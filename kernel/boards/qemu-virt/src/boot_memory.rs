//! The boot wiring of QEMU virt: the boot memory map of the device tree that
//! QEMU's loader places at the start of RAM, the page ownership table of the
//! kernel root, the two kernel table sets of the image with the execution of
//! their plans, and the call that turns the MMU on.
//!
//! Feature: krepi.platform.device-tree
//! Feature: krepi.kernel.kernel-memory
//! Feature: krepi.platform.qemu-virt-boot
//!
//! The rules are those of the contracts of the fdt and page-tables
//! components, `docs/domains/boot-platform/fdt/contract.md` and
//! `docs/domains/memory/page-tables/contract.md`. The boot storage is the
//! image, with its BSS, its stack and the pools of the kernel tables, then
//! the tree and, in an image that holds one, the boot bundle, the section
//! `.boot_bundle` of the image after its end, from `__boot_bundle_start` to
//! `__boot_bundle_end`. The layout of the lower kernel set, which
//! `krepi_arch::mmu::layout` builds, maps the text of the image
//! `ReadExecute`, its read-only data `ReadOnly`, its data, BSS and
//! stack `ReadWrite`, the pages of the tree `ReadOnly` and the registers of
//! the PL011 and of the GICv2 `Device`, at their physical addresses, and
//! leaves the guard page below the stack out; the board adds the boot bundle
//! `ReadOnly`. The direct map maps the usable ranges of the boot memory
//! map. Before it maps them, the wiring holds the ranges of the layout to
//! `address_space::check_kernel_ranges`, so that no entry of the lower
//! kernel set lies in the EL0 window.
//!
//! The boot memory map and the page ownership table are written once into
//! statics of the module, so that no frame carries them, and the two table
//! sets are statics of the image aligned to 4 KiB, which `Tables::new`
//! initializes, so they lie in its data, zero but for the record of the
//! tables in use. The parts that compute the map, the exclusions, the banks,
//! the layout and the counts of the steps of a plan are plain code, which
//! the host tests run; the statics and `wire`, which executes the plans and
//! turns the MMU on with the caches off, are compiled only for the
//! bare-metal target.

#[cfg(all(target_arch = "aarch64", target_os = "none"))]
use core::mem::MaybeUninit;

pub use krepi_arch::mmu::ImageSpans;
use krepi_arch::mmu::{self, Plan};
use krepi_kernel::fdt::{MemoryPlan, PlanError, ReservedRegion, Span};
use krepi_kernel::page_tables::{
    EXCLUSION_RECORDS, EXTENTS, Excluder, Exclusion, Layout, LayoutKind, LayoutRange,
    MAX_LAYOUT_RANGES, Ownership, OwnershipError, PhysRange, Step,
};
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
use krepi_kernel::{
    address_space::{self, Range},
    fdt::Fdt,
    page_tables::{DIRECT_MAP_TABLES, ENTRIES, KERNEL_TABLES, Tables, direct_map, kernel_map},
};

use crate::{GIC_CPU, GIC_DISTRIBUTOR, UART_BASE};
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
use krepi_arch::cpu;

#[cfg(test)]
mod tests;

/// The address at which QEMU's loader places the device tree: the start of
/// the RAM of QEMU virt, 2 MiB below the image.
pub const TREE_BASE: u64 = 0x4000_0000;

/// The arena of the page ownership table of the kernel root.
pub const ROOT_ARENA: u64 = 1;

/// The most banks of a boot memory map.
pub const BANKS: usize = 32;

/// A page, 4 KiB.
const PAGE_SIZE: u64 = 0x1000;

/// The register frame of the PL011: one page.
const UART_SIZE: u64 = PAGE_SIZE;

/// The register frame of the CPU interface of the GICv2, which follows its
/// distributor: 64 KiB.
const GIC_CPU_SIZE: u64 = 0x1_0000;

/// Bits 1 and 0 of a descriptor.
const TYPE_MASK: u64 = 0b11;

/// Bits 1 and 0 of a block descriptor.
const BLOCK: u64 = 0b01;

/// Bits 1 and 0 of a table or page descriptor.
const TABLE_OR_PAGE: u64 = 0b11;

/// The access flag `AF`, bit 10, which every leaf holds and no table
/// descriptor does.
const ACCESS_FLAG: u64 = 1 << 10;

/// The boot memory map of the RAM ranges `ram` and the reserved regions
/// `firmware` of the tree, with the boot storage of the image `image`, then
/// of the tree `tree` and then of the boot bundle `bundle`, which an empty
/// span leaves out, managing every complete page of every bank.
pub fn memory_plan(
    ram: &[Span],
    firmware: &[ReservedRegion],
    image: Span,
    tree: Span,
    bundle: Span,
) -> Result<MemoryPlan, PlanError> {
    let storage = [image, tree, bundle];
    let count = if bundle.size == 0 { 2 } else { 3 };
    MemoryPlan::all_ram(ram, &storage[..count], firmware)
}

/// The managed banks of `map` in `out`, as physical ranges in address
/// order; their number. More than [`BANKS`], which the boot memory map does
/// not admit, are `MetadataExhausted`.
pub fn banks(map: &MemoryPlan, out: &mut [PhysRange; BANKS]) -> Result<usize, OwnershipError> {
    let managed = map.managed_banks();
    if managed.len() > BANKS {
        return Err(OwnershipError::MetadataExhausted);
    }
    for (slot, bank) in out.iter_mut().zip(managed) {
        *slot = PhysRange::new(bank.start, bank.size)?;
    }
    Ok(managed.len())
}

/// The exclusions of `map` in `out`: the first span of its boot storage,
/// the image, as `Image`, its other spans as `BootStorage`, and its firmware
/// reservations as `Firmware`, in this order; their number. More than
/// `EXCLUSION_RECORDS`, which the boot memory map does not admit, are
/// `MetadataExhausted`.
pub fn exclusions(
    map: &MemoryPlan,
    out: &mut [Exclusion; EXCLUSION_RECORDS],
) -> Result<usize, OwnershipError> {
    if map.reservations().len() > EXCLUSION_RECORDS {
        return Err(OwnershipError::MetadataExhausted);
    }
    let boot = map.boot_ranges().iter().enumerate().map(|(index, span)| {
        let owner = if index == 0 {
            Excluder::Image
        } else {
            Excluder::BootStorage
        };
        (span, owner)
    });
    let firmware = map
        .firmware_ranges()
        .iter()
        .map(|span| (span, Excluder::Firmware));
    let mut count = 0;
    for (slot, (span, owner)) in out.iter_mut().zip(boot.chain(firmware)) {
        *slot = Exclusion {
            range: PhysRange::new(span.start, span.size)?,
            owner,
        };
        count += 1;
    }
    Ok(count)
}

/// The page ownership table of the kernel root, in the arena
/// [`ROOT_ARENA`], of the managed banks and the exclusions of `map`.
pub fn ownership(
    map: &MemoryPlan,
) -> Result<Ownership<EXTENTS, EXCLUSION_RECORDS>, OwnershipError> {
    let unused = PhysRange::new(0, PAGE_SIZE)?;
    let mut ranges = [unused; BANKS];
    let bank_count = banks(map, &mut ranges)?;
    let mut records = [Exclusion {
        range: unused,
        owner: Excluder::Firmware,
    }; EXCLUSION_RECORDS];
    let exclusion_count = exclusions(map, &mut records)?;
    Ownership::new(
        ROOT_ARENA,
        &ranges[..bank_count],
        &records[..exclusion_count],
    )
}

/// The layout of the lower kernel set for the image `image`, the pages
/// `tree` of the tree and the boot bundle `bundle`, with the guard page of
/// `guards`, which holds `__stack_guard`: [`mmu::layout`] with the PL011 and
/// the distributor and CPU interface of the GICv2 as its device windows, in
/// this order, and then the bundle `ReadOnly`, which an empty span leaves
/// out. A bundle that is not a range of whole pages is `InvalidRange`.
pub fn layout<'a>(
    image: &ImageSpans,
    tree: Span,
    bundle: Span,
    guards: &'a [u64; 1],
) -> Result<Layout<'a>, OwnershipError> {
    let devices = [
        Span {
            start: UART_BASE as u64,
            size: UART_SIZE,
        },
        Span {
            start: GIC_DISTRIBUTOR as u64,
            size: GIC_CPU as u64 + GIC_CPU_SIZE - GIC_DISTRIBUTOR as u64,
        },
    ];
    let mut layout = mmu::layout(image, tree, &devices, guards)?;
    if bundle.size != 0 {
        if layout.count >= MAX_LAYOUT_RANGES {
            return Err(OwnershipError::MetadataExhausted);
        }
        if !bundle.start.is_multiple_of(PAGE_SIZE) || !bundle.size.is_multiple_of(PAGE_SIZE) {
            return Err(OwnershipError::InvalidRange);
        }
        layout.ranges[layout.count] = LayoutRange {
            range: PhysRange::new(bundle.start, bundle.size)?,
            kind: LayoutKind::ReadOnly,
        };
        layout.count += 1;
    }
    Ok(layout)
}

/// The counts of the steps of the plans of one table set: the tables in
/// use, the blocks and the pages that they map.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Counts {
    /// The tables: the root, which `Tables::new` puts in use, and one for
    /// each `Zero` step.
    pub tables: usize,
    /// The `Store` steps of a block descriptor.
    pub blocks: usize,
    /// The `Store` steps of a page descriptor.
    pub pages: usize,
}

impl Counts {
    /// The counts of a set that no plan has written: its root.
    pub const fn new() -> Counts {
        Counts {
            tables: 1,
            blocks: 0,
            pages: 0,
        }
    }

    /// Counts `step`: a `Zero` as a table, a `Store` of bits 1 and 0 `0b01`
    /// as a block and one of `0b11` with the access flag as a page; a table
    /// descriptor, which holds no attribute, and the barriers count as
    /// nothing.
    pub fn count(&mut self, step: Step) {
        match step {
            Step::Zero(_) => self.tables += 1,
            Step::Store(_, _, descriptor) if descriptor & TYPE_MASK == BLOCK => self.blocks += 1,
            Step::Store(_, _, descriptor)
                if descriptor & TYPE_MASK == TABLE_OR_PAGE && descriptor & ACCESS_FLAG != 0 =>
            {
                self.pages += 1
            }
            _ => {}
        }
    }
}

impl Default for Counts {
    fn default() -> Counts {
        Counts::new()
    }
}

/// A plan that counts each step that it passes on into `counts`.
pub struct Counted<'c, P> {
    /// The plan.
    pub plan: P,
    /// The counts.
    pub counts: &'c mut Counts,
}

impl<const N: usize, P: Plan<N>> Plan<N> for Counted<'_, P> {
    fn next_step(&mut self) -> Option<Step> {
        let step = self.plan.next_step()?;
        self.counts.count(step);
        Some(step)
    }
}

/// A table set at the alignment of a table, 4 KiB: the set is the only
/// field, at offset 0, and its pool comes first, so the address of the
/// static is the address of table 0.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
#[repr(C, align(4096))]
struct Aligned<T>(T);

/// The lower kernel set, of 32 tables.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
static mut LOWER: Aligned<Tables<KERNEL_TABLES, false>> =
    Aligned(Tables::new([[0; ENTRIES]; KERNEL_TABLES]));

/// The direct map's set, of 80 tables.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
static mut DIRECT: Aligned<Tables<DIRECT_MAP_TABLES, true>> =
    Aligned(Tables::new([[0; ENTRIES]; DIRECT_MAP_TABLES]));

/// The boot memory map, which `wire` writes once.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
static mut MEMORY: MaybeUninit<MemoryPlan> = MaybeUninit::uninit();

/// The page ownership table of the kernel root, as the result of
/// [`ownership`], which `wire` writes once and stops on unless it is `Ok`.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
static mut OWNERSHIP: MaybeUninit<Result<Ownership<EXTENTS, EXCLUSION_RECORDS>, OwnershipError>> =
    MaybeUninit::uninit();

/// What the boot wiring leaves: the span of the tree, the link symbols of
/// the image, the span of the boot bundle, the physical address size, the
/// counts of the plans of the two kernel table sets, the lower kernel set
/// with the address of its pool, the boot memory map and the page ownership
/// table of the kernel root, from which the boot wiring of the object table
/// carves its storage.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub struct Wired {
    /// The span of the tree, of its `totalsize`.
    pub tree: Span,
    /// The link symbols of the image.
    pub image: ImageSpans,
    /// The span of the boot bundle, empty in an image that holds none.
    pub bundle: Span,
    /// The physical address size of the CPU.
    pub bits: u8,
    /// The counts of the plan of the lower kernel set.
    pub lower: Counts,
    /// The counts of the plan of the direct map.
    pub direct: Counts,
    /// The lower kernel set, which no plan changes after the wiring, the
    /// source of the copy of each address space.
    pub kernel_tables: &'static Tables<KERNEL_TABLES, false>,
    /// The address of the pool of the lower kernel set, of its root.
    pub kernel_base: u64,
    /// The boot memory map.
    pub memory: &'static MemoryPlan,
    /// The page ownership table of the kernel root.
    pub ownership: &'static mut Ownership<EXTENTS, EXCLUSION_RECORDS>,
}

/// Builds the boot memory, the kernel tables and the page ownership table
/// from the device tree `tree`, and turns the MMU on with the caches off:
/// it parses the tree; writes the boot memory map of its memory with the
/// image, the tree and the boot bundle of the image as boot storage, and the
/// page ownership table of the kernel root; reads the physical address size
/// of the CPU; checks the ranges of the layout with
/// `address_space::check_kernel_ranges`; executes the plans of `kernel_map`
/// with the layout of the image and of `direct_map` with the boot memory
/// map on the two kernel table sets, counting their steps; and calls
/// `mmu::enable` with their roots.
///
/// # Panics
///
/// Panics with a static message when a step fails: `MMU must be off`,
/// `invalid device tree`, `boot memory map rejected`, `page ownership table
/// rejected`, `unsupported physical address size`, `kernel tables
/// rejected` and, for a range of the layout above the start of the EL0
/// window, `address-space: KernelLayout`.
///
/// # Safety
///
/// It is called once, on the boot CPU at EL1, with every exception masked
/// and the MMU off. `tree` holds the tree that QEMU's loader placed at
/// [`TREE_BASE`], below the image, which nothing writes while the kernel
/// runs.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub unsafe fn wire(tree: &'static [u8]) -> Wired {
    // The link script defines these symbols; only their addresses are read.
    unsafe extern "C" {
        static __text_start: u8;
        static __text_end: u8;
        static __rodata_start: u8;
        static __rodata_end: u8;
        static __stack_guard: u8;
        static __stack_bottom: u8;
        static __image_end: u8;
        static __boot_bundle_start: u8;
        static __boot_bundle_end: u8;
    }
    assert!(cpu::system_control() & 1 == 0, "MMU must be off");
    let Ok(fdt) = Fdt::parse(tree) else {
        panic!("invalid device tree")
    };
    let tree_span = Span {
        start: tree.as_ptr().addr() as u64,
        size: fdt.total_size(),
    };
    let image = ImageSpans {
        text_start: (&raw const __text_start).addr() as u64,
        text_end: (&raw const __text_end).addr() as u64,
        rodata_start: (&raw const __rodata_start).addr() as u64,
        rodata_end: (&raw const __rodata_end).addr() as u64,
        stack_guard: (&raw const __stack_guard).addr() as u64,
        stack_bottom: (&raw const __stack_bottom).addr() as u64,
        image_end: (&raw const __image_end).addr() as u64,
    };
    let bundle_start = (&raw const __boot_bundle_start).addr() as u64;
    let bundle = Span {
        start: bundle_start,
        size: ((&raw const __boot_bundle_end).addr() as u64).wrapping_sub(bundle_start),
    };
    let memory_slot = &raw mut MEMORY;
    let ownership_slot = &raw mut OWNERSHIP;
    // SAFETY: `wire` runs once, so no other reference to `MEMORY` exists or
    // has existed; the map is written here and only read afterwards.
    let memory = store_memory(
        unsafe { &mut *memory_slot },
        fdt,
        image.span(),
        tree_span,
        bundle,
    );
    // SAFETY: as for `MEMORY`; nothing else forms a reference to the table,
    // and `Wired` hands on the one reference that `store_ownership` returns.
    let ownership = store_ownership(unsafe { &mut *ownership_slot }, memory);
    let Some(bits) = mmu::physical_width() else {
        panic!("unsupported physical address size")
    };
    let Some(tree_pages) = memory.boot_ranges().get(1).copied() else {
        panic!("boot memory map rejected")
    };
    let guards = [image.stack_guard];
    let Ok(layout) = layout(&image, tree_pages, bundle, &guards) else {
        panic!("kernel tables rejected")
    };
    let mut ranges = [Range { start: 0, end: 0 }; MAX_LAYOUT_RANGES];
    let count = layout.count.min(MAX_LAYOUT_RANGES);
    for (slot, range) in ranges.iter_mut().zip(&layout.ranges[..count]) {
        slot.start = range.range.start();
        slot.end = slot.start + range.range.size();
    }
    if address_space::check_kernel_ranges(&ranges[..count]).is_err() {
        panic!("address-space: KernelLayout")
    }
    let lower = &raw mut LOWER;
    let direct = &raw mut DIRECT;
    let base_lower = lower.expose_provenance() as u64;
    let base_direct = direct.expose_provenance() as u64;
    // SAFETY: `wire` runs once, so these are the only references to the two
    // sets, and the plans below are their only users. Each set is the first
    // field of its `Aligned` static, at offset 0, and its pool the first
    // field of the set, `#[repr(C)]`, so `[base, base + 4096 N)` is its pool,
    // aligned to 4 KiB, whose provenance the lines above exposed. The image
    // runs at its load address, so the CPU reaches the pool at its physical
    // address with the MMU off, and with the MMU on through the `ReadWrite`
    // range of the layout that holds the data of the image. Only the plans of
    // `kernel_map` and `direct_map` write the pools, through these handles;
    // a plan reads an entry only before its own steps write it, and the
    // references are not used after the plans. That argument is not shown
    // under either aliasing model of Rust, Stacked Borrows or Tree Borrows:
    // each plan holds its shared reference to its set while `apply` stores
    // into the set, and Miri reports undefined behaviour for a host copy of
    // these calls under both models, whether the plan is passed by value or
    // by reference, as the `SAFETY` comments of the stores of
    // `krepi_arch::mmu` state. The open obligations leave the question to the
    // proof of the unsafe sites; a later design of the core, in which a plan
    // holds no reference while it executes, removes it.
    let (set_lower, set_direct, mut pool_lower, mut pool_direct) = unsafe {
        (
            &mut (*lower).0,
            &mut (*direct).0,
            mmu::Pool::<KERNEL_TABLES>::new(base_lower),
            mmu::Pool::<DIRECT_MAP_TABLES>::new(base_direct),
        )
    };
    let mut counts_lower = Counts::new();
    let Ok(plan) = kernel_map(set_lower, layout, base_lower, bits) else {
        panic!("kernel tables rejected")
    };
    let plan = Counted {
        plan,
        counts: &mut counts_lower,
    };
    mmu::apply(&mut pool_lower, plan);
    let mut counts_direct = Counts::new();
    let Ok(plan) = direct_map(set_direct, memory, base_direct, bits) else {
        panic!("kernel tables rejected")
    };
    let plan = Counted {
        plan,
        counts: &mut counts_direct,
    };
    mmu::apply(&mut pool_direct, plan);
    // SAFETY: the MMU is off, as checked above, and every exception masked,
    // as the caller vouches. Both plans were executed to their last step, a
    // `Sync`, and no plan changes either set afterwards. The lower set maps
    // the text, with the exception vectors, the data, the BSS and the stack
    // of the image, the tree and the PL011 at their physical addresses with
    // kinds that allow the accesses of the code after the call, and `bits`
    // is what `physical_width` reported. The caches stay off.
    unsafe { mmu::enable(base_lower, base_direct, bits, false) };
    // SAFETY: a new shared reference, formed from the storage of the lower
    // set after its plan was executed to its last step, a `Sync`, as
    // `mmu::Pool::new` asks of a later access; no plan writes the set again,
    // and the copies of the set into the tables of each address space only
    // read it.
    let kernel_tables: &'static Tables<KERNEL_TABLES, false> = unsafe { &(*lower).0 };
    Wired {
        tree: tree_span,
        image,
        bundle,
        bits,
        lower: counts_lower,
        direct: counts_direct,
        kernel_tables,
        kernel_base: base_lower,
        memory,
        ownership,
    }
}

/// Writes the boot memory map of `tree`, with the image `image`, the tree
/// `tree_span` and the boot bundle `bundle` as boot storage, into `slot`,
/// and returns it. It is a call of its own, so that the discovery and its
/// copies leave the stack before the next step.
///
/// # Panics
///
/// Panics with `boot memory map rejected` on an error of the discovery or
/// of the map.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
#[inline(never)]
fn store_memory(
    slot: &'static mut MaybeUninit<MemoryPlan>,
    tree: Fdt<'_>,
    image: Span,
    tree_span: Span,
    bundle: Span,
) -> &'static MemoryPlan {
    let Ok(found) = tree.discover_memory() else {
        panic!("boot memory map rejected")
    };
    let Ok(map) = memory_plan(found.ram(), found.reserved(), image, tree_span, bundle) else {
        panic!("boot memory map rejected")
    };
    slot.write(map)
}

/// Writes the page ownership table of the kernel root of `memory` into
/// `slot` and returns it. The result of [`ownership`] goes into the slot
/// whole and is matched there, so that the frame holds the one copy that
/// the call returns into, and no second copy of its payload. Not inlined,
/// so that this copy and the temporaries of the table leave the stack
/// before the next step of `wire`.
///
/// # Panics
///
/// Panics with `page ownership table rejected` on an error.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
#[inline(never)]
fn store_ownership(
    slot: &'static mut MaybeUninit<Result<Ownership<EXTENTS, EXCLUSION_RECORDS>, OwnershipError>>,
    memory: &MemoryPlan,
) -> &'static mut Ownership<EXTENTS, EXCLUSION_RECORDS> {
    match slot.write(ownership(memory)) {
        Ok(table) => table,
        Err(_) => panic!("page ownership table rejected"),
    }
}
