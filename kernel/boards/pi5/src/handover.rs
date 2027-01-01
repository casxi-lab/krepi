//! The hand-over of the Raspberry Pi 5: the device tree whose address the
//! firmware passes in `x0`, checked against the hand-over profile of the
//! board, its resources and boot memory map, the two kernel table sets of
//! the image with the execution of their plans, the invalidation of the
//! image in the caches, and the call that turns the MMU on with the caches
//! on.
//!
//! Feature: krepi.platform.pi5-boot
//!
//! The rules are those of the contracts of the fdt and page-tables
//! components, `docs/domains/boot-platform/fdt/contract.md` and
//! `docs/domains/memory/page-tables/contract.md`, and of the cache
//! maintenance of the boot component. The firmware loads the image at
//! [`IMAGE_START`] and the tree at the address that `config.txt` gives,
//! `0x1000_0000`, within the window that `device_tree_end` closes at
//! `0x1020_0000`; the board takes the address from `x0` as given and
//! compares it with no constant. The image with its BSS, stack and tables
//! lies in [`IMAGE_WINDOW`], below the tree.
//!
//! A search for free memory in the boot memory starts at
//! [`SEARCH_FLOOR`] at the lowest, above the windows of the image and of the
//! tree: the boot memory knows only the image as it is linked and the tree,
//! not the rest of the window of the image, which the boot bundle of a
//! later image fills. [`find_available`] is the one search of the boot memory
//! of the board. The boot wiring of the object table carves its storage
//! from the lowest free page right after the image, at the start of the
//! window that the link script leaves for a later boot bundle.
//!
//! The parts that compute these bounds are plain code, which the host tests
//! run; the statics and `wire`, which reads the tree, executes the plans,
//! invalidates the image and turns the MMU on, are compiled only for the
//! bare-metal target. A step of `wire` that fails writes the failure record
//! `CASXI_HANDOVER_FAIL` to UART10, with the step and what it refused, and
//! then panics with its static message.

#[cfg(all(target_arch = "aarch64", target_os = "none"))]
use core::fmt::Debug;
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
use core::mem::MaybeUninit;
use core::ops::Range;

use krepi_kernel::fdt::{BootMemory, Error, HandOverProfile, Span};
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
use krepi_kernel::{
    fdt::Fdt,
    page_tables::{DIRECT_MAP_TABLES, ENTRIES, KERNEL_TABLES, Tables, direct_map, kernel_map},
};

#[cfg(all(target_arch = "aarch64", target_os = "none"))]
use crate::resources::{Devices, Resources};
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
use crate::uart10;
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
use krepi_arch::mmu::ImageSpans;
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
use krepi_arch::mmu::{Counted, Counts};
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
use krepi_arch::{cache, cpu, mmu};

#[cfg(test)]
mod tests;

/// The hand-over profile of the Raspberry Pi 5, which the board gives
/// `Fdt::discover_boot_memory`: a tree of at most 128 KiB, at a multiple of
/// 8, whose root `compatible` holds `raspberrypi,5-model-b` and
/// `brcm,bcm2712`.
pub const HAND_OVER: HandOverProfile<'static> = HandOverProfile {
    max_blob_size: 0x2_0000,
    alignment_log2: 3,
    compatible: b"raspberrypi,5-model-b\0brcm,bcm2712\0",
};

/// The address at which the firmware loads the image, `kernel_address` of
/// `config.txt`, and its first instruction, `_start`.
pub const IMAGE_START: u64 = 0x8_0000;

/// The window of the image with its boot bundle, below the tree:
/// `[0x8_0000, 0x1000_0000)`. The link script requires the image to end
/// within it.
pub const IMAGE_WINDOW: Range<u64> = IMAGE_START..0x1000_0000;

/// The end of the window of the tree, `device_tree_end` of `config.txt`,
/// and the lowest address of a search of the boot memory for free memory.
pub const SEARCH_FLOOR: u64 = 0x1020_0000;

/// The size of the header of a device tree, which holds its `totalsize` at
/// offset 4.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
const HEADER_SIZE: usize = 40;

/// The span of `size` bytes aligned to `alignment` in `[minimum, limit)` of
/// `BootMemory::find_available` on `memory`, with `minimum` raised to
/// [`SEARCH_FLOOR`] when it is below, so that the span lies above the
/// windows of the image and of the tree; the errors of
/// `BootMemory::find_available`, among them `EmptyRegion` when the raised
/// minimum is not below `limit`.
pub fn find_available(
    memory: &BootMemory,
    size: u64,
    alignment: u64,
    minimum: u64,
    limit: u64,
) -> Result<Option<Span>, Error> {
    let minimum = if minimum < SEARCH_FLOOR {
        SEARCH_FLOOR
    } else {
        minimum
    };
    memory.find_available(size, alignment, minimum, limit)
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

/// The resources of the tree, which `wire` writes once.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
static mut RESOURCES: MaybeUninit<Resources> = MaybeUninit::uninit();

/// What the hand-over leaves: the span of the tree, the link symbols of the
/// image, the physical address size, the range of the image that it
/// invalidated in the caches, the resources of the tree and the counts of
/// the direct map.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub struct Wired {
    /// The span of the tree, from the address that the firmware passed, of
    /// its `totalsize`.
    pub tree: Span,
    /// The link symbols of the image.
    pub image: ImageSpans,
    /// The physical address size of the CPU.
    pub bits: u8,
    /// The range that `cache::invalidate_handoff_image` invalidated.
    pub invalidated: Span,
    /// The resources of the tree.
    pub resources: &'static Resources,
    /// The counts of the plan of the direct map.
    pub direct: Counts,
}

/// Takes over from the firmware with the device tree at `dtb`: forms the
/// slice of the tree and parses it; writes its resources, with the boot
/// memory of the hand-over profile and the boot memory map of all its RAM;
/// calls `devices` with them and the tree, for the devices that the image
/// brings up while the MMU is off; reads the physical address size of the
/// CPU; executes the plans of `kernel_map` with the layout of the image, the
/// tree, UART10, the GIC-400 and the windows that `devices` returned, at most
/// [`DEVICE_WINDOWS`], and of `direct_map` with the boot memory map on the two
/// kernel table sets; invalidates the whole image in the caches, from
/// `__text_start` to `__image_end`, within [`IMAGE_WINDOW`]; and turns the
/// MMU on with the caches on. It is a call of its own, so that its frame
/// leaves the stack before the boot goes on.
///
/// # Panics
///
/// Panics with a static message when a step fails: `MMU must be off`,
/// `device tree address out of bounds`, `device tree size out of bounds`,
/// `invalid device tree`, `Pi 5 resources rejected`, `unsupported physical
/// address size`, `kernel tables rejected`, and `bounded image cache walk`
/// from the invalidation. Before the panic, the steps `address`, `size`,
/// `parse`, `resources`, `tree-pages`, `layout`, `kernel-map` and
/// `direct-map` write the failure record `CASXI_HANDOVER_FAIL` with the
/// step and what it refused, as the step `rp1` of `pcie::device::start` does.
///
/// # Safety
///
/// It is called once, on the boot CPU at EL1, with every exception masked,
/// the MMU and the caches off and no other CPU running, after the cold
/// entry has cleared BSS and the stack. `dtb` is the value of `x0` at the
/// cold entry, which the firmware sets to the address of the tree that it
/// loaded into RAM above the image: its bytes, up to its `totalsize`, are
/// readable and nothing writes them while the kernel runs. The firmware
/// wrote the image and the tree to the point of coherency and left no dirty
/// line of them in a cache. From the load of the image to the return of
/// `wire` no device writes the image, neither one that the firmware left
/// running nor one that `devices` brings up: the invalidation of the image
/// would lose or keep such a write.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
#[inline(never)]
pub unsafe fn wire<W: AsRef<[Span]>>(
    dtb: u64,
    devices: impl FnOnce(&mut Resources, Fdt<'_>) -> W,
) -> Wired {
    // The link script defines these symbols; only their addresses are read.
    unsafe extern "C" {
        static __text_start: u8;
        static __text_end: u8;
        static __rodata_start: u8;
        static __rodata_end: u8;
        static __stack_guard: u8;
        static __stack_bottom: u8;
        static __image_end: u8;
    }
    assert!(cpu::system_control() & 1 == 0, "MMU must be off");
    let image = ImageSpans {
        text_start: (&raw const __text_start).addr() as u64,
        text_end: (&raw const __text_end).addr() as u64,
        rodata_start: (&raw const __rodata_start).addr() as u64,
        rodata_end: (&raw const __rodata_end).addr() as u64,
        stack_guard: (&raw const __stack_guard).addr() as u64,
        stack_bottom: (&raw const __stack_bottom).addr() as u64,
        image_end: (&raw const __image_end).addr() as u64,
    };
    // SAFETY: the caller vouches that `dtb` is the address of the tree that
    // the firmware loaded, above the image, which nothing writes.
    let tree = unsafe { device_tree(dtb, image.image_end) };
    let Ok(fdt) = Fdt::parse(tree).inspect_err(|error| report("parse", error)) else {
        panic!("invalid device tree")
    };
    let tree_span = Span {
        start: dtb,
        size: fdt.total_size(),
    };
    let slot = &raw mut RESOURCES;
    // SAFETY: `wire` runs once, so no other reference to `RESOURCES` exists
    // or has existed. The resources are written here, `devices` may add to
    // them through this reference, and after it they are only read.
    let resources = store_resources(unsafe { &mut *slot }, fdt, dtb, image.span());
    let others = devices(resources, fdt);
    let resources: &'static Resources = resources;
    let Some(bits) = mmu::physical_width() else {
        panic!("unsupported physical address size")
    };
    let Some(tree_pages) = resources.memory.boot_ranges().get(1).copied() else {
        report("tree-pages", &None::<Span>);
        panic!("Pi 5 resources rejected")
    };
    let guards = [image.stack_guard];
    let (devices, count) = device_windows(&resources.devices, others.as_ref());
    let layout = mmu::layout(&image, tree_pages, &devices[..count], &guards);
    let Ok(layout) = layout.inspect_err(|error| report("layout", error)) else {
        panic!("kernel tables rejected")
    };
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
    // references are not used after the plans. As for the boot wiring of
    // QEMU virt, that argument is not shown under either aliasing model of
    // Rust, as the `SAFETY` comments of the stores of `krepi_arch::mmu`
    // state; the open obligations leave the question to the proof of the
    // unsafe sites.
    let (set_lower, set_direct, mut pool_lower, mut pool_direct) = unsafe {
        (
            &mut (*lower).0,
            &mut (*direct).0,
            mmu::Pool::<KERNEL_TABLES>::new(base_lower),
            mmu::Pool::<DIRECT_MAP_TABLES>::new(base_direct),
        )
    };
    let plan = kernel_map(set_lower, layout, base_lower, bits);
    let Ok(plan) = plan.inspect_err(|error| report("kernel-map", error)) else {
        panic!("kernel tables rejected")
    };
    mmu::apply(&mut pool_lower, plan);
    let plan = direct_map(set_direct, &resources.memory, base_direct, bits);
    let Ok(plan) = plan.inspect_err(|error| report("direct-map", error)) else {
        panic!("kernel tables rejected")
    };
    let mut direct = Counts::new();
    let counts = &mut direct;
    mmu::apply(&mut pool_direct, Counted { plan, counts });
    let invalidated = image.span();
    // SAFETY: the CPU runs at EL1 with the MMU and the caches off and every
    // exception masked, and no other CPU runs, as the caller vouches.
    // `invalidated` is the whole image, its BSS, stack and the two table
    // sets among it, at its physical address, from `__text_start`, the start
    // of `IMAGE_WINDOW`, to `__image_end`, which the link script keeps in
    // the window; the kernel owns it alone. The firmware left no dirty line
    // of it, and since then no device has written it, as the caller vouches,
    // so only this CPU has, with the caches off, and the invalidation loses
    // no write. The window holds neither the tree nor a reservation of
    // another owner.
    unsafe { cache::invalidate_handoff_image(invalidated.start, invalidated.size, IMAGE_WINDOW) };
    // SAFETY: the MMU is off, as checked above, and every exception masked,
    // as the caller vouches. Both plans were executed to their last step, a
    // `Sync`, and no plan changes either set afterwards. The lower set maps
    // the text, with the exception vectors, the data, the BSS and the stack
    // of the image, the tree, UART10 and the GIC-400 at their physical
    // addresses with kinds that allow the accesses of the code after the
    // call, and `bits` is what `physical_width` reported. The invalidation
    // above is the cache maintenance that turning the caches on requires.
    unsafe { mmu::enable(base_lower, base_direct, bits, true) };
    Wired {
        tree: tree_span,
        image,
        bits,
        invalidated,
        resources,
        direct,
    }
}

/// Writes the failure record of the step `step` of [`wire`], before the
/// panic of that step: `CASXI_HANDOVER_FAIL step=<step> error=<error>`,
/// `error` in its `Debug` form. That is the error that the step returned,
/// with its inner error, such as `Fdt(Overlap)`; for `address` the refused
/// `x0` in 16 hexadecimal digits, for `size` the refused `totalsize` in
/// decimal, and for `tree-pages` `None`, the missing span of the tree.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub fn report(step: &str, error: &dyn Debug) {
    uart10::print(format_args!(
        "CASXI_HANDOVER_FAIL step={step} error={error:?}\n"
    ));
}

/// The most windows that the devices of an image add to those of UART10 and
/// the GIC-400; with the parts of the image and the tree they fit a layout.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub const DEVICE_WINDOWS: usize = 8;

/// The windows of the devices that the lower kernel set maps, and their
/// number: UART10, the distributor and the CPU interface of the GIC-400 as
/// one window, and `others`.
///
/// # Panics
///
/// Panics when `others` has more than [`DEVICE_WINDOWS`] windows.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
fn device_windows(devices: &Devices, others: &[Span]) -> ([Span; 2 + DEVICE_WINDOWS], usize) {
    let regions = devices.regions();
    let (distributor, interface) = (regions[1], regions[2]);
    let mut windows = [devices.uart(); 2 + DEVICE_WINDOWS];
    windows[1] = Span {
        start: distributor.start,
        size: interface.start + interface.size - distributor.start,
    };
    windows[2..][..others.len()].copy_from_slice(others);
    (windows, 2 + others.len())
}

/// The tree at `dtb`: the slice of its 40-byte header, then of its
/// `totalsize` bytes once that is at least 40 and at most the
/// `max_blob_size` of [`HAND_OVER`], 128 KiB.
///
/// # Panics
///
/// Panics with `device tree address out of bounds` when `dtb` is not a
/// multiple of 8 or lies below `image_end`, the end of the image, before any
/// read, and with `device tree size out of bounds` on another `totalsize`,
/// after the failure record of `dtb` or of the `totalsize`.
///
/// # Safety
///
/// As for [`wire`]: `dtb` is the address of the tree that the firmware
/// loaded into RAM above the image, which nothing writes.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
unsafe fn device_tree(dtb: u64, image_end: u64) -> &'static [u8] {
    if !(dtb.is_multiple_of(8)
        && dtb >= image_end
        && dtb.checked_add(HAND_OVER.max_blob_size).is_some())
    {
        report("address", &format_args!("{dtb:#018x}"));
        panic!("device tree address out of bounds");
    }
    let base = core::ptr::with_exposed_provenance::<u8>(dtb as usize);
    // SAFETY: the 40 bytes at `dtb` are RAM above the image, where the
    // firmware placed the tree, which the CPU reads with the MMU off and
    // which nothing writes while the kernel runs; a byte slice needs no
    // alignment.
    let header = unsafe { core::slice::from_raw_parts(base, HEADER_SIZE) };
    let size = u32::from_be_bytes([header[4], header[5], header[6], header[7]]);
    let size = u64::from(size);
    if !(HEADER_SIZE as u64..=HAND_OVER.max_blob_size).contains(&size) {
        report("size", &size);
        panic!("device tree size out of bounds");
    }
    // SAFETY: the `size` bytes from `dtb` hold the tree, which the firmware
    // loaded whole into RAM above the image, as the caller vouches, and
    // which nothing writes while the kernel runs.
    unsafe { core::slice::from_raw_parts(base, size as usize) }
}

/// Writes the resources of `tree` at `dtb` with the image `image` into
/// `slot`, and returns them. It is a call of its own, so that the discovery
/// and its copies leave the stack before the next step.
///
/// # Panics
///
/// Panics with `Pi 5 resources rejected` on an error of the resources,
/// after its failure record.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
#[inline(never)]
fn store_resources(
    slot: &'static mut MaybeUninit<Resources>,
    tree: Fdt<'_>,
    dtb: u64,
    image: Span,
) -> &'static mut Resources {
    let resources = Resources::discover(tree, dtb, image);
    let Ok(resources) = resources.inspect_err(|error| report("resources", error)) else {
        panic!("Pi 5 resources rejected")
    };
    slot.write(resources)
}
