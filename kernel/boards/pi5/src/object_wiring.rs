//! The boot wiring of the object table on the Raspberry Pi 5: the default
//! capacity record of the board, its encoding and checks, the page
//! ownership table of the kernel root, which it builds from the boot memory
//! map of the hand-over, and the carving of the storage of the object table
//! from that table.
//!
//! Feature: krepi.kernel.object-table
//!
//! The rules are those of the contract of the objects component,
//! `docs/domains/objects-capabilities/objects/contract.md`. Once the
//! hand-over has turned the MMU on with the caches on, this wiring builds
//! the page ownership table of the kernel root with `Ownership::new` from
//! the boot memory map of the hand-over: its managed banks, the image as
//! the image, the tree as boot storage and the firmware reservations. It
//! encodes the record and checks it with `objects::validate_capacities`
//! against the free pages of the table, then with [`check_threads`], the
//! thread capacity against the records of a ledger, `ledger::MAX_THREADS`,
//! before it carves anything. It then
//! carves the eight allocations of `Capacities::allocations` in their
//! order, each in one step of zeroing before publication:
//! `Ownership::choose` at an alignment of one page and a low placement
//! without a window, the zeroing of the chosen pages through the direct
//! map, and `Ownership::assign`. The lowest free pages lie right after the
//! image, in the window that `config.txt` leaves it below the tree. A check
//! or an allocation that fails stops the boot with a panic whose static
//! message names the component and its error, `objects: <error>` or
//! `ledger: RecordCapacity`.
//!
//! The parts of the boot that later components carve are passed as they
//! are: no pages for other holders, one segment of the table pool
//! that the address-space component names, and the CPUs of the CPU nodes of
//! the tree, four on the board, of which only CPU 0 runs. The record, its
//! encoding, the page ownership table of a map, the free pages and the
//! carving with a given zeroing are plain code, which the host tests run;
//! [`carve`], which reads the tree and zeroes through the direct map, is
//! compiled only for the bare-metal target. The page ownership table is
//! written once into a static of the module, so that no frame carries it,
//! and [`Carved`] hands it on with the storage.

#[cfg(all(target_arch = "aarch64", target_os = "none"))]
use core::mem::MaybeUninit;

use krepi_kernel::address_space::SEGMENT_PAGES;
use krepi_kernel::fdt::{AffinityLevel, CpuProfile, MemoryPlan, PsciConduit};
use krepi_kernel::ledger::MAX_THREADS;
use krepi_kernel::objects::{Allocation, ObjectError};
use krepi_kernel::page_tables::{
    Direction, EXCLUSION_RECORDS, EXTENTS, Excluder, Exclusion, Ownership, OwnershipError,
    PhysRange, Placement,
};
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
use {
    crate::handover::Wired,
    krepi_arch::mmu,
    krepi_kernel::{
        fdt::Fdt,
        objects::{Capacities, validate_capacities},
    },
};

#[cfg(test)]
mod tests;

/// The bytes of a capacity record: its object part, its VM part and its
/// loading part.
pub const RECORD_BYTES: usize = 92;

/// The pages of the segment of one process slot in the table pool,
/// `SEGMENT_PAGES` of the address-space contract, which carves the pool; the
/// checks count one segment for each process.
pub const TABLE_POOL: u64 = SEGMENT_PAGES;

/// The pages that the boot carves for other holders before the root: none,
/// as no other component carves its storage yet.
pub const OTHER_PAGES: u64 = 0;

/// The number of the first pool of the object table of the kernel root.
pub const FIRST_POOL: u64 = 1;

/// The arena of the page ownership table of the kernel root.
pub const ROOT_ARENA: u64 = 1;

/// The most banks of a boot memory map.
pub const BANKS: usize = 32;

/// A page, 4 KiB.
const PAGE_SIZE: u64 = 0x1000;

/// The placement of every allocation: from the lowest free extent, without a
/// window.
const LOW: Placement = Placement {
    direction: Direction::Low,
    window: None,
};

/// The CPU profile of the Raspberry Pi 5: PSCI over SMC, CPU IDs at
/// affinity level 1, exactly four CPUs, an `enable-method` also on CPU 0,
/// and no timer interrupts that the core checks.
pub const CPU_PROFILE: CpuProfile = CpuProfile {
    conduit: PsciConduit::Smc,
    affinity_level: AffinityLevel::Aff1,
    cpu_counts: 1 << 4,
    cpu0_enable_method: true,
    timer_interrupts: None,
};

/// A capacity record: the twelve fields of its object part, the four of its
/// VM part and the seven of its loading part, unsigned 32-bit and named as
/// the contracts name them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Record {
    /// The capacity of the process pool.
    pub processes: u32,
    /// The capacity of the thread pool.
    pub threads: u32,
    /// The capacity of the endpoint pool.
    pub endpoints: u32,
    /// The capacity of the notification pool.
    pub notifications: u32,
    /// The capacity of the device-grant pool.
    pub device_grants: u32,
    /// The slots of the capability table of each process.
    pub capability_slots: u32,
    /// The rows of the VM region table of each process.
    pub vm_regions: u32,
    /// The control reserve of the process pool.
    pub reserved_processes: u32,
    /// The control reserve of the thread pool.
    pub reserved_threads: u32,
    /// The control reserve of the endpoint pool.
    pub reserved_endpoints: u32,
    /// The control reserve of the notification pool.
    pub reserved_notifications: u32,
    /// The control reserve of the device-grant pool.
    pub reserved_device_grants: u32,
    /// The root's starting limit of committed VM pages.
    pub root_vm_pages: u32,
    /// The cap of the committed VM pages of each process.
    pub vm_page_cap: u32,
    /// The frames of the page pool.
    pub pool_pages: u32,
    /// The reserved field of the VM part, 0.
    pub vm_reserved: u32,
    /// The pages of the image window of every child.
    pub image_window_pages: u32,
    /// The segments of the plan of an image at most.
    pub image_segments: u32,
    /// The private pages of an image at most.
    pub image_private_pages: u32,
    /// The pages of the initial stack of every child.
    pub image_stack_pages: u32,
    /// The root's starting limit of private pages of loaded images.
    pub root_private_pages: u32,
    /// The pages of the boot bundle at most.
    pub bundle_pages: u32,
    /// The entries of the directory of the boot bundle at most.
    pub bundle_entries: u32,
}

/// The default record of the Raspberry Pi 5, which the boot uses while the
/// boot bundle holds no capacity record, with the values of that of QEMU
/// virt: 64 processes, 256 threads, endpoints, notifications and capability
/// slots, 32 device grants, 64 VM regions, a control reserve of one process and
/// one thread, limits of 256 committed VM pages for the root and for each
/// process, and 4,096 frames in the page pool. With the table pools of its
/// processes, the write-set buffers of the four CPUs and the page pool it takes
/// about 36 MiB of the RAM of the board. The boot of this board does not check
/// the VM part and the loading part yet; a host test does.
pub const DEFAULT_CAPACITIES: Record = Record {
    processes: 64,
    threads: 256,
    endpoints: 256,
    notifications: 256,
    device_grants: 32,
    capability_slots: 256,
    vm_regions: 64,
    reserved_processes: 1,
    reserved_threads: 1,
    reserved_endpoints: 0,
    reserved_notifications: 0,
    reserved_device_grants: 0,
    // The values of QEMU virt, whose record says where each comes from.
    root_vm_pages: 256,
    vm_page_cap: 256,
    pool_pages: 4_096,
    vm_reserved: 0,
    // The provisional values of QEMU virt, whose record says where each comes
    // from.
    image_window_pages: 512,
    image_segments: 8,
    image_private_pages: 64,
    image_stack_pages: 4,
    root_private_pages: 510,
    bundle_pages: 256,
    bundle_entries: 64,
};

impl Record {
    /// The twelve fields of the object part in the order of the record.
    pub const fn fields(&self) -> [u32; 12] {
        [
            self.processes,
            self.threads,
            self.endpoints,
            self.notifications,
            self.device_grants,
            self.capability_slots,
            self.vm_regions,
            self.reserved_processes,
            self.reserved_threads,
            self.reserved_endpoints,
            self.reserved_notifications,
            self.reserved_device_grants,
        ]
    }

    /// The four fields of the VM part and the seven of the loading part, which
    /// follow the object part, in the order of the record.
    pub const fn vm_and_loading_fields(&self) -> [u32; 11] {
        [
            self.root_vm_pages,
            self.vm_page_cap,
            self.pool_pages,
            self.vm_reserved,
            self.image_window_pages,
            self.image_segments,
            self.image_private_pages,
            self.image_stack_pages,
            self.root_private_pages,
            self.bundle_pages,
            self.bundle_entries,
        ]
    }

    /// The 92 bytes of the record: the fields in their order, each
    /// little-endian, without padding.
    pub fn encode(&self) -> [u8; RECORD_BYTES] {
        let fields = self.fields().into_iter();
        let fields = fields.chain(self.vm_and_loading_fields());
        let mut bytes = [0; RECORD_BYTES];
        for (chunk, field) in bytes.as_chunks_mut::<4>().0.iter_mut().zip(fields) {
            *chunk = field.to_le_bytes();
        }
        bytes
    }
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
/// the image, as `Image`, its other spans, the tree, as `BootStorage`, and
/// its firmware reservations as `Firmware`, in this order; their number.
/// More than `EXCLUSION_RECORDS`, which the boot memory map does not admit,
/// are `MetadataExhausted`.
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
    let firmware = (map.firmware_ranges().iter()).map(|span| (span, Excluder::Firmware));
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
/// [`ROOT_ARENA`], of the managed banks and the exclusions of `map`, as
/// [`banks`] and [`exclusions`] give them; their errors, then those of
/// `Ownership::new`.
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

/// The free pages of the page ownership table that [`ownership`] builds
/// from `map`, before anything is carved: the pages of the usable ranges of
/// the map, which the table manages and does not exclude.
pub fn free_pages(map: &MemoryPlan) -> u64 {
    let mut pages = 0;
    let mut ranges = map.available_ranges();
    while let Some(range) = ranges.next() {
        pages += range.size / PAGE_SIZE;
    }
    pages
}

/// The ranges of the eight allocations `allocations`, carved from
/// `ownership` in their order, each in one step: `choose` for the owner
/// identity of the allocation with its pages at an alignment of one page
/// and the low placement without a window, then `zero` on the chosen pages,
/// then `assign`. `zero` must complete the zeroing of every range that it
/// is given. The first allocation for which the table gives no range, or
/// whose pages it does not take, is `InsufficientMemory`; the allocations
/// before it stay held.
pub fn carve_with(
    ownership: &mut Ownership<EXTENTS, EXCLUSION_RECORDS>,
    allocations: &[Allocation; 8],
    mut zero: impl FnMut(PhysRange),
) -> Result<[PhysRange; 8], ObjectError> {
    let short = |_| ObjectError::InsufficientMemory;
    let unused = PhysRange::new(0, PAGE_SIZE).map_err(short)?;
    let mut ranges = [unused; 8];
    for (range, allocation) in ranges.iter_mut().zip(allocations) {
        let choice = ownership
            .choose(allocation.owner, allocation.pages, 1, LOW)
            .map_err(short)?;
        zero(choice.range());
        *range = ownership.assign(choice, true).map_err(short)?.range;
    }
    Ok(ranges)
}

/// The error of the check of the budget ledger: more threads than a ledger
/// has records.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RecordCapacity;

/// The check of the budget ledger on `record`: its thread capacity is at
/// most `ledger::MAX_THREADS`, the records of a ledger, and otherwise
/// [`RecordCapacity`]. It writes nothing; [`carve`] makes it after
/// `validate_capacities`.
pub fn check_threads(record: &Record) -> Result<(), RecordCapacity> {
    if record.threads as usize > MAX_THREADS {
        Err(RecordCapacity)
    } else {
        Ok(())
    }
}

/// Stops the boot with `error` of the objects component: a panic whose
/// static message is `objects: ` and the name of the error.
pub fn stop(error: ObjectError) -> ! {
    match error {
        ObjectError::InvalidConfiguration => panic!("objects: InvalidConfiguration"),
        ObjectError::InsufficientMemory => panic!("objects: InsufficientMemory"),
        ObjectError::WrongPool => panic!("objects: WrongPool"),
        ObjectError::StaleReference => panic!("objects: StaleReference"),
        ObjectError::QuotaExceeded => panic!("objects: QuotaExceeded"),
        ObjectError::PoolExhausted => panic!("objects: PoolExhausted"),
        ObjectError::InvalidState => panic!("objects: InvalidState"),
        ObjectError::WriteSetFull => panic!("objects: WriteSetFull"),
        ObjectError::InjectedFault => panic!("objects: InjectedFault"),
    }
}

/// The page ownership table of the kernel root, which [`carve`] writes once.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
static mut OWNERSHIP: MaybeUninit<Ownership<EXTENTS, EXCLUSION_RECORDS>> = MaybeUninit::uninit();

/// What the boot wiring of the object table leaves: the capacities of the
/// record, the ranges of its eight allocations, in their order, zeroed and
/// held by the page ownership table of the kernel root for their owner
/// identities, and that table.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub struct Carved {
    /// The capacities.
    pub capacities: Capacities,
    /// The ranges of the allocations.
    pub ranges: [PhysRange; 8],
    /// The page ownership table of the kernel root.
    pub ownership: &'static mut Ownership<EXTENTS, EXCLUSION_RECORDS>,
}

/// Checks `record` and carves the storage of the object table for it: it
/// reads the device tree of the hand-over `wired` and discovers its CPUs
/// with [`CPU_PROFILE`], builds the page ownership table of the kernel root
/// from the boot memory map of `wired` with [`ownership`], checks the record
/// with `validate_capacities` against [`free_pages`] of the map, with
/// [`TABLE_POOL`], the CPUs and [`OTHER_PAGES`], and then with
/// [`check_threads`], and carves the allocations of the capacities with
/// [`carve_with`], zeroing each range with `mmu::zero_frames`.
///
/// # Panics
///
/// Panics with `invalid device tree` or `CPU nodes rejected` when the CPU
/// nodes cannot be read, with `page ownership table rejected` when the
/// table cannot be built, as [`stop`] does with the error of
/// `validate_capacities` or with `InsufficientMemory` for an allocation that
/// the table cannot carve, and with `ledger: RecordCapacity` when
/// [`check_threads`] fails.
///
/// # Safety
///
/// It is called once, on the boot CPU, after `handover::wire` gave `wired`
/// with the MMU on, the lower kernel set, which maps the pages of the tree
/// `ReadOnly` at their physical addresses, in `TTBR0_EL1` and the direct
/// map, which maps every usable range of the boot memory map `ReadWrite`,
/// in `TTBR1_EL1`. The usable ranges are used by nothing else, and nothing
/// writes the tree.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub unsafe fn carve(wired: &Wired, record: &Record) -> Carved {
    let base = core::ptr::with_exposed_provenance::<u8>(wired.tree.start as usize);
    // SAFETY: `wired.tree` is the span of the tree that the hand-over
    // checked and parsed, of its `totalsize`, which the lower kernel set maps
    // `ReadOnly` at its physical address, as the caller vouches, and which
    // nothing writes; a byte slice needs no alignment.
    let tree = unsafe { core::slice::from_raw_parts(base, wired.tree.size as usize) };
    let Ok(fdt) = Fdt::parse(tree) else {
        panic!("invalid device tree")
    };
    let Ok(cpus) = fdt.discover_cpus(CPU_PROFILE) else {
        panic!("CPU nodes rejected")
    };
    let memory = &wired.resources.memory;
    let slot = &raw mut OWNERSHIP;
    // SAFETY: `carve` runs once, as the caller vouches, so no other reference
    // to `OWNERSHIP` exists or has existed; the table is written here, only
    // the carving below changes it, and `Carved` hands this one reference on.
    let table = store_ownership(unsafe { &mut *slot }, memory);
    let free = free_pages(memory);
    let capacities = match validate_capacities(
        &record.encode(),
        free,
        TABLE_POOL,
        cpus.count(),
        OTHER_PAGES,
    ) {
        Ok(capacities) => capacities,
        Err(error) => stop(error),
    };
    if check_threads(record).is_err() {
        panic!("ledger: RecordCapacity");
    }
    let zero = |range| {
        // SAFETY: the MMU is on with the direct map, which maps the usable
        // ranges `ReadWrite`, as the caller vouches; `range` holds free pages
        // of the table, which lie in those ranges, and which nothing uses
        // until `assign` publishes them, so no reference reaches their
        // bytes. `zero_frames` writes every byte of a range that the direct
        // map maps, so the zeroing completes.
        unsafe { mmu::zero_frames(range) }
    };
    match carve_with(table, &capacities.allocations(), zero) {
        Ok(ranges) => Carved {
            capacities,
            ranges,
            ownership: table,
        },
        Err(error) => stop(error),
    }
}

/// Writes the page ownership table of the kernel root of `memory` into
/// `slot`, in a call of its own, so that its temporaries leave the stack
/// before the carving, and returns it.
///
/// # Panics
///
/// Panics with `page ownership table rejected` on an error.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
#[inline(never)]
fn store_ownership(
    slot: &'static mut MaybeUninit<Ownership<EXTENTS, EXCLUSION_RECORDS>>,
    memory: &MemoryPlan,
) -> &'static mut Ownership<EXTENTS, EXCLUSION_RECORDS> {
    let Ok(table) = ownership(memory) else {
        panic!("page ownership table rejected")
    };
    slot.write(table)
}
