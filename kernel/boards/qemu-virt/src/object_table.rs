//! The boot wiring of the object table on QEMU virt: the default capacity
//! record of the board, its encoding and checks, and the carving of the
//! storage of the object table from the page ownership table of the kernel
//! root.
//!
//! Feature: krepi.kernel.object-table
//!
//! The rules are those of the contract of the objects component,
//! `docs/domains/objects-capabilities/objects/contract.md`. Once the boot
//! wiring of memory has built the page ownership table and turned the MMU
//! on, this wiring encodes the record and checks it with
//! `objects::validate_capacities` against the free pages of the table,
//! before it carves anything. It then carves the eight allocations of
//! `Capacities::allocations` in their order, each in one step of zeroing
//! before publication: `Ownership::choose` at an alignment of one page and
//! a low placement without a window, the zeroing of the chosen pages
//! through the direct map, and `Ownership::assign`. A check or an allocation
//! that fails stops the boot with a panic whose static message names the
//! component and its error, `objects: <error>`.
//!
//! The parts of the boot that later components carve are passed as they
//! are: no pages for other holders, the table pool of one address space
//! that the address-space component names, and the CPUs of the CPU nodes of
//! the tree. The record, its encoding, the free pages and the carving with a
//! given zeroing are plain code, which the host tests run; [`carve`], which
//! zeroes through the direct map, is compiled only for the bare-metal
//! target.

use krepi_kernel::fdt::{AffinityLevel, CpuProfile, MemoryPlan, PsciConduit};
use krepi_kernel::objects::{Allocation, ObjectError};
use krepi_kernel::page_tables::{
    Direction, EXCLUSION_RECORDS, EXTENTS, Ownership, PhysRange, Placement,
};
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
use {
    crate::boot_memory::Wired,
    krepi_arch::mmu,
    krepi_kernel::{
        fdt::Fdt,
        objects::{Capacities, validate_capacities},
    },
};

#[cfg(test)]
mod tests;

/// The bytes of the object part of a capacity record.
pub const RECORD_BYTES: usize = 48;

/// The pages of the table pool of one address space, `TABLES_PER_SPACE` of
/// the address-space contract, which carves the pools; the checks count one
/// pool for each process.
pub const TABLE_POOL: u64 = 32;

/// The pages that the boot carves for other holders before the root: none,
/// as no other component carves its storage yet.
pub const OTHER_PAGES: u64 = 0;

/// The number of the first pool of the object table of the kernel root.
pub const FIRST_POOL: u64 = 1;

/// A page, 4 KiB.
const PAGE_SIZE: u64 = 0x1000;

/// The placement of every allocation: from the lowest free extent, without a
/// window.
const LOW: Placement = Placement {
    direction: Direction::Low,
    window: None,
};

/// The CPU profile of QEMU virt with PSCI over HVC, the runner's machine:
/// CPU IDs at affinity level 0, one, two or four CPUs, and no
/// `enable-method` needed on CPU 0. The board does not check the timer
/// interrupts of the tree.
pub const CPU_PROFILE: CpuProfile = CpuProfile {
    conduit: PsciConduit::Hvc,
    affinity_level: AffinityLevel::Aff0,
    cpu_counts: (1 << 1) | (1 << 2) | (1 << 4),
    cpu0_enable_method: false,
    timer_interrupts: None,
};

/// The object part of a capacity record: its twelve unsigned 32-bit
/// fields, named as the contract names them.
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
}

/// The default record of QEMU virt, which the boot uses while the boot
/// bundle holds no capacity record: 64 processes, 256 threads, endpoints,
/// notifications and capability slots, 32 device grants, 64 VM regions and a
/// control reserve of one process and one thread. With the table pools of
/// its processes it takes about 9 MiB of the 128 MiB that the runner gives
/// the machine.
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
};

impl Record {
    /// The twelve fields in the order of the record.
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

    /// The 48 bytes of the object part: the fields in their order, each
    /// little-endian, without padding.
    pub fn encode(&self) -> [u8; RECORD_BYTES] {
        let mut bytes = [0; RECORD_BYTES];
        for (chunk, field) in bytes.as_chunks_mut::<4>().0.iter_mut().zip(self.fields()) {
            *chunk = field.to_le_bytes();
        }
        bytes
    }
}

/// The free pages of the page ownership table that the boot wiring of
/// memory builds from `map`, before anything is carved: the pages of the
/// usable ranges of the map, which the table manages and does not exclude.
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

/// What the boot wiring of the object table leaves: the capacities of the
/// record and the ranges of its eight allocations, in their order, zeroed
/// and held by the page ownership table for their owner identities.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub struct Carved {
    /// The capacities.
    pub capacities: Capacities,
    /// The ranges of the allocations.
    pub ranges: [PhysRange; 8],
}

/// Checks `record` and carves the storage of the object table for it from
/// the page ownership table of `wired`: it discovers the CPUs of the device
/// tree `tree` with [`CPU_PROFILE`], checks the record with
/// `validate_capacities` against [`free_pages`] of the boot memory map, with
/// [`TABLE_POOL`], the CPUs and [`OTHER_PAGES`], and carves the allocations
/// of the capacities with [`carve_with`], zeroing each range with
/// `mmu::zero_frames`.
///
/// # Panics
///
/// Panics with `invalid device tree` or `CPU nodes rejected` when the CPU
/// nodes cannot be read, and as [`stop`] does with the error of the first
/// check that fails or with `InsufficientMemory` for an allocation that the
/// table cannot carve.
///
/// # Safety
///
/// It is called once, on the boot CPU, after `boot_memory::wire` gave
/// `wired` with the MMU on and the direct map in `TTBR1_EL1`, which maps
/// every usable range of the boot memory map `ReadWrite`; the free pages of
/// the page ownership table are used by nothing else, and `tree` is the tree
/// of `wire`.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub unsafe fn carve(tree: &[u8], wired: &mut Wired, record: &Record) -> Carved {
    let Ok(fdt) = Fdt::parse(tree) else {
        panic!("invalid device tree")
    };
    let Ok(cpus) = fdt.discover_cpus(CPU_PROFILE) else {
        panic!("CPU nodes rejected")
    };
    let free = free_pages(wired.memory);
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
    let zero = |range| {
        // SAFETY: the MMU is on with the direct map, which maps the usable
        // ranges `ReadWrite`, as the caller vouches; `range` holds free pages
        // of the table, which lie in those ranges, and which nothing uses
        // until `assign` publishes them, so no reference reaches their
        // bytes. `zero_frames` writes every byte of a range that the direct
        // map maps, so the zeroing completes.
        unsafe { mmu::zero_frames(range) }
    };
    match carve_with(wired.ownership, &capacities.allocations(), zero) {
        Ok(ranges) => Carved { capacities, ranges },
        Err(error) => stop(error),
    }
}
