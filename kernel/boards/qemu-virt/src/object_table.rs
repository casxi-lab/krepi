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
//! on, this wiring checks the bytes of the record before it carves
//! anything: the VM part with `vm::check_config`, then checks 2 to 5 with
//! `objects::validate_capacities` against the free pages of the table, where
//! the page pool and its metadata, which the module `root` carves, count as
//! pages for other holders, then the check of the budget ledger, the thread
//! capacity against the records of a ledger, `ledger::MAX_THREADS`, then
//! check 6, the process capacity against the ASID capacity of the CPU, with
//! `address_space::check_processes`, and then the limits of loading, with the
//! step `Limits` of `loader::validate`. It then
//! carves the eight allocations of `Capacities::allocations` in their
//! order, each in one step of zeroing before publication:
//! `Ownership::choose` at an alignment of one page and a low placement
//! without a window, the zeroing of the chosen pages through the direct map,
//! and `Ownership::assign`. A check or an allocation that fails stops the
//! boot with a panic whose static message names the component and its
//! error, `vm: <error>`, `objects: <error>`, `ledger: RecordCapacity`,
//! `address-space: <error>` or `loader: <error>`.
//!
//! The parts of the boot that later components carve are passed as they
//! are: the pages that the boot carves for other holders before the root,
//! which its caller counts, one segment of the table pool that the
//! address-space component names, and the CPUs of the CPU nodes of the
//! tree. The record, its encoding, the free pages, the checks and the
//! carving with a given zeroing are plain code, which the host tests run;
//! [`carve`], which reads the ASID fields of the CPU and zeroes through the
//! direct map, is compiled only for the bare-metal target.

use krepi_kernel::address_space::{
    Access, AddressSpaceError, Directory, EntryKind, ROOT_STACK_PAGES, SEGMENT_PAGES,
    TABLES_PER_SPACE, check_processes,
};
use krepi_kernel::fdt::{AffinityLevel, CpuProfile, MemoryPlan, PsciConduit};
use krepi_kernel::ledger::MAX_THREADS;
use krepi_kernel::loader;
use krepi_kernel::objects::{Allocation, Capacities, ObjectError, validate_capacities};
use krepi_kernel::page_tables::{
    Direction, EXCLUSION_RECORDS, EXTENTS, Ownership, OwnershipError, PhysRange, Placement,
};
use krepi_kernel::vm::{self, Config, check_config};
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
use {
    crate::boot_memory::Wired,
    krepi_arch::{el0, mmu},
    krepi_kernel::{address_space::asid_capacity, fdt::Fdt},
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

/// The pages that the boot carves for other holders before the root in an
/// image that creates no root, beside the page pool and its metadata, which
/// [`check_record`] counts itself: none.
pub const OTHER_PAGES: u64 = 0;

/// The number of the first pool of the object table of the kernel root.
pub const FIRST_POOL: u64 = 1;

/// The first field of the loading part in a capacity record, at byte 64.
const LOADING_PART: usize = 16;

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

/// The default record of QEMU virt, which the boot uses while the boot
/// bundle holds no capacity record: 64 processes, 256 threads, endpoints,
/// notifications and capability slots, 32 device grants, 64 VM regions, a
/// control reserve of one process and one thread, limits of 256 committed VM
/// pages for the root and for each process, and 4,096 frames in the page pool.
/// With the table pools of its processes and the page pool it takes about 36
/// MiB of the 128 MiB that the runner gives the machine. Its limits of loading
/// are provisional, until the tests of these limits measure them: an image
/// window of 512 pages, 8 segments, 64 private pages and a stack of 4 for a
/// child, 510 private pages for the root, and a boot bundle of 256 pages and 64
/// entries.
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
    // The least limits that the contract of the VM component allows in a default
    // record, and a pool of 16 MiB, a provisional value, which holds the 64
    // private pages of an image for each of the 64 processes.
    root_vm_pages: 256,
    vm_page_cap: 256,
    pool_pages: 4_096,
    vm_reserved: 0,
    // The limits of the test vectors of the dispatch contract. The prototype
    // had a window of 512 KiB, 4 segments, 64 KiB of data and 16 KiB of stack.
    image_window_pages: 512,
    image_segments: 8,
    image_private_pages: 64,
    image_stack_pages: 4,
    // The most that a root plan charges: the 494 pages of the range of its
    // segments and the 16 of its stack.
    root_private_pages: 510,
    // The 1 MiB of the prototype.
    bundle_pages: 256,
    // This number has no source: it stands in for a measured one.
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

/// The ranges of the allocations `allocations`, carved from `ownership` in
/// their order, each in one step: `choose` for the owner identity of the
/// allocation with its pages at an alignment of one page and the low
/// placement without a window, then `zero` on the chosen pages, then
/// `assign`. `zero` must complete the zeroing of every range that it is
/// given. The first error of the table ends the carving; the allocations
/// before it stay held.
pub fn carve_pages<const N: usize>(
    ownership: &mut Ownership<EXTENTS, EXCLUSION_RECORDS>,
    allocations: &[Allocation; N],
    mut zero: impl FnMut(PhysRange),
) -> Result<[PhysRange; N], OwnershipError> {
    let mut ranges = [PhysRange::new(0, PAGE_SIZE)?; N];
    for (range, allocation) in ranges.iter_mut().zip(allocations) {
        let choice = ownership.choose(allocation.owner, allocation.pages, 1, LOW)?;
        zero(choice.range());
        *range = ownership.assign(choice, true)?.range;
    }
    Ok(ranges)
}

/// The ranges of the eight allocations of the objects component, carved by
/// [`carve_pages`], whose errors are `InsufficientMemory` here.
pub fn carve_with(
    ownership: &mut Ownership<EXTENTS, EXCLUSION_RECORDS>,
    allocations: &[Allocation; 8],
    zero: impl FnMut(PhysRange),
) -> Result<[PhysRange; 8], ObjectError> {
    carve_pages(ownership, allocations, zero).map_err(|_| ObjectError::InsufficientMemory)
}

/// What the checks of a capacity record are given beside its bytes: the
/// free pages of the page ownership table, the CPUs, the pages that the boot
/// carves for other holders before the root, beside the page pool and its
/// metadata, and the ASID capacity of the CPU.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    /// The free pages of the page ownership table.
    pub free: u64,
    /// The number of CPUs.
    pub cpus: u64,
    /// The pages for other holders of check 5, but for those of the page pool
    /// and its metadata, which the record gives.
    pub others: u64,
    /// The ASID capacity.
    pub asids: u32,
}

/// The error of a check of a capacity record, with the component whose
/// check gives it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CheckError {
    /// The error of the check of the VM part, of the VM component.
    Vm(vm::Error),
    /// An error of checks 2 to 5, of the objects component.
    Objects(ObjectError),
    /// The error of the check of the budget ledger: more threads than a
    /// ledger has records, `ledger::MAX_THREADS`.
    RecordCapacity,
    /// An error of check 6, of the address-space component.
    AddressSpace(AddressSpaceError),
    /// An error of the step `Limits`, of the loading component.
    Loader(loader::Error),
}

/// The checks of the capacity record `bytes` with `limits` but for those of
/// its loading part, in this order: the check of its VM part with
/// `check_config`, for the process capacity of the record; checks 2 to 5 with
/// `validate_capacities`, with [`TABLE_POOL`] and, for other holders, the
/// pages of `limits` with those of the page pool and its metadata; the check
/// of the budget ledger, the thread capacity of the record at most
/// `ledger::MAX_THREADS`; then check 6, the process capacity of the record
/// against the ASID capacity, with `check_processes`. The capacities and the
/// VM part, or the error of the first check that fails with its component. It
/// writes nothing.
pub fn check_record(bytes: &[u8], limits: Limits) -> Result<(Capacities, Config), CheckError> {
    let processes = field(bytes, 0);
    let config = check_config(bytes, processes).map_err(CheckError::Vm)?;
    let [pool, metadata] = config.allocations();
    let others = limits.others + pool.pages + metadata.pages;
    let capacities = validate_capacities(bytes, limits.free, TABLE_POOL, limits.cpus, others)
        .map_err(CheckError::Objects)?;
    if field(bytes, 1) as usize > MAX_THREADS {
        return Err(CheckError::RecordCapacity);
    }
    check_processes(processes, limits.asids).map_err(CheckError::AddressSpace)?;
    Ok((capacities, config))
}

/// Field `index` of the record `bytes`, or 0 for a field beyond its end.
fn field(bytes: &[u8], index: usize) -> u32 {
    let field = bytes.get(4 * index..).and_then(|rest| rest.first_chunk());
    field.map_or(0, |field| u32::from_le_bytes(*field))
}

/// The limits of loading of the record `bytes`, the seven fields of its
/// loading part; a field beyond the end of the record is 0.
pub fn loading_limits(bytes: &[u8]) -> loader::Limits {
    let field = |index| field(bytes, LOADING_PART + index);
    loader::Limits {
        image_window_pages: field(0),
        image_segments: field(1),
        image_private_pages: field(2),
        image_stack_pages: field(3),
        root_private_pages: field(4),
        bundle_pages: field(5),
        bundle_entries: field(6),
    }
}

/// The facts of the boot for the step `Limits`: the bytes of the record, the
/// tables that a lower kernel set of `used` tables leaves to EL0, the pages of
/// the boot bundle of `bundle` bytes, and, from its directory, the private
/// pages of the root, those of its RW segments and of its stack, and the
/// entries. An image without a boot bundle has 0 for the last three.
pub fn boot_facts(
    record: &[u8],
    used: usize,
    bundle: u64,
    directory: Option<&Directory<'_>>,
) -> loader::Boot {
    let mut boot = loader::Boot {
        record_bytes: record.len() as u64,
        tables: TABLES_PER_SPACE - used as u64,
        root_private_pages: 0,
        bundle_pages: bundle / PAGE_SIZE,
        bundle_entries: 0,
    };
    if let Some(directory) = directory {
        boot.root_private_pages = ROOT_STACK_PAGES;
        for entry in (0..).map_while(|index| directory.entry(index)) {
            boot.bundle_entries += 1;
            if entry.kind == EntryKind::RootSegment && entry.access == Some(Access::ReadWrite) {
                boot.root_private_pages += entry.memory_bytes.div_ceil(PAGE_SIZE);
            }
        }
    }
    boot
}

/// The limits of loading of the record `bytes` once the step `Limits` of
/// `loader::validate` has accepted them with `boot`, or its error. It writes
/// nothing.
pub fn check_loading(bytes: &[u8], boot: loader::Boot) -> Result<loader::Limits, CheckError> {
    match loader::validate(None, loader::Step::Limits(boot), loading_limits(bytes)) {
        Ok(loader::Accepted::Limits(limits)) => Ok(limits),
        // The step gives no other value.
        Ok(_) => Err(CheckError::Loader(loader::Error::InvalidConfiguration)),
        Err(error) => Err(CheckError::Loader(error)),
    }
}

/// The parts of the record `bytes` that the checks accept and the ranges of the
/// eight allocations of its capacities, carved from `ownership` by
/// [`carve_with`] once [`check_record`] has passed with `limits` and then
/// [`check_loading`] with `boot`; the error of the first check that fails
/// before anything is carved, or the error of the carving.
pub fn carve_record(
    ownership: &mut Ownership<EXTENTS, EXCLUSION_RECORDS>,
    bytes: &[u8],
    limits: Limits,
    boot: loader::Boot,
    zero: impl FnMut(PhysRange),
) -> Result<Carved, CheckError> {
    let (capacities, config) = check_record(bytes, limits)?;
    let limits = check_loading(bytes, boot)?;
    let ranges =
        carve_with(ownership, &capacities.allocations(), zero).map_err(CheckError::Objects)?;
    Ok(Carved {
        capacities,
        config,
        limits,
        ranges,
    })
}

/// Stops the boot with `error` of the checks: with the static message
/// `vm: InvalidConfiguration` for the check of the VM part, the only error that
/// it gives, as [`stop`] for the objects component, with
/// `ledger: RecordCapacity` for the check of the budget ledger, with
/// `address-space: AsidCapacity` for check 6, the only error that it gives, and
/// as [`stop_loader`] for the loading component.
pub fn stop_check(error: CheckError) -> ! {
    match error {
        CheckError::Vm(_) => panic!("vm: InvalidConfiguration"),
        CheckError::Objects(error) => stop(error),
        CheckError::RecordCapacity => panic!("ledger: RecordCapacity"),
        CheckError::AddressSpace(_) => panic!("address-space: AsidCapacity"),
        CheckError::Loader(error) => stop_loader(error),
    }
}

/// Stops the boot with `error` of the loading component: a panic whose static
/// message is `loader: ` and the name of the error.
pub fn stop_loader(error: loader::Error) -> ! {
    match error {
        loader::Error::Bounds => panic!("loader: Bounds"),
        loader::Error::Alignment => panic!("loader: Alignment"),
        loader::Error::Overflow => panic!("loader: Overflow"),
        loader::Error::Permissions => panic!("loader: Permissions"),
        loader::Error::Entry => panic!("loader: Entry"),
        loader::Error::NotStaged => panic!("loader: NotStaged"),
        loader::Error::Truncated => panic!("loader: Truncated"),
        loader::Error::Overlap => panic!("loader: Overlap"),
        loader::Error::Capacity => panic!("loader: Capacity"),
        loader::Error::PrivatePages => panic!("loader: PrivatePages"),
        loader::Error::InvalidConfiguration => panic!("loader: InvalidConfiguration"),
        loader::Error::WindowTables => panic!("loader: WindowTables"),
        loader::Error::RootPrivatePages => panic!("loader: RootPrivatePages"),
        loader::Error::BundleLimits => panic!("loader: BundleLimits"),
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

/// What the boot wiring of the object table leaves: the capacities of the
/// record, its VM part, its limits of loading and the ranges of its eight
/// allocations, in their order, zeroed and held by the page ownership table for
/// their owner identities.
pub struct Carved {
    /// The capacities.
    pub capacities: Capacities,
    /// The VM part, which `check_config` accepted.
    pub config: Config,
    /// The limits of loading that the step `Limits` accepted.
    pub limits: loader::Limits,
    /// The ranges of the allocations.
    pub ranges: [PhysRange; 8],
}

/// Checks the capacity record `record` and carves the storage of the object
/// table for it from the page ownership table of `wired`: it discovers the
/// CPUs of the device tree `tree` with [`CPU_PROFILE`], reads the ASID
/// fields of the CPU, and checks the record and carves the allocations of
/// its capacities with [`carve_record`], with [`free_pages`] of the boot
/// memory map, the CPUs, the pages `others` for other holders and the ASID
/// capacity, and with [`boot_facts`] of the tables and the boot bundle of
/// `wired` and of `directory`, that of the bundle, none for an image without
/// one; it zeroes each range with `mmu::zero_frames`.
///
/// # Panics
///
/// Panics with `invalid device tree` or `CPU nodes rejected` when the CPU
/// nodes cannot be read, and as [`stop_check`] does with the error of the
/// first check that fails or with `InsufficientMemory` for an allocation
/// that the table cannot carve.
///
/// # Safety
///
/// It is called once, on the boot CPU, after `boot_memory::wire` gave
/// `wired` with the MMU on and the direct map in `TTBR1_EL1`, which maps
/// every usable range of the boot memory map `ReadWrite`; the free pages of
/// the page ownership table are used by nothing else, and `tree` is the tree
/// of `wire`.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub unsafe fn carve(
    tree: &[u8],
    wired: &mut Wired,
    record: &[u8],
    others: u64,
    directory: Option<&Directory<'_>>,
) -> Carved {
    let Ok(fdt) = Fdt::parse(tree) else {
        panic!("invalid device tree")
    };
    let Ok(cpus) = fdt.discover_cpus(CPU_PROFILE) else {
        panic!("CPU nodes rejected")
    };
    let (asid_bits, asid_size) = el0::asid_fields();
    let limits = Limits {
        free: free_pages(wired.memory),
        cpus: cpus.count(),
        others,
        asids: asid_capacity(asid_bits, asid_size),
    };
    let boot = boot_facts(record, wired.lower.tables, wired.bundle.size, directory);
    let zero = |range| {
        // SAFETY: the MMU is on with the direct map, which maps the usable
        // ranges `ReadWrite`, as the caller vouches; `range` holds free pages
        // of the table, which lie in those ranges, and which nothing uses
        // until `assign` publishes them, so no reference reaches their
        // bytes. `zero_frames` writes every byte of a range that the direct
        // map maps, so the zeroing completes.
        unsafe { mmu::zero_frames(range) }
    };
    carve_record(wired.ownership, record, limits, boot, zero)
        .unwrap_or_else(|error| stop_check(error))
}
