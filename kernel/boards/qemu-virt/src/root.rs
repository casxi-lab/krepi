//! The boot of the root on QEMU virt: the steps of the first process that
//! the address-space and creation contracts give the boot wiring. They are
//! the carving of the table pool, of the root's private allocation and of the
//! page pool with its metadata, the calls of the module `creation` of the core
//! with the execution of the plans that it gives, the copy of the file bytes of
//! the RW segments and of the boot information into the private pages, the
//! publication of the code of the boot bundle, and what the first return to EL0
//! loads. The module `transition` executes the table plans of the dispatch with
//! [`execute`] as well.
//!
//! Feature: krepi.kernel.user-execution
//! Feature: krepi.kernel.root
//!
//! The rules are those of the section "First process and boot information"
//! of `docs/domains/memory/address-space/contract.md` and of the section "The
//! boot of the root" of
//! `docs/domains/objects-capabilities/creation/contract.md`. The module
//! `creation` creates the process and the thread of the root and gives the
//! plans of its lower tables one at a time; this module executes each and
//! acknowledges it. It writes the tables through the direct map, while the
//! descriptors hold physical addresses. [`first_return`] starts the scheduler
//! dispatch of the root's thread and gives its return, which the module
//! `transition` makes. A test image that creates processes of its own takes the
//! steps of a creation itself. The carving, the calls of the core that give the
//! plans, their execution, the copy and the publication are compiled only for
//! the bare-metal target; the rest is plain code, which the host tests run.

use crate::{object_table, stop_install};
use krepi_arch::cache_range::MAX_RANGE_BYTES;
use krepi_arch::percpu::InstallError;
use krepi_kernel::address_space::{
    Access, AddressSpaceError, Directory, EL0_END, EL0_START, EntryKind, MAX_ROOT_SEGMENTS,
    PageSource, RootMapping, RootPlan, SEGMENT_PAGES, TablePool,
};
use krepi_kernel::capabilities::CapabilityError;
use krepi_kernel::context::Bounds;
use krepi_kernel::creation::{CreationError, Process, RootBoot};
use krepi_kernel::dispatch::{self, Cpu, ReturnPlan, Transition};
use krepi_kernel::fdt::Span;
use krepi_kernel::page_tables::{Kind, OwnershipError, PhysRange, TableError, direct_address};
use krepi_kernel::vm::{self, Config};
use krepi_kernel::{FirstReturn, KernelRoot};
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
use {
    crate::boot_memory::Wired,
    core::{ptr, slice},
    krepi_arch::{cache, cpu, mmu, percpu},
    krepi_kernel::{
        address_space::{BootInfo, OWNER_ROOT_PAGES, OWNER_TABLE_POOL},
        creation::{self, Buffers, Segment, Segments, Step},
        dispatch::TablePlan,
        objects::Allocation,
        page_tables::KERNEL_TABLES,
    },
};

#[cfg(test)]
mod tests;

/// A page, 4 KiB.
const PAGE_SIZE: u64 = 0x1000;

/// The copy of the file bytes of one RW segment of the root into the first
/// of its private pages.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SegmentCopy {
    /// The start of the segment in the bundle.
    pub offset: u64,
    /// The bytes of the segment in the bundle.
    pub file_bytes: u64,
    /// The index of the first page of the segment in the private allocation.
    pub private_page: u64,
}

/// The copies of the RW segments of the root, into the first entries of
/// `out`, and their number:
/// the root's segments of `directory`, in its order, are the mappings of the
/// root plan `plan` after the boot information, in the same order, and each
/// RW segment pairs with the private pages of its mapping. A segment whose
/// mapping has another address, or an RW segment whose mapping takes no
/// private pages, is `Segment`; the plan of the directory has neither.
pub fn segment_copies(
    directory: &Directory<'_>,
    plan: &RootPlan,
    out: &mut [SegmentCopy; MAX_ROOT_SEGMENTS],
) -> Result<usize, AddressSpaceError> {
    let mappings = plan.mappings();
    let (mut segment, mut count) = (0, 0);
    let entries = (0..).map_while(|index| directory.entry(index));
    for entry in entries.filter(|entry| entry.kind == EntryKind::RootSegment) {
        segment += 1;
        let Some(mapping) = mappings.get(segment) else {
            return Err(AddressSpaceError::Segment);
        };
        if mapping.address != entry.address {
            return Err(AddressSpaceError::Segment);
        }
        if entry.access != Some(Access::ReadWrite) {
            continue;
        }
        let PageSource::Private(page) = mapping.source else {
            return Err(AddressSpaceError::Segment);
        };
        out[count] = SegmentCopy {
            offset: entry.offset,
            file_bytes: entry.file_bytes,
            private_page: page,
        };
        count += 1;
    }
    Ok(count)
}

/// The kind of the page tables for the access of a mapping of the root.
pub fn kind(access: Access) -> Kind {
    match access {
        Access::ReadExecute => Kind::UserReadExecute,
        Access::ReadOnly => Kind::UserReadOnly,
        Access::ReadWrite => Kind::UserReadWrite,
    }
}

/// The physical address of page `page` of `mapping`, for a bundle that
/// starts at `bundle` and a private allocation that starts at `private`:
/// the page of its source at the same offset.
pub fn physical_page(mapping: &RootMapping, page: u64, bundle: u64, private: u64) -> u64 {
    match mapping.source {
        PageSource::Bundle(offset) => bundle + offset + page * PAGE_SIZE,
        PageSource::Private(first) => private + (first + page) * PAGE_SIZE,
    }
}

/// Stops the boot with `error` of the address-space component: a panic
/// whose static message is `address-space: ` and the name of the error.
pub fn stop(error: AddressSpaceError) -> ! {
    match error {
        AddressSpaceError::AsidCapacity => panic!("address-space: AsidCapacity"),
        AddressSpaceError::Exhausted => panic!("address-space: Exhausted"),
        AddressSpaceError::GenerationExhausted => panic!("address-space: GenerationExhausted"),
        AddressSpaceError::InvalidToken => panic!("address-space: InvalidToken"),
        AddressSpaceError::TooLong => panic!("address-space: TooLong"),
        AddressSpaceError::Address => panic!("address-space: Address"),
        AddressSpaceError::KernelLayout => panic!("address-space: KernelLayout"),
        AddressSpaceError::BundleRange => panic!("address-space: BundleRange"),
        AddressSpaceError::Magic => panic!("address-space: Magic"),
        AddressSpaceError::Version => panic!("address-space: Version"),
        AddressSpaceError::DirectoryRange => panic!("address-space: DirectoryRange"),
        AddressSpaceError::Reserved => panic!("address-space: Reserved"),
        AddressSpaceError::EntryKind => panic!("address-space: EntryKind"),
        AddressSpaceError::EntryRange => panic!("address-space: EntryRange"),
        AddressSpaceError::EntryForm => panic!("address-space: EntryForm"),
        AddressSpaceError::Segment => panic!("address-space: Segment"),
        AddressSpaceError::RootEntry => panic!("address-space: RootEntry"),
        AddressSpaceError::CapacityRecords => panic!("address-space: CapacityRecords"),
        AddressSpaceError::RootTables => panic!("address-space: RootTables"),
    }
}

/// Stops the boot with `error` of the page ownership table: a panic whose
/// static message is `page-tables: ` and the name of the error.
pub fn stop_ownership(error: OwnershipError) -> ! {
    match error {
        OwnershipError::InvalidRange => panic!("page-tables: InvalidRange"),
        OwnershipError::AddressOverflow => panic!("page-tables: AddressOverflow"),
        OwnershipError::InvalidAlignment => panic!("page-tables: InvalidAlignment"),
        OwnershipError::InvalidSize => panic!("page-tables: InvalidSize"),
        OwnershipError::InvalidArena => panic!("page-tables: InvalidArena"),
        OwnershipError::MetadataExhausted => panic!("page-tables: MetadataExhausted"),
        OwnershipError::OutOfMemory => panic!("page-tables: OutOfMemory"),
        OwnershipError::GenerationExhausted => panic!("page-tables: GenerationExhausted"),
        OwnershipError::ZeroFailed => panic!("page-tables: ZeroFailed"),
        OwnershipError::WrongArena => panic!("page-tables: WrongArena"),
        OwnershipError::WrongOwner => panic!("page-tables: WrongOwner"),
        OwnershipError::InvalidAllocation => panic!("page-tables: InvalidAllocation"),
    }
}

/// Stops the boot with `error` of the module `creation`: a panic whose static
/// message is `creation: ` and the name of the error, or, for an error of a
/// component below it, the name of that component and of its error.
pub fn stop_creation(error: CreationError) -> ! {
    match error {
        CreationError::RootSlots => panic!("creation: RootSlots"),
        CreationError::InvalidState => panic!("creation: InvalidState"),
        CreationError::ReservedBits => panic!("creation: ReservedBits"),
        CreationError::SameSlot => panic!("creation: SameSlot"),
        CreationError::NoImage => panic!("creation: NoImage"),
        CreationError::NotOwnProcess => panic!("creation: NotOwnProcess"),
        CreationError::ProcessNotAlive => panic!("creation: ProcessNotAlive"),
        CreationError::Staged => panic!("creation: Staged"),
        CreationError::NotStaged => panic!("creation: NotStaged"),
        CreationError::SlotTaken => panic!("creation: SlotTaken"),
        CreationError::GrantsFull => panic!("creation: GrantsFull"),
        CreationError::InvalidClass => panic!("creation: InvalidClass"),
        CreationError::EntryAlignment => panic!("creation: EntryAlignment"),
        CreationError::EntrySegment => panic!("creation: EntrySegment"),
        CreationError::ImageShare => panic!("creation: ImageShare"),
        CreationError::Object(error) => object_table::stop(error),
        CreationError::Capability(error) => match error {
            CapabilityError::InvalidConfiguration => panic!("capabilities: InvalidConfiguration"),
            CapabilityError::InvalidRights => panic!("capabilities: InvalidRights"),
            CapabilityError::InvalidSlot => panic!("capabilities: InvalidSlot"),
            CapabilityError::InvalidHandle => panic!("capabilities: InvalidHandle"),
            CapabilityError::NoCapability => panic!("capabilities: NoCapability"),
            CapabilityError::StaleHandle => panic!("capabilities: StaleHandle"),
            CapabilityError::WrongType => panic!("capabilities: WrongType"),
            CapabilityError::WrongPool => panic!("capabilities: WrongPool"),
            CapabilityError::StaleReference => panic!("capabilities: StaleReference"),
            CapabilityError::TransferGone => panic!("capabilities: TransferGone"),
            CapabilityError::PermissionDenied => panic!("capabilities: PermissionDenied"),
            CapabilityError::RevocationPending => panic!("capabilities: RevocationPending"),
            CapabilityError::TransferPending => panic!("capabilities: TransferPending"),
            CapabilityError::InvalidBadge => panic!("capabilities: InvalidBadge"),
            CapabilityError::SlotOccupied => panic!("capabilities: SlotOccupied"),
            CapabilityError::GenerationExhausted => panic!("capabilities: GenerationExhausted"),
            CapabilityError::DepthExceeded => panic!("capabilities: DepthExceeded"),
            CapabilityError::Object(error) => object_table::stop(error),
        },
        CreationError::AddressSpace(error) => stop(error),
        CreationError::Ledger(error) => stop_install(InstallError::Ledger(error)),
        CreationError::Scheduler(error) => stop_install(InstallError::Scheduler(error)),
        CreationError::Table(error) => match error {
            TableError::Alignment => panic!("page-tables: Alignment"),
            TableError::AddressWidth => panic!("page-tables: AddressWidth"),
            TableError::TableBacking => panic!("page-tables: TableBacking"),
            TableError::OutOfTables => panic!("page-tables: OutOfTables"),
            TableError::AlreadyMapped => panic!("page-tables: AlreadyMapped"),
            TableError::NotMapped => panic!("page-tables: NotMapped"),
            TableError::InvalidDescriptor => panic!("page-tables: InvalidDescriptor"),
        },
        CreationError::Loader(error) => object_table::stop_loader(error),
        CreationError::Vm(error) => match error {
            vm::Error::InvalidConfiguration => panic!("vm: InvalidConfiguration"),
            vm::Error::Alignment => panic!("vm: Alignment"),
            vm::Error::Length => panic!("vm: Length"),
            vm::Error::Window => panic!("vm: Window"),
            vm::Error::Protection => panic!("vm: Protection"),
            vm::Error::WrongPool => panic!("vm: WrongPool"),
            vm::Error::StaleReference => panic!("vm: StaleReference"),
            vm::Error::NoRegion => panic!("vm: NoRegion"),
            vm::Error::RegionBounds => panic!("vm: RegionBounds"),
            vm::Error::ExecuteDenied => panic!("vm: ExecuteDenied"),
            vm::Error::Overlap => panic!("vm: Overlap"),
            vm::Error::WindowFull => panic!("vm: WindowFull"),
            vm::Error::Pending => panic!("vm: Pending"),
            vm::Error::AlreadyCommitted => panic!("vm: AlreadyCommitted"),
            vm::Error::NotCommitted => panic!("vm: NotCommitted"),
            vm::Error::QuotaExceeded => panic!("vm: QuotaExceeded"),
            vm::Error::CommitLimit => panic!("vm: CommitLimit"),
            vm::Error::OutOfTables => panic!("vm: OutOfTables"),
            vm::Error::RegionTableFull => panic!("vm: RegionTableFull"),
            vm::Error::OutOfPages => panic!("vm: OutOfPages"),
            vm::Error::InvalidState => panic!("vm: InvalidState"),
            vm::Error::InjectedFault => panic!("vm: InjectedFault"),
        },
        // The type of the error is private to the core, so no pattern names it,
        // not even `_`.
        CreationError::Ipc(..) => panic!("creation: Ipc"),
    }
}

/// The table pool of the kernel root on `range`, the range that the boot
/// carved for it, which gives the physical base of each segment, the address
/// that the descriptors hold.
pub fn table_pool(range: PhysRange) -> TablePool {
    let segments = range.size() / (SEGMENT_PAGES * PAGE_SIZE);
    TablePool::new(range.start(), segments as u32)
}

/// The address in the direct map of the segment of process slot `slot` of that
/// pool, through which the boot CPU writes the pages at that physical base;
/// none for a slot beyond the pool or a segment outside the direct map.
pub fn segment_address(range: PhysRange, slot: u32) -> Option<u64> {
    let base = table_pool(range).segment(slot)?;
    direct_address(PhysRange::new(base, SEGMENT_PAGES * PAGE_SIZE).ok()?)
}

/// Whether the page at `page` lies in `range`. That `page` is the start of a page is
/// the check of `frames::apply`, not of this function.
pub fn holds(range: PhysRange, page: u64) -> bool {
    let offset = page.checked_sub(range.start());
    offset.is_some_and(|offset| offset < range.size() && range.size() - offset >= PAGE_SIZE)
}

/// What a step of the boot of the root was, once its plan has been executed, or what
/// another plan of lower tables was.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Executed {
    /// The copy of the lower kernel set.
    Kernel,
    /// The mapping of one page.
    Page,
    /// The reset of the tables of a process that is destroyed, no step of the boot.
    Reset,
    /// The end, which has no plan.
    End,
}

/// The round trip at boot after `first`, the step of `boot_root`: `next`
/// acknowledges the plan executed last and executes the plan that it gets.
/// Between the copy of the lower kernel set and its acknowledgement `fill`
/// writes the private pages of the root; between the last page of the
/// mappings of `plan`, known by their number, and its acknowledgement, which
/// writes the initial context, `publish` publishes the code of the root.
///
/// # Panics
///
/// Panics with `root plans out of order` at another step than these.
pub fn round_trip(
    first: Executed,
    plan: &RootPlan,
    mut next: impl FnMut() -> Executed,
    fill: impl FnOnce(),
    publish: impl FnOnce(),
) {
    let expect = |step, kind| assert!(step == kind, "root plans out of order");
    expect(first, Executed::Kernel);
    fill();
    let pages = plan.mappings().iter().map(|mapping| mapping.pages).sum();
    for _ in 0u64..pages {
        expect(next(), Executed::Page);
    }
    publish();
    expect(next(), Executed::End);
}

/// The first return of the root `process` on the CPU `cpu`, once the boot of
/// the root has given its end: `dispatch::start` starts the scheduler dispatch
/// of its thread at `now`, the CPU joins its address space, and
/// `Context::validate` checks its saved context. It gives the return, or the
/// halt for a refused context. The caller has admitted no thread but that of
/// `process`: the dispatch is of the thread that the scheduler chooses, and the
/// context is that of the thread of `process`.
///
/// # Panics
///
/// Panics as [`stop_install`] does with the error of `dispatch::start`, and
/// with `no first return of the root` before the boot of the root has given
/// its end.
pub fn first_return<'r>(
    root: &'r mut KernelRoot<'_>,
    cpu: &mut Cpu<'_>,
    process: Process,
    now: u64,
) -> Transition<'r, 'static> {
    let deadline = dispatch::start(root, cpu, now)
        .unwrap_or_else(|error| stop_install(InstallError::Scheduler(error)));
    let Some(first) = root.first_return(process, cpu.number) else {
        panic!("no first return of the root")
    };
    checked(first, deadline)
}

/// The return `first` of a dispatch with the deadline `deadline`, in the form
/// in which the dispatch gives one, once `Context::validate` has passed for
/// its saved context with the bounds of the EL0 window; for a refused context
/// the halt, which the checks of the directory exclude at the first return of
/// the root.
fn checked(first: FirstReturn<'_>, deadline: u64) -> Transition<'_, 'static> {
    let window = EL0_END - EL0_START;
    let bounds = Bounds::new(EL0_START, window, EL0_START, window);
    match bounds.and_then(|bounds| first.context.validate(&bounds)) {
        Ok(()) => Transition::Return(ReturnPlan {
            context: first.context,
            ttbr0: first.ttbr0,
            deadline,
        }),
        Err(_) => Transition::Halt,
    }
}

/// Carves the table pool of `processes` process slots and then the private
/// allocation of the root plan `plan` from the page ownership table of
/// `wired`, with the owner identities `OWNER_TABLE_POOL` and
/// `OWNER_ROOT_PAGES`, and returns the two ranges in this order. Each is carved
/// in one step of zeroing before publication, as `object_table::carve_pages`
/// states, with the zeroing of the pages through the direct map.
///
/// # Panics
///
/// Panics as [`stop_ownership`] does with the error of the table.
///
/// # Safety
///
/// It is called once, on the boot CPU, after the storage of the object
/// table was carved from the table of `wired`, with the MMU on and the
/// direct map, which maps every usable range `ReadWrite`; the free pages of
/// the table are used by nothing else.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub unsafe fn carve_storage(wired: &mut Wired, processes: u32, plan: &RootPlan) -> [PhysRange; 2] {
    let allocations = [
        Allocation {
            pages: TablePool::pages(processes),
            owner: OWNER_TABLE_POOL,
        },
        Allocation {
            pages: plan.private_pages(),
            owner: OWNER_ROOT_PAGES,
        },
    ];
    // SAFETY: the MMU is on with the direct map, which maps the usable ranges
    // `ReadWrite`, as the caller vouches; `carve_pages` gives free pages of the
    // table, which lie in those ranges and which nothing uses until `assign`
    // publishes them. `zero_frames` writes every byte of a range that the direct
    // map maps.
    let zero = |range| unsafe { mmu::zero_frames(range) };
    object_table::carve_pages(wired.ownership, &allocations, zero)
        .unwrap_or_else(|error| stop_ownership(error))
}

/// Carves the page pool of `config` and then the metadata of its frames from
/// the page ownership table of `wired`, as [`carve_storage`] carves its two
/// ranges, with the owner identities that `config` gives, and builds the pool,
/// with a chain for each of `processes` process slots, on them. It checks that the
/// frames of the pool are those of the range with [`check_frames`], and gives the
/// pool with that range.
///
/// # Panics
///
/// Panics as [`stop_ownership`] does with the error of the table, with
/// `page pool misplaced` when the range of the frames is not that of
/// `OWNER_PAGE_POOL` or has another size, with `frame metadata unmapped` when the
/// direct map lacks the metadata, as `vm::Pool::new` does when the metadata,
/// sized for the process capacity with which `config` was checked, has no room for
/// `processes` slots, and as `check_frames` does.
///
/// # Safety
///
/// It is called once, on the boot CPU, after [`carve_storage`] on the table of
/// `wired`, with the MMU on and the direct map, which maps every usable range
/// `ReadWrite`; the free pages of the table are used by nothing else.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub unsafe fn page_pool(
    wired: &mut Wired,
    config: &Config,
    processes: u32,
) -> (vm::Pool<'static>, PhysRange) {
    // SAFETY: as in `carve_storage`, whose caller vouches for the same.
    let zero = |range| unsafe { mmu::zero_frames(range) };
    let allocations = config.allocations();
    let [frames, metadata] = object_table::carve_pages(wired.ownership, &allocations, zero)
        .unwrap_or_else(|error| stop_ownership(error));
    // The metadata has another owner and, for more than one frame, another size.
    let (pages, owner) = (config.pool_pages(), allocations[0].owner);
    let placed = owner == vm::OWNER_PAGE_POOL && frames.size() == u64::from(pages) * PAGE_SIZE;
    assert!(placed, "page pool misplaced");
    // SAFETY: the MMU is on with the direct map; the pages were just carved and
    // zeroed for the metadata, and this is the one call for them.
    let metadata = unsafe { frame_metadata(metadata) };
    let pool = vm::Pool::new(frames.start(), pages, metadata, processes);
    check_frames(&pool, frames);
    (pool, frames)
}

/// Checks that the frames of `pool`, by the address of the first and their number,
/// are the pages of `frames`, the range that the boot carved and zeroed for them.
/// No later check would find a pool that is off by a page: only the file bytes of a
/// child go through [`holds`], and a frame without them would be mapped at EL0
/// although the kernel does not hold it.
///
/// # Panics
///
/// Panics with `page pool off its range` when they are not.
pub fn check_frames(pool: &vm::Pool<'_>, frames: PhysRange) {
    let (first, count) = pool.range();
    let same = first == frames.start() && u64::from(count) * PAGE_SIZE == frames.size();
    assert!(same, "page pool off its range");
}

/// The words of the frame metadata on `range`, 1,024 for each page, formed
/// through the direct map.
///
/// # Panics
///
/// Panics with `frame metadata unmapped` when the direct map lacks the range.
///
/// # Safety
///
/// The MMU is on with the direct map, which maps `range` `ReadWrite`; `range`
/// is whole pages, which the page ownership table holds for the frame metadata,
/// zeroed; nothing else uses them, and the function is called once for them.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
unsafe fn frame_metadata(range: PhysRange) -> &'static mut [u32] {
    let address = direct_address(range).unwrap_or_else(|| panic!("frame metadata unmapped"));
    let count = range.size() as usize / size_of::<u32>();
    // SAFETY: `address` is the start of the pages in the direct map, which maps
    // the whole range there `ReadWrite` for the life of the kernel, and it is
    // aligned to a page, more than a word needs. The words fill the range. The
    // pages are zeroed, and any bytes are a value of a word. The slice is the
    // one reference to them, as nothing else uses them and the caller calls
    // once. They belong to no allocation of the Rust program, so the pointer
    // needs the provenance of none.
    unsafe { slice::from_raw_parts_mut(ptr::with_exposed_provenance_mut(address as usize), count) }
}

/// The `count` rows of the region tables of the kernel root, from the start of
/// `range` on, formed through the direct map.
///
/// # Panics
///
/// Panics with `object storage rejected` when `range` has no room for them or the
/// direct map lacks it.
///
/// # Safety
///
/// The MMU is on with the direct map, which maps `range` `ReadWrite`; `range`
/// is whole pages, which the page ownership table holds for the region tables,
/// zeroed; nothing else uses them, and the function is called once for them.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub unsafe fn region_rows(range: PhysRange, count: u32) -> &'static mut [vm::Row] {
    let count = count as usize;
    let fits = (count * size_of::<vm::Row>()) as u64 <= range.size();
    let address = direct_address(range).filter(|_| fits);
    let address = address.unwrap_or_else(|| panic!("object storage rejected"));
    // SAFETY: as in `frame_metadata`, but that the rows, by the check above, may
    // fill only the start of the range; a page is aligned to more than a row
    // needs, and a row of zeros is valid, in the layout of C.
    unsafe { slice::from_raw_parts_mut(ptr::with_exposed_provenance_mut(address as usize), count) }
}

/// The arguments of the boot of the root of `plan` at the time `now`, with its
/// private pages from `private` and the bundle from `bundle`, both physical;
/// the root's limit of committed VM pages is `root_vm_pages` of `config`.
///
/// # Panics
///
/// Panics with `root pages misaligned` when a physical base is off a page
/// boundary or a page of the plan lies beyond 64 bits.
pub fn root_boot(
    plan: &RootPlan,
    config: &Config,
    private: u64,
    bundle: u64,
    now: u64,
) -> RootBoot {
    let committed = u64::from(config.root_vm_pages());
    RootBoot::new(*plan, private, bundle, committed, now)
        .unwrap_or_else(|| panic!("root pages misaligned"))
}

/// Copies, through the direct map, the file bytes of each RW segment of
/// `directory` from the bundle `bundle` into the first of its private pages
/// of `private`, and the boot information `info` into the first private
/// page; the rest of the pages stay zero.
///
/// # Panics
///
/// Panics as [`stop`] does when the segments and the plan do not pair, and
/// with `root pages unmapped` when a private page lies outside the direct
/// map.
///
/// # Safety
///
/// The MMU is on with the direct map; `private` is the root's private
/// allocation of `plan`, which the boot carved and zeroed and which nothing
/// else uses; `bundle` is the bundle of `directory`, read-only.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub unsafe fn fill_private(
    directory: &Directory<'_>,
    plan: &RootPlan,
    bundle: &[u8],
    private: PhysRange,
    info: &BootInfo,
) {
    let Some(base) = direct_address(private) else {
        panic!("root pages unmapped")
    };
    let mut copies = [SegmentCopy::default(); MAX_ROOT_SEGMENTS];
    let count = match segment_copies(directory, plan, &mut copies) {
        Ok(count) => count,
        Err(error) => stop(error),
    };
    for copy in &copies[..count] {
        let (start, bytes) = (copy.offset as usize, copy.file_bytes as usize);
        let source = &bundle[start..start + bytes];
        let target = base + copy.private_page * PAGE_SIZE;
        // SAFETY: the segment's private pages hold at least its file bytes,
        // by the checks of `Directory::parse`, and lie in `private`, which
        // the direct map maps `ReadWrite` at `base` and which nothing else
        // uses, as the caller vouches; the source is in the bundle, which
        // shares no page with them. The pages belong to no allocation of the
        // Rust program, so the pointer needs the provenance of none.
        unsafe {
            ptr::copy_nonoverlapping(
                source.as_ptr(),
                ptr::with_exposed_provenance_mut::<u8>(target as usize),
                bytes,
            )
        };
    }
    // SAFETY: the first private page is that of the boot information, in
    // `private`, mapped and unused as above; the information is shorter
    // than a page.
    unsafe {
        ptr::copy_nonoverlapping(
            info.bytes.as_ptr(),
            ptr::with_exposed_provenance_mut::<u8>(base as usize),
            info.bytes.len(),
        )
    };
}

/// The parts of the range of `pages` pages from `start`, each as its start and
/// its bytes, in their order: one call of the cache maintenance by address
/// walks at most `MAX_RANGE_BYTES`, and a boot bundle may be longer.
pub fn code_parts(start: u64, pages: u64) -> impl Iterator<Item = (u64, u64)> {
    let bytes = pages * PAGE_SIZE;
    let parts = (0..bytes).step_by(MAX_RANGE_BYTES as usize);
    parts.map(move |at| (start + at, MAX_RANGE_BYTES.min(bytes - at)))
}

/// Publishes the code of the whole boot bundle `bundle`, that of its images among
/// it, with `cache::invalidate_code_to_pou` of its pages, through the kernel's
/// mapping of the image, and gives the range of each RX mapping of `plan` to
/// `published`, as its start and its pages.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub fn publish_code(plan: &RootPlan, bundle: Span, published: impl FnMut(u64, u64)) {
    publish_with(plan, bundle, cache::invalidate_code_to_pou, published)
}

/// [`publish_code`] with the maintenance `invalidate`, of a start and its bytes.
pub fn publish_with(
    plan: &RootPlan,
    bundle: Span,
    mut invalidate: impl FnMut(u64, u64),
    mut published: impl FnMut(u64, u64),
) {
    for (part, bytes) in code_parts(bundle.start, bundle.size.div_ceil(PAGE_SIZE)) {
        invalidate(part, bytes);
    }
    for mapping in plan.mappings() {
        if mapping.access == Access::ReadExecute {
            published(physical_page(mapping, 0, bundle.start, 0), mapping.pages);
        }
    }
}

/// What the boot of the root takes beside the kernel root and the buffers.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub struct Parts<'b> {
    /// The boot wiring of memory.
    pub wired: &'b Wired,
    /// The directory of the boot bundle, with its root plan.
    pub directory: &'b Directory<'b>,
    /// The root plan.
    pub plan: &'b RootPlan,
    /// The VM part of the capacity record.
    pub config: &'b Config,
    /// The boot bundle.
    pub bundle: &'b [u8],
    /// The table pool and the private allocation, as [`carve_storage`] gives
    /// them.
    pub storage: [PhysRange; 2],
}

/// Boots the root on `root`, by `creation::boot_root` on the record of the CPU
/// and the [`round_trip`] of its plans, and gives its process; `published` is
/// that of [`publish_code`].
///
/// # Panics
///
/// Panics as [`stop_creation`] does at the first error of the core, as
/// [`root_boot`] does, with `per-CPU record missing` before `percpu::install`,
/// and as its steps do.
///
/// # Safety
///
/// It is called once, on the boot CPU, with the MMU on and the direct map,
/// every exception masked. `parts` holds what one boot gave: `wired`, the
/// directory and the plan of `bundle`, which is the bundle of `wired`, and the
/// storage carved for that plan, which nothing else uses; `root` was built with
/// `table_pool` of the same range.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub unsafe fn boot(
    root: &mut KernelRoot<'_>,
    buffers: &mut Buffers,
    parts: &Parts<'_>,
    published: impl FnMut(u64, u64),
) -> Process {
    let (wired, plan, [pool, private]) = (parts.wired, parts.plan, parts.storage);
    let (private_base, bundle_base) = (private.start(), wired.bundle.start);
    let now = cpu::virtual_counter();
    let boot = root_boot(plan, parts.config, private_base, bundle_base, now);
    let lend = || {
        // SAFETY: the pool is the carved one, as the caller vouches. Each call
        // of the core gets a slice of its own and gives back at most a plan
        // that borrows from it, which `execute` consumes before the next one is
        // formed, so no reference of an earlier call is alive here.
        let segments = unsafe { segments(pool) };
        Segments::new(segments, wired.kernel_tables, wired.kernel_base, wired.bits)
    };
    let booted = percpu::enter_masked(|cpu| {
        let (ledger, run_queues) = cpu.parts_mut();
        creation::boot_root(root, ledger, run_queues, buffers, lend(), boot)
    });
    let booted = booted.unwrap_or_else(|| panic!("per-CPU record missing"));
    let (process, first) = booted.unwrap_or_else(|error| stop_creation(error));
    let (_, slot, _) = process.parts();
    let run = |step: Step<'_>| {
        let plan = match step {
            Step::CloneKernel(plan, _) => TablePlan::Clone(plan),
            Step::MapPage(plan, _) => TablePlan::Page(plan),
            Step::Complete => return Executed::End,
            // The commit of a child alone gives these two.
            Step::CopyFrame(_) | Step::Created(..) => panic!("root plans out of order"),
            // No step of the boot of the root is a failure: its entries return theirs.
            Step::Failed(error) => stop_creation(error),
        };
        // SAFETY: the plan is of the boot of the root in process slot `slot`, whose
        // segment no `TTBR0_EL1` holds before the first return.
        unsafe { execute(plan, pool, slot) }
    };
    let next = || match creation::acknowledge(root, buffers, lend(), process) {
        Ok(step) => run(step),
        Err(error) => stop_creation(error),
    };
    let fill = || {
        let info = BootInfo::new(parts.directory, &[]);
        // SAFETY: the MMU is on with the direct map, and the private allocation
        // of the plan is carved and unused, as the caller vouches; no plan
        // reads or writes its pages, which no lower tables map yet.
        unsafe { fill_private(parts.directory, plan, parts.bundle, private, &info) }
    };
    let publish = || publish_code(plan, wired.bundle, published);
    round_trip(run(first), plan, next, fill, publish);
    process
}

/// The segments of the table pool on `range`, formed anew from its pages
/// through the direct map, for one call of the core.
///
/// # Panics
///
/// Panics with `table pool unmapped` when the direct map lacks the range.
///
/// # Safety
///
/// The MMU is on with the direct map, which maps `range` `ReadWrite`; `range`
/// is the table pool, carved and zeroed at boot; of each segment only its plans
/// write the 32 tables, and only the core, through a slice that this function
/// gave, the count of those in use, in the page behind them; and no other
/// reference to a segment is used again.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub(crate) unsafe fn segments(range: PhysRange) -> &'static mut [Segment] {
    let address = direct_address(range).unwrap_or_else(|| panic!("table pool unmapped"));
    let count = range.size() as usize / size_of::<Segment>();
    // SAFETY: `address` is the start of the pages in the direct map, aligned to
    // a page as `Segment` is, and not their physical base, which only the
    // descriptors and the checks of the core use; the segments fit the range.
    // Zeroed pages, and those that a plan has written since, hold a value of
    // `Segment`, whose words take any bits. The caller vouches that no other
    // reference is alive. The CPU may walk the tables of the process that runs
    // meanwhile, which `TTBR0_EL1` holds: such a walk only reads, since `HA` and
    // `HD` of `TCR_EL1` are 0, and only the 32 tables, which the core reads through
    // the slice and does not write. The count that it writes is in the page behind
    // them, which no descriptor names. That the compiler makes no store of its own
    // through the slice to those tables is not shown: the open obligation of this
    // function leaves it to the proof of the unsafe sites. The pages belong to no
    // allocation of the Rust program, so the pointer needs the provenance of none.
    unsafe { slice::from_raw_parts_mut(ptr::with_exposed_provenance_mut(address as usize), count) }
}

/// Executes `plan` on the segment of process slot `slot` in the table pool on
/// `range`, and tells what it was.
///
/// # Panics
///
/// Panics with `table pool unmapped` when the direct map lacks the segment.
///
/// # Safety
///
/// As for [`segments`]; `plan` is the last that the core gave for the process in
/// `slot`. Either no `TTBR0_EL1` holds the set of the segment and no TLB holds a
/// translation made from it but those of the global leaves of the lower kernel set,
/// which the lower tables of every process have with the same bits; or no other CPU
/// runs, the set is that of the process that runs, and `plan` is one that `map_page`
/// or `unmap_page` of `krepi_kernel::page_tables` made for a page of the VM window, so
/// its steps invalidate what they replace and leave the lower kernel set in these
/// tables as it is. A `TablePlan::Reset` is always of the first case, with the slot of
/// the process that is destroyed, once its ASID has been invalidated. A
/// `TablePlan::Page` can hold the plan of another function, which this one cannot tell
/// apart.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub(crate) unsafe fn execute(plan: TablePlan<'_>, range: PhysRange, slot: u32) -> Executed {
    let address = segment_address(range, slot);
    let address = address.unwrap_or_else(|| panic!("table pool unmapped"));
    // SAFETY: the pool of a segment is its first field, so the 32 tables start
    // at `address`, a multiple of 4 KiB, where the direct map maps them
    // `ReadWrite`; the plan holds the physical base of the same pages in its
    // descriptors, not this address. Only the plans of the set write them, one
    // at a time, each through the one `Pool` that this function makes for it.
    // The pages belong to no allocation of the Rust program, so the stores need
    // the provenance of none.
    // No reference to the set is alive while the steps store: the plan of the
    // copy holds one to its source alone, the lower kernel set, and the plans of
    // a page and of a reset none. So the open question of `krepi_arch::mmu` about a
    // plan that borrows the set that it writes does not arise here.
    // In the first case of the caller no CPU walks these tables. A global leaf that a
    // TLB may still hold is never at odds with them: the reset clears its entry and
    // the copy writes the same leaf again. The plan of the reset has no barrier of its
    // own, and none is missing: a walk reaches the tables only once a process of the slot
    // runs, after the plan of the copy for it, which ends with `DSB ISH` and `ISB`.
    // In the second case the executing CPU, the only one that runs, walks the tables
    // while the plan is executed:
    // - A walk only reads, since `HA` and `HD` of `TCR_EL1` are 0, and a store of a
    //   descriptor is atomic, so a walk sees the old one or the new one whole.
    // - A map changes one invalid entry, of which a TLB holds nothing: that of the
    //   page, or that which links the new tables, which the plan has written before
    //   with a fence between. It ends with `DSB ISH` and `ISB`, so what the CPU
    //   does after it finds the entry.
    // - An unmap clears the entry of the page and invalidates its translation before
    //   it ends. Another map of the page is a later plan, so the entry is broken
    //   before it is made again.
    // - Both leave every other entry as it is. The lower kernel set, by whose copy in
    //   these tables the CPU runs this code, lies in other entries of the root.
    let mut pool = unsafe { mmu::Pool::<KERNEL_TABLES>::new(address) };
    match plan {
        TablePlan::Clone(plan) => {
            mmu::apply(&mut pool, plan);
            Executed::Kernel
        }
        TablePlan::Page(plan) => {
            mmu::apply(&mut pool, mmu::WriteSteps::new(plan));
            Executed::Page
        }
        TablePlan::Reset(plan) => {
            mmu::apply(&mut pool, mmu::WriteSteps::new(plan));
            Executed::Reset
        }
    }
}
