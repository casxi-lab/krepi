//! The boot of the root on QEMU virt: the steps of the first process that
//! the address-space contract gives the boot wiring. They are the carving of
//! the table pool and of the root's private allocation, the copy of the
//! file bytes of the RW segments and of the boot information into the
//! private pages, and the publication of the code of the RX segments.
//!
//! Feature: krepi.kernel.user-execution
//!
//! The rules are those of the section "First process and boot information"
//! of `docs/domains/memory/address-space/contract.md`. The module `creation`
//! of the core has the other steps: the process and the thread of the root,
//! its ASID, its lower tables with their mappings, and its initial context.
//! No image calls it yet (planned): a test image takes the parts of those
//! steps that belong to the address space and to the initial context. The
//! pairing of the RW segments with their private pages, the kinds of the
//! mappings, the physical page of each page of a mapping and the stop of the
//! boot are plain code, which the host tests run; the carving, the copy and
//! the publication are compiled only for the bare-metal target.

use krepi_kernel::address_space::{
    Access, AddressSpaceError, Directory, EntryKind, MAX_ROOT_SEGMENTS, PageSource, RootMapping,
    RootPlan,
};
use krepi_kernel::page_tables::{Kind, OwnershipError};
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
use {
    crate::boot_memory::Wired,
    core::ptr,
    krepi_arch::{cache, mmu},
    krepi_kernel::{
        address_space::{BootInfo, OWNER_ROOT_PAGES, OWNER_TABLE_POOL, TablePool},
        page_tables::{Direction, PhysRange, Placement, direct_address},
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

/// Carves the table pool of `processes` process slots and then the private
/// allocation of the root plan `plan` from the page ownership table of
/// `wired`, and returns the two ranges in this order. Each is carved in one
/// step of zeroing before publication: `choose` with its owner identity,
/// `OWNER_TABLE_POOL` or `OWNER_ROOT_PAGES`, at an alignment of one page and
/// the low placement without a window, the zeroing of the pages through the
/// direct map, and `assign`.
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
    let mut take = |owner, pages| {
        let low = Placement {
            direction: Direction::Low,
            window: None,
        };
        let choice = match wired.ownership.choose(owner, pages, 1, low) {
            Ok(choice) => choice,
            Err(error) => stop_ownership(error),
        };
        // SAFETY: the MMU is on with the direct map, which maps the usable
        // ranges `ReadWrite`, as the caller vouches; the chosen pages are
        // free pages of the table, which lie in those ranges and which
        // nothing uses until `assign` publishes them. `zero_frames` writes
        // every byte of a range that the direct map maps.
        unsafe { mmu::zero_frames(choice.range()) };
        match wired.ownership.assign(choice, true) {
            Ok(allocation) => allocation.range,
            Err(error) => stop_ownership(error),
        }
    };
    let table_pool = take(OWNER_TABLE_POOL, TablePool::pages(processes));
    [table_pool, take(OWNER_ROOT_PAGES, plan.private_pages())]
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

/// Publishes the code of each RX mapping of `plan` with
/// `cache::invalidate_code_to_pou` of its pages of the bundle that starts at
/// `bundle`, through the kernel's mapping of the image, and gives each
/// published range to `published`, as its start and its pages.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub fn publish_code(plan: &RootPlan, bundle: u64, mut published: impl FnMut(u64, u64)) {
    for mapping in plan.mappings() {
        if mapping.access == Access::ReadExecute {
            let start = physical_page(mapping, 0, bundle, 0);
            cache::invalidate_code_to_pou(start, mapping.pages * PAGE_SIZE);
            published(start, mapping.pages);
        }
    }
}
