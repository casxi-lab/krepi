//! The boot-bundle directory, the plan of the root and the boot
//! information: the checks of the directory as untrusted input, its entries
//! and its capacity record, the pages and mappings of the root, and the
//! bytes of the boot information page.
//!
//! Feature: krepi.kernel.user-execution
//!
//! `Directory::parse` makes the seven checks of the contract in their
//! order and returns the error of the first that fails; it reads the header
//! once and each entry once, compares each entry with the one before it
//! and each root's segment with the earlier ones, at most seven, and writes
//! nothing. The fields are little-endian and put together from single
//! bytes, and every read lies in a part of the bundle whose length a check
//! before it compared.

use super::{
    Access, AddressSpaceError, BOOT_INFO, BOOT_INFO_BYTES, BUNDLE_WINDOW, BootCapability, BootInfo,
    Directory, Entry, EntryKind, MAX_BOOT_CAPABILITIES, MAX_ROOT_SEGMENTS, PAGE_SIZE, PageSource,
    ROOT_IMAGE_END, ROOT_IMAGE_START, ROOT_MAPPINGS, ROOT_STACK_PAGES, ROOT_STACK_TOP, RootMapping,
    RootPlan, RootSegment, TABLES_PER_SPACE,
};

/// The bytes of the header of the directory.
const HEADER_BYTES: u64 = 64;

/// The bytes of an entry of the directory.
const ENTRY_BYTES: u64 = 48;

/// The magic of the directory, the ASCII bytes `KREPIBB1` read as a
/// little-endian word.
const DIRECTORY_MAGIC: u64 = 0x3142_4249_5045_524b;

/// The magic of the boot information, the ASCII bytes `KREPIBI1` read as a
/// little-endian word.
const BOOT_INFO_MAGIC: u64 = 0x3149_4249_5045_524b;

/// The version of the directory and of the boot information.
const VERSION: u32 = 1;

/// The bytes of a 2 MiB block, which one level 3 table maps.
const BLOCK_BYTES: u64 = 0x20_0000;

/// The tables that the root needs beyond the copy of the lower kernel set
/// apart from those of the bundle window: the level 2 table of the first
/// 1 GiB slot of the EL0 window and the level 3 table of the root block.
const ROOT_BLOCK_TABLES: u64 = 2;

/// The bytes of the header of the boot information, where its initial
/// capability table starts.
const CAPABILITY_OFFSET: u64 = 64;

/// The bytes of an entry of the initial capability table.
const CAPABILITY_BYTES: u64 = 16;

/// A root's segment that no entry has given yet.
const NO_SEGMENT: RootSegment = RootSegment {
    offset: 0,
    file_bytes: 0,
    memory_bytes: 0,
    address: 0,
    access: Access::ReadOnly,
};

/// A mapping that the root plan has not given yet.
const NO_MAPPING: RootMapping = RootMapping {
    address: 0,
    pages: 0,
    source: PageSource::Bundle(0),
    access: Access::ReadOnly,
};

/// What the checks of the entries have found so far.
#[derive(Clone, Copy)]
struct Scan {
    /// The end of the previous entry in the bundle, or the size of the
    /// directory before the first entry.
    previous_end: u64,
    /// The root's segments so far, the first `segment_count` used.
    segments: [RootSegment; MAX_ROOT_SEGMENTS],
    /// The number of root's segments so far.
    segment_count: usize,
    /// The index of the first capacity record, if there is one.
    record: Option<u32>,
    /// The number of capacity records so far.
    records: u32,
}

impl<'a> Directory<'a> {
    /// `Directory::parse(bundle, start)`: checks the directory at the start
    /// of `bundle`, the bytes of the boot bundle, which starts at the
    /// address `start`, as untrusted input, and gives it, or the error of
    /// the first of the seven checks of the contract that fails. The length
    /// of the bundle is that of `bundle`.
    pub fn parse(bundle: &'a [u8], start: u64) -> Result<Directory<'a>, AddressSpaceError> {
        let length = bundle.len() as u64;
        if start % PAGE_SIZE != 0 || length % PAGE_SIZE != 0 || length < HEADER_BYTES {
            return Err(AddressSpaceError::BundleRange);
        }
        if le64(bundle, 0) != DIRECTORY_MAGIC {
            return Err(AddressSpaceError::Magic);
        }
        if le32(bundle, 8) != VERSION {
            return Err(AddressSpaceError::Version);
        }
        let entry_count = le32(bundle, 12);
        let directory_bytes = le64(bundle, 16);
        if entry_count == 0
            || directory_bytes != HEADER_BYTES + ENTRY_BYTES * entry_count as u64
            || directory_bytes > length
            || le64(bundle, 24) != length
        {
            return Err(AddressSpaceError::DirectoryRange);
        }
        if le64(bundle, 40) != 0 || le64(bundle, 48) != 0 || le64(bundle, 56) != 0 {
            return Err(AddressSpaceError::Reserved);
        }
        let scan = check_entries(bundle, entry_count, directory_bytes)?;
        let root_entry = le64(bundle, 32);
        if !starts_in_code(&scan.segments, scan.segment_count, root_entry) {
            return Err(AddressSpaceError::RootEntry);
        }
        if scan.records > 1 {
            return Err(AddressSpaceError::CapacityRecords);
        }
        Ok(Directory {
            bundle,
            entry_count,
            root_entry,
            capacity_record: scan.record,
            segments: scan.segments,
            segment_count: scan.segment_count,
        })
    }

    /// `entry(index)`: the entry at `index` in the order of the directory,
    /// or none for an index at or beyond the number of entries.
    pub fn entry(&self, index: u32) -> Option<Entry> {
        if index >= self.entry_count {
            return None;
        }
        let at = entry_at(index);
        match kind_of(le32(self.bundle, at)) {
            None => None,
            Some(kind) => Some(Entry {
                kind,
                access: access_of(le32(self.bundle, at + 4)),
                offset: le64(self.bundle, at + 8),
                file_bytes: le64(self.bundle, at + 16),
                memory_bytes: le64(self.bundle, at + 24),
                address: le64(self.bundle, at + 32),
            }),
        }
    }

    /// `capacity_record()`: the bytes of the capacity record of the bundle,
    /// or none when the directory holds no capacity record, so that the
    /// boot wiring uses the default record of its board.
    pub fn capacity_record(&self) -> Option<&'a [u8]> {
        match self.capacity_record {
            None => None,
            Some(index) => {
                let at = entry_at(index);
                let offset = le64(self.bundle, at + 8) as usize;
                let end = offset + le64(self.bundle, at + 16) as usize;
                Some(&self.bundle[offset..end])
            }
        }
    }

    /// `root_plan(kernel_tables)`: checks the root's segments of the
    /// directory with the tables that the root needs and gives the root
    /// plan. `kernel_tables` is $K$, the tables of the copy of the lower
    /// kernel set; the root needs $2 + \lceil S_b / 2\,\mathrm{MiB} \rceil$
    /// more for a bundle of $S_b$ bytes, and a bundle for which they are
    /// more than $N - K$ is refused with `RootTables`.
    pub fn root_plan(&self, kernel_tables: u64) -> Result<RootPlan, AddressSpaceError> {
        let length = self.bundle.len() as u64;
        let needed = ROOT_BLOCK_TABLES + pages_of(length, BLOCK_BYTES);
        if kernel_tables > TABLES_PER_SPACE || needed > TABLES_PER_SPACE - kernel_tables {
            return Err(AddressSpaceError::RootTables);
        }
        let mut plan = RootPlan {
            private_pages: 0,
            mappings: [NO_MAPPING; ROOT_MAPPINGS],
            count: 0,
            entry: self.root_entry,
        };
        plan.push(RootMapping {
            address: BOOT_INFO,
            pages: 1,
            source: PageSource::Private(0),
            access: Access::ReadOnly,
        });
        plan.private_pages = 1;
        add_segments(&mut plan, &self.segments, self.segment_count);
        let stack = plan.private_pages;
        plan.push(RootMapping {
            address: ROOT_STACK_TOP - ROOT_STACK_PAGES * PAGE_SIZE,
            pages: ROOT_STACK_PAGES,
            source: PageSource::Private(stack),
            access: Access::ReadWrite,
        });
        plan.private_pages = stack + ROOT_STACK_PAGES;
        plan.push(RootMapping {
            address: BUNDLE_WINDOW,
            pages: length / PAGE_SIZE,
            source: PageSource::Bundle(0),
            access: Access::ReadOnly,
        });
        Ok(plan)
    }
}

impl RootPlan {
    /// A plan without a page, a mapping or an entry, for a record that holds
    /// no plan: every byte of its fields is 0, since the access and the source
    /// of its unused mappings are the first of their enumerations.
    pub(crate) const EMPTY: RootPlan = RootPlan {
        private_pages: 0,
        mappings: [RootMapping {
            address: 0,
            pages: 0,
            source: PageSource::Bundle(0),
            access: Access::ReadExecute,
        }; ROOT_MAPPINGS],
        count: 0,
        entry: 0,
    };

    /// The pages of the root's private allocation.
    pub fn private_pages(&self) -> u64 {
        self.private_pages
    }

    /// The mappings of the root, in the order in which the boot of the
    /// root maps them: the boot information, the root's segments in the
    /// order of the directory, the stack and the bundle.
    pub fn mappings(&self) -> &[RootMapping] {
        prefix(&self.mappings, self.count)
    }

    /// The root entry of the directory, the address of the root's first
    /// instruction.
    pub fn entry(&self) -> u64 {
        self.entry
    }

    /// Appends a mapping to the plan.
    fn push(&mut self, mapping: RootMapping) {
        let index = self.count;
        self.mappings[index] = mapping;
        self.count = index + 1;
    }
}

impl BootInfo {
    /// `BootInfo::new(directory, capabilities)`: the boot information of
    /// the root for the bundle of `directory` and the initial capability
    /// table `capabilities`, of which it writes at most the first
    /// `MAX_BOOT_CAPABILITIES` entries.
    pub fn new(directory: &Directory, capabilities: &[BootCapability]) -> BootInfo {
        let count = capability_count(capabilities.len());
        let mut bytes = [0; BOOT_INFO_BYTES];
        put64(&mut bytes, 0, BOOT_INFO_MAGIC);
        put32(&mut bytes, 8, VERSION);
        put32(&mut bytes, 12, count as u32);
        put64(
            &mut bytes,
            16,
            CAPABILITY_OFFSET + CAPABILITY_BYTES * count as u64,
        );
        put64(&mut bytes, 24, BUNDLE_WINDOW);
        put64(&mut bytes, 32, directory.bundle.len() as u64);
        put32(&mut bytes, 40, directory.entry_count);
        put32(&mut bytes, 44, CAPABILITY_OFFSET as u32);
        put_capabilities(&mut bytes, capabilities, count);
        BootInfo { bytes }
    }
}

/// Checks the entries of the directory in its order, check 5 of the
/// contract, and gives what they hold.
fn check_entries(
    bundle: &[u8],
    entry_count: u32,
    directory_bytes: u64,
) -> Result<Scan, AddressSpaceError> {
    let mut scan = Scan {
        previous_end: directory_bytes,
        segments: [NO_SEGMENT; MAX_ROOT_SEGMENTS],
        segment_count: 0,
        record: None,
        records: 0,
    };
    let mut index = 0;
    while index < entry_count {
        scan = check_entry(bundle, index, scan)?;
        index += 1;
    }
    Ok(scan)
}

/// Checks the entry at `index`: its kind, its reserved field, its range in
/// the bundle, and its form or, for a root's segment, the rules of a
/// segment; gives the scan with the entry added.
fn check_entry(bundle: &[u8], index: u32, scan: Scan) -> Result<Scan, AddressSpaceError> {
    let at = entry_at(index);
    let kind = match kind_of(le32(bundle, at)) {
        None => return Err(AddressSpaceError::EntryKind),
        Some(kind) => kind,
    };
    if le64(bundle, at + 40) != 0 {
        return Err(AddressSpaceError::Reserved);
    }
    let raw_access = le32(bundle, at + 4);
    let offset = le64(bundle, at + 8);
    let file_bytes = le64(bundle, at + 16);
    let memory_bytes = le64(bundle, at + 24);
    let address = le64(bundle, at + 32);
    let length = bundle.len() as u64;
    if !in_bundle(offset, file_bytes, round_up(scan.previous_end), length) {
        return Err(AddressSpaceError::EntryRange);
    }
    let mut next = scan;
    next.previous_end = offset + file_bytes;
    match kind {
        EntryKind::RootSegment => {
            let segment =
                check_segment(&scan, raw_access, offset, file_bytes, memory_bytes, address)?;
            next.segments[scan.segment_count] = segment;
            next.segment_count = scan.segment_count + 1;
            Ok(next)
        }
        EntryKind::CapacityRecord => {
            check_form(raw_access, file_bytes, memory_bytes, address)?;
            if scan.records == 0 {
                next.record = Some(index);
            }
            next.records = scan.records + 1;
            Ok(next)
        }
        _ => {
            check_form(raw_access, file_bytes, memory_bytes, address)?;
            Ok(next)
        }
    }
}

/// Whether the entry `[offset, offset + file_bytes)` is page aligned, not
/// empty, starts at or after `first` and ends within a bundle of `length`
/// bytes without wrapping.
fn in_bundle(offset: u64, file_bytes: u64, first: u64, length: u64) -> bool {
    offset % PAGE_SIZE == 0
        && offset >= first
        && file_bytes >= 1
        && offset <= length
        && file_bytes <= length - offset
}

/// The form of an entry other than a root's segment: its access and
/// address are 0 and its memory size is its file size, or `EntryForm`.
fn check_form(
    raw_access: u32,
    file_bytes: u64,
    memory_bytes: u64,
    address: u64,
) -> Result<(), AddressSpaceError> {
    if raw_access != 0 || address != 0 || memory_bytes != file_bytes {
        Err(AddressSpaceError::EntryForm)
    } else {
        Ok(())
    }
}

/// The rules of a root's segment, or `Segment`: fewer than
/// `MAX_ROOT_SEGMENTS` before it, an access of 1, 2 or 3, an aligned
/// address, a memory size that the access allows, and a range of whole
/// pages in the root image range that shares no page with an earlier
/// root's segment.
fn check_segment(
    scan: &Scan,
    raw_access: u32,
    offset: u64,
    file_bytes: u64,
    memory_bytes: u64,
    address: u64,
) -> Result<RootSegment, AddressSpaceError> {
    if scan.segment_count >= MAX_ROOT_SEGMENTS {
        return Err(AddressSpaceError::Segment);
    }
    let access = match access_of(raw_access) {
        None => return Err(AddressSpaceError::Segment),
        Some(access) => access,
    };
    if !sized(access, file_bytes, memory_bytes) || !in_root_image(address, memory_bytes) {
        return Err(AddressSpaceError::Segment);
    }
    let end = address + round_up(memory_bytes);
    if shares_page(&scan.segments, scan.segment_count, address, end) {
        return Err(AddressSpaceError::Segment);
    }
    Ok(RootSegment {
        offset,
        file_bytes,
        memory_bytes,
        address,
        access,
    })
}

/// Whether the memory size of a segment is its file size, for RX and RO,
/// or at least it, for RW.
fn sized(access: Access, file_bytes: u64, memory_bytes: u64) -> bool {
    match access {
        Access::ReadWrite => memory_bytes >= file_bytes,
        _ => memory_bytes == file_bytes,
    }
}

/// Whether the segment of `memory_bytes`, at least 1, from the aligned
/// `address` lies in `[ROOT_IMAGE_START, ROOT_IMAGE_END)` with its last
/// page; both ends of the range are page aligned.
fn in_root_image(address: u64, memory_bytes: u64) -> bool {
    address % PAGE_SIZE == 0
        && address >= ROOT_IMAGE_START
        && address <= ROOT_IMAGE_END
        && memory_bytes <= ROOT_IMAGE_END - address
}

/// Whether the pages `[start, end)` share a page with the pages of one of
/// the first `count` segments.
fn shares_page(
    segments: &[RootSegment; MAX_ROOT_SEGMENTS],
    count: usize,
    start: u64,
    end: u64,
) -> bool {
    let mut index = 0;
    while index < count {
        let segment = segments[index];
        let other_end = segment.address + round_up(segment.memory_bytes);
        if start < other_end && segment.address < end {
            return true;
        }
        index += 1;
    }
    false
}

/// Whether the root entry is a multiple of 4 that lies in one of the first
/// `count` segments whose access is RX; false without a segment.
fn starts_in_code(segments: &[RootSegment; MAX_ROOT_SEGMENTS], count: usize, entry: u64) -> bool {
    entry % 4 == 0 && in_code(segments, count, entry)
}

/// Whether `entry` lies in one of the first `count` segments whose access
/// is RX.
fn in_code(segments: &[RootSegment; MAX_ROOT_SEGMENTS], count: usize, entry: u64) -> bool {
    let mut index = 0;
    while index < count {
        let segment = segments[index];
        if executes(segment.access) && entry >= segment.address {
            if entry - segment.address < segment.memory_bytes {
                return true;
            }
        }
        index += 1;
    }
    false
}

/// Whether the access is RX.
fn executes(access: Access) -> bool {
    match access {
        Access::ReadExecute => true,
        _ => false,
    }
}

/// Adds the mappings of the root's segments to the plan, in the order of
/// the directory: an RX or RO segment maps its pages of the bundle, and an
/// RW segment the next pages of the private allocation.
fn add_segments(plan: &mut RootPlan, segments: &[RootSegment; MAX_ROOT_SEGMENTS], count: usize) {
    let mut index = 0;
    while index < count {
        let segment = segments[index];
        let pages = pages_of(segment.memory_bytes, PAGE_SIZE);
        let source = source_of(segment, plan.private_pages);
        plan.push(RootMapping {
            address: segment.address,
            pages,
            source,
            access: segment.access,
        });
        plan.private_pages = advance(segment.access, plan.private_pages, pages);
        index += 1;
    }
}

/// The source of the pages of a segment: its pages of the bundle, or the
/// private pages from `private` for an RW segment.
fn source_of(segment: RootSegment, private: u64) -> PageSource {
    match segment.access {
        Access::ReadWrite => PageSource::Private(private),
        _ => PageSource::Bundle(segment.offset),
    }
}

/// The private pages after a segment of `pages` pages with `access`.
fn advance(access: Access, private: u64, pages: u64) -> u64 {
    match access {
        Access::ReadWrite => private + pages,
        _ => private,
    }
}

/// The number of entries of the initial capability table for a list of
/// `length` capabilities: `length`, at most `MAX_BOOT_CAPABILITIES`.
fn capability_count(length: usize) -> usize {
    if length < MAX_BOOT_CAPABILITIES {
        length
    } else {
        MAX_BOOT_CAPABILITIES
    }
}

/// Writes the first `count` entries of `capabilities` into the initial
/// capability table.
fn put_capabilities(
    bytes: &mut [u8; BOOT_INFO_BYTES],
    capabilities: &[BootCapability],
    count: usize,
) {
    let mut index = 0;
    while index < count {
        let at = (CAPABILITY_OFFSET + CAPABILITY_BYTES * index as u64) as usize;
        put32(bytes, at, capabilities[index].kind);
        put64(bytes, at + 8, capabilities[index].handle);
        index += 1;
    }
}

/// The kind of the value of a `kind` field, or none.
fn kind_of(value: u32) -> Option<EntryKind> {
    match value {
        1 => Some(EntryKind::RootSegment),
        2 => Some(EntryKind::CapacityRecord),
        3 => Some(EntryKind::ServiceManifest),
        4 => Some(EntryKind::Image),
        _ => None,
    }
}

/// The access of the value of an `access` field, or none.
fn access_of(value: u32) -> Option<Access> {
    match value {
        1 => Some(Access::ReadExecute),
        2 => Some(Access::ReadOnly),
        3 => Some(Access::ReadWrite),
        _ => None,
    }
}

/// The first `count` items of `items`, which holds at least `count`.
fn prefix<T>(items: &[T], count: usize) -> &[T] {
    &items[0..count]
}

/// The index in the bundle of the entry at `index`.
fn entry_at(index: u32) -> usize {
    (HEADER_BYTES + ENTRY_BYTES * index as u64) as usize
}

/// The least multiple of a page that is at least `bytes`.
fn round_up(bytes: u64) -> u64 {
    pages_of(bytes, PAGE_SIZE) * PAGE_SIZE
}

/// The number of units of `unit` bytes that `bytes` bytes take, rounded
/// up.
fn pages_of(bytes: u64, unit: u64) -> u64 {
    if bytes % unit == 0 {
        bytes / unit
    } else {
        bytes / unit + 1
    }
}

/// The little-endian 32-bit field at `at`.
fn le32(bytes: &[u8], at: usize) -> u32 {
    (bytes[at] as u32)
        | ((bytes[at + 1] as u32) << 8)
        | ((bytes[at + 2] as u32) << 16)
        | ((bytes[at + 3] as u32) << 24)
}

/// The little-endian 64-bit field at `at`.
fn le64(bytes: &[u8], at: usize) -> u64 {
    (le32(bytes, at) as u64) | ((le32(bytes, at + 4) as u64) << 32)
}

/// Writes `value` little-endian at `at`.
fn put32(bytes: &mut [u8; BOOT_INFO_BYTES], at: usize, value: u32) {
    bytes[at] = value as u8;
    bytes[at + 1] = (value >> 8) as u8;
    bytes[at + 2] = (value >> 16) as u8;
    bytes[at + 3] = (value >> 24) as u8;
}

/// Writes `value` little-endian at `at`.
fn put64(bytes: &mut [u8; BOOT_INFO_BYTES], at: usize, value: u64) {
    put32(bytes, at, value as u32);
    put32(bytes, at + 4, (value >> 32) as u32);
}
