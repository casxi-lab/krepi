//! The address space of each process: the layout of the virtual addresses
//! of EL0 with its fixed boot ranges, the table pool from which the lower
//! tables of every process come, the ASID allocator with its tokens,
//! generations and release plans, the record of an address space with its
//! CPU record and its value of `TTBR0_EL1`, the range check of user
//! buffers, the classes of the exceptions taken from EL0 and of user faults,
//! the boot-bundle directory with the plan of the root, and the boot
//! information of the root.
//!
//! Feature: krepi.kernel.user-execution
//!
//! The rules are those of the component's contract,
//! `docs/domains/memory/address-space/contract.md`. The module is in layer 1
//! of the module order of the core and refers to no other module of the
//! core: it holds values, constants and the checks and computations that
//! need no other module, and it names the kinds of mappings by an access of
//! its own, which its callers turn into the kinds of the page tables. It
//! touches no register and defines no callback for a hardware action: the
//! release of an ASID gives a plan, which the architecture crate executes.
//! Every entry makes all its checks before its first write and returns one
//! error of [`AddressSpaceError`], the first of its order, and nothing
//! else; a refused entry changes nothing.
//!
//! The module follows the provable Rust subset
//! (`docs/conventions/provable-subset.md`). Every type and function that an
//! entry of the contract names is defined in this file or in an `impl`
//! block of a submodule for a type of this file: the allocator and the
//! record of an address space in `asids.rs`, the table pool in `pool.rs`
//! and the directory, the plan of the root and the boot information in
//! `directory.rs`. The types whose values keep an invariant have private
//! fields. A function holds at most one loop, which walks a slice or an
//! array by index; a check that combines comparisons is the condition of an
//! `if` or the value of a function; sums that may pass 64 bits are checked.

// The code shapes of the provable subset write a `match` where Clippy
// suggests a combinator, the `?` of an `Option` or `matches!`, `%` where it
// suggests `is_multiple_of`, two comparisons where it suggests
// `RangeInclusive::contains`, and a nested `if` where it suggests a let
// chain: each of those would reach a library function without a model or a
// shape that the pinned tools reject.
#![allow(
    clippy::collapsible_if,
    clippy::manual_is_multiple_of,
    clippy::manual_map,
    clippy::manual_range_contains,
    clippy::match_like_matches_macro,
    clippy::question_mark,
    clippy::single_match
)]

mod asids;
mod directory;
mod pool;

#[cfg(test)]
mod tests;

/// The start of the EL0 window, $2^{38}$: the first byte of the upper half
/// of the lower region, its 1 GiB slot 256. Every page that a process maps
/// at EL0 lies in `[EL0_START, EL0_END)`.
pub const EL0_START: u64 = 0x40_0000_0000;

/// The end of the EL0 window, $2^{39}$, the end of the lower region.
pub const EL0_END: u64 = 0x80_0000_0000;

/// The page of the boot information of the root, mapped `UserReadOnly`.
pub const BOOT_INFO: u64 = 0x40_0000_0000;

/// The start of the range of the root's segments.
pub const ROOT_IMAGE_START: u64 = 0x40_0000_1000;

/// The end of the range of the root's segments, `0x1ee000` bytes after its
/// start; the guard of the root's stack follows it.
pub const ROOT_IMAGE_END: u64 = 0x40_001e_f000;

/// The pages of the root's initial stack.
pub const ROOT_STACK_PAGES: u64 = 16;

/// The top of the root's initial stack: its `ROOT_STACK_PAGES` pages end
/// here, above the guard page at `ROOT_IMAGE_END`, at the end of the root
/// block, the first 2 MiB block of the EL0 window.
pub const ROOT_STACK_TOP: u64 = 0x40_0020_0000;

/// The start of the bundle window, in which the root reads the boot bundle
/// from its start: the 2 MiB block after the root block.
pub const BUNDLE_WINDOW: u64 = 0x40_0020_0000;

/// The end of the bundle window, `0x1fe00000` bytes after its start, in the
/// first 1 GiB slot of the EL0 window.
pub const BUNDLE_WINDOW_END: u64 = 0x40_2000_0000;

/// $N$, the tables of the segment of each process slot in the table pool:
/// the capacity of the pool of the lower kernel set, since a copy of the
/// kernel tables is made between two sets of one capacity.
pub const TABLES_PER_SPACE: u64 = 32;

/// The pages of the segment of each process slot in the table pool: its
/// `TABLES_PER_SPACE` tables and, in the last page, the record of the tables
/// in use, which `page_tables::Tables` holds after them.
pub const SEGMENT_PAGES: u64 = TABLES_PER_SPACE + 1;

/// The root's segments that a directory may hold.
pub const MAX_ROOT_SEGMENTS: usize = 8;

/// The entries of the initial capability table of the boot information.
pub const MAX_BOOT_CAPABILITIES: usize = 16;

/// The owner identity of the table pool in the page ownership table. The
/// two owner identities of the module hold the ASCII bytes of `ASPACE`
/// above their number, so they are nonzero and differ from each other and
/// from those of the objects component.
pub const OWNER_TABLE_POOL: u64 = 0x4153_5041_4345_0001;

/// The owner identity of the root's private allocation in the page
/// ownership table.
pub const OWNER_ROOT_PAGES: u64 = 0x4153_5041_4345_0002;

/// The ASIDs that an allocator can hold: the ASID capacity of 8-bit ASIDs,
/// which both boards use, and the bound of the scan of `choose` that the
/// work bounds of the contract state.
pub(crate) const MAX_ASIDS: usize = 255;

/// A page, 4 KiB.
const PAGE_SIZE: u64 = 0x1000;

/// The exception vector of the synchronous exceptions from EL0 in AArch64.
const VECTOR_SYNCHRONOUS: u64 = 8;

/// The exception vector of the IRQs from EL0 in AArch64.
const VECTOR_IRQ: u64 = 9;

/// The errors of the entries of the module, in the order of the error table
/// of the contract.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AddressSpaceError {
    /// A process capacity above the ASID capacity or above the 255 slots of
    /// an allocator; a number of ASIDs of 0, above the ASID capacity or above
    /// the slots of an allocator.
    AsidCapacity,
    /// Every ASID is held.
    Exhausted,
    /// The only free ASIDs have reached the last generation.
    GenerationExhausted,
    /// A token of ASID 0 or above the capacity, of a free ASID or of another
    /// generation.
    InvalidToken,
    /// A buffer longer than its limit.
    TooLong,
    /// A nonempty buffer that wraps or does not lie in its window.
    Address,
    /// A range of the kernel layout that ends above `EL0_START`.
    KernelLayout,
    /// A bundle that is not on page boundaries or shorter than the header.
    BundleRange,
    /// A directory with another magic.
    Magic,
    /// A directory with another version.
    Version,
    /// No entry; a size of the directory that does not follow from its
    /// entries or exceeds the bundle; a size of the bundle other than that
    /// of the link.
    DirectoryRange,
    /// A reserved field that is not 0.
    Reserved,
    /// An entry of an unknown kind.
    EntryKind,
    /// An entry that is not page aligned, is empty, ends beyond the bundle,
    /// starts in the directory or before the end of the previous entry.
    EntryRange,
    /// An access, an address or a memory size where the kind of the entry
    /// has none.
    EntryForm,
    /// A ninth root's segment, or a root's segment with another access, an
    /// unaligned address, a memory size that its access does not allow, or
    /// a range outside the root image range or sharing a page with another.
    Segment,
    /// No root's segment, or a root entry that is not a multiple of 4 or
    /// lies in no RX segment.
    RootEntry,
    /// More than one capacity record.
    CapacityRecords,
    /// A bundle whose mapping in the root needs more tables than its pool
    /// leaves after the copy of the lower kernel set.
    RootTables,
}

/// A range of addresses `[start, end)`: a range of the kernel layout that
/// [`check_kernel_ranges`] checks, or a user buffer that [`check_range`]
/// accepted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Range {
    /// The first address.
    pub start: u64,
    /// The address after the last.
    pub end: u64,
}

/// The ASID allocator: the ASIDs 1 to its number of ASIDs, each with a slot
/// that records whether it is held and its generation. Only
/// [`Asids::new`] builds one.
#[derive(Debug)]
pub struct Asids {
    /// The slot of ASID `index + 1` at `index`; the slots from the number
    /// of ASIDs on are not used.
    slots: [AsidSlot; MAX_ASIDS],
    /// The number of ASIDs, 1 to `MAX_ASIDS`.
    count: usize,
}

/// The slot of an ASID.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct AsidSlot {
    /// Whether the ASID is held.
    held: bool,
    /// The generation that the last take gave the ASID, 0 before the first.
    generation: u64,
}

/// The choice of [`Asids::choose`]: the lowest free ASID whose generation
/// is not exhausted, with the generation that [`Asids::take`] gives it.
#[derive(Debug, PartialEq, Eq)]
pub struct AsidChoice {
    /// The index of the slot, the ASID less one.
    slot: usize,
    /// The ASID.
    asid: u16,
    /// The generation of the slot raised by one.
    generation: u64,
}

/// The trait of the assertions of rule 6: `CHECK` is ambiguous for a type
/// that implements `Clone`, so such an assertion does not compile.
trait AmbiguousIfClone<A> {
    const CHECK: () = ();
}

impl<T: ?Sized> AmbiguousIfClone<()> for T {}

impl<T: Clone> AmbiguousIfClone<u8> for T {}

// An allocator is neither `Clone` nor `Copy`: a copy would hold the same
// ASIDs as its original, and the two could give one ASID to two address
// spaces.
const _: () = <Asids as AmbiguousIfClone<_>>::CHECK;

// A choice is neither `Clone` nor `Copy`: `take` writes its generation
// without a check, so a copy taken twice would give one token twice, or,
// taken after a release, would make the token of the release valid again.
const _: () = <AsidChoice as AmbiguousIfClone<_>>::CHECK;

/// The token of a held ASID: the ASID with the generation that its slot
/// took when the ASID was taken. Only [`Asids::take`] gives one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AsidToken {
    /// The ASID.
    asid: u16,
    /// The generation of the take.
    generation: u64,
}

/// The release plan of an ASID: the token of the held ASID with the CPUs of
/// the CPU record of its address space, on each of which the ASID is
/// invalidated before [`Asids::release`] frees it. Only
/// [`Asids::release_plan`] gives one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReleasePlan {
    /// The token of the held ASID.
    token: AsidToken,
    /// The CPU record: bit `n` set for CPU `n`.
    cpus: u64,
}

/// The record of an address space: its ASID token and its CPU record, the
/// CPUs that may hold translations tagged with its ASID.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Space {
    /// The token of the ASID of the address space.
    token: AsidToken,
    /// The CPU record: bit `n` set for CPU `n`, which `join` adds.
    cpus: u64,
}

/// The table pool: the segments of $N$ tables, one for each process slot,
/// from the start of the pool. Only [`TablePool::new`] builds one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TablePool {
    /// The start of the pool, the base of the segment of slot 0.
    base: u64,
    /// $P$, the process capacity, the number of segments.
    processes: u32,
}

/// The class of an entry from EL0, one of the ten of the contract.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Exception {
    /// `EC` `0x15`: `SVC` in AArch64 state.
    Svc,
    /// `EC` `0x24`: a Data Abort from a lower Exception level.
    DataAbort,
    /// `EC` `0x20`: an Instruction Abort from a lower Exception level.
    InstructionAbort,
    /// `EC` `0x22`: a PC alignment fault.
    PcAlignment,
    /// `EC` `0x26`: an SP alignment fault.
    SpAlignment,
    /// `EC` `0x18`, or `EC` `0x01` with `TI` `0b00`.
    TrappedAccess,
    /// `EC` `0x3c`: `BRK` in AArch64 state.
    Breakpoint,
    /// `EC` `0x00`: an exception for an unknown reason.
    Unknown,
    /// Any other `EC`.
    Other,
    /// An IRQ taken from EL0 in AArch64 state, at vector 9.
    Irq,
}

/// The cause class of a user fault, one of the nine of the contract. The
/// contract gives the classes the values 1 to 9, in the order of the
/// variants, which the discriminants of the variants are not: a fault
/// record maps each variant to its value explicitly, never with `as`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cause {
    /// A Data Abort with a translation fault.
    DataTranslation,
    /// A Data Abort with a permission fault.
    DataPermission,
    /// An Instruction Abort with a translation fault.
    InstructionTranslation,
    /// An Instruction Abort with a permission fault.
    InstructionPermission,
    /// A PC or SP alignment fault, or a Data Abort with an alignment fault.
    Alignment,
    /// An exception for an unknown reason.
    Undefined,
    /// A trapped `MSR`, `MRS` or System instruction, or a trapped `WFI`.
    TrappedAccess,
    /// `BRK`.
    Breakpoint,
    /// Every other exception of a thread at EL0 that is not a system call,
    /// and a saved context that `validate` refuses at a return.
    Other,
}

/// The kind of an entry of the boot-bundle directory.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EntryKind {
    /// 1: a segment of the root's image.
    RootSegment,
    /// 2: the capacity record.
    CapacityRecord,
    /// 3: the manifest of the services.
    ServiceManifest,
    /// 4: a static ELF image that the root asks the kernel to load.
    Image,
}

/// The access of a root's segment and of a mapping of the root, which the
/// boot of the root turns into a user kind of the page tables.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Access {
    /// 1: RX, `UserReadExecute`.
    ReadExecute,
    /// 2: RO, `UserReadOnly`.
    ReadOnly,
    /// 3: RW, `UserReadWrite`.
    ReadWrite,
}

/// An entry of the boot-bundle directory, as [`Directory::entry`] gives it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Entry {
    /// The kind of the entry.
    pub kind: EntryKind,
    /// The access of a root's segment; none for every other kind.
    pub access: Option<Access>,
    /// The start of the entry in the bundle, a multiple of 4096.
    pub offset: u64,
    /// The bytes of the entry in the bundle, at least 1.
    pub file_bytes: u64,
    /// The bytes of the entry in memory: at least `file_bytes` for an RW
    /// segment, the rest zero, and `file_bytes` for every other entry.
    pub memory_bytes: u64,
    /// The virtual address of a root's segment, a multiple of 4096; 0 for
    /// every other kind.
    pub address: u64,
}

/// A root's segment of a directory, as [`Directory::parse`] checked it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct RootSegment {
    /// The start of the segment in the bundle.
    offset: u64,
    /// The bytes of the segment in the bundle.
    file_bytes: u64,
    /// The bytes of the segment in memory.
    memory_bytes: u64,
    /// The virtual address of the segment.
    address: u64,
    /// The access of the segment.
    access: Access,
}

/// The boot-bundle directory of a bundle that [`Directory::parse`] checked,
/// with the bundle that it describes. Only `parse` builds one.
#[derive(Clone, Copy, Debug)]
pub struct Directory<'a> {
    /// The bundle, from its start to its end.
    bundle: &'a [u8],
    /// The number of entries.
    entry_count: u32,
    /// The virtual address at which the root starts.
    root_entry: u64,
    /// The index of the capacity record among the entries, if there is one.
    capacity_record: Option<u32>,
    /// The root's segments, in the order of the directory; the first
    /// `segment_count` are used.
    segments: [RootSegment; MAX_ROOT_SEGMENTS],
    /// The number of root's segments, 1 to `MAX_ROOT_SEGMENTS`.
    segment_count: usize,
}

/// Where the pages of a mapping of the root come from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PageSource {
    /// The pages of the bundle from this offset, a multiple of 4096.
    Bundle(u64),
    /// The pages of the root's private allocation from this page index.
    Private(u64),
}

/// A mapping of the root plan: `pages` pages from the virtual address
/// `address`, each the page of its source at the same offset, with one
/// access.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RootMapping {
    /// The virtual address of the first page.
    pub address: u64,
    /// The number of pages, at least 1.
    pub pages: u64,
    /// Where the first page comes from; the others follow it.
    pub source: PageSource,
    /// The access of every page.
    pub access: Access,
}

/// The root plan that [`Directory::root_plan`] gives: the pages of the
/// root's private allocation, the mappings of the root and its entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RootPlan {
    /// The pages of the private allocation: one for the boot information,
    /// those of the memory of each RW segment and `ROOT_STACK_PAGES`.
    private_pages: u64,
    /// The mappings, in the order of the boot of the root; the first
    /// `count` are used.
    mappings: [RootMapping; ROOT_MAPPINGS],
    /// The number of mappings.
    count: usize,
    /// The root entry of the directory.
    entry: u64,
}

/// The mappings of a root plan at most: the boot information, the root's
/// segments, the stack and the bundle.
pub(crate) const ROOT_MAPPINGS: usize = MAX_ROOT_SEGMENTS + 3;

/// An entry of the initial capability table of the boot information: one
/// capability that the kernel puts into the root's capability table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BootCapability {
    /// The kind of the capability, which the component that issues it names.
    pub kind: u32,
    /// The handle of the capability in the root's table.
    pub handle: u64,
}

/// The bytes of the boot information with the largest initial capability
/// table: the header of 64 bytes and 16 for each entry.
pub(crate) const BOOT_INFO_BYTES: usize = 64 + 16 * MAX_BOOT_CAPABILITIES;

/// The boot information of the root, as [`BootInfo::new`] gives it: the
/// first `BOOT_INFO_BYTES` bytes of its page, little-endian. The bytes
/// beyond `info_bytes` are 0, and so is the rest of the page.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BootInfo {
    /// The bytes.
    pub bytes: [u8; BOOT_INFO_BYTES],
}

/// `asid_capacity(asid_bits, tcr_as)`: the ASID capacity, 65,535 when
/// `ID_AA64MMFR0_EL1.ASIDBits` is `0b0010` and `TCR_EL1.AS` is 1, so that
/// ASIDs are 16 bits wide, and 255 otherwise, for 8-bit ASIDs. The two
/// arguments are the values of the two fields.
pub fn asid_capacity(asid_bits: u64, tcr_as: u64) -> u32 {
    if asid_bits == 0b0010 && tcr_as == 1 {
        65_535
    } else {
        255
    }
}

/// `check_processes(processes, capacity)`: refuses a process capacity above
/// the ASID capacity, or above 255, the slots of an allocator, with
/// `AsidCapacity`. The boot wiring runs it as the last check of the capacity
/// record, after the checks of the objects component, which give at least
/// one process, so that `Asids::new` with the same numbers does not fail.
pub fn check_processes(processes: u32, capacity: u32) -> Result<(), AddressSpaceError> {
    if processes > capacity || processes as usize > MAX_ASIDS {
        Err(AddressSpaceError::AsidCapacity)
    } else {
        Ok(())
    }
}

/// `check_kernel_ranges(ranges)`: refuses, with `KernelLayout`, a range of
/// the layout that the board gives `kernel_map` whose end is above
/// `EL0_START`, so that no entry of the lower kernel set lies in a 1 GiB
/// slot of the EL0 window. It reads each range once.
pub fn check_kernel_ranges(ranges: &[Range]) -> Result<(), AddressSpaceError> {
    let mut index = 0;
    while index < ranges.len() {
        if ranges[index].end > EL0_START {
            return Err(AddressSpaceError::KernelLayout);
        }
        index += 1;
    }
    Ok(())
}

/// `check_range(address, length, lower, upper, limit)`: the arithmetic of a
/// buffer of a process before the kernel reads or writes it, in the window
/// `[lower, upper)`. A length above `limit` is refused with `TooLong`,
/// whatever the address and the window; a length of 0 is accepted with no
/// range; otherwise the buffer `[address, address + length)` is accepted
/// when its end fits in 64 bits, `address` is at least `lower` and the end
/// is at most `upper`, and refused with `Address` otherwise, an empty or
/// reversed window among them. It reads no memory.
// Called by the copies of the kernel from and to a buffer of a process and by
// the operations with buffer arguments, which are planned.
#[allow(dead_code)]
pub(crate) fn check_range(
    address: u64,
    length: u64,
    lower: u64,
    upper: u64,
    limit: u64,
) -> Result<Option<Range>, AddressSpaceError> {
    if length > limit {
        return Err(AddressSpaceError::TooLong);
    }
    if length == 0 {
        return Ok(None);
    }
    match address.checked_add(length) {
        None => Err(AddressSpaceError::Address),
        Some(end) => buffer(address, end, lower, upper),
    }
}

/// The nonempty buffer `[address, end)` in the window `[lower, upper)`, or
/// `Address`.
fn buffer(
    address: u64,
    end: u64,
    lower: u64,
    upper: u64,
) -> Result<Option<Range>, AddressSpaceError> {
    if address < lower || end > upper {
        Err(AddressSpaceError::Address)
    } else {
        Ok(Some(Range {
            start: address,
            end,
        }))
    }
}

/// `classify(vector, esr)`: the class of an entry from EL0 from its vector
/// and, at vector 8, from the exception class `EC`, bits 26 to 31 of
/// `ESR_EL1`, with the cause class of a user fault. Vector 9 is `Irq`, with
/// no cause, and `Svc` has none either; every other class is a user fault.
/// A vector other than 8 and 9 takes no entry from EL0 and has no class.
pub fn classify(vector: u64, esr: u64) -> Option<(Exception, Option<Cause>)> {
    if vector == VECTOR_IRQ {
        return Some((Exception::Irq, None));
    }
    if vector != VECTOR_SYNCHRONOUS {
        return None;
    }
    Some(synchronous(esr))
}

/// The class and the cause of a synchronous exception from EL0 by its
/// `EC`, and, for an abort, by its fault status code, bits 0 to 5 of the
/// `ISS`.
fn synchronous(esr: u64) -> (Exception, Option<Cause>) {
    let class = (esr >> 26) & 0x3f;
    let status = esr & 0x3f;
    match class {
        0x15 => (Exception::Svc, None),
        0x24 => (Exception::DataAbort, Some(data_cause(status))),
        0x20 => (Exception::InstructionAbort, Some(instruction_cause(status))),
        0x22 => (Exception::PcAlignment, Some(Cause::Alignment)),
        0x26 => (Exception::SpAlignment, Some(Cause::Alignment)),
        0x18 => (Exception::TrappedAccess, Some(Cause::TrappedAccess)),
        0x01 => wait_trap(esr & 0x3),
        0x3c => (Exception::Breakpoint, Some(Cause::Breakpoint)),
        0x00 => (Exception::Unknown, Some(Cause::Undefined)),
        _ => (Exception::Other, Some(Cause::Other)),
    }
}

/// The class and the cause of `EC` `0x01` by its `TI`, bits 0 and 1 of the
/// `ISS`: a trapped `WFI` for `0b00`, any other the class `Other`.
fn wait_trap(trapped: u64) -> (Exception, Option<Cause>) {
    if trapped == 0 {
        (Exception::TrappedAccess, Some(Cause::TrappedAccess))
    } else {
        (Exception::Other, Some(Cause::Other))
    }
}

/// The cause of a Data Abort by its `DFSC`: a translation fault
/// `0b0001xx`, a permission fault `0b0011xx`, an alignment fault
/// `0b100001`, and `Other` for every other code.
fn data_cause(status: u64) -> Cause {
    if status >> 2 == 0b0001 {
        Cause::DataTranslation
    } else if status >> 2 == 0b0011 {
        Cause::DataPermission
    } else if status == 0b10_0001 {
        Cause::Alignment
    } else {
        Cause::Other
    }
}

/// The cause of an Instruction Abort by its `IFSC`: a translation fault
/// `0b0001xx`, a permission fault `0b0011xx`, and `Other` for every other
/// code.
fn instruction_cause(status: u64) -> Cause {
    if status >> 2 == 0b0001 {
        Cause::InstructionTranslation
    } else if status >> 2 == 0b0011 {
        Cause::InstructionPermission
    } else {
        Cause::Other
    }
}
