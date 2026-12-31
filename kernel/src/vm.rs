//! The VM window of a process with the table of its regions, the five
//! operations on them with the acknowledgement of their plans, the revocation
//! at the end of a process, the VM part of the capacity record with its check,
//! the page pool from which committed pages and the private pages of loaded
//! images come, with the metadata of its frames, and the plans that change the
//! bytes of a frame.
//!
//! Feature: krepi.kernel.kernel-memory
//! Feature: krepi.kernel.private-memory
//!
//! The rules are those of the component's contract,
//! `docs/domains/memory/vm/contract.md`, in its sections VM window and regions
//! to Quotas. The module is in layer 5 of the module order of the core. It
//! refers to `objects`, for the references and their resolution, the write
//! sets, the quota records and the pages of an allocation, to `address_space`,
//! for the tables of an address space, and to `page_tables`, for the pages that
//! a process maps and the plans that map and unmap one.
//!
//! [`check_config`] checks the bytes of the record and writes nothing.
//! [`Pool::new`] writes the metadata of every frame and of every process
//! slot. `Pool::take` makes all its checks before its first write and gives
//! the first error of its order; a refused one changes nothing. `reserve`,
//! `commit`, `decommit`, `mprotect` and `release` each make all their checks in
//! one function, end their write set themselves, and only then write the VM head,
//! the rows and the page pool and give a first plan. `acknowledge` and
//! `revoke_step` end theirs as well; the plan that `acknowledge` gives is made
//! before its write-back. A refused call changes nothing. An error of an operation
//! after its write-back is a step of its own, `Step::Failed`, and no refusal: the
//! checks exclude it when the tables, `base` and `bits` that the entry gets are those
//! of the process. One of `acknowledge` is an error. The dispatch is to stop at
//! either (planned): no system call reaches these entries yet. No function reads or
//! writes a byte of a frame or writes an entry of a table: the architecture crate
//! executes each [`FramePlan`] and each write plan.
//!
//! State, as the state fields of the contract classify it; with one CPU the
//! executing CPU holds every token:
//!
//! - The base and the frames of the pool, its free stack with its count and
//!   the metadata of its free frames are shared, under the token of the page
//!   pool. The end of the write of a frame is their linearization point, and
//!   the release of the token publishes them.
//! - The metadata of a frame that a process holds and the head of its chain
//!   are per-process, under the token of the process, to which a frame passes
//!   from the pool token when it is taken.
//! - The VM head and the [`Row`]s of a process are per-process, under the token
//!   of the process. Their writes after the write-back of a write set that holds
//!   their keys are its linearization point. The head holds a cursor from the
//!   entry that gives a plan to its `acknowledge`.
//! - The [`Config`] is shared and read-only: the boot CPU checks it, publishes
//!   it once, before the secondary CPUs start, and never changes it. So far only
//!   the boot reads it; a commit takes the cap as a value.
//!
//! The metadata is one slice of 32-bit words on the storage that the boot
//! carves. Each frame has four, in the order of the frames: its link away
//! from the head of its chain, its link towards the head, its kind and a word
//! that is 0. After them each process slot has two: the frame at the head of
//! its chain and a word that is 0. A link and a head are the number of a
//! frame, or `NONE`. The free stack takes the first of the two links, and the
//! kind tells a free frame from a loaded one and from a committed one.
//!
//! The module follows the provable Rust subset
//! (`docs/conventions/provable-subset.md`) in the code shapes of the
//! component's proof path (`docs/domains/memory/vm/proof.md`). Every entry is
//! defined in this file or in an `impl` block of `pool.rs` for a type of this
//! file; the submodules hold the bodies: `checks.rs` the checks of the
//! operations, `operations.rs` their write phases, `acknowledge.rs` those of
//! `acknowledge` and `revoke_step`, and `regions.rs` the rows. The fields of
//! [`Config`], [`Pool`], [`Row`] and `Regions` are private. The fields of the
//! record are read byte by byte after the check of its length, a function
//! holds at most one loop, which walks the frames, the process slots or the
//! pages of a range by index and the rows in use by their links, and a function
//! that branches takes the pool and the object table by `&mut` or gets the slice
//! of the metadata and copies of the other fields.

// The code shapes of the proof path write a `match` where Clippy suggests
// `matches!`, a combinator or a guard, `%` where it suggests `is_multiple_of` and
// two comparisons where it suggests `RangeInclusive::contains`: each would reach
// a library function without a model or a shape that no case records. The entries
// take the parts of the root and the arguments of their rules one by one, and a
// step holds its plan as a value.
#![allow(
    clippy::collapsible_match,
    clippy::large_enum_variant,
    clippy::manual_is_multiple_of,
    clippy::manual_ok_err,
    clippy::manual_range_contains,
    clippy::match_like_matches_macro,
    clippy::single_match,
    clippy::too_many_arguments
)]

mod acknowledge;
mod checks;
mod operations;
mod pool;
mod regions;

#[cfg(test)]
mod tests;

use crate::objects::{Allocation, Audit, FaultPoint, ObjectRef, ObjectTable, WriteSet};
use crate::page_tables::{KERNEL_TABLES, Kind, Tables, WritePlan};

/// The start of the VM window, the second 1 GiB slot of the EL0 window, in which
/// every region of every process lies.
pub const VM_START: u64 = 0x40_4000_0000;

/// The end of the VM window.
pub const VM_END: u64 = 0x40_8000_0000;

/// The rows that the table of the regions of a process has at most, the bound of
/// the field `vm_regions` of the capacity record.
pub const MAX_REGIONS: usize = 256;

/// The pages of one `commit`, `decommit` or `mprotect` at most, 2 MiB.
pub const MAX_CALL_PAGES: u64 = 512;

/// The pages that one step of a release examines at most, and the frames that one
/// step of a revocation returns at most.
pub const RELEASE_BATCH: u64 = 64;

/// The frames of a page pool at most: the pages that the page ownership table
/// manages at most, 16 GiB.
pub const MAX_POOL_PAGES: u32 = 4_194_304;

/// The owner identity of the page pool in the page ownership table. The two
/// owner identities of the module hold the ASCII bytes of `VMPOOL` above
/// their number, so they are nonzero and differ from each other and from
/// those of the objects and address-space components.
pub const OWNER_PAGE_POOL: u64 = 0x564d_504f_4f4c_0001;

/// The owner identity of the frame metadata in the page ownership table.
pub const OWNER_PAGE_FRAMES: u64 = 0x564d_504f_4f4c_0002;

/// The bytes of a capacity record up to the end of its VM part.
const RECORD_END: usize = 64;

/// A page, 4 KiB.
const PAGE_SIZE: u64 = 0x1000;

/// The words of the metadata of a frame.
const FRAME_WORDS: usize = 4;

/// The words of the metadata of a process slot.
const HEAD_WORDS: usize = 2;

/// The bytes of a word of the metadata.
const WORD_BYTES: u64 = 4;

/// The words of the set of the rows in use, 64 rows to a word.
const ROW_WORDS: usize = MAX_REGIONS / 64;

/// The words of the set of the 2 MiB slots of the VM window, 64 slots to a word.
const SLOT_WORDS: usize = 8;

/// An error of an entry of the module: the rule that the input breaks, as the
/// error table of the contract names it, in the order of that table, and last the
/// fault-injection point.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// A record shorter than the end of its VM part; a `root_vm_pages`, a
    /// `vm_page_cap` or a `pool_pages` of 0, or a `pool_pages` above
    /// [`MAX_POOL_PAGES`]; a `vm_reserved` other than 0.
    InvalidConfiguration,
    /// An address that is not a multiple of 4096.
    Alignment,
    /// No page or, but for `reserve`, more than [`MAX_CALL_PAGES`].
    Length,
    /// A range that wraps or does not lie in the VM window.
    Window,
    /// A protection with a bit above bit 2, or without bit 0.
    Protection,
    /// A reference of another pool than the process pool.
    WrongPool,
    /// A reference whose slot is not one of the process pool, is not
    /// allocated or has another generation.
    StaleReference,
    /// An address in no region; for `release`, one at which no region starts.
    NoRegion,
    /// A range that goes beyond the end of the region of its first page.
    RegionBounds,
    /// A protection with the execute bit.
    ExecuteDenied,
    /// A range that meets a region, one whose release is pending included.
    Overlap,
    /// No room in the VM window for the pages of a region that the kernel places.
    WindowFull,
    /// A region whose release is pending. A process has one thread, which ends a
    /// release before it makes another call, so no program causes it.
    Pending,
    /// A committed page in the range of a commit.
    AlreadyCommitted,
    /// A page of the range that is not committed.
    NotCommitted,
    /// The committed pages beyond the limit of the process.
    QuotaExceeded,
    /// The committed pages beyond the cap of each process.
    CommitLimit,
    /// More tables than the process has free.
    OutOfTables,
    /// No free row in the table of the regions.
    RegionTableFull,
    /// Fewer free frames than the pages.
    OutOfPages,
    /// An operation or a revocation while a plan is in flight, or an
    /// `acknowledge` without one; and an error of another component that no input
    /// causes. No program causes it.
    InvalidState,
    /// A fault-injection point of a test build. No program causes it.
    InjectedFault,
}

/// The VM part of a capacity record that [`check_config`] accepted, with the
/// pages of the frame metadata. Its fields are private, so only
/// `check_config` builds one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Config {
    /// The root's starting limit of committed VM pages.
    root_vm_pages: u32,
    /// The cap of the committed VM pages of each process.
    vm_page_cap: u32,
    /// The frames of the page pool.
    pool_pages: u32,
    /// The pages of the metadata of the frames and of the process slots.
    metadata_pages: u64,
}

impl Config {
    /// `root_vm_pages()`: the root's starting limit of committed VM pages. It
    /// writes nothing.
    pub fn root_vm_pages(&self) -> u32 {
        self.root_vm_pages
    }

    /// `vm_page_cap()`: the cap of the committed VM pages of each process, the
    /// root included. The commit of pages gets it from its composer. It writes
    /// nothing.
    pub fn vm_page_cap(&self) -> u32 {
        self.vm_page_cap
    }

    /// `pool_pages()`: the frames of the page pool. It writes nothing.
    pub fn pool_pages(&self) -> u32 {
        self.pool_pages
    }

    /// The two allocations that the boot wiring carves, in their order: the
    /// page pool and the frame metadata, each with its pages and its owner
    /// identity. It writes nothing.
    pub fn allocations(&self) -> [Allocation; 2] {
        [
            Allocation {
                pages: self.pool_pages as u64,
                owner: OWNER_PAGE_POOL,
            },
            Allocation {
                pages: self.metadata_pages,
                owner: OWNER_PAGE_FRAMES,
            },
        ]
    }
}

/// `check_config(record, processes)`: the checks of the VM part of the
/// capacity record on its bytes, and the [`Config`] for the process capacity
/// `processes`, which the boot wiring reads from the record before the objects
/// component has checked it. In this order, each with `InvalidConfiguration`:
/// the record holds its 64 bytes up to the end of the part; the three counts
/// of pages are each at least 1, and `pool_pages` is at most
/// [`MAX_POOL_PAGES`]; the reserved field is 0. It writes nothing.
pub fn check_config(record: &[u8], processes: u32) -> Result<Config, Error> {
    if record.len() < RECORD_END {
        return Err(Error::InvalidConfiguration);
    }
    let root_vm_pages = le32(record, 48);
    let vm_page_cap = le32(record, 52);
    let pool_pages = le32(record, 56);
    if root_vm_pages == 0 || vm_page_cap == 0 || pool_pages == 0 || pool_pages > MAX_POOL_PAGES {
        return Err(Error::InvalidConfiguration);
    }
    if le32(record, 60) != 0 {
        return Err(Error::InvalidConfiguration);
    }
    Ok(Config {
        root_vm_pages,
        vm_page_cap,
        pool_pages,
        metadata_pages: metadata_pages(pool_pages, processes),
    })
}

/// The unsigned 32-bit little-endian value of the four bytes from `index`,
/// which the caller has checked lie in `bytes`.
fn le32(bytes: &[u8], index: usize) -> u32 {
    (bytes[index] as u32)
        | ((bytes[index + 1] as u32) << 8)
        | ((bytes[index + 2] as u32) << 16)
        | ((bytes[index + 3] as u32) << 24)
}

/// The pages of the metadata of `frames` frames and `processes` process
/// slots, rounded up. The bytes of any two counts of 32 bits fit 64 bits.
fn metadata_pages(frames: u32, processes: u32) -> u64 {
    let words = frames as u64 * FRAME_WORDS as u64 + processes as u64 * HEAD_WORDS as u64;
    let bytes = words * WORD_BYTES;
    if bytes % PAGE_SIZE == 0 {
        bytes / PAGE_SIZE
    } else {
        bytes / PAGE_SIZE + 1
    }
}

/// What the architecture crate does to one frame of the page pool, which never
/// fails.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FramePlan {
    /// Copies bytes of the boot bundle to the start of a frame and leaves the
    /// rest of the frame as it is.
    Copy {
        /// The offset of the first byte in the boot bundle.
        source: u64,
        /// The physical address of the frame.
        frame: u64,
        /// The number of the bytes, at most 4096.
        bytes: u64,
    },
    /// Zeroes a frame, which is unmapped, before it returns to the pool.
    Zero {
        /// The physical address of the frame.
        frame: u64,
    },
}

/// The phase of a region.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
enum Phase {
    /// No release has begun.
    Live,
    /// A release has begun and has not completed.
    Pending,
}

/// A row of the table of the regions of a process: one region, with its links in
/// address order. A link is the number of a row plus 1, or 0 for none. Its fields
/// are private, so only the entries of the module write one; a row that the VM head
/// does not list has no meaning. Every byte 0 is a valid row, and the layout is that
/// of C, so a board forms the rows on zeroed pages.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct Row {
    /// The address of the first page.
    start: u64,
    /// The pages, at least 1.
    pages: u64,
    /// The pages that hold a frame.
    count: u64,
    /// The pages from the start that a release has examined, 0 in a live region.
    progress: u64,
    /// The phase.
    phase: Phase,
    /// The link of the region before this one.
    previous: u32,
    /// The link of the region after this one.
    next: u32,
    /// 0.
    unused: [u32; 5],
}

/// The VM head of a process: which of its rows are in use, the first of them in
/// address order, the 2 MiB slots of its VM window that have a level 3 table, and
/// the operation in progress. Its fields are private, so only [`Regions::new`] and
/// the entries of the module write one; it is neither `Clone` nor `Copy`.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Regions {
    /// The set of the rows in use.
    used: [u64; ROW_WORDS],
    /// The link of the first region.
    first: u32,
    /// The set of the 2 MiB slots.
    slots: [u64; SLOT_WORDS],
    /// The operation in progress.
    cursor: Cursor,
}

/// The pages that an operation on a region still has to do. A page is the number
/// of a page of the address space, its address divided by 4096.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub(crate) struct Work {
    /// The link of the row of the region.
    row: u32,
    /// The page after the one whose plan is in flight.
    next: u64,
    /// The page after the last of the operation or, for a release, of the step.
    stop: u64,
    /// The physical address of the frame of the page whose plan is in flight.
    frame: u64,
}

/// The operation in progress, with the plan that is in flight. The layout is that
/// of C and the empty cursor is first, so that every byte of it is 0.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub(crate) enum Cursor {
    /// No plan is in flight.
    None,
    /// The map of a page of a commit.
    Commit {
        /// The pages.
        work: Work,
    },
    /// A plan of a page of a decommit.
    Decommit {
        /// The pages.
        work: Work,
        /// Whether the plan zeroes the frame, after the one that unmaps the page.
        zeroing: bool,
    },
    /// A plan of a page of an `mprotect`.
    Mprotect {
        /// The pages.
        work: Work,
        /// The kind that the pages get.
        kind: Kind,
        /// Whether the plan maps the page, after the one that unmaps it.
        mapping: bool,
    },
    /// A plan of a page of a step of a release.
    Release {
        /// The pages.
        work: Work,
        /// Whether the plan zeroes the frame, after the one that unmaps the page.
        zeroing: bool,
    },
    /// The zeroing of the first frame of the chain of a process that ends.
    Revoke {
        /// The physical address of the frame.
        frame: u64,
        /// The frames that the step may still return, this one included.
        left: u64,
    },
}

/// What an operation, `acknowledge` or `revoke_step` gives: a plan, which the
/// architecture crate executes before `acknowledge` is called, or how the call ends.
/// It borrows nothing.
// No system call reaches a step yet.
#[allow(dead_code)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Step {
    /// A plan of the lower tables of the process.
    Write(WritePlan),
    /// A plan of a frame.
    Frame(FramePlan),
    /// The end of a step of a release or of a revocation, whose progress is stored:
    /// the caller makes the same call again.
    Again,
    /// The result: the operation or the revocation is complete.
    Done,
    /// An error of an operation after its write-back, which its checks and the premise
    /// of its caller exclude. The write set stays written, so it is no refusal.
    Failed(Error),
}

/// The page pool: the frames of one range of RAM, the stack of the free ones
/// and, for each process slot, the chain of the frames that its process holds.
/// Its fields are private, so only [`Pool::new`] builds one and only the
/// entries of the module link a frame; it is neither `Clone` nor `Copy`.
pub struct Pool<'a> {
    /// The physical address of frame 0.
    base: u64,
    /// The number of frames.
    frames: u32,
    /// The frame on top of the free stack while `count` is not 0.
    top: u32,
    /// The number of free frames.
    count: u32,
    /// The number of process slots, each with a chain.
    processes: u32,
    /// The words of the frames and then those of the process slots.
    metadata: &'a mut [u32],
}

/// The trait of the assertions of rule 6: `CHECK` is ambiguous for a type
/// that implements `Clone`, so such an assertion does not compile.
trait AmbiguousIfClone<A> {
    const CHECK: () = ();
}

impl<T: ?Sized> AmbiguousIfClone<()> for T {}

impl<T: Clone> AmbiguousIfClone<u8> for T {}

// A pool is neither `Clone` nor `Copy`: a copy would give a frame twice.
const _: () = <Pool<'static> as AmbiguousIfClone<_>>::CHECK;

// A VM head is neither `Clone` nor `Copy`: a copy would let two operations of one
// process be in progress.
const _: () = <Regions as AmbiguousIfClone<_>>::CHECK;

// The bytes of a row for which the module `objects` carves the storage.
const _: () = assert!(size_of::<Row>() == 64);

/// Takes a value of a type that borrows nothing.
fn borrows_nothing<T: 'static>(_: T) {}

// A step borrows nothing: its composer holds it while it calls the next entry with
// the same parts of the root. A step with a lifetime would not compile here.
const _: fn(Step) = borrows_nothing;

/// `reserve(address, pages)`: reserves a region of `pages` pages at `address`, or
/// at the lowest address of the VM window with room for them when `address` is 0,
/// for the process, and gives its start. No page of it is committed. `rows` are the
/// rows of the process alone, as in every entry that takes them. It checks in this
/// order: the address (`Alignment`), the pages (`Length`) and the range (`Window`);
/// the reference (`WrongPool`, `StaleReference`); that no plan is in flight
/// (`InvalidState`); that the range meets no region (`Overlap`) or, for the address
/// 0, that the window has room (`WindowFull`); and a free row (`RegionTableFull`).
// No system call reaches it yet.
#[allow(dead_code)]
pub(crate) fn reserve(
    objects: &mut ObjectTable<'_>,
    regions: &mut Regions,
    rows: &mut [Row],
    buffer: &mut WriteSet,
    audit: &mut Audit,
    process: ObjectRef,
    address: u64,
    pages: u64,
) -> Result<u64, Error> {
    operations::reserve(
        objects,
        regions,
        rows,
        buffer,
        audit,
        process,
        address,
        pages,
        FaultPoint::NONE,
    )
}

/// `commit(address, pages)`: maps each of the pages from `address` read-write to a
/// frame of the pool, which is zero. `tables` are the lower tables of the process,
/// whose pool is at `base`, of physical width `bits`, and `cap` is the most pages
/// that a process commits. It charges every page and takes every frame before its
/// first plan. It checks in this order: the range, as `reserve`, with at most
/// [`MAX_CALL_PAGES`] pages; the reference; the region of the first page
/// (`NoRegion`) and its end (`RegionBounds`); its phase (`Pending`); that no plan is
/// in flight (`InvalidState`); that no page is committed (`AlreadyCommitted`); the
/// limit of the process (`QuotaExceeded`), the cap (`CommitLimit`) and its tables
/// (`OutOfTables`); and the free frames (`OutOfPages`).
// No system call reaches it yet.
#[allow(dead_code)]
pub(crate) fn commit(
    objects: &mut ObjectTable<'_>,
    regions: &mut Regions,
    rows: &mut [Row],
    tables: &mut Tables<KERNEL_TABLES, false>,
    base: u64,
    bits: u8,
    pool: &mut Pool<'_>,
    cap: u32,
    buffer: &mut WriteSet,
    audit: &mut Audit,
    process: ObjectRef,
    address: u64,
    pages: u64,
) -> Result<Step, Error> {
    operations::commit(
        objects,
        regions,
        rows,
        tables,
        base,
        bits,
        pool,
        cap,
        buffer,
        audit,
        process,
        address,
        pages,
        FaultPoint::NONE,
    )
}

/// `decommit(address, pages)`: unmaps each of the pages from `address`, zeroes its
/// frame and returns it to the pool, page by page. The region stays reserved. It
/// checks as `commit` does up to `InvalidState`, and then that every page is
/// committed (`NotCommitted`).
// No system call reaches it yet.
#[allow(dead_code)]
pub(crate) fn decommit(
    objects: &mut ObjectTable<'_>,
    regions: &mut Regions,
    rows: &mut [Row],
    tables: &mut Tables<KERNEL_TABLES, false>,
    base: u64,
    bits: u8,
    buffer: &mut WriteSet,
    audit: &mut Audit,
    process: ObjectRef,
    address: u64,
    pages: u64,
) -> Result<Step, Error> {
    operations::decommit(
        objects,
        regions,
        rows,
        tables,
        base,
        bits,
        buffer,
        audit,
        process,
        address,
        pages,
        FaultPoint::NONE,
    )
}

/// `mprotect(address, pages, protection)`: maps each of the pages from `address`
/// read-only for the protection 1 and read-write for 3, by an unmap and a map of its
/// frame. A page that has the access gets no plan, and a call that changes no page
/// writes nothing and is done at once. The bits are 1 for read, 2 for write and 4
/// for execute. The flags of a segment of an image have other bits: this call refuses
/// each of their values, and the loader the protections 1 and 3. It
/// checks as `decommit` does, with the protection (`Protection`) after the range and
/// the execute bit (`ExecuteDenied`) after the bounds of the region.
// No system call reaches it yet.
#[allow(dead_code)]
pub(crate) fn mprotect(
    objects: &mut ObjectTable<'_>,
    regions: &mut Regions,
    rows: &mut [Row],
    tables: &mut Tables<KERNEL_TABLES, false>,
    base: u64,
    bits: u8,
    buffer: &mut WriteSet,
    audit: &mut Audit,
    process: ObjectRef,
    address: u64,
    pages: u64,
    protection: u64,
) -> Result<Step, Error> {
    operations::mprotect(
        objects,
        regions,
        rows,
        tables,
        base,
        bits,
        buffer,
        audit,
        process,
        address,
        pages,
        protection,
        FaultPoint::NONE,
    )
}

/// `release(address)`: one step of the release of the region that starts at
/// `address`: it examines the next [`RELEASE_BATCH`] pages at most and returns the
/// frames of the committed ones, as `decommit` does. The first step marks the region
/// pending. A step ends with `Again`, given here when it has no committed page and
/// otherwise by `acknowledge`, until the last one removes the region. It checks in
/// this order: the address (`Alignment`, `Window`); the reference; the region
/// (`NoRegion`); and that no plan is in flight (`InvalidState`).
// No system call reaches it yet.
#[allow(dead_code)]
pub(crate) fn release(
    objects: &mut ObjectTable<'_>,
    regions: &mut Regions,
    rows: &mut [Row],
    tables: &mut Tables<KERNEL_TABLES, false>,
    base: u64,
    bits: u8,
    buffer: &mut WriteSet,
    audit: &mut Audit,
    process: ObjectRef,
    address: u64,
) -> Result<Step, Error> {
    operations::release(
        objects,
        regions,
        rows,
        tables,
        base,
        bits,
        buffer,
        audit,
        process,
        address,
        FaultPoint::NONE,
    )
}

/// `acknowledge(process)`: takes the plan in flight as executed and gives what
/// follows it: the next plan, the end of a step or that of the operation. After the
/// zeroing of a frame it returns the frame to the pool and credits its page to the
/// process. It checks the reference and that a plan is in flight (`InvalidState`), and
/// has no fault-injection point. The state excludes every other error of it.
// No system call reaches it yet.
#[allow(dead_code)]
pub(crate) fn acknowledge(
    objects: &mut ObjectTable<'_>,
    regions: &mut Regions,
    rows: &mut [Row],
    tables: &mut Tables<KERNEL_TABLES, false>,
    base: u64,
    bits: u8,
    pool: &mut Pool<'_>,
    buffer: &mut WriteSet,
    audit: &mut Audit,
    process: ObjectRef,
) -> Result<Step, Error> {
    acknowledge::acknowledge(
        objects, regions, rows, tables, base, bits, pool, buffer, audit, process,
    )
}

/// `revoke_step(process)`: one step of the return of every frame of a process that
/// has ended, once its lower tables are reset: it gives the zeroing of the first
/// frame of its chain, and `acknowledge` those of the next, up to
/// [`RELEASE_BATCH`] frames. For a process without a frame it empties the VM head,
/// which frees every row, and is done. It checks the reference and that no plan is in
/// flight (`InvalidState`), and has no fault-injection point. It writes its write set
/// back with the items that its composer has staged in the buffer before, whichever
/// step it gives.
// Called by the module lifecycle, which is planned.
#[allow(dead_code)]
pub(crate) fn revoke_step(
    objects: &mut ObjectTable<'_>,
    regions: &mut Regions,
    pool: &mut Pool<'_>,
    buffer: &mut WriteSet,
    audit: &mut Audit,
    process: ObjectRef,
) -> Result<Step, Error> {
    acknowledge::revoke_step(objects, regions, pool, buffer, audit, process)
}
