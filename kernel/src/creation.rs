//! The creation of endpoints and notifications, the staging of a child process,
//! the boot of the root, and the round trip of the plans that fill the lower
//! tables of a new process.
//!
//! Feature: krepi.kernel.creation
//! Feature: krepi.kernel.root
//!
//! [`create_endpoint`] and [`create_notification`] create an object with its
//! first capability. [`spawn_begin`], [`spawn_segment`], [`spawn_grant`] and
//! [`spawn_abort`] change what the staging record of their caller holds: the
//! image with its plan, the two slots of the creator's table, the masks of the
//! fixed slots, the shares and the grants. [`spawn_commit`] checks what is staged
//! again and creates the child with its thread, and [`boot_root`] creates the root
//! process with its thread. Each gives the first plan of the lower tables of the new
//! process; the caller executes each plan and calls [`acknowledge`], which gives the
//! next one and, after the last, the result. At any error of `boot_root` or of
//! `acknowledge` the caller stops and calls neither again. Between two calls the
//! staging record of the process that made the call, the root at its boot, holds the
//! cursor, the page whose plan comes next.
//!
//! The module composes the entries of the components below it, so its entries
//! take the kernel root by `&mut`; the ledger, the run queues and the
//! [`Buffers`] of the executing CPU are arguments beside it, and so are the
//! [`Segments`], the storage of the lower tables, which the caller lends for
//! one call. An entry does no more with the root than lend its parts, once
//! and in one call; every other function takes the parts that it uses, never
//! the root. The checks of an entry come before its first write. Each write
//! set but those of `create_endpoint` and `create_notification`, which the
//! dispatch ends, is written back by this module, the buffer first and then the
//! counts of the capability tables, the copies of the ledger and of the
//! scheduler and the tables of the root, or discarded with every copy. The VM
//! head of a new process is an item of its own, whose value is written after the
//! write-back. The lifecycle record of a new process, with the links of its
//! neighbours, belongs to the items of their slots, and its values are written
//! after the write-back too. What a staging record holds is no part of a write
//! set: the four staging entries write it after the write-back. A commit has two
//! write sets as the boot of the root does: the occupation with the charges and
//! the capabilities, then the admission, with no refusal between them.
//!
//! State:
//!
//! - [`Staging`], the staging record of each process slot, is per-process: a
//!   row of the tables that the kernel root borrows, whose owner is the token
//!   of the process slot; with one CPU the executing CPU holds it. The release
//!   of the token after the write-back is its linearization point and
//!   publishes it.
//! - [`Buffers`] are per-CPU: only the CPU that they belong to uses them, and
//!   they are empty between two calls.
//!
//! The module follows the provable Rust subset
//! (`docs/conventions/provable-subset.md`) in the code shapes of the
//! component's proof path
//! (`docs/domains/objects-capabilities/creation/proof.md`). The root has several
//! fields that borrow for one lifetime, so in the translation of a function
//! that lends the whole root again and again, what gives the borrows back
//! grows manyfold with each call; that is why the entries alone take it. A
//! function that branches takes the object table by `&mut` also where it only
//! lends it by `&`, since the pinned tools reject a branch in a function that
//! takes it by `&`, and changes nothing in it but by a write-back. A function
//! without a branch takes it by `&`: it makes its calls, the later ones also
//! after one that failed, and gives their results to a function that takes no
//! table and gives the first error. The entries are defined in this file at
//! the paths of the roots of the target; the submodules hold their bodies.

// The code shapes of the proof path write a `match` where Clippy suggests a
// combinator, `is_some`, the `?` of an `Option` or `if let`, a comparison
// where it suggests `saturating_sub` and a remainder where it suggests
// `is_multiple_of`: each of those would reach a library function without a
// model or a shape that the pinned tools reject. The functions take the parts
// of the root and the arguments of their rules one by one.
#![allow(
    clippy::implicit_saturating_sub,
    clippy::manual_is_multiple_of,
    clippy::manual_map,
    clippy::manual_unwrap_or,
    clippy::manual_unwrap_or_default,
    clippy::match_like_matches_macro,
    clippy::question_mark,
    clippy::redundant_pattern_matching,
    clippy::single_match,
    clippy::too_many_arguments
)]

mod checks;
mod commit;
mod create;
mod plans;
mod root;
mod segments;
mod spawn;
mod staging;

#[cfg(test)]
pub(crate) mod tests;

pub(crate) use staging::Staging;

use crate::KernelRoot;
use crate::address_space::{
    AddressSpaceError, Directory, PageSource, RootMapping, RootPlan, SEGMENT_PAGES,
    TABLES_PER_SPACE,
};
use crate::capabilities::{CapabilityError, Handle};
use crate::ipc::{IpcCopies, IpcError};
use crate::ledger::{Amounts, Ledger, LedgerError};
use crate::loader;
use crate::objects::{Audit, FaultPoint, ObjectError, ObjectRef, WriteSet};
use crate::page_tables::{ClonePlan, KERNEL_TABLES, TableError, Tables, WritePlan};
use crate::scheduler::{RunQueues, SchedulerError};
use crate::vm::{self, FramePlan};

/// `PROCESS_SLOT`, slot 0: the slot of the table of a new process that holds
/// its capability to itself.
pub const PROCESS_SLOT: u64 = 0;

/// `THREAD_SLOT`, slot 1: the slot of the table of a new process that holds
/// its capability to its thread.
pub const THREAD_SLOT: u64 = 1;

/// `SPAWN_GRANTS`, 4: the capabilities that a creation stages for its child at
/// most, beside those of the two fixed slots.
pub(crate) const SPAWN_GRANTS: usize = 4;

/// A page, 4 KiB.
const PAGE_SIZE: u64 = 0x1000;

/// An error of an entry of the module: a rule of its own, or the error of the
/// component below that has the rule.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CreationError {
    /// A capability table with fewer slots than the root has fixed ones.
    RootSlots,
    /// A `class_and_ceiling` with a bit outside its fields, or a field that names
    /// no class.
    InvalidClass,
    /// An entry of a child that is not a multiple of 4.
    EntryAlignment,
    /// An `acknowledge` whose process has no cursor, or storage of the lower
    /// tables without the segment of the process. A staging entry gives it only
    /// for a result that its step does not have, so no call gets it there, and
    /// `spawn_commit` only when the dispatch lends too little storage.
    InvalidState,
    /// A bit of a packed register outside its fields.
    ReservedBits,
    /// The same slot of the creator's table for the child and for its thread.
    SameSlot,
    /// An index of the directory of the boot bundle that names no image.
    NoImage,
    /// A creation right to another process than the caller.
    NotOwnProcess,
    /// An endpoint for a thread whose process is dying or dead.
    ProcessNotAlive,
    /// A `spawn_begin` of a caller whose staging record is not empty.
    Staged,
    /// A `spawn_grant`, a `spawn_commit` or a `spawn_abort` of a caller without a
    /// staged creation. `spawn_segment` gives the error of this name of the loading
    /// component.
    NotStaged,
    /// A grant for a fixed slot or for the slot of a staged grant.
    SlotTaken,
    /// A grant beside [`SPAWN_GRANTS`] staged ones.
    GrantsFull,
    /// An entry of a child in no RX segment of its plan.
    EntrySegment,
    /// More private pages of an image than the share of its creation.
    ImageShare,
    /// An error of the objects component.
    Object(ObjectError),
    /// An error of the capabilities component.
    Capability(CapabilityError),
    /// An error of the address-space component.
    AddressSpace(AddressSpaceError),
    /// An error of the budget-ledger component.
    Ledger(LedgerError),
    /// An error of the scheduler.
    Scheduler(SchedulerError),
    /// An error of the page-tables component.
    Table(TableError),
    /// An error of the loading component.
    Loader(loader::Error),
    /// An error of the page pool.
    Vm(vm::Error),
    /// An error of the module `ipc` in the write phase, which the checks of an
    /// endpoint exclude.
    // The type of the error is private to the core, as its module is; the board
    // matches the variant without naming what it holds.
    #[allow(private_interfaces)]
    Ipc(IpcError),
}

/// The write-set buffer and the audit counters of one CPU, which the entries of
/// this module and the compositions of the module `dispatch` write. The layout
/// is that of C, so zeroed storage holds an empty buffer and counters of 0.
#[repr(C)]
pub struct Buffers {
    /// The write-set buffer.
    pub(crate) buffer: WriteSet,
    /// The audit counters.
    pub(crate) audit: Audit,
}

/// The process whose staging record holds a cursor: its reference, which the caller
/// gives to [`acknowledge`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Process {
    /// The reference.
    pub(crate) reference: ObjectRef,
}

impl Process {
    /// `parts()`: the pool number, the slot number and the generation of the
    /// reference.
    pub fn parts(&self) -> (u64, u32, u64) {
        let reference = self.reference;
        (reference.pool, reference.slot, reference.generation)
    }
}

/// The segment of one process slot in the table pool: a set of lower tables
/// at the alignment of a page, which fills its [`SEGMENT_PAGES`] pages.
/// Zeroed storage holds a set without a table in use, which only the copy of
/// the lower kernel set fills.
#[repr(C, align(4096))]
pub struct Segment {
    /// The lower tables.
    tables: Tables<KERNEL_TABLES, false>,
}

const _: () = assert!(KERNEL_TABLES as u64 == TABLES_PER_SPACE);
const _: () = assert!(size_of::<Tables<KERNEL_TABLES, false>>() == 131_080);
const _: () = assert!(size_of::<Segment>() as u64 == SEGMENT_PAGES * PAGE_SIZE);
const _: () = assert!(align_of::<Segment>() as u64 == PAGE_SIZE);

/// The storage of the lower tables that a caller lends for one call: the
/// segments of the table pool by process slot, and the lower kernel set with
/// the physical base of its pool and the physical width of both.
pub struct Segments<'s> {
    /// The segments, that of process slot `i` at `i`.
    segments: &'s mut [Segment],
    /// The lower kernel set.
    kernel: &'s Tables<KERNEL_TABLES, false>,
    /// The physical base of the pool of the lower kernel set.
    kernel_base: u64,
    /// The physical width.
    bits: u8,
}

impl<'s> Segments<'s> {
    /// `Segments::new(segments, kernel, kernel_base, bits)`: the storage for
    /// one call. It checks nothing: the entry checks that the slice holds the
    /// segment that it needs, and the page tables check the base and the
    /// width.
    pub fn new(
        segments: &'s mut [Segment],
        kernel: &'s Tables<KERNEL_TABLES, false>,
        kernel_base: u64,
        bits: u8,
    ) -> Segments<'s> {
        Segments {
            segments,
            kernel,
            kernel_base,
            bits,
        }
    }

    /// `tables(slot)`: the lower tables of the process slot, or none for a slot
    /// beyond the segments. It writes nothing.
    pub(crate) fn tables(&mut self, slot: u32) -> Option<&mut Tables<KERNEL_TABLES, false>> {
        let index = slot as usize;
        if index >= self.segments.len() {
            return None;
        }
        Some(&mut self.segments[index].tables)
    }

    /// `bits()`: the physical width. It writes nothing.
    pub(crate) fn bits(&self) -> u8 {
        self.bits
    }
}

/// The boot bundle as an operation reads it: its directory and its physical
/// base, which the board lends for one call.
pub struct Images<'s> {
    /// The directory, with the bundle that it describes.
    directory: &'s Directory<'s>,
    /// The physical base of the bundle.
    base: u64,
}

impl<'s> Images<'s> {
    /// `Images::new(directory, base)`: the boot bundle for one call. It checks
    /// nothing.
    pub fn new(directory: &'s Directory<'s>, base: u64) -> Images<'s> {
        Images { directory, base }
    }
}

/// The arguments of the boot of the root that the boot wiring gives: the plan
/// of the root, the physical bases of its private allocation and of the boot
/// bundle, the limit of the root that the kernel root does not hold, and the
/// time.
pub struct RootBoot {
    /// The root plan.
    plan: RootPlan,
    /// The physical base of the private allocation.
    private_base: u64,
    /// The physical base of the boot bundle.
    bundle_base: u64,
    /// The limit of the root on committed VM pages.
    committed: u64,
    /// The time of the boot of the root.
    now: u64,
}

impl RootBoot {
    /// `RootBoot::new(plan, private_base, bundle_base, committed, now)`: the
    /// arguments, or none for a base off a page boundary or one with which the
    /// address of a page of the plan does not fit 64 bits.
    pub fn new(
        plan: RootPlan,
        private_base: u64,
        bundle_base: u64,
        committed: u64,
        now: u64,
    ) -> Option<RootBoot> {
        if !pages_fit(plan.mappings(), private_base, bundle_base) {
            return None;
        }
        Some(RootBoot {
            plan,
            private_base,
            bundle_base,
            committed,
            now,
        })
    }
}

/// Whether both bases are page aligned and the address of every page of the
/// mappings fits 64 bits.
fn pages_fit(mappings: &[RootMapping], private_base: u64, bundle_base: u64) -> bool {
    let mut fit = private_base % PAGE_SIZE == 0 && bundle_base % PAGE_SIZE == 0;
    let mut index = 0;
    while index < mappings.len() {
        if !last_page_fits(mappings[index], private_base, bundle_base) {
            fit = false;
        }
        index += 1;
    }
    fit
}

/// Whether the address of the last page of the mapping fits 64 bits.
fn last_page_fits(mapping: RootMapping, private_base: u64, bundle_base: u64) -> bool {
    let (base, first) = match mapping.source {
        PageSource::Bundle(offset) => (bundle_base, Some(offset)),
        PageSource::Private(page) => (private_base, page.checked_mul(PAGE_SIZE)),
    };
    let others = if mapping.pages == 0 {
        0
    } else {
        mapping.pages - 1
    };
    let start = match first {
        Some(offset) => base.checked_add(offset),
        None => None,
    };
    match (start, others.checked_mul(PAGE_SIZE)) {
        (Some(start), Some(bytes)) => match start.checked_add(bytes) {
            Some(_) => true,
            None => false,
        },
        _ => false,
    }
}

/// What an entry gives: a plan, which the caller executes before it calls
/// [`acknowledge`], the result of the creation, or, from [`spawn_commit`]
/// alone, a failure after its first write-back.
pub enum Step<'s> {
    /// The copy of the lower kernel set into the segment of the process slot.
    CloneKernel(ClonePlan<'s, KERNEL_TABLES, false>, u32),
    /// The mapping of one page in the segment of the process slot.
    MapPage(WritePlan, u32),
    /// The copy of bytes of the file into the frame of a page of a child, which the
    /// next plan maps.
    CopyFrame(FramePlan),
    /// The boot of the root is complete: every page is mapped and the thread
    /// has its initial context.
    Complete,
    /// The commit of a child is complete in the same way: the handles of its creator
    /// to the child and to its thread.
    // The type of a handle is private to the core, whose dispatch alone reads the two.
    #[allow(private_interfaces)]
    Created([Handle; 2]),
    /// A commit has met this error after its first write-back, which its checks
    /// exclude: a violated premise of the core, no refusal. The write set in
    /// progress is discarded, those before it stay, and no plan follows.
    Failed(CreationError),
}

/// `boot_root(boot)`: creates the root process and its thread, once, and gives
/// the process with the first plan of its lower tables. It checks in this
/// order, before its first write: a capability table has a slot for each fixed
/// slot of the root (`RootSlots`); no root has been admitted
/// (`AdmissionRejected` of the ledger); an ASID is free; the private pages of
/// loaded images of the plan do not exceed `root_private_pages` of the limits
/// of loading that the kernel root holds (`QuotaExceeded`); the process pool
/// and then the thread pool have a free slot; and the storage has the segment
/// of the chosen process slot (`InvalidState`). After these checks no step
/// fails for the storage and the plan that the boot wiring gives; an error
/// that comes all the same is given as it is, and the write set in progress is
/// discarded, while those that have been written back before it stay.
pub fn boot_root<'s>(
    root: &mut KernelRoot<'_>,
    ledger: &mut Ledger,
    run_queues: &mut RunQueues,
    buffers: &mut Buffers,
    segments: Segments<'s>,
    boot: RootBoot,
) -> Result<(Process, Step<'s>), CreationError> {
    root::boot(
        &mut root.objects,
        root.capacities,
        root.first_pool,
        &mut root.capabilities,
        &mut root.asids,
        root.tables,
        root.limits,
        root.slots,
        ledger,
        run_queues,
        buffers,
        segments,
        boot,
        FaultPoint::NONE,
    )
}

/// `acknowledge(process)`: after the caller has executed the plan in flight of the
/// creation whose cursor the record of the process holds, the root at its boot or the
/// creator of a child, gives the next plan and moves the cursor on; or, after the
/// last, empties the record, writes the initial context of the new thread and gives
/// the result. A commit maps the segments in the order of their staging, each page in
/// the order of the addresses, and then the stack; the bytes of the file of a page of
/// an RW segment are copied into its frame before it is mapped. The entry checks,
/// before its first write and for the result as for a plan, that the process is live
/// and has a cursor and that the storage has the segment of the new process
/// (`InvalidState`). A mapping that the page tables refuse (`Table`) leaves the cursor
/// and the tables as they were. The write set has 1 item, the process slot of the
/// record, and with the result 2, with the slot of the new thread; it has no
/// fault-injection point.
pub fn acknowledge<'s>(
    root: &mut KernelRoot<'_>,
    buffers: &mut Buffers,
    segments: Segments<'s>,
    process: Process,
) -> Result<Step<'s>, CreationError> {
    plans::acknowledge(
        &mut root.objects,
        &mut root.capabilities,
        root.tables,
        root.limits,
        &mut root.pool,
        root.slots,
        buffers,
        segments,
        process.reference,
    )
}

/// `create_endpoint(create, thread, slot)`, on the copies: an endpoint of the
/// process `caller`, bound to the thread of its capability `thread`, with its
/// first capability, which has every right of the kind, in the slot of the table
/// of the caller. It gives the handle of that capability. It checks in this
/// order: the slot is below `capability_slots` (`InvalidSlot`); `create` names a
/// process with CREATE and `thread` a thread with CONTROL, where of two errors
/// that of the earlier place decides, resolution before rights before object
/// state, and at the same place that of `create`; the process of `create` is the
/// caller (`NotOwnProcess`), and that of the thread is alive (`ProcessNotAlive`);
/// the slot holds no capability (`SlotOccupied`) and has not retired
/// (`GenerationExhausted`); and the quota of the caller (`QuotaExceeded`) and the
/// ordinary range of the pool (`PoolExhausted`) have room for an endpoint. Its
/// write set has 4 items. The dispatch ends it: the entry writes nothing back, and
/// leaves the copies also after an error.
pub(crate) fn create_endpoint(
    root: &mut KernelRoot<'_>,
    copies: &mut IpcCopies,
    buffer: &mut WriteSet,
    caller: ObjectRef,
    create: Handle,
    thread: Handle,
    slot: u64,
) -> Result<Handle, CreationError> {
    create::endpoint(
        &mut root.objects,
        root.capacities,
        root.first_pool,
        &mut root.capabilities,
        root.slots,
        copies,
        buffer,
        caller,
        create,
        thread,
        slot,
    )
}

/// `create_notification(create, slot)`, on the copies: a notification of the
/// process `caller` with its first capability, by the checks of
/// [`create_endpoint`] without those of the thread, on the quota and the pool of
/// notifications. It gives the handle of that capability. Its write set has 4
/// items, which the dispatch ends in the same way. The word and the queues of the
/// new notification need no write: the module `waits` reads what an earlier
/// object of the slot left as cleared.
pub(crate) fn create_notification(
    root: &mut KernelRoot<'_>,
    buffer: &mut WriteSet,
    caller: ObjectRef,
    create: Handle,
    slot: u64,
) -> Result<Handle, CreationError> {
    create::notification(
        &mut root.objects,
        root.capacities,
        root.first_pool,
        &mut root.capabilities,
        buffer,
        caller,
        create,
        slot,
    )
}

/// `spawn_begin(create, slots_and_masks, page_shares, object_shares, image)`:
/// stages the creation of a child of the process `caller` from the image at the
/// index `image` of the directory of `images`. The registers hold, from bit 0
/// on: `slots_and_masks` the slots of the table of the caller for the child and
/// for its thread, 16 bits each, and the rights of the child to itself and to its
/// thread, 5 bits each; `page_shares` the shares of committed VM pages and of
/// private pages of loaded images, 32 bits each; and `object_shares` those of
/// child processes, endpoints and notifications, 21 bits each. It checks in this
/// order: every other bit is 0 (`ReservedBits`); both slots are below
/// `capability_slots` (`InvalidSlot`) and differ (`SameSlot`); the rights to the
/// thread have no bit 4 (`InvalidRights`); a fixed slot of the child that gets
/// rights is below `capability_slots` (`InvalidSlot`); `create` names a process
/// with CREATE, and the index an image (`NoImage`, between the errors of the
/// resolution of `create` and the others of its lookup); that process is the
/// caller (`NotOwnProcess`); its staging record is empty (`Staged`); the slot for
/// the child and then that for its thread are free, as for an endpoint; and its
/// quota has room for the shares, with 1 child process more for the child itself
/// (`QuotaExceeded`). It ends its write set, 1 item, itself, and after any error
/// the record is as it was.
pub(crate) fn spawn_begin(
    root: &mut KernelRoot<'_>,
    buffers: &mut Buffers,
    images: Images<'_>,
    caller: ObjectRef,
    create: Handle,
    slots_and_masks: u64,
    page_shares: u64,
    object_shares: u64,
    image: u64,
) -> Result<(), CreationError> {
    spawn::begin(
        &mut root.objects,
        root.capacities,
        &root.capabilities,
        root.slots,
        buffers,
        images,
        caller,
        create,
        slots_and_masks,
        page_shares,
        object_shares,
        image,
        FaultPoint::NONE,
    )
}

/// `spawn_segment(offset, file_bytes, address, memory_bytes, flags)`: adds the
/// segment of these five arguments to the plan that the process `caller` has
/// staged. The checks are those of the step of a segment of
/// [`loader::validate`], whose errors it gives as they are (`Loader`), with
/// `NotStaged` for a caller whose staging record is empty or holds a cursor.
/// The entry does not resolve `caller`: the dispatch passes the process of the
/// running thread, and the record is that of the slot, none for a slot
/// beyond the table. It ends its write set itself, and after any error the
/// plan is as it was.
pub(crate) fn spawn_segment(
    root: &mut KernelRoot<'_>,
    buffers: &mut Buffers,
    caller: ObjectRef,
    offset: u64,
    file_bytes: u64,
    address: u64,
    memory_bytes: u64,
    flags: u64,
) -> Result<(), CreationError> {
    let segment = loader::Segment {
        offset,
        file_bytes,
        address,
        memory_bytes,
        flags,
    };
    segments::spawn_segment(
        &mut root.objects,
        root.limits,
        root.slots,
        buffers,
        caller,
        segment,
        FaultPoint::NONE,
    )
}

/// `spawn_grant(source, rights, slot)`: adds to the creation that the process
/// `caller` has staged a copy of its capability `source`, with the rights, into
/// the slot of the table of the child. It checks in this order: the rights are a
/// mask of the bits 0 to 4 that is not 0 (`InvalidRights`); the slot is below
/// `capability_slots` (`InvalidSlot`); `source` names a capability of any kind
/// with GRANT and the rights, by
/// [`Tables::check_source`](crate::capabilities::Tables::check_source); a
/// creation is staged (`NotStaged`); the slot is neither a fixed one nor that of
/// a staged grant (`SlotTaken`); fewer than [`SPAWN_GRANTS`] grants are staged
/// (`GrantsFull`); and the path of the copy is not too long (`DepthExceeded`). It
/// ends its write set, 1 item, itself, and after any error the record is as it
/// was.
pub(crate) fn spawn_grant(
    root: &mut KernelRoot<'_>,
    buffers: &mut Buffers,
    caller: ObjectRef,
    source: Handle,
    rights: u64,
    slot: u64,
) -> Result<(), CreationError> {
    spawn::grant(
        &mut root.objects,
        root.capacities,
        &root.capabilities,
        root.slots,
        buffers,
        caller,
        source,
        rights,
        slot,
        FaultPoint::NONE,
    )
}

/// `spawn_commit(create, entry, class_and_ceiling, amount_control,
/// amount_interactive, amount_background)`: creates the child that the process
/// `caller` has staged, in the call of its thread `creator` at the time `now`, and
/// gives the first plan of its lower tables. `class_and_ceiling` holds from bit 0
/// on the class of the thread of the child and its ceiling, 8 bits each, where 0 is
/// background, 1 interactive and 2 control. It checks in this order, before its
/// first write:
///
/// 1. the two classes (`InvalidClass`), the form of the amounts
///    (`InvalidConfiguration` of the ledger) and that `entry` is a multiple of 4
///    (`EntryAlignment`);
/// 2. `create` names a process with CREATE, and the source of each grant a
///    capability with GRANT and its rights, where of several errors that of the
///    earliest place decides, resolution before rights before object state, and at
///    the same place that of `create` and then that of the first staged grant;
/// 3. that process is the caller (`NotOwnProcess`), which has staged a creation
///    (`NotStaged`) with a segment (`Capacity`) and with `entry` in an RX segment
///    (`EntrySegment`), and the slot for the child and then that for its thread are
///    free, as for an endpoint;
/// 4. the quota of the caller has room for the shares, as for `spawn_begin`
///    (`QuotaExceeded`); the private pages are within the limit of an image
///    (`PrivatePages`) and the share (`ImageShare`); and neither class is above that
///    of `creator` (`AdmissionRejected` of the scheduler) and no amount above its
///    holding (`AdmissionRejected` of the ledger);
/// 5. the process pool and the thread pool have an ordinary slot (`PoolExhausted`);
///    an ASID is free; the page pool has the private pages (`OutOfPages`); no path
///    of a grant is too long (`DepthExceeded`); and the storage has the segment of
///    the child (`InvalidState`).
///
/// After any of these errors the state is as it was, what is staged included. The
/// first write set, at most 27 items, occupies the pair with its shares, its
/// charges, its capabilities and an empty VM head, and links the child to the other
/// children of its creator; the staging record gains the cursor. The second, at most
/// 5, admits the thread. The record of the address space and then the frame of the
/// first private page in the cursor have one of 1 item each. An error after the first
/// write-back, which the checks exclude, is [`Step::Failed`]. The thread is ready
/// before the plans of its lower tables are executed, so no choice of a thread may
/// come before the last of them.
pub(crate) fn spawn_commit<'s>(
    root: &mut KernelRoot<'_>,
    ledger: &mut Ledger,
    run_queues: &mut RunQueues,
    buffers: &mut Buffers,
    segments: Segments<'s>,
    images: Images<'_>,
    caller: ObjectRef,
    creator: ObjectRef,
    create: Handle,
    entry: u64,
    class_and_ceiling: u64,
    amounts: Amounts,
    now: u64,
) -> Result<Step<'s>, CreationError> {
    commit::commit(
        &mut root.objects,
        root.first_pool,
        &mut root.capabilities,
        &mut root.asids,
        root.tables,
        root.limits,
        &mut root.pool,
        root.slots,
        ledger,
        run_queues,
        buffers,
        segments,
        images.base,
        caller,
        creator,
        create,
        commit::Arguments {
            entry,
            class_and_ceiling,
            amounts,
        },
        now,
        FaultPoint::NONE,
    )
}

/// `spawn_abort()`: empties the staging record of the process `caller`, which
/// has staged a creation (`NotStaged`), its only check. It takes no handle, so a
/// caller that has lost its creation right still discards what it has staged. It
/// ends its write set, 1 item, itself.
pub(crate) fn spawn_abort(
    root: &mut KernelRoot<'_>,
    buffers: &mut Buffers,
    caller: ObjectRef,
) -> Result<(), CreationError> {
    let (objects, slots) = (&mut root.objects, &mut *root.slots);
    spawn::abort(objects, slots, buffers, caller, FaultPoint::NONE)
}
