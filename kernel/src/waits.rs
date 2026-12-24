//! The wait record and the wait set of each thread, the notifications and the
//! deadline table: the signal of a notification and the wait on one, the sleep
//! of a thread, the registration of the sources of a wait set and the wait on
//! it, the beginning of the wait of a call or of a receive, the delivery of a
//! queued call, the completion of a wait with its results, among them the
//! report of a wait set, the end of the waits on an object before its release,
//! the wait that a revocation ends, the end of a pause, the kill of a thread
//! that waits, the first wait of the table, and the copies through which the
//! write entries change them.
//!
//! Feature: krepi.kernel.waits
//!
//! The rules are those of `docs/domains/ipc-waits/waits/contract.md`.
//!
//! The module is in layer 5 of the core: it refers to `objects`, for the
//! references, their resolution and the write sets, to `context`, for the
//! result registers, and to `capabilities`, for the references of entries, the
//! lookup of a handle and the subtree of a revocation.
//! Every entry makes all its checks before its first write and returns the
//! first error of its order; a refused entry changes and stages nothing.
//!
//! The state of the component, as the contract's state fields classify it;
//! with one CPU the executing CPU holds every token:
//!
//! - The fields of a wait record but its links are per-thread. Their owner is
//!   the CPU that runs the thread, then the object that the thread waits on,
//!   and while it is paused the table of its process. The write-back of the
//!   write set is their linearization point; a completion publishes them by
//!   the release of the token of the object before the thread is ready.
//! - The registrations of a wait set but their links are per-thread. Their
//!   owner is the CPU that runs the thread, and while the thread waits on its
//!   wait set the sources of its registrations. The write-back of the write set
//!   is their linearization point; they are published as the record is.
//! - The queue links of a record are shared, under the token of the endpoint
//!   whose queue holds the call, or of the notification whose waiter queue
//!   holds the thread, and the direct links under that of the notification, as
//!   are the links of a registration; the deadline links and the ends of the
//!   deadline table under the token of the table. The word and the ends of the
//!   two queues of a notification are shared, under the token of its slot. The
//!   release of the token after the write-back is their linearization point and
//!   publishes them.
//! - The copies of the write set in progress are per-CPU, lent with the
//!   write-set buffer of the CPU. They are not published.
//!
//! The records are not in the thread slots of the objects component: they are
//! a table by slot number, each with the reference of the thread that it
//! describes, so that a record of another generation reads as that of a new
//! thread. A slot beyond the table reads as new and a write there changes
//! nothing, so a thread pool of at most `RECORDS` slots is a premise of the
//! composition, as it is for the record table of the budget ledger. The fields
//! of the notifications are a second table in the same way, by the number of a
//! notification slot, each with the reference of its notification: those of
//! another one read as cleared, and a notification pool of at most
//! `NOTIFICATIONS` slots is a premise as well. The wait sets are a third table,
//! by the number of a thread slot, each with a reference of its own and not
//! that of the record: a thread may register a source before its first wait,
//! which writes its record. The wait set of another thread reads as one without
//! a registration.
//!
//! A write entry changes the copies and stages each item in the buffer. The
//! composer commits the copies with the buffer and writes the results that the
//! commit gives into the saved context of their thread, or discards both.
//! Every read goes through the copies. A write set within the capacity of a
//! buffer that ends at most one wait is a premise of the composition: the end
//! of a wait replaces the results that the copies hold, by none for a kill.
//!
//! The module follows the provable Rust subset
//! (`docs/conventions/provable-subset.md`) in the code shapes of the
//! component's proof path (`docs/domains/ipc-waits/waits/proof.md`). The
//! entries take the object table by `&mut`, as their composer holds it, and
//! change nothing in it: they return early, which the pinned tools reject in a
//! function that takes the table by `&`, and lend it by `&` in each call. The
//! submodules hold the functions without the table.

// The subset writes a `match` or a comparison where Clippy suggests a
// library function without a model or a shape that the pinned tools reject;
// the entries take the arguments of their rules one by one.
#![allow(
    clippy::manual_map,
    clippy::manual_unwrap_or,
    clippy::match_like_matches_macro,
    clippy::question_mark,
    clippy::redundant_pattern_matching,
    clippy::single_match,
    clippy::too_many_arguments
)]

mod copies;
mod deadlines;
mod notifications;
mod queues;
mod records;
mod registrations;

#[cfg(test)]
mod tests;

use crate::capabilities::{CapabilityError, EntryRef, Handle, Rights, Tables};
use crate::objects::{ObjectKind, ObjectRef, ObjectTable, WRITE_SET_CAPACITY, WriteSet};

/// The wait records: one for each thread slot of the thread pool, whose
/// capacity the boot wiring keeps at most this.
const RECORDS: usize = 256;

/// The notifications: one for each slot of the notification pool, whose
/// capacity the boot wiring keeps at most this.
const NOTIFICATIONS: usize = 256;

/// The records, the wait sets and the notifications that the copies hold: the
/// capacity of a write-set buffer.
const STAGE: usize = WRITE_SET_CAPACITY;

/// The most entries of a wait: the capability of a call or of a receive, and
/// the source of the capability that a queued call transfers.
const ENTRIES: usize = 2;

/// The entries through which a thread waits at most, as `revoked` scans them:
/// those of its record, then those of its registrations by position.
const SCANNED: usize = ENTRIES + WAIT_SET_SOURCES;

/// The values of a result after its status, the registers `x1` to `x5`.
pub(crate) const VALUES: usize = 5;

/// The positions of the wait set of a thread, from 0: the sources that it holds
/// at most.
pub(crate) const WAIT_SET_SOURCES: usize = 4;

/// A set of positions of a wait set: whether each position is in it.
pub(crate) type Positions = [bool; WAIT_SET_SOURCES];

/// The set of no position.
pub(crate) const NO_POSITION: Positions = [false, false, false, false];

/// An error of the component, in the order of the contract's error table. Those
/// from `InvalidHandle` to `TransferPending` are the errors of a lookup and of
/// a reference, with the names that their components give them. The last one
/// carries any other error of the capabilities component, which no lookup
/// gives.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum WaitsError {
    /// A signal with the bits 0.
    InvalidBits,
    /// A position that is not below `WAIT_SET_SOURCES`.
    InvalidPosition,
    /// A handle whose slot is beyond the table.
    InvalidHandle,
    /// A handle of a slot without a usable capability.
    NoCapability,
    /// A handle of another generation than that of its slot.
    StaleHandle,
    /// A capability of another kind than the operation needs.
    WrongType,
    /// A reference of another pool than its kind's.
    WrongPool,
    /// A reference that is not live.
    StaleReference,
    /// A capability without the right that the operation needs.
    PermissionDenied,
    /// A capability under a pending revocation.
    RevocationPending,
    /// The source of a pending move.
    TransferPending,
    /// A source whose object another position of the wait set registers.
    DuplicateSource,
    /// A position that holds a registration.
    PositionOccupied,
    /// A position that holds no registration.
    PositionEmpty,
    /// A wait on a wait set without a registration.
    EmptyWaitSet,
    /// A wait that would block at the wait generation $2^{64} - 1$.
    GenerationExhausted,
    /// A call that no composer makes: `begin` of a thread with a pending wait
    /// or a pause, or with a deadline that has passed; `deliver` of a thread
    /// without a pending call.
    InvalidState,
    /// Another error of the capabilities component.
    Capability(CapabilityError),
}

/// The kind of a wait.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum WaitKind {
    /// No pending wait.
    None,
    /// A wait on a notification.
    Notification,
    /// A call, queued or delivered.
    Call,
    /// A receive.
    Receive,
    /// A wait on the wait set of the thread.
    WaitSet,
    /// A sleep.
    Sleep,
}

/// The kind of a wait that `begin` begins.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum IpcWait {
    /// A call.
    Call,
    /// A receive.
    Receive,
}

/// The form of the result registers that a completion writes. That of every
/// wait is six; the record of a new thread has two, which no completion reads.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Form {
    /// `x0` and `x1`.
    Two,
    /// `x0` to `x5`.
    Six,
}

/// The error of a refused delivery, with which a queued call ends.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum DeliveryError {
    /// The object of the source of the transfer has been released.
    StaleReference,
    /// The loan would exceed the depth of the budget ledger.
    LoanDepth,
}

/// The outcome with which `complete` ends a wait.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Outcome {
    /// Success, with the values of the operation, 0 for each unused one.
    Success([u64; VALUES]),
    /// The deadline has passed.
    Timeout,
    /// The other side is gone.
    PeerClosed,
    /// The error of a refused delivery.
    Refused(DeliveryError),
    /// A revocation through the entry, which becomes the pause of the thread,
    /// with the positions of a wait set whose entries it removes: none for
    /// another wait, which does not read them.
    Revoked(EntryRef, Positions),
    /// The kill of the thread, which gets no result.
    Cancelled,
}

/// The results of a completed wait, which the commit of its write set gives
/// the composer to write into the saved context of the thread.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Completion {
    /// The thread.
    pub(crate) thread: ObjectRef,
    /// The outcome, never `Cancelled`. That of a wait on a wait set by an event
    /// or by a revocation is success with the values of its report.
    pub(crate) outcome: Outcome,
    /// The form of the wait.
    form: Form,
}

/// The running thread that makes an operation, with its process, whose table
/// holds its handles. The composer passes both.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Party {
    /// The thread.
    pub(crate) thread: ObjectRef,
    /// The process.
    pub(crate) process: ObjectRef,
}

/// The target of a signal.
// Given by the composers of `signal`, which are planned.
#[allow(dead_code)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SignalTarget {
    /// The handle of a caller.
    Handle(Party, u64),
    /// The reference of a notification, for the signals of the kernel.
    Reference(ObjectRef),
}

/// What `wait`, `sleep` and `wait_set_wait` give: the results of a call that
/// returns at once, or the block of its thread, whose results the end of its
/// wait writes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum WaitReturn {
    /// The results.
    Results(Outcome),
    /// The thread waits.
    Blocked,
}

/// What `first_deadline` gives of the first wait of the deadline table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Expiry {
    /// The thread.
    pub(crate) thread: ObjectRef,
    /// The generation of its wait, with which the composer completes it.
    pub(crate) generation: u64,
    /// The deadline.
    pub(crate) deadline: u64,
    /// The kind, by which the composer settles it: a sleep ends with success.
    pub(crate) kind: WaitKind,
}

/// The kind of a source of a wait set.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SourceKind {
    /// A notification, registered through a capability with WAIT.
    Notification,
    /// An endpoint, registered through a capability with RECEIVE.
    Endpoint,
}

/// A source of a wait set, which `check_source` gives and `wait_set_add`
/// registers. Its fields are private, so only `check_source` makes one, whose
/// object is that of its capability. A copy names the same capability, and a
/// second position refuses its object.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Source {
    /// The kind.
    kind: SourceKind,
    /// The notification or the endpoint.
    object: ObjectRef,
    /// The entry of the capability.
    entry: EntryRef,
}

/// The report of a wait set: the positions whose sources are ready and those
/// whose sources are removed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Report {
    /// The ready positions.
    ready: Positions,
    /// The removed positions, none of them ready.
    removed: Positions,
}

/// The object that `drain` drains before its release.
// Given by the module lifecycle, which is planned.
#[allow(dead_code)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum DrainTarget {
    /// A notification.
    Notification(ObjectRef),
    /// An endpoint, with the thread that it is bound to.
    Endpoint(ObjectRef, ObjectRef),
}

/// What `revoked` gives of a wait through the subtree of a revocation, with
/// which the composer completes it as `Revoked`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Revocation {
    /// The generation of the wait.
    pub(crate) generation: u64,
    /// The first entry of the wait in the subtree.
    pub(crate) entry: EntryRef,
    /// The positions of a wait set whose entries are in the subtree.
    pub(crate) positions: Positions,
}

/// How an entry ends a wait.
#[derive(Clone, Copy)]
struct Ending {
    /// The outcome whose results the thread gets, or none for a kill.
    outcome: Option<Outcome>,
    /// The entry that becomes the pause of the thread, or none.
    pause: Option<EntryRef>,
    /// The positions of the wait set whose registrations the end clears.
    removed: Positions,
}

/// The links of a thread in a queue: the slots of the threads before and
/// after it, or none.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Links {
    /// The thread before it.
    pub(crate) prev: Option<u32>,
    /// The thread after it.
    pub(crate) next: Option<u32>,
}

/// The ends of a queue: the slots of its first and of its last thread, or none.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Ends {
    /// The first thread.
    first: Option<u32>,
    /// The last thread.
    last: Option<u32>,
}

/// A queue of this page.
#[derive(Clone, Copy)]
enum Queue {
    /// The waiter queue of a notification: every thread that waits on it.
    Waiters(ObjectRef),
    /// The direct queue of a notification: the threads that wait on it with
    /// `wait`.
    Direct(ObjectRef),
    /// The deadline table.
    Deadlines,
}

/// The fields of this page in the slot of a notification.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Notification {
    /// The reference of the notification that the fields describe.
    object: ObjectRef,
    /// The word: the bits of the signals since the last consumption.
    word: u64,
    /// The ends of the waiter queue.
    waiters: Ends,
    /// The ends of the direct queue.
    direct: Ends,
}

/// The fields of a wait record but its queue links.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Wait {
    /// The reference of the thread that the record describes.
    thread: ObjectRef,
    /// The kind.
    kind: WaitKind,
    /// The notification or the endpoint, or none for a wait set, for a sleep
    /// and before the first wait.
    source: Option<ObjectRef>,
    /// The entries of the wait, the capability of the operation first.
    entries: [Option<EntryRef>; ENTRIES],
    /// The generation of the last wait that blocked.
    generation: u64,
    /// The deadline, or 0.
    deadline: u64,
    /// The form of the result registers.
    form: Form,
    /// The entry whose removal ends the pause of the thread, or none.
    pause: Option<EntryRef>,
    /// The links in the direct queue of its notification.
    direct: Links,
    /// The links in the deadline table.
    deadlines: Links,
}

/// The wait record of a thread. Every field but the queue links is private,
/// so only the entries of this module begin and end a wait, raise a
/// generation or write a pause; it is neither `Clone` nor `Copy`.
pub(crate) struct WaitRecord {
    /// The fields of this module.
    wait: Wait,
    /// The links in the queue of its source: those of a queued call in the
    /// queue of its endpoint, open to the core, since the module `ipc` writes
    /// them, or those of a wait on a notification in its waiter queue.
    pub(crate) queue: Links,
}

/// The fields of a registration of a wait set.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Registered {
    /// The source.
    source: Source,
    /// The links of the thread in the waiter queue of a notification source
    /// while it waits on its wait set, and those of no queue otherwise.
    links: Links,
}

/// A position of a wait set with its registration. The field is private, so
/// only the entries of this module register, clear and link a source; it is
/// neither `Clone` nor `Copy`.
pub(crate) struct Registration {
    /// The fields of the registration, or none at a free position.
    held: Option<Registered>,
}

/// The wait set of a thread. Its fields are private, so only the entries of
/// this module change its positions; it is neither `Clone` nor `Copy`.
pub(crate) struct WaitSet {
    /// The reference of the thread whose sources the positions register.
    thread: ObjectRef,
    /// The positions.
    positions: [Registration; WAIT_SET_SOURCES],
}

/// The fields of this page in every notification slot. The field is private,
/// so only the entries of this module write a word or the ends of a queue; it
/// is neither `Clone` nor `Copy`.
pub(crate) struct Notifications {
    /// The fields of each notification slot, by its slot number.
    slots: [Notification; NOTIFICATIONS],
}

/// The deadline table: the first and the last of the pending waits with a
/// deadline, by thread slot, in the order of the deadline and then of the
/// joining. Its fields are private, so only the entries of this module link a
/// wait; it is neither `Clone` nor `Copy`.
pub(crate) struct DeadlineTable {
    /// The slot of the first wait, or none.
    first: Option<u32>,
    /// The slot of the last wait, or none.
    last: Option<u32>,
}

/// The state of the component as the last write-back left it.
pub(crate) struct Waits {
    /// The wait record of each thread slot, by its slot number.
    records: [WaitRecord; RECORDS],
    /// The wait set of each thread slot, by its slot number.
    sets: [WaitSet; RECORDS],
    /// The notifications.
    notifications: Notifications,
    /// The deadline table.
    deadlines: DeadlineTable,
}

/// The copies of the wait sets that a write set changes: the first `len` of
/// `fields`, each thread slot once, found by its number in `index`.
struct WaitSetCopies {
    /// For each slot, 0 when the copies hold no wait set of it, and otherwise
    /// one more than the index of its copy.
    index: [u8; RECORDS],
    /// The wait sets.
    fields: [WaitSet; STAGE],
    /// The number of wait sets.
    len: usize,
}

/// The copies of the notifications that a write set changes: the first `len`
/// of `fields`, each slot once, found by its number in `index`.
struct NotificationCopies {
    /// For each slot, 0 when the copies hold no notification of it, and
    /// otherwise one more than the index of its copy.
    index: [u8; NOTIFICATIONS],
    /// The fields.
    fields: [Notification; STAGE],
    /// The number of notifications.
    len: usize,
}

/// The copies of a [`Waits`] for the write set in progress on one CPU: the
/// records that the write set changes, the first `len` of `records`, each slot
/// once, with its slot number in `slots` and found by it in `index`; the wait
/// sets and the notifications that it changes; the deadline table, once the
/// write set has changed it; and the results of the wait that it completes.
pub(crate) struct WaitCopies {
    /// For each slot, 0 when the copies hold no record of it, and otherwise
    /// one more than the index of its copy.
    index: [u8; RECORDS],
    /// The slot numbers of the records.
    slots: [u32; STAGE],
    /// The records.
    records: [WaitRecord; STAGE],
    /// The number of records.
    len: usize,
    /// The wait sets.
    sets: WaitSetCopies,
    /// The notifications.
    notifications: NotificationCopies,
    /// The deadline table, which counts while `changed` is set.
    deadlines: DeadlineTable,
    /// Whether the write set has changed the deadline table.
    changed: bool,
    /// The results of the completed wait.
    completion: Option<Completion>,
}

/// What the checks of the module `ipc` read of the wait of a thread.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Waiting {
    /// The kind.
    pub(crate) kind: WaitKind,
    /// The notification or the endpoint, or none for a wait set, for a sleep
    /// and before the first wait.
    pub(crate) source: Option<ObjectRef>,
    /// The generation.
    pub(crate) generation: u64,
}

/// The trait of the assertions of rule 6: `CHECK` is ambiguous for a type
/// that implements `Clone`, so such an assertion does not compile.
trait AmbiguousIfClone<A> {
    const CHECK: () = ();
}

impl<T: ?Sized> AmbiguousIfClone<()> for T {}

impl<T: Clone> AmbiguousIfClone<u8> for T {}

// A copy of a wait record would let two records of one thread diverge, one
// ended while the other stays pending, so that a wait could complete twice.
const _: () = <WaitRecord as AmbiguousIfClone<_>>::CHECK;

// A copy of a registration at a second position would register one object twice
// and link its thread twice into one queue; a copy of a wait set would put back
// a registration that a report has cleared.
const _: () = <Registration as AmbiguousIfClone<_>>::CHECK;
const _: () = <WaitSet as AmbiguousIfClone<_>>::CHECK;

// A copy of the deadline table would let two tables diverge, one still naming
// a wait that has ended.
const _: () = <DeadlineTable as AmbiguousIfClone<_>>::CHECK;

// A copy of the notifications would let two words of one notification diverge,
// so that bits could be delivered twice.
const _: () = <Notifications as AmbiguousIfClone<_>>::CHECK;

// Both hold wait records, wait sets, notifications and a deadline table: a copy
// of the state would let two tables of records diverge, and a copy of the copies
// could write one write set back twice.
const _: () = <Waits as AmbiguousIfClone<_>>::CHECK;
const _: () = <WaitCopies as AmbiguousIfClone<_>>::CHECK;

/// `signal(target, bits)`, on the copies: the bits in the word of a
/// notification. It checks that the bits are not 0 (`InvalidBits`) and then
/// looks up the handle of a caller for a notification with SIGNAL, or resolves
/// the reference that the kernel gives. The word takes the bits. When the
/// direct queue holds a thread, the first gets the whole word with success and
/// the word becomes 0. Otherwise, when the waiter queue holds a thread, which
/// then waits on its wait set, the first gets its report with success and the
/// word stays. The signal gives the thread to make ready, and none without a
/// waiter. It stages the slot of the notification and the items of the end of
/// the wait, at most 11: for a wait set the slot is a neighbour of its first
/// waiter.
// Called by the modules dispatch and lifecycle, which are planned.
#[allow(dead_code)]
pub(crate) fn signal(
    waits: &Waits,
    copies: &mut WaitCopies,
    tables: &Tables,
    table: &mut ObjectTable<'_>,
    buffer: &mut WriteSet,
    target: SignalTarget,
    bits: u64,
) -> Result<Option<ObjectRef>, WaitsError> {
    if bits == 0 {
        return Err(WaitsError::InvalidBits);
    }
    let object = signalled(tables, table, target)?;
    let notification = notifications::notification_of(waits, copies, object);
    let word = notification.word | bits;
    let _ = buffer.stage(table, notifications::notification_key(object.slot));
    match notification.direct.first {
        Some(slot) => {
            notifications::set_word(waits, copies, object, 0);
            let wait = copies::wait_at(waits, copies, slot);
            let outcome = Outcome::Success([word, 0, 0, 0, 0]);
            let ending = records::ending(waits, copies, wait, outcome);
            Ok(end_wait(waits, copies, table, buffer, wait, ending))
        }
        None => {
            notifications::set_word(waits, copies, object, word);
            match notification.waiters.first {
                Some(slot) => {
                    let wait = copies::wait_at(waits, copies, slot);
                    let (thread, none) = (wait.thread, NO_POSITION);
                    let ending = records::reported(waits, copies, thread, none, none);
                    Ok(end_wait(waits, copies, table, buffer, wait, ending))
                }
                None => Ok(None),
            }
        }
    }
}

/// The notification that a signal names: the object of the handle of a caller,
/// or the reference, which is live.
fn signalled(
    tables: &Tables,
    table: &mut ObjectTable<'_>,
    target: SignalTarget,
) -> Result<ObjectRef, WaitsError> {
    let kind = ObjectKind::Notification;
    match target {
        SignalTarget::Handle(caller, handle) => {
            let (process, handle) = (caller.process, Handle(handle));
            let looked_up = tables.lookup(table, process, handle, kind, Rights::SIGNAL);
            Ok(records::found(looked_up)?.object)
        }
        SignalTarget::Reference(object) => {
            records::resolution(table.resolve(object, kind))?;
            Ok(object)
        }
    }
}

/// `wait(caller, handle, deadline, now)`, on the copies: the wait of the caller
/// on a notification. It looks up the handle for a notification with WAIT. A
/// deadline that has passed then ends the call with `Timeout`, changing
/// nothing; a word that is not 0 ends it with success and the whole word, which
/// becomes 0. Otherwise the wait blocks, unless the generation of the thread is
/// $2^{64} - 1$ (`GenerationExhausted`): the thread joins the tails of the
/// waiter queue and of the direct queue and, with a deadline, the deadline
/// table. It stages the slot of the notification for the word that it takes,
/// and for a block at most 6 items: the slots of the caller and of the
/// notification, the last thread of each queue and the neighbours in the table.
// Called by the module dispatch, which is planned.
#[allow(dead_code)]
pub(crate) fn wait(
    waits: &Waits,
    copies: &mut WaitCopies,
    tables: &Tables,
    table: &mut ObjectTable<'_>,
    buffer: &mut WriteSet,
    caller: Party,
    handle: u64,
    deadline: u64,
    now: u64,
) -> Result<WaitReturn, WaitsError> {
    let Party { thread, process } = caller;
    let (handle, kind) = (Handle(handle), ObjectKind::Notification);
    let found = records::found(tables.lookup(table, process, handle, kind, Rights::WAIT))?;
    if records::passed(deadline, now) {
        return Ok(WaitReturn::Results(Outcome::Timeout));
    }
    let object = found.object;
    let word = notifications::notification_of(waits, copies, object).word;
    if word != 0 {
        let _ = buffer.stage(table, notifications::notification_key(object.slot));
        notifications::set_word(waits, copies, object, 0);
        return Ok(WaitReturn::Results(Outcome::Success([word, 0, 0, 0, 0])));
    }
    records::check_generation(copies::wait_of(waits, copies, thread))?;
    let (kind, source, entries) = (
        WaitKind::Notification,
        Some(object),
        [Some(found.entry), None],
    );
    start_wait(
        waits, copies, table, buffer, thread, kind, source, entries, deadline,
    );
    let (waiters, direct) = (Queue::Waiters(object), Queue::Direct(object));
    append(waits, copies, table, buffer, waiters, thread.slot);
    append(waits, copies, table, buffer, direct, thread.slot);
    Ok(WaitReturn::Blocked)
}

/// `sleep(caller, deadline, now)`, on the copies: the wait of the caller on no
/// object until the time `deadline`. A time that is not later than `now`, 0
/// among them, ends the call at once with success. Otherwise the sleep blocks,
/// unless the generation of the thread is $2^{64} - 1$
/// (`GenerationExhausted`), and joins the deadline table. It stages the items
/// of `begin`.
// Called by the module dispatch, which is planned.
#[allow(dead_code)]
pub(crate) fn sleep(
    waits: &Waits,
    copies: &mut WaitCopies,
    table: &mut ObjectTable<'_>,
    buffer: &mut WriteSet,
    caller: Party,
    deadline: u64,
    now: u64,
) -> Result<WaitReturn, WaitsError> {
    if deadline <= now {
        return Ok(WaitReturn::Results(Outcome::Success([0; VALUES])));
    }
    let thread = caller.thread;
    records::check_generation(copies::wait_of(waits, copies, thread))?;
    let (kind, source, entries) = (WaitKind::Sleep, None, [None, None]);
    start_wait(
        waits, copies, table, buffer, thread, kind, source, entries, deadline,
    );
    Ok(WaitReturn::Blocked)
}

impl Source {
    /// The endpoint of the source, whose bound thread the composer checks to be
    /// the caller before it registers the source, and none for a notification.
    // Called by the module dispatch, which is planned.
    #[allow(dead_code)]
    pub(crate) fn endpoint(self) -> Option<ObjectRef> {
        match self.kind {
            SourceKind::Endpoint => Some(self.object),
            SourceKind::Notification => None,
        }
    }
}

/// `check_source(caller, position, handle)`: the source that the handle names,
/// for the position of the wait set of the caller. It checks that the position
/// is below `WAIT_SET_SOURCES` (`InvalidPosition`) and looks up the handle, for
/// a notification with WAIT and, when its slot holds a capability of another
/// kind, for an endpoint with RECEIVE. So a capability of any other kind fails
/// with `WrongType`, and the first lookup gives every other error of its slot.
/// It writes nothing.
// Called by the module dispatch, which is planned.
#[allow(dead_code)]
pub(crate) fn check_source(
    tables: &Tables,
    table: &mut ObjectTable<'_>,
    caller: Party,
    position: u64,
    handle: u64,
) -> Result<Source, WaitsError> {
    registrations::index_of(position)?;
    let (process, handle) = (caller.process, Handle(handle));
    let (kind, right) = registrations::use_of(SourceKind::Notification);
    let looked_up = tables.lookup(table, process, handle, kind, right);
    if !records::is_wrong_type(looked_up) {
        return registrations::source_of(SourceKind::Notification, looked_up);
    }
    let (kind, right) = registrations::use_of(SourceKind::Endpoint);
    let looked_up = tables.lookup(table, process, handle, kind, right);
    registrations::source_of(SourceKind::Endpoint, looked_up)
}

/// `wait_set_add(caller, position, source)`, on the copies: the registration of
/// a source that `check_source` gave and, for an endpoint, whose bound thread
/// the composer found to be the caller. It checks in this order: the position
/// is below `WAIT_SET_SOURCES` (`InvalidPosition`); no other position registers
/// the object (`DuplicateSource`); the position is free (`PositionOccupied`).
/// The registration is in no queue until the thread waits. It stages the slot
/// of the caller.
// Called by the module dispatch, which is planned.
#[allow(dead_code)]
pub(crate) fn wait_set_add(
    waits: &Waits,
    copies: &mut WaitCopies,
    table: &mut ObjectTable<'_>,
    buffer: &mut WriteSet,
    caller: Party,
    position: u64,
    source: Source,
) -> Result<(), WaitsError> {
    let thread = caller.thread;
    let position = registrations::index_of(position)?;
    registrations::check_add(waits, copies, thread, position, source.object)?;
    let _ = buffer.stage(table, copies::slot_key(thread.slot));
    let links = copies::UNLINKED;
    let registered = Some(Registered { source, links });
    registrations::set_held(waits, copies, thread, position, registered);
    Ok(())
}

/// `wait_set_remove(caller, position)`, on the copies: the end of the
/// registration at the position. It checks that the position is below
/// `WAIT_SET_SOURCES` (`InvalidPosition`) and holds a registration
/// (`PositionEmpty`). The caller runs, so the registration is in no queue. It
/// stages the slot of the caller.
// Called by the module dispatch, which is planned.
#[allow(dead_code)]
pub(crate) fn wait_set_remove(
    waits: &Waits,
    copies: &mut WaitCopies,
    table: &mut ObjectTable<'_>,
    buffer: &mut WriteSet,
    caller: Party,
    position: u64,
) -> Result<(), WaitsError> {
    let thread = caller.thread;
    let position = registrations::index_of(position)?;
    registrations::check_taken(registrations::held_at(waits, copies, thread, position))?;
    let _ = buffer.stage(table, copies::slot_key(thread.slot));
    registrations::set_held(waits, copies, thread, position, None);
    Ok(())
}

/// `sources(caller)`: by position, the endpoint that the wait set of the caller
/// registers, for which the composer reads whether a call is queued. It is none
/// at a position that is free or registers a notification, and at one whose
/// endpoint has been released, which `wait_set_wait` finds removed. It writes
/// nothing.
// Called by the module dispatch, which is planned.
#[allow(dead_code)]
pub(crate) fn sources(
    waits: &Waits,
    copies: &WaitCopies,
    table: &mut ObjectTable<'_>,
    caller: Party,
) -> [Option<ObjectRef>; WAIT_SET_SOURCES] {
    let thread = caller.thread;
    [
        live_endpoint(table, registrations::endpoint_at(waits, copies, thread, 0)),
        live_endpoint(table, registrations::endpoint_at(waits, copies, thread, 1)),
        live_endpoint(table, registrations::endpoint_at(waits, copies, thread, 2)),
        live_endpoint(table, registrations::endpoint_at(waits, copies, thread, 3)),
    ]
}

/// The endpoint when it is live, and none otherwise.
fn live_endpoint(table: &mut ObjectTable<'_>, endpoint: Option<ObjectRef>) -> Option<ObjectRef> {
    match endpoint {
        Some(object) => match table.resolve(object, ObjectKind::Endpoint) {
            Ok(_) => Some(object),
            Err(_) => None,
        },
        None => None,
    }
}

/// `wait_set_wait(caller, deadline, queued, now)`, on the copies: the wait of
/// the caller on its wait set, with `queued` whether a call is queued on the
/// endpoint that `sources` gives at each position. It checks that the wait set
/// holds a registration (`EmptyWaitSet`). A deadline that has passed then ends
/// the call with `Timeout`, changing nothing. Otherwise it looks up the
/// capability of each registration again. When a position is removed or ready,
/// the call ends with success and the report of both sets, which consumes
/// nothing, and the registrations of the removed positions are cleared.
/// Otherwise the wait blocks, unless the generation of the thread is
/// $2^{64} - 1$ (`GenerationExhausted`): the thread joins the tail of the
/// waiter queue of each notification that it registers and, with a deadline,
/// the deadline table. It stages the slot of the caller for a removed position,
/// and for a block at most 11 items: that slot, the slot and the last waiter of
/// each notification, and the neighbours in the table.
// Called by the module dispatch, which is planned.
#[allow(dead_code)]
pub(crate) fn wait_set_wait(
    waits: &Waits,
    copies: &mut WaitCopies,
    tables: &Tables,
    table: &mut ObjectTable<'_>,
    buffer: &mut WriteSet,
    caller: Party,
    deadline: u64,
    queued: [bool; WAIT_SET_SOURCES],
    now: u64,
) -> Result<WaitReturn, WaitsError> {
    let thread = caller.thread;
    registrations::check_any(waits, copies, thread)?;
    if records::passed(deadline, now) {
        return Ok(WaitReturn::Results(Outcome::Timeout));
    }
    let report = check_sources(waits, copies, tables, table, caller, queued);
    if !registrations::is_empty(report) {
        clear_removed(waits, copies, table, buffer, thread, report.removed);
        let values = registrations::values_of(report);
        return Ok(WaitReturn::Results(Outcome::Success(values)));
    }
    records::check_generation(copies::wait_of(waits, copies, thread))?;
    let (kind, source, entries) = (WaitKind::WaitSet, None, [None, None]);
    start_wait(
        waits, copies, table, buffer, thread, kind, source, entries, deadline,
    );
    join_source(waits, copies, table, buffer, thread, 0);
    join_source(waits, copies, table, buffer, thread, 1);
    join_source(waits, copies, table, buffer, thread, 2);
    join_source(waits, copies, table, buffer, thread, 3);
    Ok(WaitReturn::Blocked)
}

/// The report of the wait set of the caller when it is checked: the positions
/// whose capability no longer gives its object as removed, and of the others as
/// ready each notification whose word is not 0 and each endpoint on which a
/// call is queued.
fn check_sources(
    waits: &Waits,
    copies: &WaitCopies,
    tables: &Tables,
    table: &mut ObjectTable<'_>,
    caller: Party,
    queued: [bool; WAIT_SET_SOURCES],
) -> Report {
    let mut report = Report {
        ready: NO_POSITION,
        removed: NO_POSITION,
    };
    let mut position = 0;
    while position < WAIT_SET_SOURCES {
        let held = registrations::held_at(waits, copies, caller.thread, position);
        let called = registrations::is_called(held, queued[position]);
        let gone = is_gone(tables, table, caller.process, held);
        report.ready[position] = registrations::is_ready(waits, copies, held, called, gone);
        report.removed[position] = gone;
        position += 1;
    }
    report
}

/// Whether the lookup of the capability of a registration, for the kind of its
/// source and the right that the source needs, fails: not for a free position.
fn is_gone(
    tables: &Tables,
    table: &mut ObjectTable<'_>,
    process: ObjectRef,
    held: Option<Registered>,
) -> bool {
    match held {
        Some(registered) => {
            let source = registered.source;
            let handle = registrations::handle_of(source.entry);
            let (kind, right) = registrations::use_of(source.kind);
            match tables.lookup(table, process, handle, kind, right) {
                Ok(_) => false,
                Err(_) => true,
            }
        }
        None => false,
    }
}

/// Clears the removed positions of the wait set of `thread`, and stages its
/// slot when there is one.
fn clear_removed(
    waits: &Waits,
    copies: &mut WaitCopies,
    table: &mut ObjectTable<'_>,
    buffer: &mut WriteSet,
    thread: ObjectRef,
    removed: Positions,
) {
    if registrations::holds_any(removed) {
        let _ = buffer.stage(table, copies::slot_key(thread.slot));
        registrations::clear(waits, copies, thread, removed);
    }
}

/// Puts `thread`, whose wait on its wait set has begun, at the tail of the
/// waiter queue of the source at the position; nothing for a position without
/// such a queue.
fn join_source(
    waits: &Waits,
    copies: &mut WaitCopies,
    table: &mut ObjectTable<'_>,
    buffer: &mut WriteSet,
    thread: ObjectRef,
    position: usize,
) {
    match registrations::queue_at(waits, copies, thread, position) {
        Some(queue) => append(waits, copies, table, buffer, queue, thread.slot),
        None => {}
    }
}

/// The beginning of a wait of `thread` that blocks, after the checks of its
/// entry: its record at the next generation, and the thread in the deadline
/// table when the wait has a deadline. It stages the thread slot and, with a
/// deadline, the neighbours of the thread in the table, each a thread slot or
/// the table.
fn start_wait(
    waits: &Waits,
    copies: &mut WaitCopies,
    table: &ObjectTable<'_>,
    buffer: &mut WriteSet,
    thread: ObjectRef,
    kind: WaitKind,
    source: Option<ObjectRef>,
    entries: [Option<EntryRef>; ENTRIES],
    deadline: u64,
) {
    let place = deadlines::place_of(waits, copies, deadline);
    let keys = deadlines::keys(place, thread.slot);
    let _ = buffer.stage(table, keys[0]);
    let _ = buffer.stage(table, keys[1]);
    let _ = buffer.stage(table, keys[2]);
    let wait = records::begun(waits, copies, thread, kind, source, entries, deadline);
    records::start(waits, copies, wait, place);
}

/// Puts the thread of slot `slot`, whose wait has begun, at the tail of the
/// queue. It stages the last thread of the queue and the item of its ends.
fn append(
    waits: &Waits,
    copies: &mut WaitCopies,
    table: &ObjectTable<'_>,
    buffer: &mut WriteSet,
    queue: Queue,
    slot: u32,
) {
    let place = queues::tail(waits, copies, queue);
    let keys = queues::neighbour_keys(queue, place);
    let _ = buffer.stage(table, keys[0]);
    let _ = buffer.stage(table, keys[1]);
    queues::join(waits, copies, queue, place, slot);
}

/// The end of the pending wait `wait` as `ending` states it, one for every entry
/// that ends a wait. It gives the thread to make ready, or none. It stages the
/// thread slot and the neighbours of the thread in each queue that holds it, at
/// most 11 items.
fn end_wait(
    waits: &Waits,
    copies: &mut WaitCopies,
    table: &ObjectTable<'_>,
    buffer: &mut WriteSet,
    wait: Wait,
    ending: Ending,
) -> Option<ObjectRef> {
    let keys = records::end_keys(waits, copies, wait);
    let _ = buffer.stage(table, keys[0]);
    let _ = buffer.stage(table, keys[1]);
    let _ = buffer.stage(table, keys[2]);
    let _ = buffer.stage(table, keys[3]);
    let _ = buffer.stage(table, keys[4]);
    let _ = buffer.stage(table, keys[5]);
    let _ = buffer.stage(table, keys[6]);
    let _ = buffer.stage(table, keys[7]);
    let _ = buffer.stage(table, keys[8]);
    let _ = buffer.stage(table, keys[9]);
    let _ = buffer.stage(table, keys[10]);
    records::finish(waits, copies, wait, ending)
}

/// `begin(thread, kind, endpoint, entry, transfer, deadline, now)`, on the
/// copies: the wait of a call or of a receive that blocks its caller. It
/// checks in this order: the thread resolves; it has no pending wait and no
/// pause, and the deadline has not passed (`InvalidState`); its wait
/// generation is below $2^{64} - 1$ (`GenerationExhausted`). The record takes
/// the kind, the endpoint as its source, the entry of the capability with the
/// source of the transfer of a queued call, the next generation, the deadline
/// and the form six, in no queue; with a deadline, the thread joins the
/// deadline table after every wait whose deadline is not later. It stages the
/// thread slot and, with a deadline, the neighbours of the thread in the
/// table, each a thread slot or the table.
pub(crate) fn begin(
    waits: &Waits,
    copies: &mut WaitCopies,
    table: &mut ObjectTable<'_>,
    buffer: &mut WriteSet,
    thread: ObjectRef,
    kind: IpcWait,
    endpoint: ObjectRef,
    entry: EntryRef,
    transfer: Option<EntryRef>,
    deadline: u64,
    now: u64,
) -> Result<(), WaitsError> {
    records::resolution(table.resolve(thread, ObjectKind::Thread))?;
    records::check_start(copies::wait_of(waits, copies, thread), deadline, now)?;
    let (kind, source) = (records::kind_of(kind), Some(endpoint));
    let entries = [Some(entry), transfer];
    start_wait(
        waits, copies, table, buffer, thread, kind, source, entries, deadline,
    );
    Ok(())
}

/// `deliver(thread)`, on the copies: the delivery of the queued call of
/// `thread`, whose wait no longer goes through the source of its transfer. It
/// checks that the thread resolves and waits in a call (`InvalidState`), and
/// stages the thread slot.
pub(crate) fn deliver(
    waits: &Waits,
    copies: &mut WaitCopies,
    table: &mut ObjectTable<'_>,
    buffer: &mut WriteSet,
    thread: ObjectRef,
) -> Result<(), WaitsError> {
    records::resolution(table.resolve(thread, ObjectKind::Thread))?;
    let wait = copies::wait_of(waits, copies, thread);
    records::check_call(wait)?;
    let _ = buffer.stage(table, copies::slot_key(thread.slot));
    records::drop_transfer(waits, copies, wait);
    Ok(())
}

/// `complete(thread, generation, outcome)`, on the copies: the end of the wait
/// of `thread`. It resolves the thread, its only check. For a pending wait
/// with that generation, the thread leaves both queues of its notification, or
/// the waiter queue of each notification of its wait set, and the deadline
/// table, the copies take its results, none for `Cancelled`, and the kind
/// becomes none; it gives the thread to make ready, but for `Cancelled` and for
/// `Revoked`, whose entry becomes the pause. A wait set that `Revoked` ends
/// reports the positions of the outcome removed, with success, and their
/// registrations are cleared. For a wait that has ended or has another
/// generation it changes and stages nothing and gives none. The module `ipc`
/// takes a queued call out of the queue of its endpoint. It stages the items of
/// `begin` and, for a wait on a notification, at most 4 neighbours in its
/// queues, the slot of the notification among them, or, for one on a wait set,
/// at most 2 neighbours for each of its notifications.
pub(crate) fn complete(
    waits: &Waits,
    copies: &mut WaitCopies,
    table: &mut ObjectTable<'_>,
    buffer: &mut WriteSet,
    thread: ObjectRef,
    generation: u64,
    outcome: Outcome,
) -> Result<Option<ObjectRef>, WaitsError> {
    records::resolution(table.resolve(thread, ObjectKind::Thread))?;
    let wait = copies::wait_of(waits, copies, thread);
    if !records::is_pending(wait, generation) {
        return Ok(None);
    }
    let ending = records::ending(waits, copies, wait, outcome);
    Ok(end_wait(waits, copies, table, buffer, wait, ending))
}

/// `first_deadline()`: the first wait of the deadline table, or none for an
/// empty table. It writes nothing. Before the operation of a transition the
/// composer settles it while its deadline has passed; the deadline of the
/// first one that remains is the external deadline of the scheduler.
// Called by the module dispatch, which is planned.
#[allow(dead_code)]
pub(crate) fn first_deadline(waits: &Waits, copies: &WaitCopies) -> Option<Expiry> {
    let (first, _) = copies::ends(waits, copies);
    match first {
        Some(slot) => {
            let wait = copies::wait_at(waits, copies, slot);
            Some(Expiry {
                thread: wait.thread,
                generation: wait.generation,
                deadline: wait.deadline,
                kind: wait.kind,
            })
        }
        None => None,
    }
}

/// `source_ready(endpoint, thread)`, on the copies: a call has joined the queue
/// of `endpoint`, whose bound thread is `thread`. It resolves the thread, its
/// only check. When the thread waits on its wait set with the endpoint
/// registered, its wait ends with the report of that position as ready, and the
/// entry gives the thread to make ready; otherwise it changes and stages nothing
/// and gives none. It stages the items of the end of the wait, at most 9: the
/// endpoint is no notification source, of which at most 3 are left.
pub(crate) fn source_ready(
    waits: &Waits,
    copies: &mut WaitCopies,
    table: &mut ObjectTable<'_>,
    buffer: &mut WriteSet,
    endpoint: ObjectRef,
    thread: ObjectRef,
) -> Result<Option<ObjectRef>, WaitsError> {
    records::resolution(table.resolve(thread, ObjectKind::Thread))?;
    let wait = copies::wait_of(waits, copies, thread);
    match registrations::waits_on(waits, copies, wait, SourceKind::Endpoint, endpoint) {
        Some(position) => {
            let ready = registrations::single(position);
            let ending = records::reported(waits, copies, thread, ready, NO_POSITION);
            Ok(end_wait(waits, copies, table, buffer, wait, ending))
        }
        None => Ok(None),
    }
}

/// `drain(target)`, on the copies: the end of one wait on an object that its
/// composer is about to release, with the thread to make ready, or none, without
/// a write, when no wait on it remains. For a notification it resolves the
/// reference, its only check, and takes the first thread of the waiter queue:
/// one that waits on the notification itself ends with `PeerClosed`, and one
/// that waits on its wait set with the report of that position as removed,
/// whose registration is cleared. For an endpoint it resolves the bound thread,
/// and one that is not live has no wait on it; the bound thread ends its wait in
/// the same way when it waits on its wait set with the endpoint registered. It
/// stages the items of `complete`.
///
/// The composer calls it until it gives none, in the transition of the release
/// and before it. A wait that it left would name a notification that is not
/// live, and the end of that wait would write the fields of that notification
/// over the word and the queues of the next one in its slot.
// Called by the module lifecycle, which is planned.
#[allow(dead_code)]
pub(crate) fn drain(
    waits: &Waits,
    copies: &mut WaitCopies,
    table: &mut ObjectTable<'_>,
    buffer: &mut WriteSet,
    target: DrainTarget,
) -> Result<Option<ObjectRef>, WaitsError> {
    match drained(waits, copies, table, target)? {
        Some((wait, position)) => {
            let ending = records::released(waits, copies, wait, position);
            Ok(end_wait(waits, copies, table, buffer, wait, ending))
        }
        None => Ok(None),
    }
}

/// The wait that `drain` ends, with the position of a wait set that registers
/// the object, none for a wait on the notification itself; or none.
fn drained(
    waits: &Waits,
    copies: &WaitCopies,
    table: &mut ObjectTable<'_>,
    target: DrainTarget,
) -> Result<Option<(Wait, Option<usize>)>, WaitsError> {
    match target {
        DrainTarget::Notification(object) => {
            records::resolution(table.resolve(object, ObjectKind::Notification))?;
            Ok(registrations::first_waiter(waits, copies, object))
        }
        DrainTarget::Endpoint(endpoint, thread) => {
            match records::resolution(table.resolve(thread, ObjectKind::Thread)) {
                Ok(()) => Ok(registrations::bound_waiter(waits, copies, thread, endpoint)),
                Err(WaitsError::StaleReference) => Ok(None),
                Err(error) => Err(error),
            }
        }
    }
}

/// `revoked(thread, target)`: what a pending revocation of `target` ends of
/// the wait of `thread`. It resolves the thread, its only check. For a pending
/// wait through an entry in the subtree of `target` it gives the generation of
/// the wait, the first such entry, in the order of the entries of the record
/// and then of the positions of the registrations, and the positions of a wait
/// set whose entries lie in the subtree; it gives none for any other wait and
/// for a thread without one. It writes nothing. The composer calls it after the
/// write-back of the mark of the revocation, for each thread, and completes the
/// wait that it gives in a write set of its own.
// Called by the module dispatch, which is planned.
#[allow(dead_code)]
pub(crate) fn revoked(
    waits: &Waits,
    copies: &WaitCopies,
    tables: &Tables,
    table: &mut ObjectTable<'_>,
    thread: ObjectRef,
    target: EntryRef,
) -> Result<Option<Revocation>, WaitsError> {
    records::resolution(table.resolve(thread, ObjectKind::Thread))?;
    let wait = copies::wait_of(waits, copies, thread);
    let entries = registrations::entries_of(waits, copies, wait);
    let within = scan(tables, table, target, entries);
    Ok(records::revocation(wait, entries, within))
}

/// Whether each of the entries lies in the subtree of a revocation of
/// `target`, not for none.
fn scan(
    tables: &Tables,
    table: &mut ObjectTable<'_>,
    target: EntryRef,
    entries: [Option<EntryRef>; SCANNED],
) -> [bool; SCANNED] {
    let mut within = [false; SCANNED];
    let mut index = 0;
    while index < SCANNED {
        within[index] = is_within(tables, table, target, entries[index]);
        index += 1;
    }
    within
}

/// Whether the entry lies in the subtree of a revocation of `target`, not for
/// none.
fn is_within(
    tables: &Tables,
    table: &mut ObjectTable<'_>,
    target: EntryRef,
    entry: Option<EntryRef>,
) -> bool {
    match entry {
        Some(entry) => tables.in_subtree(table, target, entry),
        None => false,
    }
}

/// `unpause(thread, entry)`, on the copies: the end of the pause of `thread`
/// when a step of a revocation removes `entry`. The composer of the step calls
/// it for each capability that the step removes: the module dispatch in every
/// step of a revocation, and the module lifecycle in a teardown that makes one.
/// It resolves the thread, its only check. When the pause names the entry it is
/// cleared, and the entry gives the thread to make ready; otherwise it changes
/// and stages nothing and gives none. It stages the slot of the thread.
// Called by the modules dispatch and lifecycle, which are planned.
#[allow(dead_code)]
pub(crate) fn unpause(
    waits: &Waits,
    copies: &mut WaitCopies,
    table: &mut ObjectTable<'_>,
    buffer: &mut WriteSet,
    thread: ObjectRef,
    entry: EntryRef,
) -> Result<Option<ObjectRef>, WaitsError> {
    records::resolution(table.resolve(thread, ObjectKind::Thread))?;
    let wait = copies::wait_of(waits, copies, thread);
    if !records::is_paused_by(wait.pause, entry) {
        return Ok(None);
    }
    let _ = buffer.stage(table, copies::slot_key(thread.slot));
    records::clear_pause(waits, copies, wait);
    Ok(Some(thread))
}

/// `cancel(thread)`, on the copies: the part of this page in the kill of a
/// thread. It resolves the thread, its only check. A wait of this page ends
/// without a result, and the thread leaves its queues; a pause is cleared; it
/// changes nothing for a wait of the module `ipc`, whose `settle` ends it, and
/// for a thread without a wait or a pause. It stages the items of `complete`,
/// or the thread slot for a pause.
// Called by the module lifecycle, which is planned.
#[allow(dead_code)]
pub(crate) fn cancel(
    waits: &Waits,
    copies: &mut WaitCopies,
    table: &mut ObjectTable<'_>,
    buffer: &mut WriteSet,
    thread: ObjectRef,
) -> Result<(), WaitsError> {
    records::resolution(table.resolve(thread, ObjectKind::Thread))?;
    let wait = copies::wait_of(waits, copies, thread);
    match wait.kind {
        WaitKind::Call => {}
        WaitKind::Receive => {}
        WaitKind::None => {
            if records::is_paused(wait.pause) {
                let _ = buffer.stage(table, copies::slot_key(thread.slot));
                records::clear_pause(waits, copies, wait);
            }
        }
        _ => {
            let ending = records::ending(waits, copies, wait, Outcome::Cancelled);
            let _ = end_wait(waits, copies, table, buffer, wait, ending);
        }
    }
    Ok(())
}
