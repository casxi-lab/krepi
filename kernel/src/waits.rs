//! The wait record of each thread and the deadline table: the beginning of
//! the wait of a call or of a receive, the delivery of a queued call, the
//! completion of a wait with its results, the place of a wait with a deadline
//! in the table, and the copies through which the write entries change them.
//!
//! Feature: krepi.kernel.ipc
//!
//! The rules are those of `docs/domains/ipc-waits/waits/contract.md`. The
//! module holds the four entries that the module `ipc` (planned) composes:
//! `begin`, `deliver`, `complete` and `source_ready`. Every wait is that of a
//! call or of a receive. The other entries of the contract are planned, and
//! with them the kinds of their waits, the direct links of a record, the
//! registrations of a wait set and the errors that only they give.
//!
//! The module is in layer 5 of the core: it refers to `objects`, for the
//! references, their resolution and the write sets, to `context`, for the
//! result registers, and to `capabilities`, for the references of entries.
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
//! - The queue links of a record are shared, under the token of the endpoint
//!   whose queue holds the call, and the deadline links and the ends of the
//!   deadline table under the token of the table. The release of the token
//!   after the write-back is their linearization point and publishes them.
//! - The copies of the write set in progress are per-CPU, lent with the
//!   write-set buffer of the CPU. They are not published.
//!
//! The records are not in the thread slots of the objects component: they are
//! a table by slot number, each with the reference of the thread that it
//! describes, so that a record of another generation reads as that of a new
//! thread. A slot beyond the table reads as new and a write there changes
//! nothing, so a thread pool of at most `RECORDS` slots is a premise of the
//! composition, as it is for the record table of the budget ledger.
//!
//! A write entry changes the copies and stages each item in the buffer. The
//! composer commits the copies with the buffer and writes the results that the
//! commit gives into the saved context of their thread, or discards both.
//! Every read goes through the copies. A write set within the capacity of a
//! buffer, with at most one completion, is a premise of the composition.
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
    clippy::manual_unwrap_or,
    clippy::match_like_matches_macro,
    clippy::question_mark,
    clippy::redundant_pattern_matching,
    clippy::single_match,
    clippy::too_many_arguments
)]

mod copies;
mod deadlines;
mod records;

#[cfg(test)]
mod tests;

use crate::capabilities::EntryRef;
use crate::objects::{ObjectKind, ObjectRef, ObjectTable, WRITE_SET_CAPACITY, WriteSet};

/// The wait records: one for each thread slot of the thread pool, whose
/// capacity the boot wiring keeps at most this.
const RECORDS: usize = 256;

/// The records that the copies hold: the capacity of a write-set buffer.
const STAGE: usize = WRITE_SET_CAPACITY;

/// The most entries of a wait: the capability of a call or of a receive, and
/// the source of the capability that a queued call transfers.
const ENTRIES: usize = 2;

/// The values of a result after its status, the registers `x1` to `x5`.
pub(crate) const VALUES: usize = 5;

/// An error of the component, in the order of the contract's error table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum WaitsError {
    /// A reference of another pool than the thread pool.
    WrongPool,
    /// A thread reference that is not live.
    StaleReference,
    /// A wait that would block at the wait generation $2^{64} - 1$.
    GenerationExhausted,
    /// A call that no composer makes: `begin` of a thread with a pending wait
    /// or a pause, or with a deadline that has passed; `deliver` of a thread
    /// without a pending call.
    InvalidState,
}

/// The kind of a wait.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum WaitKind {
    /// No pending wait.
    None,
    /// A call, queued or delivered.
    Call,
    /// A receive.
    Receive,
}

/// The kind of a wait that `begin` begins.
// The variants are given by the module ipc, which is planned.
#[allow(dead_code)]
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
// The variants are given by the module ipc, which is planned.
#[allow(dead_code)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum DeliveryError {
    /// The object of the source of the transfer has been released.
    StaleReference,
    /// The loan would exceed the depth of the budget ledger.
    LoanDepth,
}

/// The outcome with which `complete` ends a wait.
// The variants are given by the module ipc, which is planned.
#[allow(dead_code)]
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
    /// A revocation through the entry, which becomes the pause of the thread.
    /// The positions of a wait set that it removes come with the wait sets.
    Revoked(EntryRef),
    /// The kill of the thread, which gets no result.
    Cancelled,
}

/// The results of a completed wait, which the commit of its write set gives
/// the composer to write into the saved context of the thread.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Completion {
    /// The thread.
    pub(crate) thread: ObjectRef,
    /// The outcome, never `Cancelled`.
    pub(crate) outcome: Outcome,
    /// The form of the wait.
    form: Form,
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

/// The fields of a wait record but its queue links.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Wait {
    /// The reference of the thread that the record describes.
    thread: ObjectRef,
    /// The kind.
    kind: WaitKind,
    /// The endpoint, or none before the first wait.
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
    /// The links in the deadline table.
    deadlines: Links,
}

/// The wait record of a thread. Every field but the queue links is private,
/// so only the entries of this module begin and end a wait, raise a
/// generation or write a pause; it is neither `Clone` nor `Copy`.
pub(crate) struct WaitRecord {
    /// The fields of this module.
    wait: Wait,
    /// The links of a queued call in the queue of its endpoint, open to the
    /// core: the module `ipc` writes them.
    pub(crate) queue: Links,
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
    /// The deadline table.
    deadlines: DeadlineTable,
}

/// The copies of a [`Waits`] for the write set in progress on one CPU: the
/// records that the write set changes, the first `len` of `records`, each slot
/// once, with its slot number in `slots` and found by it in `index`; the
/// deadline table, once the write set has changed it; and the results of the
/// wait that it completes.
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
    /// The endpoint, or none before the first wait.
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

// A copy of the deadline table would let two tables diverge, one still naming
// a wait that has ended.
const _: () = <DeadlineTable as AmbiguousIfClone<_>>::CHECK;

// Both hold wait records and a deadline table: a copy of the state would let
// two tables of records diverge, and a copy of the copies could write one
// write set back twice.
const _: () = <Waits as AmbiguousIfClone<_>>::CHECK;
const _: () = <WaitCopies as AmbiguousIfClone<_>>::CHECK;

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
// Called by the module ipc, which is planned.
#[allow(dead_code)]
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
    let wait = copies::wait_of(waits, copies, thread);
    records::check_start(wait, deadline, now)?;
    let place = deadlines::place_of(waits, copies, deadline);
    let keys = deadlines::keys(place, thread.slot);
    let _ = buffer.stage(table, keys[0]);
    let _ = buffer.stage(table, keys[1]);
    let _ = buffer.stage(table, keys[2]);
    let begun = Wait {
        thread,
        kind: records::kind_of(kind),
        source: Some(endpoint),
        entries: [Some(entry), transfer],
        generation: wait.generation + 1,
        deadline,
        form: Form::Six,
        pause: None,
        deadlines: copies::UNLINKED,
    };
    records::start(waits, copies, begun, place);
    Ok(())
}

/// `deliver(thread)`, on the copies: the delivery of the queued call of
/// `thread`, whose wait no longer goes through the source of its transfer. It
/// checks that the thread resolves and waits in a call (`InvalidState`), and
/// stages the thread slot.
// Called by the module ipc, which is planned.
#[allow(dead_code)]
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
/// with that generation, the thread leaves the deadline table, the copies take
/// its results, none for `Cancelled`, and the kind becomes none; it gives the
/// thread to make ready, but for `Cancelled` and for `Revoked`, whose entry
/// becomes the pause. For a wait that has ended or has another generation it
/// changes and stages nothing and gives none. The module `ipc` takes a queued
/// call out of the queue of its endpoint. It stages the items of `begin`.
// Called by the module ipc, which is planned.
#[allow(dead_code)]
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
    let place = deadlines::place_in(wait);
    let keys = deadlines::keys(place, thread.slot);
    let _ = buffer.stage(table, keys[0]);
    let _ = buffer.stage(table, keys[1]);
    let _ = buffer.stage(table, keys[2]);
    Ok(records::finish(waits, copies, wait, place, outcome))
}

/// `source_ready(endpoint, thread)`: a call has joined the queue of
/// `endpoint`, whose bound thread is `thread`. It resolves the thread, its
/// only check, and gives the thread whose wait on its wait set the call
/// completes: none, and it stages nothing, while no wait set exists. The
/// arguments that it does not read are those that the contract gives it.
// Called by the module ipc, which is planned.
#[allow(dead_code)]
pub(crate) fn source_ready(
    _waits: &Waits,
    _copies: &mut WaitCopies,
    table: &mut ObjectTable<'_>,
    _buffer: &mut WriteSet,
    _endpoint: ObjectRef,
    thread: ObjectRef,
) -> Result<Option<ObjectRef>, WaitsError> {
    records::resolution(table.resolve(thread, ObjectKind::Thread))?;
    Ok(None)
}
