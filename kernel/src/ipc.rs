//! The calls between processes: the endpoints with the thread that each
//! binds, their queues of calls and their receivers; the call and the
//! receive, with the refusal of a call to oneself and of a call that closes a
//! cycle; the reply record of each thread; the delivery of a call with its
//! badge, its reply capability, its transfer and its loan; the end of a call
//! by its reply or by another outcome, with the withdrawal of its loan; the
//! drain of an endpoint; and the copies through which the write entries change
//! them.
//!
//! Feature: krepi.kernel.ipc
//!
//! The rules are those of `docs/domains/ipc-waits/ipc/contract.md`.
//!
//! The module is in layer 6 of the core: it refers to `objects`, for the
//! references, their resolution and the write sets, to `context`, for the
//! saved contexts, to `capabilities`, for the lookups, the reply capability
//! and the transfers, to `ledger`, for the loans, to `waits`, for the wait
//! records of calls and receives, and to `scheduler`, for blocking and
//! readiness. Every entry makes all its checks before its first write and
//! returns one [`IpcError`], the first of its order; a refused entry changes
//! and stages nothing. Whether an endpoint is served and the time are
//! arguments.
//!
//! The state of the component, as the contract's state fields classify it;
//! with one CPU the executing CPU holds every token:
//!
//! - The bound thread of an endpoint is shared and read-only after the
//!   creation of the endpoint. The queue and the receiver of an endpoint are
//!   shared, under the token of the endpoint. The release of the token after
//!   the write-back is their linearization point and publishes them.
//! - The fields of a reply record but the served call are per-thread. Their
//!   owner is the CPU that runs the thread, and while the thread waits in a
//!   call or a receive the token of the endpoint of its wait. The write-back
//!   is their linearization point; the release of that token publishes them
//!   at the handover from the thread to its wait and back.
//! - The served call of a reply record is shared, under the token of the
//!   thread slot of the server. The release of the token after the write-back
//!   is its linearization point and publishes it.
//! - The copies of the write set in progress are per-CPU, lent with the
//!   write-set buffer of the CPU. They are not published.
//!
//! The records are not in the slots of the objects component: they are two
//! tables by slot number, each record with the reference of the endpoint or
//! of the thread that it describes, so that a record of another generation
//! reads as cleared. A slot beyond a table reads as cleared and a write there
//! changes nothing, so endpoint and thread pools of at most `RECORDS` slots
//! are a premise of the composition.
//!
//! A write entry changes the copies of this module and those of the modules
//! that it composes, and stages each item in the buffer. Its composer ends
//! the write set with [`IpcCopies::finish`] alone, which writes all of them
//! back, and the results of a completed wait into the saved context of its
//! thread, or discards all of them. `receive` ends each queued call whose
//! delivery it refuses in a write set of its own, so it takes the state by
//! `&mut`, and an empty buffer is its premise. Every read of a record goes
//! through the copies. A write set within the capacity of a buffer, with at
//! most one completion, is a premise of the composition.
//!
//! The module follows the provable Rust subset
//! (`docs/conventions/provable-subset.md`) in the code shapes of the
//! component's proof path (`docs/domains/ipc-waits/ipc/proof.md`). A function
//! that branches while it lends the object table takes the table by `&mut`,
//! since the pinned tools reject a branch in a function that takes it by `&`,
//! and changes nothing in it but by a write-back. The submodules hold the
//! bodies of the entries.

// The subset writes a `match` or a comparison where Clippy suggests a
// library function without a model or a shape that the pinned tools reject;
// the entries take the state and the arguments of their rules one by one.
#![allow(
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
mod copies;
mod delivery;
mod ending;
mod transaction;
mod transfers;
mod waiting;
mod walk;

#[cfg(test)]
mod tests;

use crate::capabilities::{CapabilityError, EntryRef, Handle, Rights, Tables, TransferMode};
use crate::context::{Bounds, Context};
use crate::ledger::{Ledger, LedgerError};
use crate::objects::{
    Audit, ObjectError, ObjectKind, ObjectRef, ObjectTable, WRITE_SET_CAPACITY, WriteSet,
};
use crate::scheduler::{RunQueues, SchedulerError};
use crate::waits::{Outcome, VALUES, WaitCopies, Waits, WaitsError};

/// `MESSAGE_WORDS` = 2: the words that a call carries to its receiver and a
/// reply back to the caller.
pub(crate) const MESSAGE_WORDS: usize = 2;

/// The endpoint records and the reply records: one for each slot of the
/// endpoint pool and of the thread pool, whose capacities the boot wiring
/// keeps at most this.
const RECORDS: usize = 256;

/// The records of each table that the copies hold: the capacity of a
/// write-set buffer.
const STAGE: usize = WRITE_SET_CAPACITY;

/// An error of the component: the rule that the input breaks, as the
/// contract's error table names it, in the order of that table, with the two
/// errors `GenerationExhausted` apart. The last five carry an error that an
/// entry of another component meets in the write phase, which the premises of
/// the composition exclude.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum IpcError {
    /// A rights mask of a transfer that is 0 or has a bit above bit 4.
    InvalidRights,
    /// A transfer by move whose source is the handle of the call.
    SelfTransfer,
    /// A reply slot or a transfer slot beyond the table.
    InvalidSlot,
    /// A reply slot and a transfer slot that are the same slot.
    SameSlot,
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
    /// A capability without a right that the operation needs.
    PermissionDenied,
    /// A capability under a pending revocation.
    RevocationPending,
    /// The source of a pending move.
    TransferPending,
    /// A receive, or a registration of the endpoint in a wait set, by a
    /// thread other than the bound thread.
    NotReceiver,
    /// A receive by a thread that serves a call.
    ReplyPending,
    /// A reply slot or a transfer slot that holds a capability.
    SlotOccupied,
    /// A reply slot or a transfer slot that has retired.
    SlotGenerationExhausted,
    /// A call by a thread whose reply record has the generation $2^{64} - 1$.
    ReplyExhausted,
    /// A call to an endpoint whose bound thread is the caller.
    SelfCall,
    /// A call that would close a cycle of the call graph.
    Cycle,
    /// A call or a receive that would block at the wait generation
    /// $2^{64} - 1$.
    WaitGenerationExhausted,
    /// A reply with a capability whose call has ended.
    ReplyGone,
    /// A transferred capability whose new path would be too long.
    DepthExceeded,
    /// A delivery whose loan would be too deep.
    LoanDepth,
    /// Another error of the objects component.
    Object(ObjectError),
    /// Another error of the capabilities component.
    Capability(CapabilityError),
    /// Another error of the budget ledger.
    Ledger(LedgerError),
    /// An error of the waits component.
    Waits(WaitsError),
    /// An error of the scheduler.
    Scheduler(SchedulerError),
}

/// The running thread that makes a call, a receive or a reply, with its
/// process, whose table holds its handles. The composer passes both.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Party {
    /// The thread.
    pub(crate) thread: ObjectRef,
    /// The process.
    pub(crate) process: ObjectRef,
}

/// The transfer that a call names: the handle of its source, the requested
/// rights and the mode.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Transfer {
    /// The handle of the source.
    pub(crate) source: u64,
    /// The requested rights.
    pub(crate) rights: u64,
    /// The mode.
    pub(crate) mode: TransferMode,
}

/// What `call`, `receive` and `reply` give: the results of an operation that
/// ends at once, an outcome with its values, or the block of its thread, whose
/// results the end of its wait writes. A reply never blocks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Returned {
    /// The results.
    Results(Outcome),
    /// The thread waits.
    Blocked,
}

/// The outcome with which `settle` ends a call or a receive.
// Given by the composers of `settle`, which are planned.
#[allow(dead_code)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SettleOutcome {
    /// The deadline has passed.
    Timeout,
    /// The kill of the thread.
    Cancelled,
    /// A revocation through the entry, which becomes the pause of the thread.
    Revoked(EntryRef),
}

/// What `settle` and `reply_deleted` give.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SettleResult {
    /// The call or the receive has ended.
    Settled,
    /// The thread has none, and nothing changed.
    None,
}

/// What `drain_step` gives.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum DrainResult {
    /// A wait on the endpoint has ended, and another may remain.
    More,
    /// No wait remains on the endpoint, whose bound thread this is.
    Drained(ObjectRef),
}

/// The codes that the inventory of the ABI (planned) gives the outcomes of a
/// wait, for the register `x0` of its results.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Codes {
    /// The code of success.
    pub(crate) success: u64,
    /// The code of `Timeout`.
    pub(crate) timeout: u64,
    /// The code of `PeerClosed`.
    pub(crate) peer_closed: u64,
    /// The code of `Revoked`.
    pub(crate) revoked: u64,
    /// The code of a delivery refused with `StaleReference`.
    pub(crate) stale_reference: u64,
    /// The code of a delivery refused with `LoanDepth`.
    pub(crate) loan_depth: u64,
}

/// The state of the call of a thread.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CallState {
    /// No call.
    None,
    /// A call in the queue of its endpoint.
    Queued,
    /// A call that its receiver serves.
    Delivered,
}

/// The transfer of a queued call: the entry reference of its source, the
/// requested rights and the mode.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct QueuedTransfer {
    /// The source.
    source: EntryRef,
    /// The requested rights.
    rights: u64,
    /// The mode.
    mode: TransferMode,
}

/// The receiver of a delivery: the thread that receives with its process, and
/// the two slots of the table of that process that its receive named.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Receiver {
    /// The thread and its process.
    party: Party,
    /// The slot that takes the reply capability.
    reply: u64,
    /// The slot that takes a transferred capability.
    transfer: u64,
}

/// The fields of a reply record.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Reply {
    /// The reference of the thread that the record describes.
    thread: ObjectRef,
    /// The generation of the replies of the thread, from 1.
    generation: u64,
    /// The state of the call of the thread.
    call: CallState,
    /// The badge of a queued call.
    badge: u64,
    /// The words of a queued call.
    message: [u64; MESSAGE_WORDS],
    /// The transfer of a queued call, or none.
    transfer: Option<QueuedTransfer>,
    /// The receive in which the thread waits, or none.
    receive: Option<Receiver>,
    /// The thread slot of the caller whose delivered call the thread serves,
    /// or none.
    serving: Option<u32>,
}

/// The fields of this component of an endpoint.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Endpoint {
    /// The reference of the endpoint that the record describes.
    endpoint: ObjectRef,
    /// The reference of the bound thread.
    bound: ObjectRef,
    /// The thread slot of the first caller of the queue, or none.
    first: Option<u32>,
    /// The thread slot of the last caller of the queue, or none.
    last: Option<u32>,
    /// The thread slot of the bound thread while it waits in a receive from
    /// the endpoint, or none.
    receiver: Option<u32>,
}

/// The reply record of a thread. Its fields are private, so only the entries
/// of this module raise its generation, write the state of its call or its
/// served call; it is neither `Clone` nor `Copy`.
pub(crate) struct ReplyRecord {
    /// The fields.
    fields: Reply,
}

/// The fields of this component of an endpoint slot. They are private, so
/// only `init_endpoint` binds a thread and only the entries of this module
/// change the queue and the receiver; it is neither `Clone` nor `Copy`.
pub(crate) struct EndpointRecord {
    /// The fields.
    fields: Endpoint,
}

/// The state of the component as the last write-back left it.
pub(crate) struct Ipc {
    /// The record of each endpoint slot, by its slot number.
    endpoints: [EndpointRecord; RECORDS],
    /// The reply record of each thread slot, by its slot number.
    replies: [ReplyRecord; RECORDS],
}

/// The slots of a table of records that the copies hold: the first `len` of
/// `slots`, each once, found by their number in `index`.
struct Places {
    /// For each slot, 0 when the copies hold no record of it, and otherwise
    /// one more than the index of its copy.
    index: [u8; RECORDS],
    /// The slot numbers of the copies.
    slots: [u32; STAGE],
    /// The number of copies.
    len: usize,
}

/// The copies of an [`Ipc`] for the write set in progress on one CPU: the
/// endpoint records and the reply records that the write set changes.
pub(crate) struct IpcCopies {
    /// The places of the endpoint records.
    endpoint_places: Places,
    /// The endpoint records.
    endpoints: [EndpointRecord; STAGE],
    /// The places of the reply records.
    reply_places: Places,
    /// The reply records.
    replies: [ReplyRecord; STAGE],
}

/// The trait of the assertions of rule 6: `CHECK` is ambiguous for a type
/// that implements `Clone`, so such an assertion does not compile.
trait AmbiguousIfClone<A> {
    const CHECK: () = ();
}

impl<T: ?Sized> AmbiguousIfClone<()> for T {}

impl<T: Clone> AmbiguousIfClone<u8> for T {}

// A copy of a reply record would let two records of one thread diverge, the
// generation of one raised by the end of a call while the other still matches
// the badge of its reply capability.
const _: () = <ReplyRecord as AmbiguousIfClone<_>>::CHECK;

// A copy of the fields of an endpoint would let two queues of one endpoint
// diverge.
const _: () = <EndpointRecord as AmbiguousIfClone<_>>::CHECK;

// Both hold records of the two kinds: a copy of the state would let two tables
// of records diverge, and a copy of the copies could write one write set back
// twice.
const _: () = <Ipc as AmbiguousIfClone<_>>::CHECK;
const _: () = <IpcCopies as AmbiguousIfClone<_>>::CHECK;

/// `init_endpoint(endpoint, thread)`, on the copies: the fields of a new
/// endpoint, bound to `thread`, with an empty queue and no receiver. It
/// resolves `thread`, its only check. Its composer calls it in the write set
/// that occupies the slot of the endpoint, so `endpoint` does not resolve yet.
/// It stages the endpoint slot.
// Called by the module creation, which is planned.
#[allow(dead_code)]
pub(crate) fn init_endpoint(
    copies: &mut IpcCopies,
    table: &mut ObjectTable<'_>,
    buffer: &mut WriteSet,
    endpoint: ObjectRef,
    thread: ObjectRef,
) -> Result<(), IpcError> {
    checks::resolution(table.resolve(thread, ObjectKind::Thread))?;
    let _ = buffer.stage(table, copies::endpoint_key(endpoint.slot));
    let created = Endpoint {
        endpoint,
        bound: thread,
        first: None,
        last: None,
        receiver: None,
    };
    copies::set_endpoint(copies, created);
    Ok(())
}

/// `call(caller, endpoint, message, deadline, transfer, served, now)`, on the
/// copies: a call through the capability `endpoint` of the caller. It checks
/// in this order: the form of the transfer (`InvalidRights`, `SelfTransfer`);
/// the lookups of `endpoint` with SEND and of the source with GRANT and the
/// requested rights, of whose two errors the one of the earlier place decides;
/// the reply generation (`ReplyExhausted`); the walk of the call graph
/// (`SelfCall`, `Cycle`); when the call would block, the wait generation; the
/// depth of the new path (`DepthExceeded`); and, when the receiver waits, the
/// depth of the loan (`LoanDepth`). A deadline that has passed then ends the
/// call with `Timeout` and an endpoint that is not served with `PeerClosed`,
/// each changing nothing. A receiver that waits gets the call at once and is
/// made ready; otherwise the call joins the tail of the queue. The caller
/// blocks. It stages at most 25 items.
// Called by the module dispatch, which is planned.
#[allow(dead_code)]
pub(crate) fn call(
    ipc: &Ipc,
    copies: &mut IpcCopies,
    waits: &Waits,
    w_copies: &mut WaitCopies,
    tables: &mut Tables,
    queues: &mut RunQueues,
    ledger: &mut Ledger,
    table: &mut ObjectTable<'_>,
    buffer: &mut WriteSet,
    caller: Party,
    endpoint: u64,
    message: [u64; MESSAGE_WORDS],
    deadline: u64,
    transfer: Option<Transfer>,
    served: bool,
    now: u64,
) -> Result<Returned, IpcError> {
    let Party { thread, process } = caller;
    checks::transfer_form(endpoint, transfer)?;
    let handle = Handle(endpoint);
    let found = tables.lookup(table, process, handle, ObjectKind::Endpoint, Rights::SEND);
    let source = transfers::source(tables, table, buffer, process, transfer);
    let (found, source) = checks::call_lookups(found, source)?;
    let own = copies::reply_of(ipc, copies, thread);
    let target = copies::endpoint_of(ipc, copies, found.object);
    checks::reply_generation(own)?;
    walk::check(ipc, copies, waits, w_copies, table, thread, target.bound)?;
    let ended = checks::ended_at_once(deadline, now, served);
    checks::wait_generation(ended, waits.waiting(w_copies, thread))?;
    transfers::depth(tables, table, buffer, source)?;
    let receiver = delivery::receiver_of(ipc, copies, target, ended);
    delivery::loan_depth(ledger, table, thread, receiver)?;
    match ended {
        Some(outcome) => return Ok(Returned::Results(outcome)),
        None => {}
    }
    let queued = Reply {
        call: CallState::Queued,
        badge: found.badge,
        message,
        transfer: source,
        ..own
    };
    copies::set_reply(copies, queued);
    let entry = found.entry;
    match receiver {
        Some(receiver) => delivery::at_once(
            ipc, copies, waits, w_copies, tables, queues, ledger, table, buffer, thread, receiver,
            target, entry, deadline, now,
        )?,
        None => waiting::queue_call(
            copies, waits, w_copies, queues, ledger, table, buffer, queued, target, entry,
            deadline, now,
        )?,
    }
    Ok(Returned::Blocked)
}

/// `receive(receiver, endpoint, deadline, reply_slot, transfer_slot, served,
/// now)`: a receive through the capability `endpoint` of the receiver. It
/// checks in this order: the two slots (`InvalidSlot`, `SameSlot`); the lookup
/// of `endpoint` with RECEIVE; the binding (`NotReceiver`); that the receiver
/// serves no call (`ReplyPending`); that each slot is empty and has not
/// retired; and, when no queued call passes the checks of its delivery and the
/// receive would block, the wait generation. A deadline that has passed then
/// ends the receive with `Timeout` and an endpoint that is not served with
/// `PeerClosed`, each changing nothing. While the queue holds a call, it takes
/// the first: one whose checks pass is delivered, and the receive gives its
/// results; one whose checks fail ends with their error in a write set of its
/// own, which the receive writes back with the results of the caller. With the
/// queue empty the receiver blocks. On the copies are then the delivery, of at
/// most 19 items, or the block, of at most 8. The buffer and the copies are
/// empty when the receive begins.
// Called by the module dispatch, which is planned.
#[allow(dead_code)]
pub(crate) fn receive(
    ipc: &mut Ipc,
    copies: &mut IpcCopies,
    waits: &mut Waits,
    w_copies: &mut WaitCopies,
    tables: &mut Tables,
    queues: &mut RunQueues,
    ledger: &mut Ledger,
    table: &mut ObjectTable<'_>,
    buffer: &mut WriteSet,
    audit: &mut Audit,
    contexts: &mut [Context],
    bounds: &Bounds,
    codes: &Codes,
    receiver: Party,
    endpoint: u64,
    deadline: u64,
    reply_slot: u64,
    transfer_slot: u64,
    served: bool,
    now: u64,
) -> Result<Returned, IpcError> {
    let Party { thread, process } = receiver;
    let first = tables.check_slot(table, buffer, process, reply_slot);
    let second = tables.check_slot(table, buffer, process, transfer_slot);
    checks::slot_numbers(first, second, reply_slot, transfer_slot)?;
    let (handle, kind) = (Handle(endpoint), ObjectKind::Endpoint);
    let found = checks::found(tables.lookup(table, process, handle, kind, Rights::RECEIVE))?;
    let called = found.object;
    checks::binding(copies::endpoint_of(ipc, copies, called), thread)?;
    checks::serves_none(copies::reply_of(ipc, copies, thread))?;
    checks::slot(first)?;
    checks::slot(second)?;
    let ended = checks::ended_at_once(deadline, now, served);
    match checks::wait_generation(ended, waits.waiting(w_copies, thread)) {
        Ok(()) => {}
        Err(error) => {
            if !delivery::any_passes(
                ipc, copies, waits, w_copies, tables, ledger, table, buffer, called, process,
            ) {
                return Err(error);
            }
        }
    }
    match ended {
        Some(outcome) => return Ok(Returned::Results(outcome)),
        None => {}
    }
    let receiver = Receiver {
        party: receiver,
        reply: reply_slot,
        transfer: transfer_slot,
    };
    let taken = delivery::take(
        ipc, copies, waits, w_copies, tables, queues, ledger, table, buffer, audit, contexts,
        bounds, codes, receiver, called, now,
    )?;
    match taken {
        Some(values) => Ok(Returned::Results(Outcome::Success(values))),
        None => waiting::block_receive(
            ipc, copies, waits, w_copies, queues, ledger, table, buffer, receiver, found, deadline,
            now,
        ),
    }
}

/// `reply(replier, reply, message, now)`, on the copies: the reply to the call
/// of the reply capability `reply` of the replier. It checks in this order: the
/// lookup of `reply` for the kind reply with REPLY, which refuses a caller that
/// has been reaped (`StaleReference`); and that the call of the caller is
/// delivered at the generation of the badge (`ReplyGone`). It deletes the
/// capability and ends the call: it withdraws the loan of the replier, raises
/// the reply generation of the caller, completes its wait with the two words
/// and makes it ready. It gives success without values, the results of the
/// replier. It stages at most 16 items.
// Called by the module dispatch, which is planned.
#[allow(dead_code)]
pub(crate) fn reply(
    ipc: &Ipc,
    copies: &mut IpcCopies,
    waits: &Waits,
    w_copies: &mut WaitCopies,
    tables: &mut Tables,
    queues: &mut RunQueues,
    ledger: &mut Ledger,
    table: &mut ObjectTable<'_>,
    buffer: &mut WriteSet,
    replier: Party,
    reply: u64,
    message: [u64; MESSAGE_WORDS],
    now: u64,
) -> Result<Returned, IpcError> {
    let Party { thread, process } = replier;
    let (handle, kind) = (Handle(reply), ObjectKind::Reply);
    let found = checks::found(tables.lookup(table, process, handle, kind, Rights::REPLY))?;
    let caller = found.object;
    checks::answers(copies::reply_of(ipc, copies, caller), found.badge)?;
    checks::slot(tables.close(table, buffer, process, handle))?;
    let outcome = Outcome::Success([message[0], message[1], 0, 0, 0]);
    ending::delivered(
        ipc, copies, waits, w_copies, queues, ledger, table, buffer, caller, thread, outcome, now,
    )?;
    Ok(Returned::Results(Outcome::Success([0; VALUES])))
}

/// `settle(thread, outcome, now)`, on the copies: the end of the call or of the
/// receive of `thread` with a timeout, its kill or a revocation. It resolves
/// `thread`, its only check, and gives `None` without a write when the thread
/// has no live call and waits in no receive. A queued call leaves the queue of
/// its endpoint; of a delivered one the loans are withdrawn along its chain,
/// the reply generation is raised and the server serves no call; the end of a
/// receive leaves the endpoint without a receiver. The wait is then completed,
/// and the thread is ready after a timeout, paused after a revocation. It
/// stages at most 17 items.
// Called by the modules dispatch and lifecycle, which are planned.
#[allow(dead_code)]
pub(crate) fn settle(
    ipc: &Ipc,
    copies: &mut IpcCopies,
    waits: &Waits,
    w_copies: &mut WaitCopies,
    queues: &mut RunQueues,
    ledger: &mut Ledger,
    table: &mut ObjectTable<'_>,
    buffer: &mut WriteSet,
    thread: ObjectRef,
    outcome: SettleOutcome,
    now: u64,
) -> Result<SettleResult, IpcError> {
    checks::resolution(table.resolve(thread, ObjectKind::Thread))?;
    let live = ending::live_of(ipc, copies, waits, w_copies, thread);
    let outcome = ending::outcome_of(outcome);
    ending::settle(
        ipc, copies, waits, w_copies, queues, ledger, table, buffer, thread, live, outcome, now,
    )
}

/// `reply_deleted(caller, generation, now)`, on the copies: a reply capability
/// with the object `caller` and the badge `generation` is deleted without a
/// reply. It ends the delivered call of the caller at that generation with
/// `PeerClosed`, as `settle` does. It gives `None` without a write for a
/// capability that is not live: its caller has been reaped or its call has
/// ended. It stages at most 17 items.
// Called by the modules dispatch and lifecycle, which are planned.
#[allow(dead_code)]
pub(crate) fn reply_deleted(
    ipc: &Ipc,
    copies: &mut IpcCopies,
    waits: &Waits,
    w_copies: &mut WaitCopies,
    queues: &mut RunQueues,
    ledger: &mut Ledger,
    table: &mut ObjectTable<'_>,
    buffer: &mut WriteSet,
    caller: ObjectRef,
    generation: u64,
    now: u64,
) -> Result<SettleResult, IpcError> {
    let resolved = table.resolve(caller, ObjectKind::Thread);
    let own = copies::reply_of(ipc, copies, caller);
    let live = ending::live_of(ipc, copies, waits, w_copies, caller);
    let live = ending::answered(resolved, own, live, generation);
    let outcome = Outcome::PeerClosed;
    ending::settle(
        ipc, copies, waits, w_copies, queues, ledger, table, buffer, caller, live, outcome, now,
    )
}

/// `drain_step(endpoint, now)`, on the copies: one step of the drain of an
/// endpoint. It resolves the endpoint, its only check, and ends one wait on it
/// with `PeerClosed`, as `settle` does, the first of these: the receiver; the
/// first queued call; the call to the endpoint that its bound thread serves.
/// It gives `More` after one, and `Drained` with the bound thread, without a
/// write, when none of them remains. It stages at most 17 items.
// Called by the module lifecycle, which is planned.
#[allow(dead_code)]
pub(crate) fn drain_step(
    ipc: &Ipc,
    copies: &mut IpcCopies,
    waits: &Waits,
    w_copies: &mut WaitCopies,
    queues: &mut RunQueues,
    ledger: &mut Ledger,
    table: &mut ObjectTable<'_>,
    buffer: &mut WriteSet,
    endpoint: ObjectRef,
    now: u64,
) -> Result<DrainResult, IpcError> {
    checks::resolution(table.resolve(endpoint, ObjectKind::Endpoint))?;
    let target = copies::endpoint_of(ipc, copies, endpoint);
    let bound = table.resolve(target.bound, ObjectKind::Thread);
    let (thread, live) = match ending::first_of(ipc, copies, waits, w_copies, target, bound) {
        Some((thread, live)) => (thread, Some(live)),
        None => return Ok(DrainResult::Drained(target.bound)),
    };
    let outcome = Outcome::PeerClosed;
    ending::settle(
        ipc, copies, waits, w_copies, queues, ledger, table, buffer, thread, live, outcome, now,
    )?;
    Ok(DrainResult::More)
}

/// `check_receiver(endpoint, thread)`: that `thread` is the bound thread of
/// `endpoint` (`NotReceiver`), after the resolution of the endpoint. It
/// writes nothing.
// Called by the module dispatch, which is planned.
#[allow(dead_code)]
pub(crate) fn check_receiver(
    ipc: &Ipc,
    copies: &IpcCopies,
    table: &ObjectTable<'_>,
    endpoint: ObjectRef,
    thread: ObjectRef,
) -> Result<(), IpcError> {
    let resolved = table.resolve(endpoint, ObjectKind::Endpoint);
    let target = copies::endpoint_of(ipc, copies, endpoint);
    checks::receiver(resolved, target, thread)
}

/// `has_call(endpoint)`: whether the queue of `endpoint` holds a call, after
/// the resolution of the endpoint, its only check. It writes nothing.
// Called by the module dispatch, which is planned.
#[allow(dead_code)]
pub(crate) fn has_call(
    ipc: &Ipc,
    copies: &IpcCopies,
    table: &ObjectTable<'_>,
    endpoint: ObjectRef,
) -> Result<bool, IpcError> {
    let resolved = table.resolve(endpoint, ObjectKind::Endpoint);
    checks::holds_call(resolved, copies::endpoint_of(ipc, copies, endpoint))
}
