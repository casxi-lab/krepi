//! The waits of calls and receives: the queue of an endpoint, whose links are
//! those of the wait records of its callers; the block of a caller that queues
//! and of a receiver; and the end of a wait with the readiness of its thread.
//!
//! Feature: krepi.kernel.ipc
//!
//! `waits::begin` clears the queue links of a record, so a caller joins the
//! queue after it.

use super::copies::{endpoint_key, endpoint_of, reply_of, set_endpoint, set_reply, thread_key};
use super::{Endpoint, Ipc, IpcCopies, IpcError, Receiver, Reply, Returned, checks, transfers};
use crate::capabilities::{EntryRef, Found};
use crate::ledger::Ledger;
use crate::objects::{ObjectRef, ObjectTable, WriteKey, WriteSet};
use crate::scheduler::{self, RunQueues};
use crate::waits::{self, IpcWait, Links, Outcome, WaitCopies, Waits, WaitsError};

/// The key of the slot of a neighbour in a queue, or `own` without one, which
/// adds no item.
fn neighbour_key(neighbour: Option<u32>, own: WriteKey) -> WriteKey {
    match neighbour {
        Some(slot) => thread_key(slot),
        None => own,
    }
}

/// Writes `next` as the caller after `slot` in its queue; nothing for none.
fn set_next(waits: &Waits, w_copies: &mut WaitCopies, slot: Option<u32>, next: Option<u32>) {
    match slot {
        Some(slot) => {
            let prev = waits.queue(w_copies, slot).prev;
            w_copies.set_queue(waits, slot, Links { prev, next });
        }
        None => {}
    }
}

/// Writes `prev` as the caller before `slot` in its queue; nothing for none.
fn set_prev(waits: &Waits, w_copies: &mut WaitCopies, slot: Option<u32>, prev: Option<u32>) {
    match slot {
        Some(slot) => {
            let next = waits.queue(w_copies, slot).next;
            w_copies.set_queue(waits, slot, Links { prev, next });
        }
        None => {}
    }
}

/// The caller of thread slot `slot`, whose wait has begun, at the tail of the
/// queue of the endpoint. It stages the slots of the caller, of the endpoint
/// and of the former last caller.
fn push(
    copies: &mut IpcCopies,
    waits: &Waits,
    w_copies: &mut WaitCopies,
    table: &ObjectTable<'_>,
    buffer: &mut WriteSet,
    endpoint: Endpoint,
    slot: u32,
) {
    let own = thread_key(slot);
    let prev = endpoint.last;
    let _ = buffer.stage(table, own);
    let _ = buffer.stage(table, endpoint_key(endpoint.endpoint.slot));
    let _ = buffer.stage(table, neighbour_key(prev, own));
    set_next(waits, w_copies, prev, Some(slot));
    w_copies.set_queue(waits, slot, Links { prev, next: None });
    set_endpoint(copies, joined(endpoint, slot));
}

/// The endpoint with the caller of thread slot `slot` as the last of its
/// queue, and as the first when the queue was empty.
fn joined(endpoint: Endpoint, slot: u32) -> Endpoint {
    let first = match endpoint.first {
        Some(first) => first,
        None => slot,
    };
    Endpoint {
        first: Some(first),
        last: Some(slot),
        ..endpoint
    }
}

/// The caller of thread slot `slot` out of the queue of the endpoint, wherever
/// it is. It stages the slots of the caller, of the endpoint and of the
/// callers before and after it.
pub(super) fn unlink(
    copies: &mut IpcCopies,
    waits: &Waits,
    w_copies: &mut WaitCopies,
    table: &ObjectTable<'_>,
    buffer: &mut WriteSet,
    endpoint: Endpoint,
    slot: u32,
) {
    let own = thread_key(slot);
    let Links { prev, next } = waits.queue(w_copies, slot);
    let _ = buffer.stage(table, own);
    let _ = buffer.stage(table, endpoint_key(endpoint.endpoint.slot));
    let _ = buffer.stage(table, neighbour_key(prev, own));
    let _ = buffer.stage(table, neighbour_key(next, own));
    set_next(waits, w_copies, prev, next);
    set_prev(waits, w_copies, next, prev);
    let alone = Links {
        prev: None,
        next: None,
    };
    w_copies.set_queue(waits, slot, alone);
    set_endpoint(copies, without(endpoint, prev, next));
}

/// The endpoint without the caller between `prev` and `next` of its queue: the
/// caller after it is the first when none was before it, and the caller before
/// it the last when none was after it.
fn without(endpoint: Endpoint, prev: Option<u32>, next: Option<u32>) -> Endpoint {
    let first = match prev {
        Some(_) => endpoint.first,
        None => next,
    };
    let last = match next {
        Some(_) => endpoint.last,
        None => prev,
    };
    Endpoint {
        first,
        last,
        ..endpoint
    }
}

/// Makes the thread that a completion gives ready; nothing for none.
fn wake(
    queues: &mut RunQueues,
    ledger: &Ledger,
    table: &mut ObjectTable<'_>,
    buffer: &mut WriteSet,
    woken: Option<ObjectRef>,
    now: u64,
) -> Result<(), IpcError> {
    match woken {
        Some(thread) => {
            let ready = scheduler::enqueue(queues, ledger, table, buffer, thread, now);
            checks::scheduled(ready)
        }
        None => Ok(()),
    }
}

/// The end of the pending wait of `thread` with `outcome`: `waits::complete`
/// at its generation, and the thread ready unless it is killed or paused.
pub(super) fn complete(
    waits: &Waits,
    w_copies: &mut WaitCopies,
    queues: &mut RunQueues,
    ledger: &Ledger,
    table: &mut ObjectTable<'_>,
    buffer: &mut WriteSet,
    thread: ObjectRef,
    outcome: Outcome,
    now: u64,
) -> Result<(), IpcError> {
    let generation = waits.waiting(w_copies, thread).generation;
    match waits::complete(waits, w_copies, table, buffer, thread, generation, outcome) {
        Ok(woken) => wake(queues, ledger, table, buffer, woken, now),
        Err(error) => Err(IpcError::Waits(error)),
    }
}

/// The block of the current thread `thread` in a new wait: `waits::begin` with
/// the endpoint, the entry of the capability, the source of the transfer of a
/// queued call and the deadline, and `scheduler::block`.
pub(super) fn suspend(
    waits: &Waits,
    w_copies: &mut WaitCopies,
    queues: &mut RunQueues,
    ledger: &mut Ledger,
    table: &mut ObjectTable<'_>,
    buffer: &mut WriteSet,
    thread: ObjectRef,
    kind: IpcWait,
    endpoint: ObjectRef,
    entry: EntryRef,
    source: Option<EntryRef>,
    deadline: u64,
    now: u64,
) -> Result<(), IpcError> {
    let begun = waits::begin(
        waits, w_copies, table, buffer, thread, kind, endpoint, entry, source, deadline, now,
    );
    checks::waited(begun)?;
    checks::scheduled(scheduler::block(queues, ledger, table, buffer, now))
}

/// The thread whose wait on its wait set a call that queues completes, or
/// none. A bound thread that is not live waits on nothing.
fn waiter(ready: Result<Option<ObjectRef>, WaitsError>) -> Option<ObjectRef> {
    match ready {
        Ok(woken) => woken,
        Err(_) => None,
    }
}

/// The write phase of a call that queues: the bound thread of the endpoint
/// ready when it waits on its wait set with the endpoint registered, and the
/// caller of the queued call `call`, whose reply record is written, blocked at
/// the tail of the queue.
pub(super) fn queue_call(
    copies: &mut IpcCopies,
    waits: &Waits,
    w_copies: &mut WaitCopies,
    queues: &mut RunQueues,
    ledger: &mut Ledger,
    table: &mut ObjectTable<'_>,
    buffer: &mut WriteSet,
    call: Reply,
    endpoint: Endpoint,
    entry: EntryRef,
    deadline: u64,
    now: u64,
) -> Result<(), IpcError> {
    let (caller, called) = (call.thread, endpoint.endpoint);
    let ready = waits::source_ready(waits, w_copies, table, buffer, called, endpoint.bound);
    wake(queues, ledger, table, buffer, waiter(ready), now)?;
    let (kind, source) = (IpcWait::Call, transfers::source_of(call.transfer));
    suspend(
        waits, w_copies, queues, ledger, table, buffer, caller, kind, called, entry, source,
        deadline, now,
    )?;
    let slot = caller.slot;
    push(copies, waits, w_copies, table, buffer, endpoint, slot);
    Ok(())
}

/// The write phase of a receive that finds no call: the receiver waits in the
/// receive from the endpoint that its lookup `found` gave, with its two slots
/// in its reply record. It reads the endpoint again, whose queue the receive
/// may have changed.
pub(super) fn block_receive(
    ipc: &Ipc,
    copies: &mut IpcCopies,
    waits: &Waits,
    w_copies: &mut WaitCopies,
    queues: &mut RunQueues,
    ledger: &mut Ledger,
    table: &mut ObjectTable<'_>,
    buffer: &mut WriteSet,
    receiver: Receiver,
    found: Found,
    deadline: u64,
    now: u64,
) -> Result<Returned, IpcError> {
    let (thread, called) = (receiver.party.thread, found.object);
    let _ = buffer.stage(table, thread_key(thread.slot));
    let _ = buffer.stage(table, endpoint_key(called.slot));
    let endpoint = Endpoint {
        receiver: Some(thread.slot),
        ..endpoint_of(ipc, copies, called)
    };
    set_endpoint(copies, endpoint);
    let own = Reply {
        receive: Some(receiver),
        ..reply_of(ipc, copies, thread)
    };
    set_reply(copies, own);
    let (kind, entry) = (IpcWait::Receive, found.entry);
    suspend(
        waits, w_copies, queues, ledger, table, buffer, thread, kind, called, entry, None,
        deadline, now,
    )?;
    Ok(Returned::Blocked)
}
