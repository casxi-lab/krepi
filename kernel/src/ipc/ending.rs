//! The end of a live wait of this module by another outcome than a delivery:
//! the wait that an entry finds, a queued call out of its queue, a delivered
//! call with the withdrawal of the context that it lent, and a receive.
//!
//! Feature: krepi.kernel.ipc
//!
//! The server of a delivered call is the bound thread of its endpoint, which
//! serves it until it ends. The context that the call lent is held by the
//! server and, while each thread that holds it waits in a delivered call of
//! its own, by the server of that call; the withdrawal follows these calls in
//! one loop of at most `MAX_LOAN_DEPTH` steps.

use super::copies::{
    endpoint_key, endpoint_of, reply_at, reply_of, same, set_endpoint, set_reply, thread_key,
    without_call,
};
use super::waiting::{complete, unlink};
use super::{
    CallState, Endpoint, Ipc, IpcCopies, IpcError, Reply, SettleOutcome, SettleResult, checks,
};
use crate::ledger::{self, Ledger, MAX_LOAN_DEPTH};
use crate::objects::{ObjectError, ObjectRef, ObjectTable, Slot, WriteSet};
use crate::scheduler::{self, RunQueues};
use crate::waits::{Outcome, WaitCopies, WaitKind, Waits};

/// The live wait of a thread in a call or a receive.
pub(super) enum Live {
    /// A call in the queue of the endpoint.
    Queued(Endpoint),
    /// A delivered call, which the thread serves.
    Delivered(ObjectRef),
    /// A receive from the endpoint.
    Receive(Endpoint),
}

/// The outcome of a wait that `settle` ends.
pub(super) fn outcome_of(outcome: SettleOutcome) -> Outcome {
    match outcome {
        SettleOutcome::Timeout => Outcome::Timeout,
        SettleOutcome::Cancelled => Outcome::Cancelled,
        SettleOutcome::Revoked(entry) => Outcome::Revoked(entry, crate::waits::NO_POSITION),
    }
}

/// The live wait of `thread`: its call, as its reply record gives it, or its
/// receive; none without one.
pub(super) fn live_of(
    ipc: &Ipc,
    copies: &IpcCopies,
    waits: &Waits,
    w_copies: &WaitCopies,
    thread: ObjectRef,
) -> Option<Live> {
    let wait = waits.waiting(w_copies, thread);
    let endpoint = match wait.source {
        Some(source) => endpoint_of(ipc, copies, source),
        None => return None,
    };
    match (reply_of(ipc, copies, thread).call, wait.kind) {
        (CallState::Queued, _) => Some(Live::Queued(endpoint)),
        (CallState::Delivered, _) => Some(Live::Delivered(endpoint.bound)),
        (CallState::None, WaitKind::Receive) => Some(Live::Receive(endpoint)),
        (CallState::None, _) => None,
    }
}

/// The wait `live` of a caller with the reply record `caller` when it is the
/// delivered call of the reply capability with the badge `generation`, and
/// none otherwise, also for a caller that has not resolved.
pub(super) fn answered(
    resolved: Result<Slot, ObjectError>,
    caller: Reply,
    live: Option<Live>,
    generation: u64,
) -> Option<Live> {
    match (resolved, live) {
        (Ok(_), Some(Live::Delivered(server))) => {
            if caller.generation == generation {
                Some(Live::Delivered(server))
            } else {
                None
            }
        }
        _ => None,
    }
}

/// The wait on the endpoint that a step of its drain ends, with its thread:
/// the receiver, else the first queued call, else the call to the endpoint
/// that its bound thread, which resolved to `bound`, serves; none when none of
/// them remains.
pub(super) fn first_of(
    ipc: &Ipc,
    copies: &IpcCopies,
    waits: &Waits,
    w_copies: &WaitCopies,
    endpoint: Endpoint,
    bound: Result<Slot, ObjectError>,
) -> Option<(ObjectRef, Live)> {
    match (endpoint.receiver, endpoint.first) {
        (Some(slot), _) => {
            let receiver = reply_at(ipc, copies, slot).thread;
            Some((receiver, Live::Receive(endpoint)))
        }
        (None, Some(slot)) => {
            let caller = reply_at(ipc, copies, slot).thread;
            Some((caller, Live::Queued(endpoint)))
        }
        (None, None) => match bound {
            Ok(_) => served(ipc, copies, waits, w_copies, endpoint),
            Err(_) => None,
        },
    }
}

/// The delivered call to the endpoint that its bound thread serves, with its
/// caller; none when it serves no call or one to another endpoint.
fn served(
    ipc: &Ipc,
    copies: &IpcCopies,
    waits: &Waits,
    w_copies: &WaitCopies,
    endpoint: Endpoint,
) -> Option<(ObjectRef, Live)> {
    let slot = match reply_of(ipc, copies, endpoint.bound).serving {
        Some(slot) => slot,
        None => return None,
    };
    let call = reply_at(ipc, copies, slot);
    match (call.call, waits.waiting(w_copies, call.thread).source) {
        (CallState::Delivered, Some(source)) => {
            if same(source, endpoint.endpoint) {
                Some((call.thread, Live::Delivered(endpoint.bound)))
            } else {
                None
            }
        }
        _ => None,
    }
}

/// The end of the wait `live` of `thread` with `outcome`, in one write set;
/// nothing for none.
pub(super) fn settle(
    ipc: &Ipc,
    copies: &mut IpcCopies,
    waits: &Waits,
    w_copies: &mut WaitCopies,
    queues: &mut RunQueues,
    ledger: &mut Ledger,
    table: &mut ObjectTable<'_>,
    buffer: &mut WriteSet,
    thread: ObjectRef,
    live: Option<Live>,
    outcome: Outcome,
    now: u64,
) -> Result<SettleResult, IpcError> {
    let slot = thread.slot;
    match live {
        Some(Live::Queued(endpoint)) => queued(
            ipc, copies, waits, w_copies, queues, ledger, table, buffer, slot, endpoint, outcome,
            now,
        )?,
        Some(Live::Delivered(server)) => delivered(
            ipc, copies, waits, w_copies, queues, ledger, table, buffer, thread, server, outcome,
            now,
        )?,
        Some(Live::Receive(endpoint)) => received(
            ipc, copies, waits, w_copies, queues, ledger, table, buffer, thread, endpoint, outcome,
            now,
        )?,
        None => return Ok(SettleResult::None),
    }
    Ok(SettleResult::Settled)
}

/// The end of the queued call of thread slot `slot`, a caller in the queue of
/// the endpoint, with `outcome`: the caller out of the queue, its reply record
/// without a call at its generation, its wait completed, and the caller ready
/// unless it is killed or paused. A queued call has lent nothing.
pub(super) fn queued(
    ipc: &Ipc,
    copies: &mut IpcCopies,
    waits: &Waits,
    w_copies: &mut WaitCopies,
    queues: &mut RunQueues,
    ledger: &Ledger,
    table: &mut ObjectTable<'_>,
    buffer: &mut WriteSet,
    slot: u32,
    endpoint: Endpoint,
    outcome: Outcome,
    now: u64,
) -> Result<(), IpcError> {
    let call = reply_at(ipc, copies, slot);
    let caller = call.thread;
    unlink(copies, waits, w_copies, table, buffer, endpoint, slot);
    set_reply(copies, without_call(call, CallState::None));
    complete(
        waits, w_copies, queues, ledger, table, buffer, caller, outcome, now,
    )
}

/// The end of the delivered call of `caller`, which `server` serves, with
/// `outcome`: the context that the call lent withdrawn; the reply record of
/// the caller at the next generation without a call, so its reply capability
/// is old; the server without a served call; the wait of the caller completed,
/// and the caller ready unless it is killed or paused. The generation of a
/// live call is below $2^{64} - 1$, the check of `call`.
pub(super) fn delivered(
    ipc: &Ipc,
    copies: &mut IpcCopies,
    waits: &Waits,
    w_copies: &mut WaitCopies,
    queues: &mut RunQueues,
    ledger: &mut Ledger,
    table: &mut ObjectTable<'_>,
    buffer: &mut WriteSet,
    caller: ObjectRef,
    server: ObjectRef,
    outcome: Outcome,
    now: u64,
) -> Result<(), IpcError> {
    let last = withdraw(ipc, copies, waits, w_copies, ledger, table, buffer, server)?;
    match last {
        Some(last) => {
            let charged = scheduler::requeue(queues, ledger, table, buffer, last, now);
            checks::requeued(charged)?;
        }
        None => {}
    }
    let _ = buffer.stage(table, thread_key(caller.slot));
    let _ = buffer.stage(table, thread_key(server.slot));
    let call = reply_of(ipc, copies, caller);
    let ended = Reply {
        generation: call.generation + 1,
        ..without_call(call, CallState::None)
    };
    set_reply(copies, ended);
    let idle = Reply {
        serving: None,
        ..reply_of(ipc, copies, server)
    };
    set_reply(copies, idle);
    complete(
        waits, w_copies, queues, ledger, table, buffer, caller, outcome, now,
    )
}

/// The withdrawal of the context of the call that `server` serves: from the
/// server and, while a withdrawal finds a loan, from the server of the
/// delivered call in which the thread it withdrew waits. It gives the last
/// thread withdrawn, the only one that may be ready or running, or none when
/// the server has lost that context to the end of a call upstream.
fn withdraw(
    ipc: &Ipc,
    copies: &IpcCopies,
    waits: &Waits,
    w_copies: &WaitCopies,
    ledger: &mut Ledger,
    table: &mut ObjectTable<'_>,
    buffer: &mut WriteSet,
    server: ObjectRef,
) -> Result<Option<ObjectRef>, IpcError> {
    let mut current = server;
    let mut last = None;
    let mut loans = 0;
    while loans < MAX_LOAN_DEPTH {
        let withdrawn = ledger::withdraw(ledger, table, buffer, current);
        if !checks::withdrawn(withdrawn)? {
            return Ok(last);
        }
        last = Some(current);
        match live_of(ipc, copies, waits, w_copies, current) {
            Some(Live::Delivered(server)) => current = server,
            _ => return Ok(last),
        }
        loans += 1;
    }
    Ok(last)
}

/// The end of the receive of `thread` from the endpoint with `outcome`: the
/// endpoint without a receiver, the reply record of the thread without its two
/// slots, its wait completed, and the thread ready unless it is killed or
/// paused.
fn received(
    ipc: &Ipc,
    copies: &mut IpcCopies,
    waits: &Waits,
    w_copies: &mut WaitCopies,
    queues: &mut RunQueues,
    ledger: &Ledger,
    table: &mut ObjectTable<'_>,
    buffer: &mut WriteSet,
    thread: ObjectRef,
    endpoint: Endpoint,
    outcome: Outcome,
    now: u64,
) -> Result<(), IpcError> {
    let _ = buffer.stage(table, thread_key(thread.slot));
    let _ = buffer.stage(table, endpoint_key(endpoint.endpoint.slot));
    let left = Endpoint {
        receiver: None,
        ..endpoint
    };
    set_endpoint(copies, left);
    let idle = Reply {
        receive: None,
        ..reply_of(ipc, copies, thread)
    };
    set_reply(copies, idle);
    complete(
        waits, w_copies, queues, ledger, table, buffer, thread, outcome, now,
    )
}
