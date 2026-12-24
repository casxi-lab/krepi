//! The delivery of a call to its receiver: its checks, the installation of the
//! reply capability, the transfer, the loan and the two reply records; the
//! delivery of a call at once, when the receiver waits; and the calls that a
//! receive takes from the queue, each delivered or ended with the error of its
//! checks.
//!
//! Feature: krepi.kernel.ipc
//!
//! A receive takes at most as many calls as there are thread slots, in one
//! loop. Its deliveries fail only for a source whose object has been released
//! and for a loan that would be too deep.

use super::copies::{
    endpoint_key, endpoint_of, reply_at, reply_of, set_endpoint, set_reply, thread_key,
    without_call,
};
use super::waiting::{complete, suspend, unlink};
use super::{
    CallState, Codes, Endpoint, Ipc, IpcCopies, IpcError, Party, Receiver, Reply, checks, ending,
    transaction, transfers, walk,
};
use crate::capabilities::{EntryRef, Rights, Tables};
use crate::context::{Bounds, Context};
use crate::ledger::{self, Ledger};
use crate::objects::{Audit, FaultPoint, ObjectKind, ObjectRef, ObjectTable, Pool, WriteSet};
use crate::scheduler::{self, RunQueues};
use crate::waits::{self, DeliveryError, IpcWait, Outcome, VALUES, WaitCopies, Waits};

/// The receiver that waits on the endpoint, or none, also for a call that ends
/// at once.
pub(super) fn receiver_of(
    ipc: &Ipc,
    copies: &IpcCopies,
    endpoint: Endpoint,
    ended: Option<Outcome>,
) -> Option<Receiver> {
    match (ended, endpoint.receiver) {
        (None, Some(slot)) => reply_at(ipc, copies, slot).receive,
        _ => None,
    }
}

/// The check of the depth of the loan of a call that is delivered at once
/// (`LoanDepth`); nothing without a receiver that waits.
pub(super) fn loan_depth(
    ledger: &Ledger,
    table: &mut ObjectTable<'_>,
    caller: ObjectRef,
    receiver: Option<Receiver>,
) -> Result<(), IpcError> {
    match receiver {
        Some(_) => checks::lent(ledger::check_loan_depth(ledger, table, caller)),
        None => Ok(()),
    }
}

/// The checks of the delivery of the queued call of thread slot `slot` to a
/// receiver of the process `process`: those of the source of its transfer and
/// of the depth of its loan. They write nothing.
fn check(
    ipc: &Ipc,
    copies: &IpcCopies,
    tables: &Tables,
    ledger: &Ledger,
    table: &mut ObjectTable<'_>,
    buffer: &WriteSet,
    slot: u32,
    process: ObjectRef,
) -> Result<(), DeliveryError> {
    let call = reply_at(ipc, copies, slot);
    transfers::check_again(tables, table, buffer, process, call.transfer)?;
    match ledger::check_loan_depth(ledger, table, call.thread) {
        Ok(()) => Ok(()),
        Err(_) => Err(DeliveryError::LoanDepth),
    }
}

/// Whether a call in the queue of `endpoint` passes the checks of its delivery
/// to a receiver of the process `process`, so that a receive does not block.
pub(super) fn any_passes(
    ipc: &Ipc,
    copies: &IpcCopies,
    waits: &Waits,
    w_copies: &WaitCopies,
    tables: &Tables,
    ledger: &Ledger,
    table: &mut ObjectTable<'_>,
    buffer: &WriteSet,
    endpoint: ObjectRef,
    process: ObjectRef,
) -> bool {
    let threads = walk::capacity(table.counts(Pool::Thread));
    let mut current = endpoint_of(ipc, copies, endpoint).first;
    let mut calls = 0;
    while calls < threads {
        let slot = match current {
            Some(slot) => slot,
            None => return false,
        };
        match check(ipc, copies, tables, ledger, table, buffer, slot, process) {
            Ok(()) => return true,
            Err(_) => {}
        }
        current = waits.queue(w_copies, slot).next;
        calls += 1;
    }
    false
}

/// The delivery of the queued call that the reply record of `caller` holds to
/// the receiver: the reply capability in its reply slot, with the caller as
/// its object and the generation of the record; the transfer in its transfer
/// slot; the loan of the context of the caller; and the two reply records. It
/// gives the values of the results of the receive.
fn deliver(
    ipc: &Ipc,
    copies: &mut IpcCopies,
    tables: &mut Tables,
    ledger: &mut Ledger,
    table: &mut ObjectTable<'_>,
    buffer: &mut WriteSet,
    caller: ObjectRef,
    receiver: Receiver,
) -> Result<[u64; VALUES], IpcError> {
    let call = reply_of(ipc, copies, caller);
    let Party { thread, process } = receiver.party;
    let (slot, kind, rights) = (receiver.reply, ObjectKind::Reply, Rights::REPLY.0 as u64);
    let record = call.generation;
    let reply = tables.install(table, buffer, process, slot, kind, caller, rights, record);
    let reply = checks::filled(reply)?;
    let received = transfers::commit(tables, table, buffer, call.transfer, receiver)?;
    checks::lent(ledger::lend(ledger, table, buffer, caller, thread))?;
    let _ = buffer.stage(table, thread_key(caller.slot));
    let _ = buffer.stage(table, thread_key(thread.slot));
    set_reply(copies, without_call(call, CallState::Delivered));
    let serves = Reply {
        receive: None,
        serving: Some(caller.slot),
        ..reply_of(ipc, copies, thread)
    };
    set_reply(copies, serves);
    let message = call.message;
    Ok([reply, call.badge, message[0], message[1], received])
}

/// The write phase of a call that is delivered at once, whose reply record is
/// written as that of a queued call: the delivery; the end of the receive with
/// its results, and the receiver ready; and the caller blocked, waiting for
/// the reply, in a wait without the source of its transfer.
pub(super) fn at_once(
    ipc: &Ipc,
    copies: &mut IpcCopies,
    waits: &Waits,
    w_copies: &mut WaitCopies,
    tables: &mut Tables,
    queues: &mut RunQueues,
    ledger: &mut Ledger,
    table: &mut ObjectTable<'_>,
    buffer: &mut WriteSet,
    caller: ObjectRef,
    receiver: Receiver,
    endpoint: Endpoint,
    entry: EntryRef,
    deadline: u64,
    now: u64,
) -> Result<(), IpcError> {
    let values = deliver(ipc, copies, tables, ledger, table, buffer, caller, receiver)?;
    let (server, called) = (receiver.party.thread, endpoint.endpoint);
    let _ = buffer.stage(table, endpoint_key(called.slot));
    let left = Endpoint {
        receiver: None,
        ..endpoint
    };
    set_endpoint(copies, left);
    let outcome = Outcome::Success(values);
    complete(
        waits, w_copies, queues, ledger, table, buffer, server, outcome, now,
    )?;
    let kind = IpcWait::Call;
    suspend(
        waits, w_copies, queues, ledger, table, buffer, caller, kind, called, entry, None,
        deadline, now,
    )
}

/// The delivery of the queued call of thread slot `slot`, the first of the
/// queue of the endpoint, to the receiver, which runs: the caller out of the
/// queue, the delivery, the source of the transfer out of its wait, and the
/// dispatch of the receiver charged up to the loan.
fn take_first(
    ipc: &Ipc,
    copies: &mut IpcCopies,
    waits: &Waits,
    w_copies: &mut WaitCopies,
    tables: &mut Tables,
    queues: &mut RunQueues,
    ledger: &mut Ledger,
    table: &mut ObjectTable<'_>,
    buffer: &mut WriteSet,
    slot: u32,
    receiver: Receiver,
    endpoint: Endpoint,
    now: u64,
) -> Result<[u64; VALUES], IpcError> {
    let caller = reply_at(ipc, copies, slot).thread;
    unlink(copies, waits, w_copies, table, buffer, endpoint, slot);
    let values = deliver(ipc, copies, tables, ledger, table, buffer, caller, receiver)?;
    checks::waited(waits::deliver(waits, w_copies, table, buffer, caller))?;
    let server = receiver.party.thread;
    let charged = scheduler::requeue(queues, ledger, table, buffer, server, now);
    checks::scheduled(charged)?;
    Ok(values)
}

/// The calls that a receive takes from the queue of `endpoint`: it ends each
/// first call whose checks fail with their error, in a write set of its own
/// that it writes back with the results of the caller, and delivers the first
/// one whose checks pass, on the copies. It gives the values of the results of
/// the receive, or none once the queue is empty.
pub(super) fn take(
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
    receiver: Receiver,
    endpoint: ObjectRef,
    now: u64,
) -> Result<Option<[u64; VALUES]>, IpcError> {
    let threads = walk::capacity(table.counts(Pool::Thread));
    let process = receiver.party.process;
    let mut calls = 0;
    while calls < threads {
        let target = endpoint_of(ipc, copies, endpoint);
        let slot = match target.first {
            Some(slot) => slot,
            None => return Ok(None),
        };
        match check(ipc, copies, tables, ledger, table, buffer, slot, process) {
            Ok(()) => {
                let values = take_first(
                    ipc, copies, waits, w_copies, tables, queues, ledger, table, buffer, slot,
                    receiver, target, now,
                )?;
                return Ok(Some(values));
            }
            Err(error) => {
                let outcome = Outcome::Refused(error);
                ending::queued(
                    ipc, copies, waits, w_copies, queues, ledger, table, buffer, slot, target,
                    outcome, now,
                )?;
                let point = FaultPoint::NONE;
                transaction::write_back(
                    ipc, copies, waits, w_copies, tables, queues, ledger, table, buffer, audit,
                    contexts, bounds, codes, point,
                )?;
            }
        }
        calls += 1;
    }
    Ok(None)
}
