//! The end of a call by another outcome than its delivery: a queued call out
//! of its queue.
//!
//! Feature: krepi.kernel.ipc

use super::copies::{reply_at, set_reply, without_call};
use super::waiting::{complete, unlink};
use super::{CallState, Endpoint, Ipc, IpcCopies, IpcError};
use crate::ledger::Ledger;
use crate::objects::{ObjectTable, WriteSet};
use crate::scheduler::RunQueues;
use crate::waits::{Outcome, WaitCopies, Waits};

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
