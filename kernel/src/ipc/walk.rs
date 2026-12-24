//! The walk of the call graph that a call makes before its first write: the
//! edges from the bound thread of its endpoint, each from a thread with a live
//! call, queued or delivered, to the bound thread of the endpoint of that
//! call.
//!
//! Feature: krepi.kernel.ipc
//!
//! The walk is a loop of at most the thread capacity less one steps. Each step
//! resolves a thread and reads its records and the record of an endpoint, and
//! writes nothing.

use super::copies::{endpoint_of, reply_of, same};
use super::{CallState, Ipc, IpcCopies, IpcError};
use crate::objects::{Counts, ObjectError, ObjectKind, ObjectRef, ObjectTable, Pool, Slot};
use crate::waits::{WaitCopies, Waits};

/// The capacity of a pool, the sum of its counts: every slot is free,
/// allocated or retired.
pub(super) fn capacity(counts: Counts) -> u64 {
    counts.free + counts.allocated + counts.retired
}

/// The checks of the call graph for a call of `caller` to an endpoint whose
/// bound thread is `bound`: it is not the caller (`SelfCall`), and the walk
/// from it does not reach the caller (`Cycle`).
pub(super) fn check(
    ipc: &Ipc,
    copies: &IpcCopies,
    waits: &Waits,
    w_copies: &WaitCopies,
    table: &mut ObjectTable<'_>,
    caller: ObjectRef,
    bound: ObjectRef,
) -> Result<(), IpcError> {
    if same(bound, caller) {
        return Err(IpcError::SelfCall);
    }
    if reaches(ipc, copies, waits, w_copies, table, caller, bound) {
        Err(IpcError::Cycle)
    } else {
        Ok(())
    }
}

/// Whether the walk from the thread `bound` reaches `caller`. It ends at a
/// thread that is not live or has no live call.
fn reaches(
    ipc: &Ipc,
    copies: &IpcCopies,
    waits: &Waits,
    w_copies: &WaitCopies,
    table: &mut ObjectTable<'_>,
    caller: ObjectRef,
    bound: ObjectRef,
) -> bool {
    let threads = capacity(table.counts(Pool::Thread));
    let mut current = bound;
    let mut steps = 1;
    while steps < threads {
        if !is_live(table.resolve(current, ObjectKind::Thread)) {
            return false;
        }
        match edge(ipc, copies, waits, w_copies, current) {
            Some(bound) => {
                if same(bound, caller) {
                    return true;
                }
                current = bound;
            }
            None => return false,
        }
        steps += 1;
    }
    false
}

/// Whether a reference resolved.
fn is_live(resolved: Result<Slot, ObjectError>) -> bool {
    match resolved {
        Ok(_) => true,
        Err(_) => false,
    }
}

/// The bound thread of the endpoint of the live call of `thread`, or none
/// without a live call.
fn edge(
    ipc: &Ipc,
    copies: &IpcCopies,
    waits: &Waits,
    w_copies: &WaitCopies,
    thread: ObjectRef,
) -> Option<ObjectRef> {
    match reply_of(ipc, copies, thread).call {
        CallState::None => return None,
        _ => {}
    }
    match waits.waiting(w_copies, thread).source {
        Some(endpoint) => Some(endpoint_of(ipc, copies, endpoint).bound),
        None => None,
    }
}
