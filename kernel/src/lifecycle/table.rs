//! Phase 5 of a destruction: the teardown of the capability table of the process.
//!
//! Feature: krepi.kernel.process-lifecycle
//!
//! A step deletes the capabilities of a few slots, with the end of the call of each live
//! reply among them. Where it meets the target of a pending revocation, it makes one step
//! of that revocation in its place, with the end of the pauses at the capabilities that
//! this removes.

// None of these functions has its body yet. The bodies take this line away.
#![allow(dead_code, unused_variables)]

use super::{LifecycleError, Step};
use crate::capabilities::{Tables, TeardownResult};
use crate::context::Bounds;
use crate::ipc::{Codes, IpcCopies};
use crate::ledger::Ledger;
use crate::objects::{FaultPoint, ObjectRef, ObjectTable, WriteSet};
use crate::scheduler::RunQueues;
use crate::waits::WaitCopies;
use crate::{Buffers, CallTables, SlotTables, THREADS};

/// A step of phase 5 from the slot `next` of the capability table of the process on.
pub(super) fn teardown(
    objects: &mut ObjectTable<'_>,
    tables: &mut Tables,
    slots: &mut SlotTables,
    calls: &mut CallTables,
    ledger: &mut Ledger,
    queues: &mut RunQueues,
    buffers: &mut Buffers,
    copies: &mut IpcCopies,
    w_copies: &mut WaitCopies,
    bounds: &Bounds,
    codes: &Codes,
    process: ObjectRef,
    next: u64,
    now: u64,
    point: FaultPoint,
) -> Result<Step, LifecycleError> {
    Err(LifecycleError::InvalidState)
}

/// The items of a step of the teardown, on the copies: those of the step, the slot of the
/// process, and those of the calls or of the pauses that end with what it removes. It gives
/// the progress of the teardown. It stages at most 54 items, and at most 46 in a step of a
/// revocation.
pub(super) fn stage_teardown(
    objects: &mut ObjectTable<'_>,
    tables: &mut Tables,
    processes: &[Option<ObjectRef>; THREADS],
    calls: &CallTables,
    ledger: &mut Ledger,
    queues: &mut RunQueues,
    buffer: &mut WriteSet,
    copies: &mut IpcCopies,
    w_copies: &mut WaitCopies,
    process: ObjectRef,
    next: u64,
    now: u64,
) -> Result<TeardownResult, LifecycleError> {
    Err(LifecycleError::InvalidState)
}
