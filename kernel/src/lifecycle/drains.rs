//! Phases 2, 3 and 4 of a destruction: the scans of a pool for the endpoints that the
//! process owns, for those of other processes that its thread is bound to, and for the
//! notifications that it owns, with the drain of each and the release of its own.
//!
//! Feature: krepi.kernel.process-lifecycle
//!
//! A step examines at most [`SCAN_BATCH`](super::SCAN_BATCH) slots from its cursor on and
//! stops at the first object of its phase. Once an endpoint or a notification that is to
//! be released is found drained, the waits on it end and its release follows, each in a
//! transaction of its own and in the same call. These have no fault-injection point, and
//! an error of one is the step [`Step::Failed`].

// None of these functions has its body yet. The bodies take this line away.
#![allow(dead_code, unused_variables)]

use super::{LifecycleError, Step};
use crate::capabilities::Tables;
use crate::context::Bounds;
use crate::ipc::{Codes, IpcCopies};
use crate::ledger::Ledger;
use crate::objects::{FaultPoint, ObjectRef, ObjectTable, Pool, WriteSet};
use crate::scheduler::RunQueues;
use crate::waits::{DrainTarget, WaitCopies};
use crate::{Buffers, CallTables, SlotTables};

/// A step of phase 2 from the endpoint slot `cursor` on: the first endpoint that the
/// process owns.
pub(super) fn endpoints(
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
    cursor: u32,
    now: u64,
    point: FaultPoint,
) -> Result<Step, LifecycleError> {
    Err(LifecycleError::InvalidState)
}

/// A step of phase 3 from the endpoint slot `cursor` on: the first endpoint of another
/// process that the thread of the process is bound to. It stays with its owner.
pub(super) fn bindings(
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
    cursor: u32,
    now: u64,
    point: FaultPoint,
) -> Result<Step, LifecycleError> {
    Err(LifecycleError::InvalidState)
}

/// A step of phase 4 from the notification slot `cursor` on: the first notification that
/// the process owns.
pub(super) fn notifications(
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
    cursor: u32,
    now: u64,
    point: FaultPoint,
) -> Result<Step, LifecycleError> {
    Err(LifecycleError::InvalidState)
}

/// One step of the drain of the endpoint, on the copies: the end of one call or receive on
/// it, with the slot of the process `process`, whose destruction drains it; or the thread
/// that the endpoint is bound to, without an item, when none remains. It stages at most 18
/// items.
pub(super) fn stage_drain(
    objects: &mut ObjectTable<'_>,
    calls: &CallTables,
    ledger: &mut Ledger,
    queues: &mut RunQueues,
    buffer: &mut WriteSet,
    copies: &mut IpcCopies,
    w_copies: &mut WaitCopies,
    process: ObjectRef,
    endpoint: ObjectRef,
    now: u64,
) -> Result<Option<ObjectRef>, LifecycleError> {
    Err(LifecycleError::InvalidState)
}

/// The end of one wait on the object that is to be released, and the readiness of its
/// thread, on the copies: whether there was such a wait. It stages at most 13 items.
pub(super) fn stage_wake(
    objects: &mut ObjectTable<'_>,
    calls: &CallTables,
    ledger: &Ledger,
    queues: &mut RunQueues,
    buffer: &mut WriteSet,
    w_copies: &mut WaitCopies,
    target: DrainTarget,
    now: u64,
) -> Result<bool, LifecycleError> {
    Err(LifecycleError::InvalidState)
}

/// The release of an endpoint or of a notification of the process, by its pool, with the
/// credit of its quota, on the copies. It stages three items.
pub(super) fn stage_release(
    objects: &mut ObjectTable<'_>,
    buffer: &mut WriteSet,
    process: ObjectRef,
    pool: Pool,
    object: ObjectRef,
) -> Result<(), LifecycleError> {
    Err(LifecycleError::InvalidState)
}
