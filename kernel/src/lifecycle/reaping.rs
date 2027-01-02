//! The reap of a dead process, by a call of its owner or by a step of the destruction of
//! its owner.
//!
//! Feature: krepi.kernel.process-lifecycle
//!
//! Both make the same transaction: the holdings of the thread and the limits of the
//! process return to the owner, and the slots of the two are released. After the
//! write-back the process leaves the chain of its owner, and its rows are emptied. An
//! error leaves every state as it was.

// None of these functions has its body yet. The bodies take this line away.
#![allow(dead_code, unused_variables)]

use super::LifecycleError;
use crate::capabilities::{Handle, Tables};
use crate::context::Bounds;
use crate::ipc::{Codes, IpcCopies};
use crate::ledger::Ledger;
use crate::objects::{FaultPoint, ObjectRef, ObjectTable, WriteSet};
use crate::scheduler::RunQueues;
use crate::waits::WaitCopies;
use crate::{Buffers, CallTables, SlotTables};

/// The parties of a reap, as its checks have fixed them.
#[derive(Clone, Copy)]
pub(super) struct Reaping {
    /// The dead process.
    child: ObjectRef,
    /// Its thread.
    thread: ObjectRef,
    /// Its owner.
    owner: ObjectRef,
    /// The thread of its owner.
    owner_thread: ObjectRef,
    /// The link of the child of the owner before it.
    previous: u32,
    /// The link of the child of the owner after it.
    next: u32,
}

/// The body of [`super::reap`], with the fault-injection point `point` of its one
/// transaction.
pub(super) fn reap(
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
    caller: ObjectRef,
    process: Handle,
    now: u64,
    point: FaultPoint,
) -> Result<(), LifecycleError> {
    Err(LifecycleError::InvalidState)
}

/// The reap of the dead process `child` by its owner, the dying process of the slot `owner`.
/// Its caller has found both, so it looks for their threads alone. No dispatch runs on the
/// context of the owner any more, so none is charged.
pub(super) fn by_owner(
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
    child: ObjectRef,
    owner: u32,
    now: u64,
    point: FaultPoint,
) -> Result<(), LifecycleError> {
    Err(LifecycleError::InvalidState)
}

/// The parties of the reap of `child` by `owner`, or `InvalidState` when one of the two has
/// no thread. It writes nothing.
pub(super) fn parties(
    objects: &mut ObjectTable<'_>,
    slots: &SlotTables,
    child: ObjectRef,
    owner: ObjectRef,
) -> Result<Reaping, LifecycleError> {
    Err(LifecycleError::InvalidState)
}

/// The items of a reap, on the copies. With `requeues` it first charges the current
/// dispatch if that runs on the context of the thread of the owner. It stages at most 10
/// items, and at most 7 without `requeues`.
pub(super) fn stage_reap(
    objects: &mut ObjectTable<'_>,
    ledger: &mut Ledger,
    queues: &mut RunQueues,
    buffer: &mut WriteSet,
    reaping: Reaping,
    requeues: bool,
    now: u64,
) -> Result<(), LifecycleError> {
    Err(LifecycleError::InvalidState)
}
