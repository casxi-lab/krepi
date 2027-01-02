//! The end of a write set of this module, and the two parts that several transactions
//! share: the thread that the end of a wait makes ready, and the signal of a death
//! notification.
//!
//! Feature: krepi.kernel.process-lifecycle
//!
//! Every transaction is a function of its own and ends its write set by one call of
//! [`conclude`], so the next one begins with an empty buffer and empty copies.

use super::{LifecycleError, errors};
use crate::capabilities::Tables;
use crate::context::Bounds;
use crate::ipc::{Codes, IpcCopies};
use crate::ledger::Ledger;
use crate::objects::{FaultPoint, ObjectRef, ObjectTable, WriteSet};
use crate::scheduler::{self, RunQueues};
use crate::waits::{self, SignalTarget, WaitCopies, WaitsError};
use crate::{Buffers, CallTables, SlotTables};

/// The end of the write set in progress, whose entries gave `made`: the write-back at
/// the fault-injection point `point` when they passed, and the discard otherwise and
/// after an error of the write-back. It gives the first error, after which nothing of
/// the write set is written.
pub(super) fn conclude(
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
    made: Result<(), LifecycleError>,
    point: FaultPoint,
) -> Result<(), LifecycleError> {
    let passed = errors::passed(made);
    let written = copies.finish(
        &mut calls.ipc,
        &mut calls.waits,
        w_copies,
        tables,
        queues,
        ledger,
        objects,
        &mut buffers.buffer,
        &mut buffers.audit,
        &mut slots.contexts,
        bounds,
        codes,
        passed,
        point,
    );
    match made {
        Ok(()) => errors::of_written(written),
        Err(error) => Err(error),
    }
}

/// The readiness, on the copies, of the thread that the end of a wait or of a pause
/// gives, if it gives one.
pub(super) fn woken(
    objects: &mut ObjectTable<'_>,
    ledger: &Ledger,
    queues: &mut RunQueues,
    buffer: &mut WriteSet,
    waiter: Result<Option<ObjectRef>, WaitsError>,
    now: u64,
) -> Result<(), LifecycleError> {
    match waiter {
        Ok(Some(thread)) => {
            match scheduler::enqueue(queues, ledger, objects, buffer, thread, now) {
                Ok(()) => Ok(()),
                Err(error) => Err(errors::of_scheduler(error)),
            }
        }
        Ok(None) => Ok(()),
        Err(error) => Err(errors::of_waits(error)),
    }
}

/// The signal of the live notification with the bits, and the readiness of the thread
/// that it completes, on the copies. It stages at most 13 items.
pub(super) fn stage_signal(
    objects: &mut ObjectTable<'_>,
    tables: &Tables,
    calls: &CallTables,
    ledger: &Ledger,
    queues: &mut RunQueues,
    buffer: &mut WriteSet,
    w_copies: &mut WaitCopies,
    notification: ObjectRef,
    bits: u64,
    now: u64,
) -> Result<(), LifecycleError> {
    let (waits, target) = (&calls.waits, SignalTarget::Reference(notification));
    let waiter = waits::signal(waits, w_copies, tables, objects, buffer, target, bits);
    woken(objects, ledger, queues, buffer, waiter, now)
}

/// The transaction of one death notification. Only that of `watch`, which is the first of
/// its call, has a fault-injection point.
pub(super) fn signal(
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
    notification: ObjectRef,
    bits: u64,
    now: u64,
    point: FaultPoint,
) -> Result<(), LifecycleError> {
    let buffer = &mut buffers.buffer;
    let made = stage_signal(
        objects,
        tables,
        calls,
        ledger,
        queues,
        buffer,
        w_copies,
        notification,
        bits,
        now,
    );
    conclude(
        objects, tables, slots, calls, ledger, queues, buffers, copies, w_copies, bounds, codes,
        made, point,
    )
}
