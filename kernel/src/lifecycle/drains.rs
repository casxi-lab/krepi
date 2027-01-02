//! Phases 2, 3 and 4 of a destruction: the scans of a pool for the endpoints that the
//! process owns, for those of other processes that its thread is bound to, and for the
//! notifications that it owns, with the drain of each and the release of its own.
//!
//! Feature: krepi.kernel.process-lifecycle
//!
//! A step examines at most [`SCAN_BATCH`] slots from its cursor on and stops at the first
//! object of its phase. Once an endpoint or a notification that is to be released is found
//! drained, the waits on it end and its release follows, each in a transaction of its own
//! and in the same call. These have no fault-injection point, and an error of one is the
//! step [`Step::Failed`].

use super::{LifecycleError, Phase, SCAN_BATCH, Step, destruction, errors, records, transaction};
use crate::capabilities::Tables;
use crate::context::Bounds;
use crate::ipc::{self, Codes, DrainResult, IpcCopies};
use crate::ledger::Ledger;
use crate::objects::{
    AllocClass, FaultPoint, ObjectKind, ObjectOwner, ObjectRef, ObjectTable, Occupant, Pool,
    QuotaItem, WriteKey, WriteSet,
};
use crate::scheduler::RunQueues;
use crate::waits::{self, DrainTarget, WaitCopies};
use crate::{Buffers, CallTables, SlotTables, THREADS, capacity, names, thread_of};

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
    let (pool, slot, own) = (Pool::Endpoint, process.slot, true);
    let (stop, last) = window(cursor, capacity(objects.counts(pool)));
    match find(objects, calls, copies, pool, process, None, cursor, stop) {
        Some(endpoint) => drain_endpoint(
            objects, tables, slots, calls, ledger, queues, buffers, copies, w_copies, bounds,
            codes, process, endpoint, own, now, point,
        ),
        None => {
            let next = scanned(last, Phase::Endpoints(stop), Phase::Bindings(0));
            destruction::advance(objects, &mut slots.records, buffers, slot, next, point)?;
            Ok(Step::Again)
        }
    }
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
    let (pool, slot, own) = (Pool::Endpoint, process.slot, false);
    // Without a thread the slot is beyond the pool.
    let index = thread_of(&slots.processes, process) as u32;
    let thread = match objects.occupant(Pool::Thread, index) {
        Some(Occupant { reference, .. }) => Some(reference),
        None => return Err(LifecycleError::InvalidState),
    };
    let (stop, last) = window(cursor, capacity(objects.counts(pool)));
    match find(objects, calls, copies, pool, process, thread, cursor, stop) {
        Some(endpoint) => drain_endpoint(
            objects, tables, slots, calls, ledger, queues, buffers, copies, w_copies, bounds,
            codes, process, endpoint, own, now, point,
        ),
        None => {
            let next = scanned(last, Phase::Bindings(stop), Phase::Notifications(0));
            destruction::advance(objects, &mut slots.records, buffers, slot, next, point)?;
            Ok(Step::Again)
        }
    }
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
    let (pool, slot) = (Pool::Notification, process.slot);
    let (stop, last) = window(cursor, capacity(objects.counts(pool)));
    match find(objects, calls, copies, pool, process, None, cursor, stop) {
        Some(object) => {
            let target = DrainTarget::Notification(object);
            let next = Phase::Notifications(object.slot + 1);
            Ok(wake_and_release(
                objects, tables, slots, calls, ledger, queues, buffers, copies, w_copies, bounds,
                codes, process, pool, object, target, next, now,
            ))
        }
        None => {
            let next = scanned(last, Phase::Notifications(stop), Phase::Table(0));
            destruction::advance(objects, &mut slots.records, buffers, slot, next, point)?;
            Ok(Step::Again)
        }
    }
}

/// The end of the slots that a step examines from its cursor on, and whether it is that of
/// the pool.
fn window(cursor: u32, capacity: u64) -> (u32, bool) {
    let stop = cursor as u64 + SCAN_BATCH;
    if stop < capacity {
        (stop as u32, false)
    } else {
        (capacity as u32, true)
    }
}

/// The phase after a step that finds nothing: `here`, with the cursor behind the slots that
/// it has examined, or `next` once they reach the end of the pool.
fn scanned(last: bool, here: Phase, next: Phase) -> Phase {
    if last { next } else { here }
}

/// The first object of the phase among the slots from `cursor` up to `stop` of the pool.
fn find(
    objects: &mut ObjectTable<'_>,
    calls: &CallTables,
    copies: &IpcCopies,
    pool: Pool,
    process: ObjectRef,
    thread: Option<ObjectRef>,
    cursor: u32,
    stop: u32,
) -> Option<ObjectRef> {
    let mut slot = cursor;
    while slot < stop {
        let found = sought(calls, copies, objects.occupant(pool, slot), process, thread);
        match found {
            Some(_) => return found,
            None => slot += 1,
        }
    }
    None
}

/// The object in a slot if it is one of the phase: one that the process owns or, in phase 3,
/// which gives `thread`, an endpoint that it does not own and that is bound to the thread.
fn sought(
    calls: &CallTables,
    copies: &IpcCopies,
    occupant: Option<Occupant>,
    process: ObjectRef,
    thread: Option<ObjectRef>,
) -> Option<ObjectRef> {
    let (object, own) = match occupant {
        Some(Occupant { reference, owner }) => match owner {
            ObjectOwner::Process(owner) => (reference, names(Some(owner), process)),
            ObjectOwner::Kernel => (reference, false),
        },
        None => return None,
    };
    match thread {
        Some(thread) => {
            let bound = ipc::bound_thread(&calls.ipc, copies, object);
            if !own && names(Some(bound), thread) {
                Some(object)
            } else {
                None
            }
        }
        None => {
            if own {
                Some(object)
            } else {
                None
            }
        }
    }
}

/// The step at an endpoint on which its scan has stopped: the transaction that ends one call
/// or receive on it, after which the cursor stays there. When none remains, an endpoint of
/// the process, for which `own` is set, is released, and the cursor passes any other one.
fn drain_endpoint(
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
    endpoint: ObjectRef,
    own: bool,
    now: u64,
    point: FaultPoint,
) -> Result<Step, LifecycleError> {
    let (slot, buffer) = (endpoint.slot, &mut buffers.buffer);
    let drained = stage_drain(
        objects, calls, ledger, queues, buffer, copies, w_copies, process, endpoint, now,
    );
    let made = match drained {
        Ok(_) => Ok(()),
        Err(error) => Err(error),
    };
    match (drained, own) {
        (Ok(Some(thread)), true) => {
            let (pool, next) = (Pool::Endpoint, Phase::Endpoints(slot + 1));
            let target = DrainTarget::Endpoint(endpoint, thread);
            Ok(wake_and_release(
                objects, tables, slots, calls, ledger, queues, buffers, copies, w_copies, bounds,
                codes, process, pool, endpoint, target, next, now,
            ))
        }
        (Ok(Some(_)), false) => {
            let (records, next) = (&mut slots.records, Phase::Bindings(slot + 1));
            destruction::advance(objects, records, buffers, process.slot, next, point)?;
            Ok(Step::Again)
        }
        (Ok(None), _) | (Err(_), _) => {
            transaction::conclude(
                objects, tables, slots, calls, ledger, queues, buffers, copies, w_copies, bounds,
                codes, made, point,
            )?;
            let here = if own {
                Phase::Endpoints(slot)
            } else {
                Phase::Bindings(slot)
            };
            records::set_phase(&mut slots.records, process.slot, here);
            Ok(Step::Again)
        }
    }
}

/// The end of the waits on an object of the process, an endpoint without a call or a
/// notification, and then its release. An error of either is the step [`Step::Failed`].
fn wake_and_release(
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
    pool: Pool,
    object: ObjectRef,
    target: DrainTarget,
    next: Phase,
    now: u64,
) -> Step {
    let woken = wake_all(
        objects, tables, slots, calls, ledger, queues, buffers, copies, w_copies, bounds, codes,
        target, now,
    );
    let released = match woken {
        Ok(()) => release_owned(
            objects, tables, slots, calls, ledger, queues, buffers, copies, w_copies, bounds,
            codes, process, pool, object, next,
        ),
        Err(error) => Err(error),
    };
    match released {
        Ok(()) => Step::Again,
        Err(error) => Step::Failed(error),
    }
}

/// The end of every wait on the object, each in a transaction of its own. Each turn but the
/// last ends the wait of one thread, so a turn beyond the threads is an error.
fn wake_all(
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
    target: DrainTarget,
    now: u64,
) -> Result<(), LifecycleError> {
    let mut woken = 0;
    while woken <= THREADS {
        let more = wake_one(
            objects, tables, slots, calls, ledger, queues, buffers, copies, w_copies, bounds,
            codes, target, now,
        )?;
        if !more {
            return Ok(());
        }
        woken += 1;
    }
    Err(LifecycleError::InvalidState)
}

/// The transaction that ends one wait on the object: whether there was one.
fn wake_one(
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
    target: DrainTarget,
    now: u64,
) -> Result<bool, LifecycleError> {
    let (buffer, none) = (&mut buffers.buffer, FaultPoint::NONE);
    let woke = stage_wake(
        objects, calls, ledger, queues, buffer, w_copies, target, now,
    );
    let made = match woke {
        Ok(_) => Ok(()),
        Err(error) => Err(error),
    };
    transaction::conclude(
        objects, tables, slots, calls, ledger, queues, buffers, copies, w_copies, bounds, codes,
        made, none,
    )?;
    woke
}

/// The transaction that releases the object, after which the phase is `next`.
fn release_owned(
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
    pool: Pool,
    object: ObjectRef,
    next: Phase,
) -> Result<(), LifecycleError> {
    let (buffer, none) = (&mut buffers.buffer, FaultPoint::NONE);
    let made = stage_release(objects, buffer, process, pool, object);
    transaction::conclude(
        objects, tables, slots, calls, ledger, queues, buffers, copies, w_copies, bounds, codes,
        made, none,
    )?;
    records::set_phase(&mut slots.records, process.slot, next);
    Ok(())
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
    let (ipc, waits) = (&calls.ipc, &calls.waits);
    let drained = ipc::drain_step(
        ipc, copies, waits, w_copies, queues, ledger, objects, buffer, endpoint, now,
    );
    match drained {
        Ok(DrainResult::More) => {
            let key = WriteKey::Slot(Pool::Process, process.slot);
            errors::staged(buffer.stage(objects, key))?;
            Ok(None)
        }
        Ok(DrainResult::Drained(thread)) => Ok(Some(thread)),
        Err(error) => Err(errors::of_ipc(error)),
    }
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
    let waiter = waits::drain(&calls.waits, w_copies, objects, buffer, target);
    transaction::woken(objects, ledger, queues, buffer, waiter, now)?;
    match waiter {
        Ok(Some(_)) => Ok(true),
        Ok(None) => Ok(false),
        Err(error) => Err(errors::of_waits(error)),
    }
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
    let (kind, item) = match pool {
        Pool::Endpoint => (ObjectKind::Endpoint, QuotaItem::Endpoints),
        Pool::Notification => (ObjectKind::Notification, QuotaItem::Notifications),
        // No phase releases an object of another pool.
        Pool::Process | Pool::Thread | Pool::DeviceDirectory | Pool::DeviceGrant => {
            return Err(LifecycleError::InvalidState);
        }
    };
    let own = WriteKey::Slot(Pool::Process, process.slot);
    errors::staged(buffer.stage(objects, WriteKey::Slot(pool, object.slot)))?;
    errors::staged(buffer.stage(objects, WriteKey::Counts(pool)))?;
    errors::staged(buffer.stage(objects, own))?;
    let mut record = match buffer.record(own) {
        Some(record) => record,
        None => return Err(LifecycleError::InvalidState),
    };
    errors::staged(record.credit(item, 1, AllocClass::Ordinary))?;
    errors::staged(buffer.set_record(own, record))?;
    errors::staged(objects.release(buffer, object, kind))
}
