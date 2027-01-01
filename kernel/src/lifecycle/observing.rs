//! What others learn of a process: the bodies of `query` and `watch`.
//!
//! Feature: krepi.kernel.process-lifecycle
//!
//! `query` writes nothing. `watch` makes one transaction: that of the registration with
//! an alive process, or that of the death notification of one that has left Alive.

use super::records::{self, Standing};
use super::{
    LifecycleError, Reason, Record, Registration, State, Status, WATCH_SLOTS, errors, faults,
    transaction,
};
use crate::capabilities::{Handle, Rights, Tables};
use crate::context::Bounds;
use crate::ipc::{Codes, IpcCopies};
use crate::ledger::{self, Ledger};
use crate::objects::{
    FaultPoint, ObjectError, ObjectKind, ObjectOwner, ObjectRef, ObjectTable, Occupant, Pool, Slot,
    SlotState, WriteKey,
};
use crate::scheduler::RunQueues;
use crate::waits::WaitCopies;
use crate::{Buffers, CallTables, PROCESSES, SlotTables, names, thread_of};

/// The largest selector, that of the fault record. The other one is 0.
const SELECTOR_MAX: u64 = 1;

/// What the checks of `watch` have fixed.
enum Watched {
    /// The target is alive: its slot, the position of the registration and what the
    /// position then holds.
    Register(u32, usize, Registration),
    /// It has left Alive: the notification to signal.
    Signal(ObjectRef),
}

/// The body of [`super::query`].
pub(super) fn query(
    objects: &mut ObjectTable<'_>,
    tables: &Tables,
    slots: &SlotTables,
    ledger: &Ledger,
    caller: ObjectRef,
    process: Handle,
    selector: u64,
) -> Result<Status, LifecycleError> {
    if selector > SELECTOR_MAX {
        return Err(LifecycleError::InvalidSelector);
    }
    let (kind, rights) = (ObjectKind::Process, Rights::OBSERVE);
    let target = errors::found(tables.lookup(objects, caller, process, kind, rights))?;
    if selector == 0 {
        let cpu = cpu_time(objects, slots, ledger, target)?;
        Ok(state_status(&slots.records, target.slot, cpu))
    } else {
        Ok(fault_status(&slots.records, target.slot))
    }
}

/// The CPU time of the thread of the process, or `InvalidState` without one, although
/// every process has a thread until its reap.
fn cpu_time(
    objects: &mut ObjectTable<'_>,
    slots: &SlotTables,
    ledger: &Ledger,
    process: ObjectRef,
) -> Result<u64, LifecycleError> {
    // Without a thread the slot is beyond the pool.
    let slot = thread_of(&slots.processes, process) as u32;
    match objects.occupant(Pool::Thread, slot) {
        Some(Occupant { reference, .. }) => match ledger::cpu_time(ledger, objects, reference) {
            Ok(cpu) => Ok(cpu),
            Err(error) => Err(errors::of_ledger(error)),
        },
        None => Err(LifecycleError::InvalidState),
    }
}

/// The results of the selector 0 for the process slot.
fn state_status(records: &[Record; PROCESSES], slot: u32, cpu: u64) -> Status {
    let index = slot as usize;
    let (state, reason, code) = if index < PROCESSES {
        (
            records[index].state,
            records[index].reason,
            records[index].code,
        )
    } else {
        (State::Dead, Reason::None, 0)
    };
    Status::State {
        state: state_value(state),
        reason: reason_value(reason),
        code: code as u64,
        cpu,
    }
}

/// The value of a state in the results.
fn state_value(state: State) -> u64 {
    match state {
        State::Alive => 0,
        State::Dying => 1,
        State::Dead => 2,
    }
}

/// The value of a reason in the results.
fn reason_value(reason: Reason) -> u64 {
    match reason {
        Reason::None => 0,
        Reason::Exited => 1,
        Reason::Killed => 2,
        Reason::Faulted => 3,
    }
}

/// The results of the selector 1 for the process slot.
fn fault_status(records: &[Record; PROCESSES], slot: u32) -> Status {
    let index = slot as usize;
    let fault = if index < PROCESSES {
        records[index].fault
    } else {
        faults::NO_FAULT
    };
    Status::Fault {
        cause: fault.cause as u64,
        flags: fault.flags as u64,
        ec: fault.ec as u64,
        address: fault.address,
    }
}

/// The body of [`super::watch`], with the fault-injection point `point` of its one
/// transaction.
pub(super) fn watch(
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
    notification: Handle,
    bits: u64,
    now: u64,
    point: FaultPoint,
) -> Result<(), LifecycleError> {
    match watched(objects, tables, slots, caller, process, notification, bits)? {
        Watched::Register(slot, position, watch) => register(
            objects, tables, slots, calls, ledger, queues, buffers, copies, w_copies, bounds,
            codes, slot, position, watch, point,
        ),
        Watched::Signal(target) => transaction::signal(
            objects, tables, slots, calls, ledger, queues, buffers, copies, w_copies, bounds,
            codes, target, bits, now, point,
        ),
    }
}

/// The checks of `watch` in their order: the bits, the two lookups and, for an alive
/// target, a position. They write nothing.
fn watched(
    objects: &mut ObjectTable<'_>,
    tables: &Tables,
    slots: &SlotTables,
    caller: ObjectRef,
    process: Handle,
    notification: Handle,
    bits: u64,
) -> Result<Watched, LifecycleError> {
    if bits == 0 {
        return Err(LifecycleError::InvalidBits);
    }
    let (kind, rights) = (ObjectKind::Process, Rights::OBSERVE);
    let first = tables.lookup(objects, caller, process, kind, rights);
    let (kind, rights) = (ObjectKind::Notification, Rights::SIGNAL);
    let second = tables.lookup(objects, caller, notification, kind, rights);
    let (target, notification) = errors::found_both(first, second)?;
    let resolved = objects.resolve(target, ObjectKind::Process);
    match records::standing(&slots.records, target.slot, resolved) {
        Standing::Root | Standing::Alive => {
            let held = records::watches(&slots.records, target.slot);
            let free = lapsed(objects, held);
            let watch = Registration { notification, bits };
            let (position, watch) = placed(held, free, watch, owns(resolved, caller))?;
            Ok(Watched::Register(target.slot, position, watch))
        }
        Standing::Dying | Standing::Dead => Ok(Watched::Signal(notification)),
        // The lookup has just found the process live.
        Standing::Absent => Err(LifecycleError::InvalidState),
    }
}

/// Whether the process `caller` owns the process of the slot.
fn owns(resolved: Result<Slot, ObjectError>, caller: ObjectRef) -> bool {
    match resolved {
        Ok(Slot { state, .. }) => match state {
            SlotState::Allocated(ObjectOwner::Process(owner)) => names(Some(owner), caller),
            SlotState::Allocated(ObjectOwner::Kernel) | SlotState::Free | SlotState::Retired => {
                false
            }
        },
        Err(_) => false,
    }
}

/// Whether each position is free: the reference that it holds does not resolve. No pool
/// has the number 0 of a position without a registration, and a released notification is
/// no longer live. The function takes the table by `&`, so it has no branch.
fn lapsed(objects: &ObjectTable<'_>, held: [Registration; WATCH_SLOTS]) -> [bool; WATCH_SLOTS] {
    let kind = ObjectKind::Notification;
    [
        is_gone(objects.resolve(held[0].notification, kind)),
        is_gone(objects.resolve(held[1].notification, kind)),
        is_gone(objects.resolve(held[2].notification, kind)),
        is_gone(objects.resolve(held[3].notification, kind)),
    ]
}

/// Whether a reference has not resolved.
fn is_gone(resolved: Result<Slot, ObjectError>) -> bool {
    match resolved {
        Ok(_) => false,
        Err(_) => true,
    }
}

/// The position for the registration `watch`, with what the position then holds: the one
/// that holds the same notification, with the bits joined; otherwise position 0, for the
/// owner alone, or the lowest of the others, when it is free; `WatchCapacity` without
/// one.
fn placed(
    held: [Registration; WATCH_SLOTS],
    free: [bool; WATCH_SLOTS],
    watch: Registration,
    by_owner: bool,
) -> Result<(usize, Registration), LifecycleError> {
    let position = held_at(held, watch.notification);
    if position < WATCH_SLOTS {
        let bits = held[position].bits | watch.bits;
        Ok((position, Registration { bits, ..watch }))
    } else if by_owner && free[0] {
        Ok((0, watch))
    } else if free[1] {
        Ok((1, watch))
    } else if free[2] {
        Ok((2, watch))
    } else if free[3] {
        Ok((3, watch))
    } else {
        Err(LifecycleError::WatchCapacity)
    }
}

/// The position of the registration that holds the notification, or [`WATCH_SLOTS`].
fn held_at(held: [Registration; WATCH_SLOTS], notification: ObjectRef) -> usize {
    let mut index = 0;
    while index < WATCH_SLOTS {
        if names(Some(held[index].notification), notification) {
            return index;
        }
        index += 1;
    }
    WATCH_SLOTS
}

/// The transaction of a registration: the slot of the process, its one item, and after
/// the write-back the position of the record.
fn register(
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
    slot: u32,
    position: usize,
    watch: Registration,
    point: FaultPoint,
) -> Result<(), LifecycleError> {
    let key = WriteKey::Slot(Pool::Process, slot);
    let made = errors::staged(buffers.buffer.stage(objects, key));
    transaction::conclude(
        objects, tables, slots, calls, ledger, queues, buffers, copies, w_copies, bounds, codes,
        made, point,
    )?;
    records::register(&mut slots.records, slot, position, watch);
    Ok(())
}
