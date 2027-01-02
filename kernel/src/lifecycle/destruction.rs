//! The steps of a destruction: the descent from the target of a kill to the working
//! process, the choice of its phase, phases 1 and 8, and the acknowledgement of a plan.
//!
//! Feature: krepi.kernel.process-lifecycle
//!
//! The working process is the target or, while that is dying in phase 7, the process at
//! which the descent along the first children stops. A step does one thing for it: the
//! next step of its phase, phase 0 when it is alive, or its reap when it is dead. Each
//! transaction writes the record of the process after its write-back, so an error of the
//! first one leaves every state as it was. An error of a later one, which no contract
//! allows, is the step [`Step::Failed`]; so is one of an acknowledgement that advances the
//! process, since its plan has been executed.

use super::{
    LifecycleError, NO_PROCESS, Phase, Record, State, Step, drains, errors, leaving, memory,
    reaping, records, table,
};
use crate::address_space::{Asids, TablePool};
use crate::capabilities::Tables;
use crate::context::Bounds;
use crate::ipc::{Codes, IpcCopies};
use crate::ledger::Ledger;
use crate::objects::{
    FaultPoint, ObjectError, ObjectKind, ObjectRef, ObjectTable, Occupant, Pool, Slot, WriteKey,
};
use crate::scheduler::RunQueues;
use crate::vm;
use crate::waits::WaitCopies;
use crate::{Buffers, CallTables, PROCESSES, Segments, SlotTables};

/// What a step takes for the address space and the frames of the working process. It is
/// moved into the step, which takes it apart.
pub(super) struct Spaces<'r, 'a> {
    /// The ASIDs.
    pub(super) asids: &'r mut Asids,
    /// The page pool.
    pub(super) frames: &'r mut vm::Pool<'a>,
    /// The storage of the lower tables.
    pub(super) segments: Segments<'r>,
}

/// Where a descent stops.
#[derive(Clone, Copy)]
struct Reached {
    /// The slot of the working process.
    process: u32,
    /// The slot of the process before it on the path, its owner, or none for the target.
    above: Option<u32>,
}

/// One step of the destruction of `target`, a live process that is dying, as its callers
/// have checked. `point` is the fault-injection point of its first transaction, if that has
/// one.
pub(super) fn step(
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
    memory: Spaces<'_, '_>,
    target: ObjectRef,
    now: u64,
    point: FaultPoint,
) -> Result<Step, LifecycleError> {
    let Spaces {
        asids,
        frames,
        segments,
    } = memory;
    let Reached { process, above } = descend(&slots.records, target.slot)?;
    let process = reference(objects.occupant(Pool::Process, process))?;
    work(
        objects, tables, slots, calls, ledger, queues, buffers, copies, w_copies, bounds, codes,
        asids, frames, segments, process, above, now, point,
    )
}

/// What a step does for the working process, by its state: the next step of its phase;
/// for an alive child of `above` phase 0, as by a kill; for a dead one its reap by `above`.
fn work(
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
    asids: &mut Asids,
    frames: &mut vm::Pool<'_>,
    segments: Segments<'_>,
    process: ObjectRef,
    above: Option<u32>,
    now: u64,
    point: FaultPoint,
) -> Result<Step, LifecycleError> {
    match (records::state_of(&slots.records, process.slot), above) {
        (State::Dying, _) => phase_step(
            objects, tables, slots, calls, ledger, queues, buffers, copies, w_copies, bounds,
            codes, asids, frames, segments, process, above, now, point,
        ),
        (State::Alive, Some(_)) => {
            let leaver = leaving::leaver(objects, slots, queues, process)?;
            leaving::killed(
                objects, tables, slots, calls, ledger, queues, buffers, copies, w_copies, bounds,
                codes, leaver, now, point,
            )
        }
        (State::Dead, Some(owner)) => {
            reaping::by_owner(
                objects, tables, slots, calls, ledger, queues, buffers, copies, w_copies, bounds,
                codes, process, owner, now, point,
            )?;
            Ok(Step::Again)
        }
        // The callers have found the target dying.
        (State::Alive | State::Dead, None) => Err(LifecycleError::InvalidState),
    }
}

/// The next step of the dying working process, by its phase, in one call. No operation gives
/// a process a device grant, so phase 1 drains none. In phase 7 the process has no child, or
/// the descent would have gone on, so phase 8 follows.
fn phase_step(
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
    asids: &mut Asids,
    frames: &mut vm::Pool<'_>,
    segments: Segments<'_>,
    process: ObjectRef,
    above: Option<u32>,
    now: u64,
    point: FaultPoint,
) -> Result<Step, LifecycleError> {
    let slot = process.slot;
    match records::phase_of(&slots.records, slot) {
        Some(Phase::Devices) => {
            let next = Phase::Endpoints(0);
            advance(objects, &mut slots.records, buffers, slot, next, point)?;
            Ok(Step::Again)
        }
        Some(Phase::Endpoints(cursor)) => drains::endpoints(
            objects, tables, slots, calls, ledger, queues, buffers, copies, w_copies, bounds,
            codes, process, cursor, now, point,
        ),
        Some(Phase::Bindings(cursor)) => drains::bindings(
            objects, tables, slots, calls, ledger, queues, buffers, copies, w_copies, bounds,
            codes, process, cursor, now, point,
        ),
        Some(Phase::Notifications(cursor)) => drains::notifications(
            objects, tables, slots, calls, ledger, queues, buffers, copies, w_copies, bounds,
            codes, process, cursor, now, point,
        ),
        Some(Phase::Table(next)) => table::teardown(
            objects, tables, slots, calls, ledger, queues, buffers, copies, w_copies, bounds,
            codes, process, next, now, point,
        ),
        Some(Phase::Asid(false)) => {
            memory::asid(objects, slots, queues, buffers, asids, process, point)
        }
        Some(Phase::Tables(false)) => {
            memory::lower_tables(objects, slots, buffers, segments, process, point)
        }
        Some(Phase::Frames) => memory::frames(objects, slots, buffers, frames, process),
        Some(Phase::Release) => {
            memory::release_asid(objects, slots, buffers, asids, process, point)
        }
        Some(Phase::Children) => complete(objects, slots, buffers, slot, above, point),
        // The plan of 6a or of 6b is in flight.
        Some(Phase::Asid(true) | Phase::Tables(true)) => Err(LifecycleError::InvalidState),
        Some(Phase::None) | None => Err(LifecycleError::InvalidState),
    }
}

/// Phase 8: the process of the slot is dead after the write-back. That ends the kill of the
/// target, which has no process above it.
fn complete(
    objects: &mut ObjectTable<'_>,
    slots: &mut SlotTables,
    buffers: &mut Buffers,
    slot: u32,
    above: Option<u32>,
    point: FaultPoint,
) -> Result<Step, LifecycleError> {
    write_slot(objects, buffers, slot, point)?;
    records::dead(&mut slots.records, slot);
    match above {
        Some(_) => Ok(Step::Again),
        None => Ok(Step::Done),
    }
}

/// The descent from the process slot `target` to the working process: to the first child, as
/// long as the process reached is dying in phase 7 and has one. It passes at most
/// [`PROCESSES`] slots and gives `InvalidState` beyond them, although no chain of children
/// comes back to a process above it.
fn descend(records: &[Record; PROCESSES], target: u32) -> Result<Reached, LifecycleError> {
    let mut reached = Reached {
        process: target,
        above: None,
    };
    let mut passed = 0;
    while passed < PROCESSES {
        let child = below(records, reached.process);
        if child == NO_PROCESS {
            return Ok(reached);
        }
        reached = Reached {
            process: child - 1,
            above: Some(reached.process),
        };
        passed += 1;
    }
    Err(LifecycleError::InvalidState)
}

/// The link of the child that a descent takes at the process slot: the first one, while the
/// process is dying in phase 7.
fn below(records: &[Record; PROCESSES], slot: u32) -> u32 {
    match records::phase_of(records, slot) {
        // The slot of a phase is not beyond the records.
        Some(Phase::Children) => records[slot as usize].first_child,
        Some(_) | None => NO_PROCESS,
    }
}

/// The reference of the process that a slot holds, or `InvalidState` without one.
fn reference(occupant: Option<Occupant>) -> Result<ObjectRef, LifecycleError> {
    match occupant {
        Some(Occupant { reference, .. }) => Ok(reference),
        None => Err(LifecycleError::InvalidState),
    }
}

/// The body of [`super::destroy_step`], with the fault-injection point `point` of
/// [`step`].
pub(super) fn destroy_step(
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
    memory: Spaces<'_, '_>,
    target: ObjectRef,
    now: u64,
    point: FaultPoint,
) -> Result<Step, LifecycleError> {
    let resolved = objects.resolve(target, ObjectKind::Process);
    check(&slots.records, target.slot, resolved)?;
    step(
        objects, tables, slots, calls, ledger, queues, buffers, copies, w_copies, bounds, codes,
        memory, target, now, point,
    )
}

/// The checks of the target of `destroy_step` and `acknowledge`, `resolved` being the slot
/// that its reference resolves to: that it is live (`WrongPool`, `StaleReference`), and that
/// it is dying (`InvalidState`).
fn check(
    records: &[Record; PROCESSES],
    slot: u32,
    resolved: Result<Slot, ObjectError>,
) -> Result<(), LifecycleError> {
    match resolved {
        Ok(_) => match records::state_of(records, slot) {
            State::Dying => Ok(()),
            State::Alive | State::Dead => Err(LifecycleError::InvalidState),
        },
        Err(error) => Err(errors::of_resolve(error)),
    }
}

/// The body of [`super::acknowledge`]. `rows` holds `count` region rows for each process
/// slot, and `pool` gives the physical base of each segment.
pub(super) fn acknowledge(
    objects: &mut ObjectTable<'_>,
    slots: &mut SlotTables,
    buffers: &mut Buffers,
    frames: &mut vm::Pool<'_>,
    rows: &mut [vm::Row],
    count: u32,
    pool: TablePool,
    segments: Segments<'_>,
    target: ObjectRef,
) -> Result<Step, LifecycleError> {
    let resolved = objects.resolve(target, ObjectKind::Process);
    check(&slots.records, target.slot, resolved)?;
    let slot = descend(&slots.records, target.slot)?.process;
    let process = reference(objects.occupant(Pool::Process, slot))?;
    match records::phase_of(&slots.records, slot) {
        Some(Phase::Asid(true)) => {
            let next = Phase::Tables(false);
            Ok(executed(objects, slots, buffers, slot, next))
        }
        Some(Phase::Tables(true)) => {
            let next = Phase::Frames;
            Ok(executed(objects, slots, buffers, slot, next))
        }
        // Whether a zero plan is in flight is in the VM head.
        Some(Phase::Frames) => memory::zeroed(
            objects, slots, buffers, frames, rows, count, pool, segments, process,
        ),
        // No plan is in flight.
        Some(Phase::None | Phase::Devices | Phase::Endpoints(_) | Phase::Bindings(_))
        | Some(Phase::Notifications(_) | Phase::Table(_) | Phase::Asid(false))
        | Some(Phase::Tables(false) | Phase::Release | Phase::Children)
        | None => Err(LifecycleError::InvalidState),
    }
}

/// The end of the sub-step 6a or 6b, whose plan has been executed: the next one, `next`. It
/// has no fault-injection point, and an error is the step [`Step::Failed`].
fn executed(
    objects: &mut ObjectTable<'_>,
    slots: &mut SlotTables,
    buffers: &mut Buffers,
    slot: u32,
    next: Phase,
) -> Step {
    let none = FaultPoint::NONE;
    match advance(objects, &mut slots.records, buffers, slot, next, none) {
        Ok(()) => Step::Again,
        Err(error) => Step::Failed(error),
    }
}

/// The transaction whose one item is the process slot, and after its write-back the phase
/// `next` in the record of the slot. An error leaves every state as it was.
pub(super) fn advance(
    objects: &mut ObjectTable<'_>,
    records: &mut [Record; PROCESSES],
    buffers: &mut Buffers,
    slot: u32,
    next: Phase,
    point: FaultPoint,
) -> Result<(), LifecycleError> {
    write_slot(objects, buffers, slot, point)?;
    records::set_phase(records, slot, next);
    Ok(())
}

/// The stage of the process slot and the write-back, at the fault-injection point. An error
/// of either leaves the buffer empty and writes nothing.
fn write_slot(
    objects: &mut ObjectTable<'_>,
    buffers: &mut Buffers,
    slot: u32,
    point: FaultPoint,
) -> Result<(), LifecycleError> {
    let Buffers { buffer, audit } = buffers;
    match buffer.stage(objects, WriteKey::Slot(Pool::Process, slot)) {
        Ok(()) => match buffer.commit(objects, audit, point) {
            Ok(()) => Ok(()),
            Err(error) => Err(errors::of_objects(error)),
        },
        Err(error) => {
            buffer.discard();
            Err(errors::of_objects(error))
        }
    }
}
