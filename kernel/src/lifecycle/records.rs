//! The reads and the writes of the record of a process slot by value: its state, the
//! end of its time in Alive, its registrations, the phase of its destruction and its
//! place among the children of its owner.
//!
//! Feature: krepi.kernel.process-lifecycle
//!
//! A write set holds no copy of a record, so a write here follows the write-back of the
//! write set that holds the key of the slot. No function here takes the object table,
//! and a slot beyond the records changes nothing.

use super::{
    Fault, FaultRecord, NO_PROCESS, NO_REGISTRATION, Phase, Progress, Reason, Record, Registration,
    State, WATCH_SLOTS, faults, follow,
};
use crate::PROCESSES;
use crate::objects::{ObjectError, ObjectOwner, Slot, SlotState};

/// What makes a process leave Alive.
#[derive(Clone, Copy)]
pub(super) enum End {
    /// Its exit, with its exit code.
    Exit(u32),
    /// A user fault of its thread, with its record.
    Fault(FaultRecord),
    /// Its kill, or the destruction of its owner.
    Kill,
}

/// What a reference to a process names.
pub(super) enum Standing {
    /// The root, the process that the kernel domain owns.
    Root,
    /// An alive process.
    Alive,
    /// A dying one.
    Dying,
    /// A dead one.
    Dead,
    /// No process: the reference is not live.
    Absent,
}

/// What the reference whose slot number is `slot` names, `resolved` being the slot that
/// it resolves to.
pub(super) fn standing(
    records: &[Record; PROCESSES],
    slot: u32,
    resolved: Result<Slot, ObjectError>,
) -> Standing {
    match resolved {
        Ok(Slot { state, .. }) => match state {
            SlotState::Allocated(ObjectOwner::Kernel) => Standing::Root,
            SlotState::Allocated(ObjectOwner::Process(_)) => stands(state_of(records, slot)),
            SlotState::Free | SlotState::Retired => Standing::Absent,
        },
        Err(_) => Standing::Absent,
    }
}

/// The standing of a live process other than the root by its state.
fn stands(state: State) -> Standing {
    match state {
        State::Alive => Standing::Alive,
        State::Dying => Standing::Dying,
        State::Dead => Standing::Dead,
    }
}

/// The state of the process slot, Dead beyond the records.
pub(super) fn state_of(records: &[Record; PROCESSES], slot: u32) -> State {
    let index = slot as usize;
    if index < PROCESSES {
        records[index].state
    } else {
        State::Dead
    }
}

/// Writes that the process of the slot is dying for the cause, at the start of phase 1,
/// and takes its registrations, which it gives. The links stay.
pub(super) fn leave(
    records: &mut [Record; PROCESSES],
    slot: u32,
    cause: End,
) -> [Registration; WATCH_SLOTS] {
    let index = slot as usize;
    if index >= PROCESSES {
        return [NO_REGISTRATION; WATCH_SLOTS];
    }
    let (reason, code, fault) = written(cause);
    let taken = records[index].watches;
    records[index].state = State::Dying;
    records[index].reason = reason;
    records[index].code = code;
    records[index].fault = fault;
    records[index].watches = [NO_REGISTRATION; WATCH_SLOTS];
    records[index].progress = Progress {
        phase: Phase::Devices,
    };
    taken
}

/// The reason, the exit code and the fault record of a cause.
fn written(cause: End) -> (Reason, u32, Fault) {
    match cause {
        End::Exit(code) => (Reason::Exited, code, faults::NO_FAULT),
        End::Fault(record) => (Reason::Faulted, 0, faults::stored(record)),
        End::Kill => (Reason::Killed, 0, faults::NO_FAULT),
    }
}

/// The registrations of the process slot, none beyond the records.
pub(super) fn watches(records: &[Record; PROCESSES], slot: u32) -> [Registration; WATCH_SLOTS] {
    let index = slot as usize;
    if index < PROCESSES {
        records[index].watches
    } else {
        [NO_REGISTRATION; WATCH_SLOTS]
    }
}

/// Writes a registration at a position of the process slot.
pub(super) fn register(
    records: &mut [Record; PROCESSES],
    slot: u32,
    position: usize,
    watch: Registration,
) {
    let index = slot as usize;
    if index < PROCESSES && position < WATCH_SLOTS {
        records[index].watches[position] = watch;
    }
}

/// The phase of the destruction of the process of the slot, none for a process that is not
/// dying and beyond the records.
pub(super) fn phase_of(records: &[Record; PROCESSES], slot: u32) -> Option<Phase> {
    let index = slot as usize;
    if index >= PROCESSES {
        return None;
    }
    let (state, phase) = (records[index].state, records[index].progress.phase);
    match state {
        State::Dying => Some(phase),
        State::Alive | State::Dead => None,
    }
}

/// Writes the phase of the destruction of the dying process of the slot.
pub(super) fn set_phase(records: &mut [Record; PROCESSES], slot: u32, phase: Phase) {
    let index = slot as usize;
    if index < PROCESSES {
        records[index].progress = Progress { phase };
    }
}

/// Writes that the process of the slot is dead, which ends its progress. The reason, the
/// exit code, the fault record and the links stay until the reap.
pub(super) fn dead(records: &mut [Record; PROCESSES], slot: u32) {
    let index = slot as usize;
    if index < PROCESSES {
        records[index].state = State::Dead;
        records[index].progress = Progress { phase: Phase::None };
    }
}

/// Takes the process slot `child` out of the chain of the children of the process slot
/// `owner`, whose neighbours there, or the owner without one, then link each other. Its
/// own links stay until [`clear`].
pub(super) fn unlink(records: &mut [Record; PROCESSES], child: u32, owner: u32) {
    let (child, owner) = (child as usize, owner as usize);
    if child >= PROCESSES || owner >= PROCESSES {
        return;
    }
    let (previous, next) = (records[child].previous_sibling, records[child].next_sibling);
    follow(records, owner, previous, next);
    precede(records, owner, next, previous);
}

/// Writes the link `own` where the chain of `owner` comes back to it from: in the child
/// after it, of the link `next`, or in the owner without one.
fn precede(records: &mut [Record; PROCESSES], owner: usize, next: u32, own: u32) {
    if next == NO_PROCESS {
        records[owner].last_child = own;
    } else {
        let index = (next - 1) as usize;
        if index < PROCESSES {
            records[index].previous_sibling = own;
        }
    }
}

/// Empties the record of the slot, whose process has been reaped. It follows [`unlink`],
/// which reads its links.
pub(super) fn clear(records: &mut [Record; PROCESSES], slot: u32) {
    let index = slot as usize;
    if index < PROCESSES {
        records[index] = Record::EMPTY;
    }
}
