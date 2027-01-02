//! The reads and the writes of the record of a process slot by value: its state, the
//! end of its time in Alive and its registrations.
//!
//! Feature: krepi.kernel.process-lifecycle
//!
//! A write set holds no copy of a record, so a write here follows the write-back of the
//! write set that holds the key of the slot. No function here takes the object table,
//! and a slot beyond the records changes nothing.

use super::{
    Fault, FaultRecord, NO_REGISTRATION, Phase, Progress, Reason, Record, Registration, State,
    WATCH_SLOTS, faults,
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
fn state_of(records: &[Record; PROCESSES], slot: u32) -> State {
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
