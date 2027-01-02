//! The records of the process slots as the tests of the core set and read them: the
//! state of a process, set without an entry and so without its other effects, and its
//! links.
//!
//! Feature: krepi.kernel.process-lifecycle

use super::*;

/// Makes the process of the slot alive and leaves every other field.
pub(crate) fn set_alive(records: &mut [Record; PROCESSES], slot: u32) {
    records[slot as usize].state = State::Alive;
}

/// Makes the process of the slot dying and leaves every other field.
pub(crate) fn set_dying(records: &mut [Record; PROCESSES], slot: u32) {
    records[slot as usize].state = State::Dying;
}

/// Makes the process of the slot dead and leaves every other field.
pub(crate) fn set_dead(records: &mut [Record; PROCESSES], slot: u32) {
    records[slot as usize].state = State::Dead;
}

/// Writes into every field of the record a value that a new process does not have.
pub(crate) fn fill(records: &mut [Record; PROCESSES], slot: u32) {
    let notification = ObjectRef {
        pool: 1,
        slot: 2,
        generation: 3,
    };
    records[slot as usize] = Record {
        state: State::Dying,
        reason: Reason::Faulted,
        code: 1,
        fault: Fault {
            cause: 1,
            flags: 3,
            ec: 0x24,
            address: 4,
        },
        watches: [Registration {
            notification,
            bits: 1,
        }; WATCH_SLOTS],
        progress: Progress {
            phase: Phase::Table(1),
        },
        first_child: 1,
        last_child: 2,
        previous_sibling: 3,
        next_sibling: 4,
    };
}

/// Whether the process of the slot is alive and every other field but the links is
/// that of a new process.
pub(crate) fn is_new(records: &[Record; PROCESSES], slot: u32) -> bool {
    let record = &records[slot as usize];
    let links = Record {
        first_child: record.first_child,
        last_child: record.last_child,
        previous_sibling: record.previous_sibling,
        next_sibling: record.next_sibling,
        ..Record::new(State::Alive)
    };
    *record == links
}

/// The process slots that the record of the slot links: the first and the last child,
/// and the previous and the next sibling.
pub(crate) fn links(records: &[Record; PROCESSES], slot: u32) -> [Option<u32>; 4] {
    let record = &records[slot as usize];
    [
        record.first_child,
        record.last_child,
        record.previous_sibling,
        record.next_sibling,
    ]
    .map(|link| link.checked_sub(1))
}
