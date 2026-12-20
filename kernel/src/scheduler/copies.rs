//! The copies of a scheduler record for the write set in progress: the
//! empty record, the scheduling states and the fields of the record of the
//! CPU read through them, their writes, their write-back and their discard,
//! and the keys under which the items of the scheduler take their places in
//! a write-set buffer.
//!
//! Feature: krepi.kernel.scheduling
//!
//! A state is read from its copy, if any, and otherwise from the table; the
//! fields of the record of the CPU from their copy, which equals the record
//! between two write sets. The first write of a slot in a write set adds its
//! copy, up to `STAGE`, the capacity of a write-set buffer; a write that
//! finds the copies full writes the table, which no write set within that
//! capacity meets. A slot beyond the table reads as new and is never
//! written. A copy is found by its slot number in `at`, so no read or write
//! of an entry loops.

use super::{Copies, CpuRecord, Queue, Queues, RECORDS, RunQueues, RunState, STAGE, ThreadState};
use crate::ledger::Class;
use crate::objects::{ObjectRef, Pool, WriteKey};

/// The number of the first key of another component that this module gives
/// in a write-set buffer: the ASCII bytes of `SCHEDU` above the number of the
/// item. The record of the CPU has the key of the number 0; it names the
/// record of the executing CPU, whose buffer holds no item of another CPU.
const KEYS: u64 = 0x5343_4845_4455_0000;

/// The reference that no thread has: the pool number 0, which no pool has.
pub(super) const NOWHERE: ObjectRef = ObjectRef {
    pool: 0,
    slot: 0,
    generation: 0,
};

/// The scheduling state of a slot whose thread is new: no reference, in no
/// queue, with no time slice left and the lowest class.
const NEW: ThreadState = ThreadState {
    thread: NOWHERE,
    state: RunState::New,
    class: Class::Background,
    queue: Class::Background,
    next: None,
    left: 0,
};

/// An empty run queue.
const EMPTY: Queue = Queue {
    first: None,
    last: None,
};

/// The record of a CPU after boot: every run queue empty, no dispatch, no
/// timer deadline and the reschedule flag clear.
const IDLE: CpuRecord = CpuRecord {
    queues: Queues {
        control: EMPTY,
        interactive: EMPTY,
        background: EMPTY,
    },
    current: None,
    timer: None,
    flag: false,
};

/// The body of `RunQueues::new`: the empty record with the time slice.
pub(super) fn empty(slice: u64) -> RunQueues {
    RunQueues {
        slice,
        record: IDLE,
        states: [NEW; RECORDS],
        copies: Copies {
            record: IDLE,
            at: [0; RECORDS],
            slots: [0; STAGE],
            states: [NEW; STAGE],
            len: 0,
        },
    }
}

/// The key of a thread slot, which holds the scheduling state of its thread.
pub(super) fn slot_key(slot: u32) -> WriteKey {
    WriteKey::Slot(Pool::Thread, slot)
}

/// The key of the record of the CPU.
pub(super) fn record_key() -> WriteKey {
    WriteKey::Other(KEYS)
}

/// The key of a slot, or of the record of the CPU when there is no slot.
pub(super) fn slot_or_record(slot: Option<u32>) -> WriteKey {
    match slot {
        Some(slot) => slot_key(slot),
        None => record_key(),
    }
}

/// The fields of the record of the CPU as the copies give them.
pub(super) fn record(queues: &RunQueues) -> CpuRecord {
    queues.copies.record
}

/// Writes `record` as the copy of the fields of the record of the CPU.
pub(super) fn set_record(queues: &mut RunQueues, record: CpuRecord) {
    queues.copies.record = record;
}

/// The scheduling state of slot `slot` as the copies give it: its copy, or
/// that of the table, or that of a new thread at or beyond the table.
pub(super) fn state_at(queues: &RunQueues, slot: u32) -> ThreadState {
    let index = slot as usize;
    if index >= RECORDS {
        return NEW;
    }
    let at = queues.copies.at[index];
    if at == 0 {
        queues.states[index]
    } else {
        queues.copies.states[(at - 1) as usize]
    }
}

/// Writes `state` as the scheduling state of slot `slot`: into its copy,
/// which the first write adds, or into the table when the copies are full;
/// nothing at or beyond the table.
pub(super) fn set_state(queues: &mut RunQueues, slot: u32, state: ThreadState) {
    let index = slot as usize;
    if index >= RECORDS {
        return;
    }
    let at = queues.copies.at[index];
    if at != 0 {
        queues.copies.states[(at - 1) as usize] = state;
        return;
    }
    let len = queues.copies.len;
    if len < STAGE {
        queues.copies.slots[len] = slot;
        queues.copies.states[len] = state;
        queues.copies.at[index] = (len + 1) as u8;
        queues.copies.len = len + 1;
    } else {
        queues.states[index] = state;
    }
}

/// The state of `thread` in the scheduling state `state` of its slot: that
/// of the state when it describes `thread`, and new otherwise, as for the
/// thread of a slot that was released and occupied again.
pub(super) fn run_state(state: ThreadState, thread: ObjectRef) -> RunState {
    if same(state.thread, thread) {
        state.state
    } else {
        RunState::New
    }
}

/// Whether two references are the same, compared field by field.
pub(super) fn same(a: ObjectRef, b: ObjectRef) -> bool {
    a.pool == b.pool && a.slot == b.slot && a.generation == b.generation
}

/// The body of `RunQueues::commit`: the fields of the record of the CPU of
/// the copies, then each copied state, into the scheduler record, and the
/// copies emptied.
pub(super) fn commit(queues: &mut RunQueues) {
    queues.record = queues.copies.record;
    empty_copies(queues, true);
}

/// The body of `RunQueues::discard`: the copy of the fields of the record of
/// the CPU set to those of the record, and the copies of the states dropped.
pub(super) fn discard(queues: &mut RunQueues) {
    queues.copies.record = queues.record;
    empty_copies(queues, false);
}

/// Forgets each copied state, in the order of the copies, after writing it
/// into the table when `write` is set, and empties the copies.
fn empty_copies(queues: &mut RunQueues, write: bool) {
    let mut index = 0;
    while index < queues.copies.len && index < STAGE {
        let slot = queues.copies.slots[index] as usize;
        if slot < RECORDS {
            if write {
                queues.states[slot] = queues.copies.states[index];
            }
            queues.copies.at[slot] = 0;
        }
        index += 1;
    }
    queues.copies.len = 0;
}
