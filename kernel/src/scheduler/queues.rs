//! The run queues on the copies of a scheduler record: the queue of a class,
//! a thread that joins its tail or its head, a thread that leaves it, the
//! walk to the thread before another, and the keys of the slots that these
//! changes write.
//!
//! Feature: krepi.kernel.scheduling
//!
//! A run queue is a FIFO of the slots of its threads, linked by the `next`
//! of the scheduling state of each. A thread that joins the tail writes the
//! link of the last thread; one that leaves writes the link of the thread
//! before it; each writes the record. The walk to the thread before another
//! is the only loop, at most `RECORDS` threads.

use super::copies::{record, record_key, set_record, set_state, slot_key, state_at};
use super::{CpuRecord, Queue, Queues, RECORDS, RunQueues, ThreadState};
use crate::ledger::Class;
use crate::objects::WriteKey;

/// The level of a class in the order: control 2, interactive 1, background
/// 0, so that a higher class has the higher level.
pub(super) fn level(class: Class) -> u8 {
    match class {
        Class::Control => 2,
        Class::Interactive => 1,
        Class::Background => 0,
    }
}

/// The run queue of a class.
pub(super) fn queue(queues: Queues, class: Class) -> Queue {
    match class {
        Class::Control => queues.control,
        Class::Interactive => queues.interactive,
        Class::Background => queues.background,
    }
}

/// The run queues with `queue` as the run queue of `class`.
fn with_queue(queues: Queues, class: Class, queue: Queue) -> Queues {
    match class {
        Class::Control => Queues {
            control: queue,
            ..queues
        },
        Class::Interactive => Queues {
            interactive: queue,
            ..queues
        },
        Class::Background => Queues {
            background: queue,
            ..queues
        },
    }
}

/// Writes `queue` as the run queue of `class` in the copy of the record.
fn set_queue(queues: &mut RunQueues, class: Class, queue: Queue) {
    let current = record(queues);
    let changed = with_queue(current.queues, class, queue);
    set_record(
        queues,
        CpuRecord {
            queues: changed,
            ..current
        },
    );
}

/// Whether `at` is the slot `slot`.
fn is(at: Option<u32>, slot: u32) -> bool {
    match at {
        Some(other) => other == slot,
        None => false,
    }
}

/// The key of the item that a thread joining the tail of the run queue of
/// `class` writes besides its own slot and the record: the slot of the last
/// thread, or the record when the queue is empty.
pub(super) fn tail_key(queues: &RunQueues, class: Class) -> WriteKey {
    match queue(record(queues).queues, class).last {
        Some(last) => slot_key(last),
        None => record_key(),
    }
}

/// Writes the link of the thread of slot `slot`.
fn link(queues: &mut RunQueues, slot: u32, next: Option<u32>) {
    let state = state_at(queues, slot);
    set_state(queues, slot, ThreadState { next, ..state });
}

/// Writes `state` for the thread of slot `slot` at the tail of the run
/// queue of `class`, with no link and `class` as the class of its queue.
pub(super) fn join_tail(queues: &mut RunQueues, class: Class, slot: u32, state: ThreadState) {
    let old = queue(record(queues).queues, class);
    set_state(
        queues,
        slot,
        ThreadState {
            queue: class,
            next: None,
            ..state
        },
    );
    match old.last {
        Some(last) => link(queues, last, Some(slot)),
        None => {}
    }
    let first = match old.first {
        Some(first) => Some(first),
        None => Some(slot),
    };
    set_queue(
        queues,
        class,
        Queue {
            first,
            last: Some(slot),
        },
    );
}

/// Writes `state` for the thread of slot `slot` at the head of the run
/// queue of `class`, linked to the first thread and with `class` as the
/// class of its queue.
pub(super) fn join_head(queues: &mut RunQueues, class: Class, slot: u32, state: ThreadState) {
    let old = queue(record(queues).queues, class);
    set_state(
        queues,
        slot,
        ThreadState {
            queue: class,
            next: old.first,
            ..state
        },
    );
    let last = match old.last {
        Some(last) => Some(last),
        None => Some(slot),
    };
    set_queue(
        queues,
        class,
        Queue {
            first: Some(slot),
            last,
        },
    );
}

/// Takes the thread of slot `slot` out of the run queue of `class`, given
/// the slot of the thread before it, `before`, none when it is the first;
/// its own link is cleared.
pub(super) fn leave(queues: &mut RunQueues, class: Class, slot: u32, before: Option<u32>) {
    let next = state_at(queues, slot).next;
    match before {
        Some(previous) => link(queues, previous, next),
        None => {}
    }
    link(queues, slot, None);
    let old = queue(record(queues).queues, class);
    let first = match before {
        Some(_) => old.first,
        None => next,
    };
    let last = if is(old.last, slot) { before } else { old.last };
    set_queue(queues, class, Queue { first, last });
}

/// The slot of the thread before the thread of slot `slot` in the run queue
/// of `class`: none when it is the first or not in the queue. It walks at
/// most `RECORDS` threads.
pub(super) fn before(queues: &RunQueues, class: Class, slot: u32) -> Option<u32> {
    let mut at = queue(record(queues).queues, class).first;
    let mut previous = None;
    let mut steps = 0;
    while steps < RECORDS {
        let current = match at {
            Some(current) => current,
            None => return None,
        };
        if current == slot {
            return previous;
        }
        previous = Some(current);
        at = state_at(queues, current).next;
        steps += 1;
    }
    None
}
