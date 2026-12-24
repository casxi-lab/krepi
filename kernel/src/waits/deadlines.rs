//! The place of a wait in the deadline table, that of one that joins it and
//! that of one that is in it, and the keys of the items that its beginning
//! and its end write for the table.
//!
//! Feature: krepi.kernel.waits
//!
//! The table is a list of thread slots linked by the deadline links of their
//! records, in the order of the deadline and, for equal deadlines, of the
//! joining. A place is the links of a wait there, or none for a wait without a
//! deadline, which is not in the table. The walk to the place of a new wait,
//! from the last wait, is the only loop, at most `RECORDS` waits.

use super::copies::{ends, slot_key, wait_at};
use super::queues::{after, neighbour_keys};
use super::{Links, Queue, RECORDS, Wait, WaitCopies, Waits};
use crate::objects::WriteKey;

/// The slot of the last wait of the table whose deadline is not later than
/// `deadline`, or none when every deadline is later.
fn last_not_later(waits: &Waits, copies: &WaitCopies, deadline: u64) -> Option<u32> {
    let (_, mut current) = ends(waits, copies);
    let mut steps = 0;
    while steps < RECORDS {
        let slot = match current {
            Some(slot) => slot,
            None => return None,
        };
        let wait = wait_at(waits, copies, slot);
        if wait.deadline <= deadline {
            return Some(slot);
        }
        current = wait.deadlines.prev;
        steps += 1;
    }
    None
}

/// The place at which a wait with `deadline` joins the table: after every wait
/// whose deadline is not later. None without a deadline.
pub(super) fn place_of(waits: &Waits, copies: &WaitCopies, deadline: u64) -> Option<Links> {
    if deadline == 0 {
        return None;
    }
    let prev = last_not_later(waits, copies, deadline);
    Some(after(waits, copies, Queue::Deadlines, prev))
}

/// The place of the pending wait `wait` in the table, none without a deadline.
pub(super) fn place_in(wait: Wait) -> Option<Links> {
    if wait.deadline == 0 {
        None
    } else {
        Some(wait.deadlines)
    }
}

/// The keys of the items that the beginning or the end of a wait of the thread
/// of slot `slot` writes: the slot, and the two items that link to a wait at
/// `place`; without a place, the slot again, which adds no item.
pub(super) fn keys(place: Option<Links>, slot: u32) -> [WriteKey; 3] {
    let own = slot_key(slot);
    match place {
        Some(links) => {
            let neighbours = neighbour_keys(Queue::Deadlines, links);
            [own, neighbours[0], neighbours[1]]
        }
        None => [own, own, own],
    }
}
