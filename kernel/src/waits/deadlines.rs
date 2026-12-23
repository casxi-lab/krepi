//! The deadline table on the copies: the place of a wait that joins it, the
//! place of a wait that is in it, the links of its neighbours when it joins
//! and leaves, and the keys of the items that these changes write.
//!
//! Feature: krepi.kernel.ipc
//!
//! The table is a list of thread slots linked by the deadline links of their
//! records, in the order of the deadline and, for equal deadlines, of the
//! joining. A place is the links of a wait there, or none for a wait without a
//! deadline, which is not in the table. The walk to the place of a new wait,
//! from the last wait, is the only loop, at most `RECORDS` waits.

use super::copies::{ends, set_ends, set_wait, slot_key, wait_at};
use super::{Links, RECORDS, Wait, WaitCopies, Waits};
use crate::objects::WriteKey;

/// The number of the key of another component that this module gives the
/// deadline table: the ASCII bytes of `WAITS` above the number of the item.
const TABLE: u64 = 0x5741_4954_5300_0000;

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
    let next = match prev {
        Some(slot) => wait_at(waits, copies, slot).deadlines.next,
        None => ends(waits, copies).0,
    };
    Some(Links { prev, next })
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
        Some(links) => [own, neighbour_key(links.prev), neighbour_key(links.next)],
        None => [own, own, own],
    }
}

/// The key of a neighbour: its slot, or the table where there is none.
fn neighbour_key(neighbour: Option<u32>) -> WriteKey {
    match neighbour {
        Some(slot) => slot_key(slot),
        None => WriteKey::Other(TABLE),
    }
}

/// Links the neighbours of `place` to the wait of slot `slot`, which joins the
/// table there; nothing for none.
pub(super) fn join(waits: &Waits, copies: &mut WaitCopies, place: Option<Links>, slot: u32) {
    match place {
        Some(links) => {
            set_next(waits, copies, links.prev, Some(slot));
            set_prev(waits, copies, links.next, Some(slot));
        }
        None => {}
    }
}

/// Links the neighbours of `place` to each other: the wait there leaves the
/// table; nothing for none.
pub(super) fn leave(waits: &Waits, copies: &mut WaitCopies, place: Option<Links>) {
    match place {
        Some(links) => {
            set_next(waits, copies, links.prev, links.next);
            set_prev(waits, copies, links.next, links.prev);
        }
        None => {}
    }
}

/// Writes `next` as the wait after `prev`, or as the first of the table for
/// none.
fn set_next(waits: &Waits, copies: &mut WaitCopies, prev: Option<u32>, next: Option<u32>) {
    match prev {
        Some(slot) => {
            let wait = wait_at(waits, copies, slot);
            let prev = wait.deadlines.prev;
            let deadlines = Links { prev, next };
            set_wait(waits, copies, slot, Wait { deadlines, ..wait });
        }
        None => {
            let (_, last) = ends(waits, copies);
            set_ends(copies, next, last);
        }
    }
}

/// Writes `prev` as the wait before `next`, or as the last of the table for
/// none.
fn set_prev(waits: &Waits, copies: &mut WaitCopies, next: Option<u32>, prev: Option<u32>) {
    match next {
        Some(slot) => {
            let wait = wait_at(waits, copies, slot);
            let next = wait.deadlines.next;
            let deadlines = Links { prev, next };
            set_wait(waits, copies, slot, Wait { deadlines, ..wait });
        }
        None => {
            let (first, _) = ends(waits, copies);
            set_ends(copies, first, prev);
        }
    }
}
