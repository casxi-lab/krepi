//! The state after boot, and the copies of the wait records and of the
//! deadline table for the write set in progress: the reads through them, their
//! writes, their write-back and their discard, with those of the copies of the
//! wait sets and of the notifications, and the key of a thread slot.
//!
//! Feature: krepi.kernel.waits
//!
//! A record is read from its copy, if any, and otherwise from the table of
//! records; the deadline table from its copy once the write set has changed
//! it. The first write of a slot in a write set adds the copy of its record,
//! up to `STAGE`. A write that finds the copies full changes nothing, which no
//! write set within the capacity of a buffer meets. A copy is found by its
//! slot number in `index`, so no read or write loops; the write-back and the
//! discard walk the copies.

use super::notifications::{self, NO_COPIES, NO_NOTIFICATIONS};
use super::registrations::{self, NO_SET, NO_SET_COPIES};
use super::{
    Completion, DeadlineTable, Form, Links, RECORDS, STAGE, Wait, WaitCopies, WaitKind, WaitRecord,
    Waiting, Waits,
};
use crate::objects::{ObjectRef, Pool, WriteKey};

/// The links of a thread in no queue.
pub(super) const UNLINKED: Links = Links {
    prev: None,
    next: None,
};

/// The fields of the record of a new thread: no wait, the generation 0, the
/// deadline 0 and no pause. Its reference is one that no thread has, since no
/// pool has the number 0.
// The entries are written out: a repeat expression of an `Option` brings
// `Option::clone`, which has no model, into the extraction.
const NEW: Wait = Wait {
    thread: ObjectRef {
        pool: 0,
        slot: 0,
        generation: 0,
    },
    kind: WaitKind::None,
    source: None,
    entries: [None, None],
    generation: 0,
    deadline: 0,
    form: Form::Two,
    pause: None,
    direct: UNLINKED,
    deadlines: UNLINKED,
};

/// The wait record of a new thread.
const FRESH: WaitRecord = WaitRecord {
    wait: NEW,
    queue: UNLINKED,
};

/// A deadline table without a wait.
const EMPTY: DeadlineTable = DeadlineTable {
    first: None,
    last: None,
};

impl Waits {
    /// The state after boot: the record of every slot that of a new thread,
    /// every wait set without a registration, every notification cleared and no
    /// wait in the deadline table. The value is larger than a boot stack, so an
    /// image initializes a static with it.
    pub(crate) const fn new() -> Waits {
        Waits {
            records: [FRESH; RECORDS],
            sets: [NO_SET; RECORDS],
            notifications: NO_NOTIFICATIONS,
            deadlines: EMPTY,
        }
    }

    /// The kind, the source and the generation of the wait of `thread`, those
    /// of a new thread when the record of its slot describes another one.
    pub(crate) fn waiting(&self, copies: &WaitCopies, thread: ObjectRef) -> Waiting {
        let wait = wait_of(self, copies, thread);
        Waiting {
            kind: wait.kind,
            source: wait.source,
            generation: wait.generation,
        }
    }

    /// The links of the thread of slot `slot` in the queue of its source: that
    /// of the endpoint of a queued call or the waiter queue of a notification,
    /// but for a wait on a wait set, whose links are in its registrations.
    /// It reads the record of the slot whatever thread it describes: the links
    /// have a meaning only for a wait in such a queue.
    pub(crate) fn queue(&self, copies: &WaitCopies, slot: u32) -> Links {
        let index = slot as usize;
        if index >= RECORDS {
            return UNLINKED;
        }
        let position = copies.index[index];
        if position == 0 {
            self.records[index].queue
        } else {
            copies.records[(position - 1) as usize].queue
        }
    }
}

impl WaitCopies {
    /// Copies that hold nothing. An image keeps them in a static, as it does
    /// its write-set buffer.
    pub(crate) const fn new() -> WaitCopies {
        WaitCopies {
            index: [0; RECORDS],
            slots: [0; STAGE],
            records: [FRESH; STAGE],
            len: 0,
            sets: NO_SET_COPIES,
            notifications: NO_COPIES,
            deadlines: EMPTY,
            changed: false,
            completion: None,
        }
    }

    /// Writes the links of the thread of slot `slot` in the queue of its
    /// source. It has no check, and its caller stages the thread slot, and
    /// writes the links of a new wait after `begin`, which clears them.
    pub(crate) fn set_queue(&mut self, waits: &Waits, slot: u32, links: Links) {
        match copy_of(waits, self, slot) {
            Some(position) => self.records[position].queue = links,
            None => {}
        }
    }

    /// `commit(waits)`: writes the copies back into `waits`, empties them and
    /// gives the results of the wait that the write set completed, or none.
    /// The composer calls it once the commit of its write-set buffer has
    /// passed, and writes the results into the saved context of their thread
    /// in the same transition.
    pub(crate) fn commit(&mut self, waits: &mut Waits) -> Option<Completion> {
        let completion = self.completion;
        if self.changed {
            waits.deadlines.first = self.deadlines.first;
            waits.deadlines.last = self.deadlines.last;
        }
        write_back(self, waits);
        registrations::write_back(&self.sets, &mut waits.sets);
        notifications::write_back(&self.notifications, &mut waits.notifications);
        self.discard();
        completion
    }

    /// `discard()`: empties the copies without a write. The composer calls it
    /// when it discards its write-set buffer, and when a commit of the buffer
    /// fails at a fault-injection point.
    pub(crate) fn discard(&mut self) {
        forget(self);
        registrations::forget(&mut self.sets);
        notifications::forget(&mut self.notifications);
        self.len = 0;
        self.changed = false;
        self.completion = None;
    }
}

/// The key of a thread slot, which holds the wait record of its thread.
pub(super) fn slot_key(slot: u32) -> WriteKey {
    WriteKey::Slot(Pool::Thread, slot)
}

/// The fields of the record of slot `slot` as the copies give them.
pub(super) fn wait_at(waits: &Waits, copies: &WaitCopies, slot: u32) -> Wait {
    let index = slot as usize;
    if index >= RECORDS {
        return NEW;
    }
    let position = copies.index[index];
    if position == 0 {
        waits.records[index].wait
    } else {
        copies.records[(position - 1) as usize].wait
    }
}

/// The fields of the record of `thread`: those of its slot when they describe
/// `thread`, and otherwise those of a new thread, as for the thread of a slot
/// that was released and occupied again.
pub(super) fn wait_of(waits: &Waits, copies: &WaitCopies, thread: ObjectRef) -> Wait {
    let wait = wait_at(waits, copies, thread.slot);
    if same(wait.thread, thread) { wait } else { NEW }
}

/// Whether two references are the same, compared field by field.
pub(super) fn same(a: ObjectRef, b: ObjectRef) -> bool {
    a.pool == b.pool && a.slot == b.slot && a.generation == b.generation
}

/// The index of the copy of the record of slot `slot`, which the first write
/// of the slot adds; none at or beyond the table of records and when the
/// copies are full.
fn copy_of(waits: &Waits, copies: &mut WaitCopies, slot: u32) -> Option<usize> {
    let index = slot as usize;
    if index >= RECORDS {
        return None;
    }
    let position = copies.index[index];
    if position != 0 {
        return Some((position - 1) as usize);
    }
    let len = copies.len;
    if len >= STAGE {
        return None;
    }
    copies.slots[len] = slot;
    copies.records[len].wait = waits.records[index].wait;
    copies.records[len].queue = waits.records[index].queue;
    copies.index[index] = (len + 1) as u8;
    copies.len = len + 1;
    Some(len)
}

/// Writes the fields of the record of slot `slot`.
pub(super) fn set_wait(waits: &Waits, copies: &mut WaitCopies, slot: u32, wait: Wait) {
    match copy_of(waits, copies, slot) {
        Some(position) => copies.records[position].wait = wait,
        None => {}
    }
}

/// The slots of the first and of the last wait of the deadline table.
pub(super) fn ends(waits: &Waits, copies: &WaitCopies) -> (Option<u32>, Option<u32>) {
    if copies.changed {
        (copies.deadlines.first, copies.deadlines.last)
    } else {
        (waits.deadlines.first, waits.deadlines.last)
    }
}

/// Writes the first and the last wait of the deadline table.
pub(super) fn set_ends(copies: &mut WaitCopies, first: Option<u32>, last: Option<u32>) {
    copies.deadlines.first = first;
    copies.deadlines.last = last;
    copies.changed = true;
}

/// Writes each copied record into the table of records, in the order of the
/// copies.
fn write_back(copies: &WaitCopies, waits: &mut Waits) {
    let mut position = 0;
    while position < copies.len && position < STAGE {
        let slot = copies.slots[position] as usize;
        if slot < RECORDS {
            waits.records[slot].wait = copies.records[position].wait;
            waits.records[slot].queue = copies.records[position].queue;
        }
        position += 1;
    }
}

/// Forgets the copy of each copied record.
fn forget(copies: &mut WaitCopies) {
    let mut position = 0;
    while position < copies.len && position < STAGE {
        let slot = copies.slots[position] as usize;
        if slot < RECORDS {
            copies.index[slot] = 0;
        }
        position += 1;
    }
}
