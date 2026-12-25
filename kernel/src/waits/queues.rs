//! The queues of this page on the copies, the waiter queue and the direct
//! queue of a notification and the deadline table: the place of a thread that
//! joins one, its insertion there, its removal, and the keys of the items that
//! these write.
//!
//! Feature: krepi.kernel.waits
//!
//! A queue is a chain through the slots of its threads: its ends name the
//! first and the last thread, and the links of a thread the one before and the
//! one after it. The insertion and the removal are the same for the three
//! queues; they differ in where the ends and the links lie. No function walks
//! a queue. The links of a thread in a waiter queue are read and written by
//! `waiter_links` and `set_waiter_links` alone: a waiter queue also holds the
//! threads that wait on their wait set, whose links are not those of the wait
//! record.

use super::copies::{UNLINKED, ends, set_ends, set_wait, slot_key, wait_at};
use super::notifications::{notification_key, notification_of, set_notification};
use super::registrations;
use super::{Ends, Links, Notification, Queue, Wait, WaitCopies, WaitKind, Waits};
use crate::objects::{ObjectRef, WriteKey};

/// The number of the key of another component that this module gives the
/// deadline table: the ASCII bytes of `WAITS` above the number of the item.
const TABLE: u64 = 0x5741_4954_5300_0000;

/// The links of the thread of slot `slot` in the waiter queue of the
/// notification `object`: for a wait on its wait set those of its registration
/// of the notification, and for a direct waiter those of its wait record.
fn waiter_links(waits: &Waits, copies: &WaitCopies, object: ObjectRef, slot: u32) -> Links {
    let wait = wait_at(waits, copies, slot);
    match wait.kind {
        WaitKind::WaitSet => registrations::links_of(waits, copies, wait.thread, object),
        _ => waits.queue(copies, slot),
    }
}

/// Writes the links that `waiter_links` gives.
fn set_waiter_links(
    waits: &Waits,
    copies: &mut WaitCopies,
    object: ObjectRef,
    slot: u32,
    links: Links,
) {
    let wait = wait_at(waits, copies, slot);
    match wait.kind {
        WaitKind::WaitSet => registrations::set_links(waits, copies, wait.thread, object, links),
        _ => copies.set_queue(waits, slot, links),
    }
}

/// The links of the thread of slot `slot` in the queue.
pub(super) fn links_in(waits: &Waits, copies: &WaitCopies, queue: Queue, slot: u32) -> Links {
    match queue {
        Queue::Waiters(object) => waiter_links(waits, copies, object, slot),
        Queue::Direct(_) => wait_at(waits, copies, slot).direct,
        Queue::Deadlines => wait_at(waits, copies, slot).deadlines,
    }
}

/// Writes the links of the thread of slot `slot` in the queue.
fn set_links(waits: &Waits, copies: &mut WaitCopies, queue: Queue, slot: u32, links: Links) {
    match queue {
        Queue::Waiters(object) => set_waiter_links(waits, copies, object, slot, links),
        Queue::Direct(_) => {
            let wait = wait_at(waits, copies, slot);
            let direct = links;
            set_wait(waits, copies, slot, Wait { direct, ..wait });
        }
        Queue::Deadlines => {
            let wait = wait_at(waits, copies, slot);
            let deadlines = links;
            set_wait(waits, copies, slot, Wait { deadlines, ..wait });
        }
    }
}

/// The ends of the queue.
fn ends_of(waits: &Waits, copies: &WaitCopies, queue: Queue) -> Ends {
    match queue {
        Queue::Waiters(object) => notification_of(waits, copies, object).waiters,
        Queue::Direct(object) => notification_of(waits, copies, object).direct,
        Queue::Deadlines => {
            let (first, last) = ends(waits, copies);
            Ends { first, last }
        }
    }
}

/// Writes the ends of the queue.
fn set_ends_of(waits: &Waits, copies: &mut WaitCopies, queue: Queue, ends: Ends) {
    match queue {
        Queue::Waiters(object) => {
            let notification = notification_of(waits, copies, object);
            let waiters = ends;
            set_notification(
                copies,
                Notification {
                    waiters,
                    ..notification
                },
            );
        }
        Queue::Direct(object) => {
            let notification = notification_of(waits, copies, object);
            let direct = ends;
            set_notification(
                copies,
                Notification {
                    direct,
                    ..notification
                },
            );
        }
        Queue::Deadlines => set_ends(copies, ends.first, ends.last),
    }
}

/// Writes `next` as the thread after `prev` in the queue, or as the first for
/// none.
fn set_next(
    waits: &Waits,
    copies: &mut WaitCopies,
    queue: Queue,
    prev: Option<u32>,
    next: Option<u32>,
) {
    match prev {
        Some(slot) => {
            let prev = links_in(waits, copies, queue, slot).prev;
            set_links(waits, copies, queue, slot, Links { prev, next });
        }
        None => {
            let last = ends_of(waits, copies, queue).last;
            set_ends_of(waits, copies, queue, Ends { first: next, last });
        }
    }
}

/// Writes `prev` as the thread before `next` in the queue, or as the last for
/// none.
fn set_prev(
    waits: &Waits,
    copies: &mut WaitCopies,
    queue: Queue,
    next: Option<u32>,
    prev: Option<u32>,
) {
    match next {
        Some(slot) => {
            let next = links_in(waits, copies, queue, slot).next;
            set_links(waits, copies, queue, slot, Links { prev, next });
        }
        None => {
            let first = ends_of(waits, copies, queue).first;
            set_ends_of(waits, copies, queue, Ends { first, last: prev });
        }
    }
}

/// The place in the queue after the thread `prev`, at its front for none.
pub(super) fn after(waits: &Waits, copies: &WaitCopies, queue: Queue, prev: Option<u32>) -> Links {
    let next = match prev {
        Some(slot) => links_in(waits, copies, queue, slot).next,
        None => ends_of(waits, copies, queue).first,
    };
    Links { prev, next }
}

/// The place at the tail of the queue.
pub(super) fn tail(waits: &Waits, copies: &WaitCopies, queue: Queue) -> Links {
    let last = ends_of(waits, copies, queue).last;
    after(waits, copies, queue, last)
}

/// Puts the thread of slot `slot` into the queue at `place`.
pub(super) fn join(waits: &Waits, copies: &mut WaitCopies, queue: Queue, place: Links, slot: u32) {
    set_next(waits, copies, queue, place.prev, Some(slot));
    set_prev(waits, copies, queue, place.next, Some(slot));
    set_links(waits, copies, queue, slot, place);
}

/// Takes the thread of slot `slot` out of the queue, wherever it is.
pub(super) fn leave(waits: &Waits, copies: &mut WaitCopies, queue: Queue, slot: u32) {
    let place = links_in(waits, copies, queue, slot);
    set_next(waits, copies, queue, place.prev, place.next);
    set_prev(waits, copies, queue, place.next, place.prev);
    set_links(waits, copies, queue, slot, UNLINKED);
}

/// The key of a neighbour in the queue: its slot, or the item that holds the
/// ends of the queue where there is none.
fn neighbour_key(queue: Queue, neighbour: Option<u32>) -> WriteKey {
    match neighbour {
        Some(slot) => slot_key(slot),
        None => match queue {
            Queue::Waiters(object) => notification_key(object.slot),
            Queue::Direct(object) => notification_key(object.slot),
            Queue::Deadlines => WriteKey::Other(TABLE),
        },
    }
}

/// The keys of the two items that link to a thread at `place` in the queue.
pub(super) fn neighbour_keys(queue: Queue, place: Links) -> [WriteKey; 2] {
    [
        neighbour_key(queue, place.prev),
        neighbour_key(queue, place.next),
    ]
}

/// The keys of the two items that link to the thread of slot `slot`, which is
/// in the queue: those that its removal writes beside its slot.
pub(super) fn leave_keys(
    waits: &Waits,
    copies: &WaitCopies,
    queue: Queue,
    slot: u32,
) -> [WriteKey; 2] {
    neighbour_keys(queue, links_in(waits, copies, queue, slot))
}
