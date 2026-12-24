//! The fields of this page in the notification slots and their copies for the
//! write set in progress: the reads through them, their writes, their
//! write-back and their discard, and the key of a notification slot.
//!
//! Feature: krepi.kernel.waits
//!
//! The fields of a notification name its reference, so those of a slot that
//! was released and occupied again read as cleared: the release clears
//! nothing and the creation writes nothing. A notification is read from its
//! copy, if any, and otherwise from the table. The first write of a slot in a
//! write set adds its copy, up to `STAGE`; a write that finds the copies full,
//! which no write set within the capacity of a buffer meets, and one beyond
//! the table change nothing.

use super::copies::same;
use super::{
    Ends, NOTIFICATIONS, Notification, NotificationCopies, Notifications, STAGE, WaitCopies, Waits,
};
use crate::objects::{ObjectRef, Pool, WriteKey};

/// The ends of an empty queue.
const NO_THREAD: Ends = Ends {
    first: None,
    last: None,
};

/// The fields of a cleared notification: the word 0 and empty queues. Its
/// reference is one that no notification has, since no pool has the number 0.
const CLEARED: Notification = Notification {
    object: ObjectRef {
        pool: 0,
        slot: 0,
        generation: 0,
    },
    word: 0,
    waiters: NO_THREAD,
    direct: NO_THREAD,
};

/// Every notification slot cleared.
pub(super) const NO_NOTIFICATIONS: Notifications = Notifications {
    slots: [CLEARED; NOTIFICATIONS],
};

/// Copies of no notification.
pub(super) const NO_COPIES: NotificationCopies = NotificationCopies {
    index: [0; NOTIFICATIONS],
    fields: [CLEARED; STAGE],
    len: 0,
};

/// The key of a notification slot.
pub(super) fn notification_key(slot: u32) -> WriteKey {
    WriteKey::Slot(Pool::Notification, slot)
}

/// The fields of the notification slot `slot` as the copies give them.
fn notification_at(waits: &Waits, copies: &WaitCopies, slot: u32) -> Notification {
    let index = slot as usize;
    if index >= NOTIFICATIONS {
        return CLEARED;
    }
    let position = copies.notifications.index[index];
    if position == 0 {
        waits.notifications.slots[index]
    } else {
        copies.notifications.fields[(position - 1) as usize]
    }
}

/// The fields of the notification `object`: those of its slot when they
/// describe it, and otherwise cleared ones.
pub(super) fn notification_of(
    waits: &Waits,
    copies: &WaitCopies,
    object: ObjectRef,
) -> Notification {
    let notification = notification_at(waits, copies, object.slot);
    if same(notification.object, object) {
        notification
    } else {
        Notification { object, ..CLEARED }
    }
}

/// Writes the fields of a notification into the copy of its slot.
pub(super) fn set_notification(copies: &mut WaitCopies, notification: Notification) {
    let index = notification.object.slot as usize;
    if index >= NOTIFICATIONS {
        return;
    }
    let position = copies.notifications.index[index];
    let len = copies.notifications.len;
    if position != 0 {
        copies.notifications.fields[(position - 1) as usize] = notification;
    } else if len < STAGE {
        copies.notifications.fields[len] = notification;
        copies.notifications.index[index] = (len + 1) as u8;
        copies.notifications.len = len + 1;
    }
}

/// Writes the word of the notification `object`.
pub(super) fn set_word(waits: &Waits, copies: &mut WaitCopies, object: ObjectRef, word: u64) {
    let notification = notification_of(waits, copies, object);
    set_notification(
        copies,
        Notification {
            word,
            ..notification
        },
    );
}

/// Writes each copied notification into the table, in the order of the copies.
pub(super) fn write_back(copies: &NotificationCopies, notifications: &mut Notifications) {
    let mut position = 0;
    while position < copies.len && position < STAGE {
        let notification = copies.fields[position];
        let index = notification.object.slot as usize;
        if index < NOTIFICATIONS {
            notifications.slots[index] = notification;
        }
        position += 1;
    }
}

/// Forgets the copy of each copied notification.
pub(super) fn forget(copies: &mut NotificationCopies) {
    let mut position = 0;
    while position < copies.len && position < STAGE {
        let index = copies.fields[position].object.slot as usize;
        if index < NOTIFICATIONS {
            copies.index[index] = 0;
        }
        position += 1;
    }
    copies.len = 0;
}
