//! The beginning, the delivery and the end of a wait on the copies: the checks
//! of the entries and the errors of other components, the changes of the
//! record of the thread, the keys of the items that the end of a wait writes,
//! the pause and the results of an outcome, and their write into a saved
//! context.
//!
//! Feature: krepi.kernel.waits
//!
//! The end of a wait keeps the source, the entries, the generation, the
//! deadline and the form of its record: a record of the kind none has no
//! meaning but in its generation and its pause.

use super::copies::{UNLINKED, set_wait, slot_key, wait_at, wait_of};
use super::deadlines;
use super::queues::{self, join, leave};
use super::registrations;
use super::{
    Completion, ENTRIES, Ending, Form, IpcWait, Links, NO_POSITION, Outcome, Positions, Queue,
    Revocation, SCANNED, VALUES, WAIT_SET_SOURCES, Wait, WaitCopies, WaitKind, Waits, WaitsError,
};
use crate::capabilities::{CapabilityError, EntryRef, Found};
use crate::context::{Bounds, Context};
use crate::objects::{ObjectError, ObjectRef, Slot, WriteKey};

/// The result of the resolution of the reference of a thread or of a
/// notification: `WrongPool` as it is and every other error as
/// `StaleReference`. For these kinds `resolve` gives no other error than these
/// two.
pub(super) fn resolution(resolved: Result<Slot, ObjectError>) -> Result<(), WaitsError> {
    match resolved {
        Ok(_) => Ok(()),
        Err(ObjectError::WrongPool) => Err(WaitsError::WrongPool),
        Err(_) => Err(WaitsError::StaleReference),
    }
}

/// The result of a lookup, whose errors are those of this page with the same
/// name, and any other error, which no lookup gives, as it is.
pub(super) fn found(looked_up: Result<Found, CapabilityError>) -> Result<Found, WaitsError> {
    match looked_up {
        Ok(found) => Ok(found),
        Err(error) => Err(refused(error)),
    }
}

/// The error of this page for an error of a lookup.
fn refused(error: CapabilityError) -> WaitsError {
    match error {
        CapabilityError::InvalidHandle => WaitsError::InvalidHandle,
        CapabilityError::NoCapability => WaitsError::NoCapability,
        CapabilityError::StaleHandle => WaitsError::StaleHandle,
        CapabilityError::WrongType => WaitsError::WrongType,
        CapabilityError::WrongPool => WaitsError::WrongPool,
        CapabilityError::StaleReference => WaitsError::StaleReference,
        CapabilityError::PermissionDenied => WaitsError::PermissionDenied,
        CapabilityError::RevocationPending => WaitsError::RevocationPending,
        CapabilityError::TransferPending => WaitsError::TransferPending,
        error => WaitsError::Capability(error),
    }
}

/// Whether a lookup found a capability of another kind than it needs.
pub(super) fn is_wrong_type(looked_up: Result<Found, CapabilityError>) -> bool {
    match looked_up {
        Err(CapabilityError::WrongType) => true,
        _ => false,
    }
}

/// Whether a deadline has passed at `now`: it is not 0 and not later.
pub(super) fn passed(deadline: u64, now: u64) -> bool {
    deadline != 0 && deadline <= now
}

/// Whether the kind is that of a pending wait.
fn is_wait(kind: WaitKind) -> bool {
    match kind {
        WaitKind::None => false,
        _ => true,
    }
}

/// Whether the thread is paused.
pub(super) fn is_paused(pause: Option<EntryRef>) -> bool {
    match pause {
        Some(_) => true,
        None => false,
    }
}

/// Whether two references name the same entry.
fn same_entry(a: EntryRef, b: EntryRef) -> bool {
    a.process == b.process && a.epoch == b.epoch && a.slot == b.slot && a.generation == b.generation
}

/// Whether the pause of a thread ends with the removal of the entry.
pub(super) fn is_paused_by(pause: Option<EntryRef>, entry: EntryRef) -> bool {
    match pause {
        Some(pause) => same_entry(pause, entry),
        None => false,
    }
}

/// The checks of `begin` after the resolution, in their order, on the record
/// of the thread.
pub(super) fn check_start(wait: Wait, deadline: u64, now: u64) -> Result<(), WaitsError> {
    if is_wait(wait.kind) || is_paused(wait.pause) {
        return Err(WaitsError::InvalidState);
    }
    if passed(deadline, now) {
        return Err(WaitsError::InvalidState);
    }
    check_generation(wait)
}

/// The check of a wait that blocks: its thread has a next generation.
pub(super) fn check_generation(wait: Wait) -> Result<(), WaitsError> {
    if wait.generation == u64::MAX {
        Err(WaitsError::GenerationExhausted)
    } else {
        Ok(())
    }
}

/// The kind of the record of a wait that `begin` begins.
pub(super) fn kind_of(kind: IpcWait) -> WaitKind {
    match kind {
        IpcWait::Call => WaitKind::Call,
        IpcWait::Receive => WaitKind::Receive,
    }
}

/// The record of a wait of `thread` that blocks: the next generation of the
/// one before it, the form six and no pause, in no queue.
pub(super) fn begun(
    waits: &Waits,
    copies: &WaitCopies,
    thread: ObjectRef,
    kind: WaitKind,
    source: Option<ObjectRef>,
    entries: [Option<EntryRef>; ENTRIES],
    deadline: u64,
) -> Wait {
    Wait {
        thread,
        kind,
        source,
        entries,
        generation: wait_of(waits, copies, thread).generation + 1,
        deadline,
        form: Form::Six,
        pause: None,
        direct: UNLINKED,
        deadlines: UNLINKED,
    }
}

/// The writes of the beginning of a wait: `wait` as the record of its thread,
/// in no queue, and the thread at `place` in the deadline table.
pub(super) fn start(waits: &Waits, copies: &mut WaitCopies, wait: Wait, place: Option<Links>) {
    let slot = wait.thread.slot;
    set_wait(waits, copies, slot, wait);
    copies.set_queue(waits, slot, UNLINKED);
    match place {
        Some(place) => join(waits, copies, Queue::Deadlines, place, slot),
        None => {}
    }
}

/// The check of `deliver` after the resolution: the thread waits in a call.
pub(super) fn check_call(wait: Wait) -> Result<(), WaitsError> {
    match wait.kind {
        WaitKind::Call => Ok(()),
        _ => Err(WaitsError::InvalidState),
    }
}

/// The write of `deliver`: the entries of `wait` without the source of its
/// transfer.
pub(super) fn drop_transfer(waits: &Waits, copies: &mut WaitCopies, wait: Wait) {
    let entries = [wait.entries[0], None];
    set_wait(waits, copies, wait.thread.slot, Wait { entries, ..wait });
}

/// Whether `wait` is pending with `generation`.
pub(super) fn is_pending(wait: Wait, generation: u64) -> bool {
    is_wait(wait.kind) && wait.generation == generation
}

/// The keys of the neighbours of `thread` in the waiter queue of the source at
/// the position of its wait set; its slot twice, which adds no item, for a
/// position without such a queue.
fn source_keys(
    waits: &Waits,
    copies: &WaitCopies,
    thread: ObjectRef,
    position: usize,
) -> [WriteKey; 2] {
    let own = slot_key(thread.slot);
    match registrations::queue_at(waits, copies, thread, position) {
        Some(queue) => queues::leave_keys(waits, copies, queue, thread.slot),
        None => [own, own],
    }
}

/// The keys of the items that the end of the pending wait `wait` writes: the
/// slot of its thread and the neighbours of the thread in each queue that
/// holds it, two for each queue of its notification or for each position of its
/// wait set, and two for the deadline table; for a queue that does not hold it,
/// the slot again, which adds no item.
pub(super) fn end_keys(waits: &Waits, copies: &WaitCopies, wait: Wait) -> [WriteKey; 11] {
    let (thread, slot) = (wait.thread, wait.thread.slot);
    let own = slot_key(slot);
    let table = deadlines::keys(deadlines::place_in(wait), slot);
    match (wait.kind, wait.source) {
        (WaitKind::Notification, Some(object)) => {
            let a = queues::leave_keys(waits, copies, Queue::Waiters(object), slot);
            let b = queues::leave_keys(waits, copies, Queue::Direct(object), slot);
            [
                own, a[0], a[1], b[0], b[1], own, own, own, own, table[1], table[2],
            ]
        }
        (WaitKind::WaitSet, _) => {
            let a = source_keys(waits, copies, thread, 0);
            let b = source_keys(waits, copies, thread, 1);
            let c = source_keys(waits, copies, thread, 2);
            let d = source_keys(waits, copies, thread, 3);
            [
                own, a[0], a[1], b[0], b[1], c[0], c[1], d[0], d[1], table[1], table[2],
            ]
        }
        _ => [
            own, own, own, own, own, own, own, own, own, table[1], table[2],
        ],
    }
}

/// Takes `thread` out of the waiter queue of the source at the position of its
/// wait set; nothing for a position without such a queue.
fn leave_source(waits: &Waits, copies: &mut WaitCopies, thread: ObjectRef, position: usize) {
    match registrations::queue_at(waits, copies, thread, position) {
        Some(queue) => leave(waits, copies, queue, thread.slot),
        None => {}
    }
}

/// Takes `thread` out of the waiter queue of each notification of its wait
/// set, in the order of the positions.
fn leave_sources(waits: &Waits, copies: &mut WaitCopies, thread: ObjectRef) {
    let mut position = 0;
    while position < WAIT_SET_SOURCES {
        leave_source(waits, copies, thread, position);
        position += 1;
    }
}

/// Takes the thread of the pending wait `wait` out of every queue of this page
/// that holds it: both queues of its notification, or the waiter queue of each
/// notification of its wait set, and the deadline table.
fn leave_queues(waits: &Waits, copies: &mut WaitCopies, wait: Wait) {
    let slot = wait.thread.slot;
    match (wait.kind, wait.source) {
        (WaitKind::Notification, Some(object)) => {
            leave(waits, copies, Queue::Waiters(object), slot);
            leave(waits, copies, Queue::Direct(object), slot);
        }
        (WaitKind::WaitSet, _) => leave_sources(waits, copies, wait.thread),
        _ => {}
    }
    if wait.deadline != 0 {
        leave(waits, copies, Queue::Deadlines, slot);
    }
}

/// How the pending wait `wait` ends with `outcome`: a kill gives no results,
/// and a revocation pauses the thread; one of a wait on a wait set gives the
/// report of the positions that it removes, with success.
pub(super) fn ending(waits: &Waits, copies: &WaitCopies, wait: Wait, outcome: Outcome) -> Ending {
    match (outcome, wait.kind) {
        (Outcome::Revoked(entry, positions), WaitKind::WaitSet) => Ending {
            pause: Some(entry),
            ..reported(waits, copies, wait.thread, NO_POSITION, positions)
        },
        (Outcome::Revoked(entry, _), _) => Ending {
            outcome: Some(outcome),
            pause: Some(entry),
            removed: NO_POSITION,
        },
        (Outcome::Cancelled, _) => Ending {
            outcome: None,
            pause: None,
            removed: NO_POSITION,
        },
        _ => Ending {
            outcome: Some(outcome),
            pause: None,
            removed: NO_POSITION,
        },
    }
}

/// How the wait of `thread` on its wait set ends by an event that makes the
/// positions `ready` ready and removes the positions `removed`: with success
/// and its report, and the registrations of the removed positions cleared.
pub(super) fn reported(
    waits: &Waits,
    copies: &WaitCopies,
    thread: ObjectRef,
    ready: Positions,
    removed: Positions,
) -> Ending {
    let report = registrations::report_of(waits, copies, thread, ready, removed);
    Ending {
        outcome: Some(Outcome::Success(registrations::values_of(report))),
        pause: None,
        removed,
    }
}

/// How the pending wait `wait` ends before the release of its object: with
/// `PeerClosed`, or for a wait on a wait set, whose position registers the
/// object, with its report of that position as removed.
pub(super) fn released(
    waits: &Waits,
    copies: &WaitCopies,
    wait: Wait,
    position: Option<usize>,
) -> Ending {
    match position {
        Some(position) => {
            let removed = registrations::single(position);
            reported(waits, copies, wait.thread, NO_POSITION, removed)
        }
        None => ending(waits, copies, wait, Outcome::PeerClosed),
    }
}

/// The thread of a wait that ended as `ending` states when it is to be made
/// ready: none when it is killed or paused.
fn woken(thread: ObjectRef, ending: Ending) -> Option<ObjectRef> {
    match (ending.outcome, ending.pause) {
        (Some(_), None) => Some(thread),
        _ => None,
    }
}

/// The results of the wait `wait` that ended as `ending` states, none for a
/// kill.
fn completion_of(wait: Wait, ending: Ending) -> Option<Completion> {
    match ending.outcome {
        Some(outcome) => Some(Completion {
            thread: wait.thread,
            outcome,
            form: wait.form,
        }),
        None => None,
    }
}

/// The writes of the end of the pending wait `wait`: its thread leaves the
/// queues, the registrations of the removed positions are cleared, its record
/// has no wait and the pause of `ending`, and the copies hold its results. It
/// gives the thread to make ready, or none.
pub(super) fn finish(
    waits: &Waits,
    copies: &mut WaitCopies,
    wait: Wait,
    ending: Ending,
) -> Option<ObjectRef> {
    let thread = wait.thread;
    leave_queues(waits, copies, wait);
    registrations::clear(waits, copies, thread, ending.removed);
    let ended = Wait {
        kind: WaitKind::None,
        pause: ending.pause,
        ..wait_at(waits, copies, thread.slot)
    };
    set_wait(waits, copies, thread.slot, ended);
    copies.completion = completion_of(wait, ending);
    woken(thread, ending)
}

/// The first of the entries that is within a subtree, or none.
fn first_within(entries: [Option<EntryRef>; SCANNED], within: [bool; SCANNED]) -> Option<EntryRef> {
    let mut index = 0;
    while index < SCANNED {
        if within[index] {
            return entries[index];
        }
        index += 1;
    }
    None
}

/// What a revocation ends of the wait `wait` through the entries, those of its
/// record and then those of its registrations by position, of which those
/// marked in `within` lie in its subtree; none when it has no such entry.
pub(super) fn revocation(
    wait: Wait,
    entries: [Option<EntryRef>; SCANNED],
    within: [bool; SCANNED],
) -> Option<Revocation> {
    match first_within(entries, within) {
        Some(entry) => Some(Revocation {
            generation: wait.generation,
            entry,
            positions: [
                within[ENTRIES],
                within[ENTRIES + 1],
                within[ENTRIES + 2],
                within[ENTRIES + 3],
            ],
        }),
        None => None,
    }
}

/// The write of the end of the pause of the thread of `wait`.
pub(super) fn clear_pause(waits: &Waits, copies: &mut WaitCopies, wait: Wait) {
    set_wait(
        waits,
        copies,
        wait.thread.slot,
        Wait {
            pause: None,
            ..wait
        },
    );
}

impl Completion {
    /// `write(context, bounds, code)`: writes the results into the saved
    /// context of the thread, `code`, the code that the inventory of the ABI
    /// is to give the outcome (planned), in `x0` and the values after it, in the
    /// form of the wait and with the bounds of the EL0 window. When `validate`
    /// refuses the context it writes no register: the refusal is no error of
    /// the completion, which has taken effect.
    pub(crate) fn write(self, context: &mut Context, bounds: &Bounds, code: u64) {
        let v = match self.outcome {
            Outcome::Success(values) => values,
            _ => [0; VALUES],
        };
        let _ = match self.form {
            Form::Two => context.set_return_values(bounds, code, v[0]),
            Form::Six => context.set_return_registers(bounds, [code, v[0], v[1], v[2], v[3], v[4]]),
        };
    }
}
