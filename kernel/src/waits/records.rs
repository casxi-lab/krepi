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
use super::{
    Completion, ENTRIES, Form, IpcWait, Links, Outcome, Queue, VALUES, Wait, WaitCopies, WaitKind,
    Waits, WaitsError,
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

/// The notification in whose two queues the thread of the pending wait `wait`
/// is, or none.
fn waited_on(wait: Wait) -> Option<ObjectRef> {
    match wait.kind {
        WaitKind::Notification => wait.source,
        _ => None,
    }
}

/// The keys of the items that the end of the pending wait `wait` writes: the
/// slot of its thread and the neighbours of the thread in each queue that
/// holds it; for a queue that does not, the slot again, which adds no item.
pub(super) fn end_keys(waits: &Waits, copies: &WaitCopies, wait: Wait) -> [WriteKey; 7] {
    let slot = wait.thread.slot;
    let own = slot_key(slot);
    let table = deadlines::keys(deadlines::place_in(wait), slot);
    match waited_on(wait) {
        Some(object) => {
            let queue = Queue::Waiters(object);
            let place = queues::links_in(waits, copies, queue, slot);
            let waiters = queues::neighbour_keys(queue, place);
            let direct = queues::neighbour_keys(Queue::Direct(object), wait.direct);
            [
                own, waiters[0], waiters[1], direct[0], direct[1], table[1], table[2],
            ]
        }
        None => [own, own, own, own, own, table[1], table[2]],
    }
}

/// Takes the thread of the pending wait `wait` out of every queue of this page
/// that holds it: both queues of its notification, and the deadline table.
fn leave_queues(waits: &Waits, copies: &mut WaitCopies, wait: Wait) {
    let slot = wait.thread.slot;
    match waited_on(wait) {
        Some(object) => {
            leave(waits, copies, Queue::Waiters(object), slot);
            leave(waits, copies, Queue::Direct(object), slot);
        }
        None => {}
    }
    if wait.deadline != 0 {
        leave(waits, copies, Queue::Deadlines, slot);
    }
}

/// The writes of the end of the pending wait `wait`: its thread leaves the
/// queues, its record has no wait and the pause of the outcome, and the copies
/// hold its results. It gives the thread to make ready, or none.
pub(super) fn finish(
    waits: &Waits,
    copies: &mut WaitCopies,
    wait: Wait,
    outcome: Outcome,
) -> Option<ObjectRef> {
    let thread = wait.thread;
    let results = Some(Completion {
        thread,
        outcome,
        form: wait.form,
    });
    let (pause, completion, ready) = match outcome {
        Outcome::Revoked(entry, _) => (Some(entry), results, None),
        Outcome::Cancelled => (None, None, None),
        _ => (None, results, Some(thread)),
    };
    leave_queues(waits, copies, wait);
    let ended = Wait {
        kind: WaitKind::None,
        pause,
        ..wait_at(waits, copies, thread.slot)
    };
    set_wait(waits, copies, thread.slot, ended);
    copies.completion = completion;
    ready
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
    /// (planned) gives the outcome, in `x0` and the values after it, in the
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
