//! The beginning, the delivery and the end of a wait on the copies: the checks
//! of the entries, the changes of the record of the thread, the pause and the
//! results of an outcome, and their write into a saved context.
//!
//! Feature: krepi.kernel.ipc
//!
//! The end of a wait keeps the source, the entries, the generation, the
//! deadline and the form of its record: a record of the kind none has no
//! meaning but in its generation and its pause.

use super::copies::{UNLINKED, set_wait};
use super::deadlines::{join, leave};
use super::{
    Completion, Form, IpcWait, Links, Outcome, VALUES, Wait, WaitCopies, WaitKind, Waits,
    WaitsError,
};
use crate::capabilities::EntryRef;
use crate::context::{Bounds, Context};
use crate::objects::{ObjectError, ObjectRef, Slot};

/// The result of the resolution of a thread reference: `WrongPool` as it is
/// and every other error as `StaleReference`. For the kind thread `resolve`
/// gives no other error than these two.
pub(super) fn resolution(resolved: Result<Slot, ObjectError>) -> Result<(), WaitsError> {
    match resolved {
        Ok(_) => Ok(()),
        Err(ObjectError::WrongPool) => Err(WaitsError::WrongPool),
        Err(_) => Err(WaitsError::StaleReference),
    }
}

/// Whether the kind is that of a pending wait.
fn is_wait(kind: WaitKind) -> bool {
    match kind {
        WaitKind::None => false,
        _ => true,
    }
}

/// Whether the thread is paused.
fn is_paused(pause: Option<EntryRef>) -> bool {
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
    if deadline != 0 && deadline <= now {
        return Err(WaitsError::InvalidState);
    }
    if wait.generation == u64::MAX {
        return Err(WaitsError::GenerationExhausted);
    }
    Ok(())
}

/// The kind of the record of a wait that `begin` begins.
pub(super) fn kind_of(kind: IpcWait) -> WaitKind {
    match kind {
        IpcWait::Call => WaitKind::Call,
        IpcWait::Receive => WaitKind::Receive,
    }
}

/// The writes of `begin`: `wait` as the record of its thread, in no queue, and
/// the thread at `place` in the deadline table.
pub(super) fn start(waits: &Waits, copies: &mut WaitCopies, wait: Wait, place: Option<Links>) {
    let slot = wait.thread.slot;
    let deadlines = match place {
        Some(links) => links,
        None => UNLINKED,
    };
    set_wait(waits, copies, slot, Wait { deadlines, ..wait });
    copies.set_queue(waits, slot, UNLINKED);
    join(waits, copies, place, slot);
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

/// The writes of `complete`: the thread of `wait` leaves its place in the
/// deadline table, its record has no wait and the pause of the outcome, and
/// the copies hold its results. It gives the thread to make ready, or none.
pub(super) fn finish(
    waits: &Waits,
    copies: &mut WaitCopies,
    wait: Wait,
    place: Option<Links>,
    outcome: Outcome,
) -> Option<ObjectRef> {
    let thread = wait.thread;
    let results = Some(Completion {
        thread,
        outcome,
        form: wait.form,
    });
    let (pause, completion, ready) = match outcome {
        Outcome::Revoked(entry) => (Some(entry), results, None),
        Outcome::Cancelled => (None, None, None),
        _ => (None, results, Some(thread)),
    };
    let ended = Wait {
        kind: WaitKind::None,
        pause,
        deadlines: UNLINKED,
        ..wait
    };
    set_wait(waits, copies, thread.slot, ended);
    leave(waits, copies, place);
    copies.completion = completion;
    ready
}

impl Completion {
    /// `write(context, bounds, code)`: writes the results into the saved
    /// context of the thread, `code`, the code that the inventory of the ABI
    /// (planned) gives the outcome, in `x0` and the values after it, in the
    /// form of the wait and with the bounds of the EL0 window. When `validate`
    /// refuses the context it writes no register: the refusal is no error of
    /// the completion, which has taken effect.
    // Called by the composers of the write entries, which are planned.
    #[allow(dead_code)]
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
