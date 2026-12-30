//! Admission, readiness, removal and the move of a thread whose context a
//! loan has changed, on the copies of a scheduler record: the checks of
//! `admit`, `enqueue`, `remove` and `requeue` in their order, their plans,
//! the keys of the items that they write, and their writes; and the check of
//! `admit` of the class and the ceiling alone.
//!
//! Feature: krepi.kernel.scheduling
//!
//! A thread becomes ready at the tail of the queue of its class, with a
//! whole time slice when it is admitted or woken and with its slice left
//! when `requeue` moves it. While a dispatch runs, a thread that becomes
//! ready with credit and an effective class above that of the current
//! thread sets the reschedule flag. The plans of `remove` and `requeue` give
//! the keys that the entry stages and the charge that it makes.

use super::copies::{
    record, record_key, run_state, same, set_record, set_state, slot_key, slot_or_record, state_at,
};
use super::queues::{before, join_tail, leave, level, tail_key};
use super::stops::{Charge, charge, end_dispatch, from_ledger, remaining};
use super::{CpuRecord, Dispatch, RunQueues, RunState, SchedulerError, ThreadState};
use crate::ledger::{Admitter, Available, Class, LedgerError};
use crate::objects::{ObjectError, ObjectRef, Slot, WriteKey};

/// What the checks of `remove` and `requeue` give: the scheduling state of
/// the thread, its state, the slot of the thread before it in its queue when
/// it is ready, and the charge of the current dispatch when it is running.
#[derive(Clone, Copy)]
pub(super) struct Change {
    /// The scheduling state of the thread.
    state: ThreadState,
    /// Its state.
    run: RunState,
    /// The slot of the thread before it in its queue.
    before: Option<u32>,
    /// The charge of the current dispatch.
    charge: Option<Charge>,
}

/// The result of the resolution of a thread reference: `WrongPool` as it is
/// and every other error as `StaleReference`. For the kind thread `resolve`
/// gives no other error than these two.
fn resolution(resolved: Result<Slot, ObjectError>) -> Result<(), SchedulerError> {
    match resolved {
        Ok(_) => Ok(()),
        Err(ObjectError::WrongPool) => Err(SchedulerError::WrongPool),
        Err(_) => Err(SchedulerError::StaleReference),
    }
}

/// The reference that `admit` resolves as the creator: the creator's, or,
/// for the kernel domain, which has no thread, the thread's, whose result
/// the admission of the root does not read apart from its own.
pub(super) fn creator_reference(admitter: Admitter, thread: ObjectRef) -> ObjectRef {
    match admitter {
        Admitter::Kernel => thread,
        Admitter::Creator(creator) => creator,
    }
}

/// The class of the creator: control for the kernel domain; the effective
/// class that `available` gives for a thread without a source, its own; and
/// for one with a source, the class recorded at its admission, or the lowest
/// class when its scheduling state describes another thread.
fn creator_class(
    queues: &RunQueues,
    admitter: Admitter,
    credit: Result<Available, LedgerError>,
) -> Class {
    let creator = match admitter {
        Admitter::Kernel => return Class::Control,
        Admitter::Creator(creator) => creator,
    };
    let available = match credit {
        Ok(available) => available,
        Err(_) => return Class::Background,
    };
    if available.owner.slot == creator.slot {
        return available.effective;
    }
    let state = state_at(queues, creator.slot);
    if same(state.thread, creator) {
        state.class
    } else {
        Class::Background
    }
}

/// Check 3 of `admit`: `class` and `ceiling` are not above the class of the
/// creator (`AdmissionRejected`).
fn classes_within(
    queues: &RunQueues,
    admitter: Admitter,
    credit: Result<Available, LedgerError>,
    class: Class,
    ceiling: Class,
) -> Result<(), SchedulerError> {
    let above = level(creator_class(queues, admitter, credit));
    if level(class) > above {
        return Err(SchedulerError::AdmissionRejected);
    }
    if level(ceiling) > above {
        return Err(SchedulerError::AdmissionRejected);
    }
    Ok(())
}

/// The body of `check_class`: the creator resolves, and then check 3 of
/// `admit`.
pub(super) fn check_class(
    queues: &RunQueues,
    creator: ObjectRef,
    creator_slot: Result<Slot, ObjectError>,
    credit: Result<Available, LedgerError>,
    class: Class,
    ceiling: Class,
) -> Result<(), SchedulerError> {
    resolution(creator_slot)?;
    classes_within(queues, Admitter::Creator(creator), credit, class, ceiling)
}

/// Whether a thread made ready or moved with `credit` sets the reschedule
/// flag: while a dispatch runs, when it has credit and an effective class
/// above that of the current thread.
fn raises(current: Option<Dispatch>, credit: Result<Available, LedgerError>) -> bool {
    let dispatch = match current {
        Some(dispatch) => dispatch,
        None => return false,
    };
    let available = match credit {
        Ok(available) => available,
        Err(_) => return false,
    };
    if available.credit == 0 {
        return false;
    }
    level(available.effective) > level(dispatch.class)
}

/// Sets the reschedule flag in the copy of the record.
fn set_flag(queues: &mut RunQueues) {
    let current = record(queues);
    set_record(
        queues,
        CpuRecord {
            flag: true,
            ..current
        },
    );
}

/// The body of `admit`: checks 1 to 3 in their order, then the thread at
/// the tail of the queue of its class and the reschedule flag.
pub(super) fn admit(
    queues: &mut RunQueues,
    admitter: Admitter,
    creator_slot: Result<Slot, ObjectError>,
    creator_credit: Result<Available, LedgerError>,
    thread: ObjectRef,
    thread_slot: Result<Slot, ObjectError>,
    credit: Result<Available, LedgerError>,
    class: Class,
    ceiling: Class,
) -> Result<(), SchedulerError> {
    resolution(creator_slot)?;
    resolution(thread_slot)?;
    match run_state(state_at(queues, thread.slot), thread) {
        RunState::New => {}
        _ => return Err(SchedulerError::InvalidState),
    }
    classes_within(queues, admitter, creator_credit, class, ceiling)?;
    let flag = raises(record(queues).current, credit);
    let admitted = ThreadState {
        thread,
        state: RunState::Ready,
        class,
        queue: class,
        next: None,
        left: queues.slice,
    };
    join_tail(queues, class, thread.slot, admitted);
    if flag {
        set_flag(queues);
    }
    Ok(())
}

/// The key of the item that a thread joining the tail of the queue of its
/// effective class writes besides its own slot and the record: the slot of
/// the last thread of that queue, or the record.
pub(super) fn joined_key(queues: &RunQueues, credit: Result<Available, LedgerError>) -> WriteKey {
    match credit {
        Ok(available) => tail_key(queues, available.effective),
        Err(_) => record_key(),
    }
}

/// The body of `enqueue`: the thread resolves and is blocked, then it joins
/// the tail of the queue of its effective class with a whole time slice, and
/// the reschedule flag.
pub(super) fn enqueue(
    queues: &mut RunQueues,
    thread: ObjectRef,
    thread_slot: Result<Slot, ObjectError>,
    credit: Result<Available, LedgerError>,
) -> Result<(), SchedulerError> {
    resolution(thread_slot)?;
    let state = state_at(queues, thread.slot);
    match run_state(state, thread) {
        RunState::Blocked => {}
        _ => return Err(SchedulerError::InvalidState),
    }
    let class = match credit {
        Ok(available) => available.effective,
        Err(error) => return Err(from_ledger(error)),
    };
    let flag = raises(record(queues).current, credit);
    let woken = ThreadState {
        state: RunState::Ready,
        left: queues.slice,
        ..state
    };
    join_tail(queues, class, thread.slot, woken);
    if flag {
        set_flag(queues);
    }
    Ok(())
}

/// The checks of `remove`: the thread resolves and is ready, running or
/// blocked (`InvalidState`); the plan of its removal.
pub(super) fn removal(
    queues: &RunQueues,
    thread: ObjectRef,
    thread_slot: Result<Slot, ObjectError>,
) -> Result<Change, SchedulerError> {
    resolution(thread_slot)?;
    let state = state_at(queues, thread.slot);
    let run = run_state(state, thread);
    let (before, charge) = match run {
        RunState::Ready => (before(queues, state.queue, thread.slot), None),
        RunState::Running => (None, current_charge(record(queues).current)),
        RunState::Blocked => (None, None),
        _ => return Err(SchedulerError::InvalidState),
    };
    Ok(Change {
        state,
        run,
        before,
        charge,
    })
}

/// The checks of `requeue`: those of `remove`, and the thread is not
/// blocked (`InvalidState`).
pub(super) fn requeueing(
    queues: &RunQueues,
    thread: ObjectRef,
    thread_slot: Result<Slot, ObjectError>,
) -> Result<Change, SchedulerError> {
    let change = removal(queues, thread, thread_slot)?;
    match change.run {
        RunState::Blocked => Err(SchedulerError::InvalidState),
        _ => Ok(change),
    }
}

/// The charge of the current dispatch, if there is one.
fn current_charge(current: Option<Dispatch>) -> Option<Charge> {
    match current {
        Some(dispatch) => Some(charge(dispatch)),
        None => None,
    }
}

/// The charge that `remove` or `requeue` makes: that of the current
/// dispatch, for the current thread, and none otherwise.
pub(super) fn change_charge(plan: Result<Change, SchedulerError>) -> Option<Charge> {
    match plan {
        Ok(change) => change.charge,
        Err(_) => None,
    }
}

/// The key of the slot of the thread before a ready thread in its queue,
/// or the record for the current thread, or `other`.
pub(super) fn before_key(plan: Result<Change, SchedulerError>, other: WriteKey) -> WriteKey {
    let change = match plan {
        Ok(change) => change,
        Err(_) => return other,
    };
    match change.run {
        RunState::Ready => slot_or_record(change.before),
        RunState::Running => record_key(),
        _ => other,
    }
}

/// The key of the third item of `remove`: the record for a ready or the
/// current thread, and otherwise the thread slot of `thread` again.
pub(super) fn removal_record_key(
    plan: Result<Change, SchedulerError>,
    thread: ObjectRef,
) -> WriteKey {
    let change = match plan {
        Ok(change) => change,
        Err(_) => return slot_key(thread.slot),
    };
    match change.run {
        RunState::Blocked => slot_key(thread.slot),
        _ => record_key(),
    }
}

/// The body of `remove`: the end of the current dispatch, or the thread out
/// of its queue, and the thread removed.
pub(super) fn remove(
    queues: &mut RunQueues,
    plan: Result<Change, SchedulerError>,
    charged: Result<(), LedgerError>,
) -> Result<(), SchedulerError> {
    let change = changed(plan, charged)?;
    let slot = change.state.thread.slot;
    match change.run {
        RunState::Ready => leave(queues, change.state.queue, slot, change.before),
        RunState::Running => end_dispatch(queues),
        _ => {}
    }
    let state = state_at(queues, slot);
    let removed = ThreadState {
        state: RunState::Removed,
        next: None,
        ..state
    };
    set_state(queues, slot, removed);
    Ok(())
}

/// The plan of an entry whose checks passed and whose charge was made: the
/// error of the plan, or that of the charge, which no composer meets.
fn changed(
    plan: Result<Change, SchedulerError>,
    charged: Result<(), LedgerError>,
) -> Result<Change, SchedulerError> {
    let change = plan?;
    match charged {
        Ok(()) => Ok(change),
        Err(error) => Err(from_ledger(error)),
    }
}

/// The key of the slot of the last thread of the new queue of a ready
/// thread, or the record.
pub(super) fn requeue_tail_key(
    queues: &RunQueues,
    plan: Result<Change, SchedulerError>,
    credit: Result<Available, LedgerError>,
) -> WriteKey {
    let change = match plan {
        Ok(change) => change,
        Err(_) => return record_key(),
    };
    match (change.run, credit) {
        (RunState::Ready, Ok(available)) => tail_key(queues, available.effective),
        _ => record_key(),
    }
}

/// The body of `requeue`: the current dispatch continued from `now` on the
/// new context, or the ready thread at the tail of its new queue.
pub(super) fn requeue(
    queues: &mut RunQueues,
    plan: Result<Change, SchedulerError>,
    charged: Result<(), LedgerError>,
    credit: Result<Available, LedgerError>,
    now: u64,
) -> Result<(), SchedulerError> {
    let change = changed(plan, charged)?;
    let available = match credit {
        Ok(available) => available,
        Err(error) => return Err(from_ledger(error)),
    };
    match change.run {
        RunState::Running => continued(queues, change, available, now),
        _ => moved(queues, change, available),
    }
    Ok(())
}

/// The current dispatch, charged up to `now`, continued from `now` on the
/// context that `available` gives with its deadline, and the reschedule flag
/// set; a running thread is the current one, so the dispatch is there.
fn continued(queues: &mut RunQueues, change: Change, available: Available, now: u64) {
    let current = record(queues);
    let dispatch = match current.current {
        Some(dispatch) => dispatch,
        None => return,
    };
    let left = remaining(change.state.left, dispatch.start, now);
    let slot = change.state.thread.slot;
    set_state(
        queues,
        slot,
        ThreadState {
            left,
            ..change.state
        },
    );
    let continued = Dispatch {
        owner: available.owner,
        start: now,
        class: available.effective,
        ..dispatch
    };
    set_record(
        queues,
        CpuRecord {
            current: Some(continued),
            flag: true,
            ..current
        },
    );
}

/// The ready thread out of its old queue and at the tail of the queue of
/// its new effective class with its time slice left, and the reschedule
/// flag.
fn moved(queues: &mut RunQueues, change: Change, available: Available) {
    let slot = change.state.thread.slot;
    leave(queues, change.state.queue, slot, change.before);
    let flag = raises(record(queues).current, Ok(available));
    let state = state_at(queues, slot);
    join_tail(queues, available.effective, slot, state);
    if flag {
        set_flag(queues);
    }
}
