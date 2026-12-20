//! The stops of a dispatch, `preempt`, `yield_now` and `block`, with the
//! charge that every stop makes, and the end of the current dispatch that
//! `remove` shares.
//!
//! Feature: krepi.kernel.scheduling
//!
//! A stop charges the interval from the start of the dispatch, or from its
//! last charge by `requeue`, to `now` to the owner of its context with
//! `ledger::charge`, and takes it from the time slice left, down to 0. The
//! plan that the checks give decides the charge, which [`settle`] makes or
//! not: it holds the object table under a branch, the other exception to the
//! subset. Every stop clears the reschedule flag and the timer deadline.

use super::copies::{NOWHERE, record, record_key, set_record, set_state, slot_key, state_at};
use super::queues::{join_head, join_tail, tail_key as queue_tail};
use super::{CpuRecord, Dispatch, RunQueues, RunState, SchedulerError, ThreadState};
use crate::ledger::{self, Available, Class, Ledger, LedgerError};
use crate::objects::{ObjectRef, ObjectTable, WriteKey, WriteSet};

/// The charge of a stop: the thread that ran, the owner of the context of
/// its dispatch and the time from which the dispatch has not been charged.
#[derive(Clone, Copy)]
pub(super) struct Charge {
    /// The thread that ran.
    thread: ObjectRef,
    /// The owner of the context of the dispatch.
    owner: ObjectRef,
    /// The start of the interval.
    since: u64,
}

/// The charge of the dispatch `dispatch`.
pub(super) fn charge(dispatch: Dispatch) -> Charge {
    Charge {
        thread: dispatch.thread,
        owner: dispatch.owner,
        since: dispatch.start,
    }
}

/// The charge `charge` to `now` with `ledger::charge`, or none. It is the
/// only function of the stops that holds the object table under a branch.
pub(super) fn settle(
    ledger: &mut Ledger,
    table: &ObjectTable<'_>,
    buffer: &mut WriteSet,
    charge: Option<Charge>,
    now: u64,
) -> Result<(), LedgerError> {
    match charge {
        Some(charge) => ledger::charge(
            ledger,
            table,
            buffer,
            charge.thread,
            charge.owner,
            charge.since,
            now,
        ),
        None => Ok(()),
    }
}

/// The error of a charge or of `available`: `WrongPool` as it is and every
/// other as `StaleReference`. The composition keeps the thread and the
/// owner of a dispatch live while it runs, so no composer meets it.
pub(super) fn from_ledger(error: LedgerError) -> SchedulerError {
    match error {
        LedgerError::WrongPool => SchedulerError::WrongPool,
        _ => SchedulerError::StaleReference,
    }
}

/// The current dispatch of the record, `InvalidState` without one: the
/// check of `yield_now` and `block`.
pub(super) fn current_plan(queues: &RunQueues) -> Result<Dispatch, SchedulerError> {
    match record(queues).current {
        Some(dispatch) => Ok(dispatch),
        None => Err(SchedulerError::InvalidState),
    }
}

/// The current dispatch of the record when its deadline is not later than
/// `now` or the reschedule flag is set, and `InvalidState` otherwise: the
/// check of `preempt`.
pub(super) fn preempt_plan(queues: &RunQueues, now: u64) -> Result<Dispatch, SchedulerError> {
    let current = record(queues);
    let dispatch = match current.current {
        Some(dispatch) => dispatch,
        None => return Err(SchedulerError::InvalidState),
    };
    if dispatch.deadline <= now {
        return Ok(dispatch);
    }
    if current.flag {
        return Ok(dispatch);
    }
    Err(SchedulerError::InvalidState)
}

/// The charge that a stop makes: that of its dispatch when its checks pass,
/// and none otherwise.
pub(super) fn charge_of(plan: Result<Dispatch, SchedulerError>) -> Option<Charge> {
    match plan {
        Ok(dispatch) => Some(charge(dispatch)),
        Err(_) => None,
    }
}

/// The thread that a stop stops: that of its dispatch, or the reference
/// that no thread has when its checks fail, whose credit does not resolve.
pub(super) fn thread_of(plan: Result<Dispatch, SchedulerError>) -> ObjectRef {
    match plan {
        Ok(dispatch) => dispatch.thread,
        Err(_) => NOWHERE,
    }
}

/// The key of the thread slot of the thread that a stop stops, or of the
/// record when its checks fail.
pub(super) fn stopped_key(plan: Result<Dispatch, SchedulerError>) -> WriteKey {
    match plan {
        Ok(dispatch) => slot_key(dispatch.thread.slot),
        Err(_) => record_key(),
    }
}

/// The time slice left of a thread with `left` ticks left whose dispatch
/// ran from `since` to `now`: the slice left less the interval, at least 0.
pub(super) fn remaining(left: u64, since: u64, now: u64) -> u64 {
    let used = if now > since { now - since } else { 0 };
    if used >= left { 0 } else { left - used }
}

/// The credit and the effective class of a stopped thread after the charge,
/// or, for a credit that does not resolve, which no composer meets, no
/// credit and the class of its last queue.
fn credit_and_class(credit: Result<Available, LedgerError>, state: ThreadState) -> (u64, Class) {
    match credit {
        Ok(available) => (available.credit, available.effective),
        Err(_) => (0, state.queue),
    }
}

/// Whether a stopped thread with credit `credit` and `left` ticks of its
/// time slice left returns to the head of its queue: with credit and with
/// time slice left.
fn at_head(credit: u64, left: u64) -> bool {
    credit > 0 && left > 0
}

/// The key of the item that the placement of `preempt` writes besides the
/// thread slot and the record: the slot of the last thread of the queue when
/// the thread joins the tail, and the record otherwise.
pub(super) fn placed_key(
    queues: &RunQueues,
    plan: Result<Dispatch, SchedulerError>,
    credit: Result<Available, LedgerError>,
    now: u64,
) -> WriteKey {
    let dispatch = match plan {
        Ok(dispatch) => dispatch,
        Err(_) => return record_key(),
    };
    let state = state_at(queues, dispatch.thread.slot);
    let left = remaining(state.left, dispatch.start, now);
    let (credit, class) = credit_and_class(credit, state);
    if at_head(credit, left) {
        record_key()
    } else {
        queue_tail(queues, class)
    }
}

/// The key of the item that `yield_now` writes besides the thread slot and
/// the record: the slot of the last thread of the queue of its effective
/// class, or the record.
pub(super) fn tail_key(
    queues: &RunQueues,
    plan: Result<Dispatch, SchedulerError>,
    credit: Result<Available, LedgerError>,
) -> WriteKey {
    let dispatch = match plan {
        Ok(dispatch) => dispatch,
        Err(_) => return record_key(),
    };
    let state = state_at(queues, dispatch.thread.slot);
    let (_, class) = credit_and_class(credit, state);
    queue_tail(queues, class)
}

/// The end of the current dispatch: no dispatch, no timer deadline and the
/// reschedule flag clear.
pub(super) fn end_dispatch(queues: &mut RunQueues) {
    let current = record(queues);
    set_record(
        queues,
        CpuRecord {
            current: None,
            timer: None,
            flag: false,
            ..current
        },
    );
}

/// The dispatch of a stop whose checks passed and whose charge was made:
/// the error of the plan, or that of the charge, which no composer meets.
fn stopped(
    plan: Result<Dispatch, SchedulerError>,
    charged: Result<(), LedgerError>,
) -> Result<Dispatch, SchedulerError> {
    let dispatch = match plan {
        Ok(dispatch) => dispatch,
        Err(error) => return Err(error),
    };
    match charged {
        Ok(()) => Ok(dispatch),
        Err(error) => Err(from_ledger(error)),
    }
}

/// The body of `preempt`: the thread ready at the head with the rest of its
/// slice, or at the tail with a whole slice, and the dispatch ended.
pub(super) fn preempt(
    queues: &mut RunQueues,
    plan: Result<Dispatch, SchedulerError>,
    charged: Result<(), LedgerError>,
    credit: Result<Available, LedgerError>,
    now: u64,
) -> Result<(), SchedulerError> {
    let dispatch = stopped(plan, charged)?;
    let slot = dispatch.thread.slot;
    let state = state_at(queues, slot);
    let left = remaining(state.left, dispatch.start, now);
    let (credit, class) = credit_and_class(credit, state);
    let ready = ThreadState {
        state: RunState::Ready,
        ..state
    };
    if at_head(credit, left) {
        join_head(queues, class, slot, ThreadState { left, ..ready });
    } else {
        let whole = queues.slice;
        join_tail(
            queues,
            class,
            slot,
            ThreadState {
                left: whole,
                ..ready
            },
        );
    }
    end_dispatch(queues);
    Ok(())
}

/// The body of `yield_now`: the thread ready at the tail with a whole slice,
/// and the dispatch ended.
pub(super) fn yield_now(
    queues: &mut RunQueues,
    plan: Result<Dispatch, SchedulerError>,
    charged: Result<(), LedgerError>,
    credit: Result<Available, LedgerError>,
) -> Result<(), SchedulerError> {
    let dispatch = stopped(plan, charged)?;
    let slot = dispatch.thread.slot;
    let state = state_at(queues, slot);
    let (_, class) = credit_and_class(credit, state);
    let whole = queues.slice;
    join_tail(
        queues,
        class,
        slot,
        ThreadState {
            state: RunState::Ready,
            left: whole,
            ..state
        },
    );
    end_dispatch(queues);
    Ok(())
}

/// The body of `block`: the thread blocked with the rest of its slice, and
/// the dispatch ended.
pub(super) fn block(
    queues: &mut RunQueues,
    plan: Result<Dispatch, SchedulerError>,
    charged: Result<(), LedgerError>,
    now: u64,
) -> Result<(), SchedulerError> {
    let dispatch = stopped(plan, charged)?;
    let slot = dispatch.thread.slot;
    let state = state_at(queues, slot);
    let left = remaining(state.left, dispatch.start, now);
    set_state(
        queues,
        slot,
        ThreadState {
            state: RunState::Blocked,
            next: None,
            left,
            ..state
        },
    );
    end_dispatch(queues);
    Ok(())
}
