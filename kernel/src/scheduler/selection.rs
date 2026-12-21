//! The selection of the thread that runs: the walk of each run queue for
//! its first thread with credit, the choice of the highest class that has
//! one, the deadline of its dispatch and the wake time of an idle CPU.
//!
//! Feature: krepi.kernel.scheduling
//!
//! `choose` walks each run queue from its first thread and reads the credit
//! of each thread that it passes with `ledger::available`; a thread without
//! credit stays where it is. The walk, at most `RECORDS` threads, holds the
//! object table in a loop: it is one of the two exceptions to the subset.
//! Every sum of a deadline stays below $2^{64}$: the time slice and the
//! credit are below $2^{62}$, and `now` below $2^{63}$, by the premises of
//! time.

use super::copies::{record, set_record, set_state, slot_or_record, state_at};
use super::queues::{leave, queue};
use super::{
    CpuRecord, Dispatch, RECORDS, RunQueues, RunState, SchedulerError, Selection, ThreadState,
};
use crate::ledger::{self, Available, Class, Ledger};
use crate::objects::{ObjectTable, WriteKey};

/// The first thread with credit of a run queue.
#[derive(Clone, Copy)]
pub(super) struct Found {
    /// The slot of the thread before it.
    before: Option<u32>,
    /// Its slot.
    slot: u32,
    /// What `available` gives for it.
    available: Available,
}

/// What the walk of a run queue gives.
#[derive(Clone, Copy)]
pub(super) struct Walk {
    /// The first thread with credit.
    found: Option<Found>,
    /// Whether a thread without credit was passed over.
    throttled: bool,
    /// The end of the period that `available` gave, 0 when it read none.
    end: u64,
}

/// What `choose` takes from the three walks.
#[derive(Clone, Copy)]
pub(super) struct Pick {
    /// The chosen thread, with the class of its queue.
    found: Option<(Class, Found)>,
    /// Whether a ready thread passed over is throttled.
    throttled: bool,
    /// The end of the period.
    end: u64,
}

/// The walk of the run queue of `class` at `now`: the first thread whose
/// credit is above 0. A thread whose credit is 0 is throttled; one whose
/// reference does not resolve, which the composition never leaves in a
/// queue, is passed over as well. It walks at most `RECORDS` threads.
pub(super) fn walk(
    queues: &RunQueues,
    ledger: &Ledger,
    table: &ObjectTable<'_>,
    class: Class,
    now: u64,
) -> Walk {
    let mut at = queue(record(queues).queues, class).first;
    let mut previous = None;
    let mut throttled = false;
    let mut end = 0;
    let mut steps = 0;
    while steps < RECORDS {
        let slot = match at {
            Some(slot) => slot,
            None => {
                return Walk {
                    found: None,
                    throttled,
                    end,
                };
            }
        };
        let state = state_at(queues, slot);
        match ledger::available(ledger, table, state.thread, now) {
            Ok(available) => {
                if available.credit > 0 {
                    let found = Found {
                        before: previous,
                        slot,
                        available,
                    };
                    return Walk {
                        found: Some(found),
                        throttled,
                        end: available.end,
                    };
                }
                throttled = true;
                end = available.end;
            }
            Err(_) => {}
        }
        previous = Some(slot);
        at = state.next;
        steps += 1;
    }
    Walk {
        found: None,
        throttled,
        end,
    }
}

/// The walk of the highest class whose run queue has a thread with credit,
/// with whether a ready thread of any class is throttled and the end of the
/// period of a walk that read one.
pub(super) fn pick(control: Walk, interactive: Walk, background: Walk) -> Pick {
    let throttled = any_throttled(control, interactive, background);
    let end = period_end(control, interactive, background);
    let found = match control.found {
        Some(found) => Some((Class::Control, found)),
        None => match interactive.found {
            Some(found) => Some((Class::Interactive, found)),
            None => match background.found {
                Some(found) => Some((Class::Background, found)),
                None => None,
            },
        },
    };
    Pick {
        found,
        throttled,
        end,
    }
}

/// Whether one of the three walks passed over a throttled thread.
fn any_throttled(control: Walk, interactive: Walk, background: Walk) -> bool {
    control.throttled || interactive.throttled || background.throttled
}

/// The end of the period of the first of the three walks that read one; the
/// three give the same end, that of the period of `now`.
fn period_end(control: Walk, interactive: Walk, background: Walk) -> u64 {
    if control.end != 0 {
        return control.end;
    }
    if interactive.end != 0 {
        return interactive.end;
    }
    background.end
}

/// The key of the slot of the chosen thread, or of the record when none is
/// chosen.
pub(super) fn chosen_key(pick: Pick) -> WriteKey {
    match pick.found {
        Some((_, found)) => slot_or_record(Some(found.slot)),
        None => slot_or_record(None),
    }
}

/// The key of the slot of the thread before the chosen one in its queue, or
/// of the record when it is the first or none is chosen.
pub(super) fn before_key(pick: Pick) -> WriteKey {
    match pick.found {
        Some((_, found)) => slot_or_record(found.before),
        None => slot_or_record(None),
    }
}

/// The smaller of two values.
fn smaller(a: u64, b: u64) -> u64 {
    if a < b { a } else { b }
}

/// The smaller of a value and an optional bound.
fn bounded(value: u64, bound: Option<u64>) -> u64 {
    match bound {
        Some(bound) => smaller(value, bound),
        None => value,
    }
}

/// The wake time of an idle CPU: the earlier of the end of the period, when
/// a ready thread is throttled, and the external deadline; none when
/// neither applies.
fn wake(throttled: bool, end: u64, external: Option<u64>) -> Option<u64> {
    if throttled {
        return Some(bounded(end, external));
    }
    external
}

/// The body of `choose`: no dispatch (`InvalidState`), then the dispatch of
/// the chosen thread or the wake time of an idle CPU.
pub(super) fn choose(
    queues: &mut RunQueues,
    pick: Pick,
    now: u64,
    external: Option<u64>,
) -> Result<Selection, SchedulerError> {
    let current = record(queues);
    match current.current {
        Some(_) => return Err(SchedulerError::InvalidState),
        None => {}
    }
    match pick.found {
        Some((class, found)) => Ok(dispatch(queues, class, found, now, external)),
        None => {
            let timer = wake(pick.throttled, pick.end, external);
            set_record(queues, CpuRecord { timer, ..current });
            Ok(Selection::Idle(timer))
        }
    }
}

/// The dispatch of the thread `found` of the run queue of `class` at `now`:
/// it leaves the queue and runs, with the deadline
/// $\min(now + s, now + a, p, e)$, which is also the timer deadline.
fn dispatch(
    queues: &mut RunQueues,
    class: Class,
    found: Found,
    now: u64,
    external: Option<u64>,
) -> Selection {
    let state = state_at(queues, found.slot);
    leave(queues, class, found.slot, found.before);
    set_state(
        queues,
        found.slot,
        ThreadState {
            state: RunState::Running,
            next: None,
            ..state
        },
    );
    let available = found.available;
    let limit = smaller(now + state.left, now + available.credit);
    let deadline = bounded(smaller(limit, available.end), external);
    let dispatch = Dispatch {
        thread: state.thread,
        owner: available.owner,
        start: now,
        deadline,
        class: available.effective,
    };
    let current = record(queues);
    set_record(
        queues,
        CpuRecord {
            current: Some(dispatch),
            timer: Some(deadline),
            ..current
        },
    );
    Selection::Thread(state.thread, deadline)
}
