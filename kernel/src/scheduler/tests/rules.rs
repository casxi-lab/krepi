//! The rules of the contract's testing obligations besides the run queues
//! and the write sets: the four limits of a deadline and the wake time of
//! an idle CPU, preemption with the reschedule flag and at the timer
//! interrupt, the states of a thread, the order of the errors of a composed
//! admission, and the check of the class and the ceiling made alone.
//!
//! Feature: krepi.kernel.scheduling

use super::*;
use Class::{Background, Control, Interactive};
use SchedulerError::{AdmissionRejected, InvalidState, StaleReference, WrongPool};

/// Each of the four limits decides the deadline of a dispatch once: the
/// time slice left, the credit, the end of the period and the external
/// deadline; an idle CPU wakes at the end of the period when a thread is
/// throttled, at the external deadline, at the earlier of the two, or not
/// at all.
#[test]
fn each_limit_decides_the_deadline_and_the_wake_time() {
    let mut store = Store::new();
    let mut bench = Bench::new(&mut store, BUDGET, 10);
    let a = bench.admit(Control, 13, 0).expect("a");
    bench.runs(0, None, a, 10);
    assert_eq!(bench.preempt(10), Ok(()));
    bench.runs(10, None, a, 13);
    assert_eq!(bench.preempt(13), Ok(()));
    bench.idles(13, None, Some(100));
    bench.idles(13, Some(50), Some(50));
    bench.idles(13, Some(150), Some(100));
    bench.runs(100, Some(105), a, 105);
    assert_eq!(bench.preempt(105), Ok(()));
    assert_eq!((bench.left(a), bench.credit(a, 197)), (5, 8));
    bench.runs(197, None, a, 200);
    assert_eq!(bench.block(199), Ok(()));
    bench.idles(199, None, None);
    bench.idles(199, Some(300), Some(300));
}

/// A schedule of 400 periods against budgets that count one tick after the other: a
/// thread of each class with the cap of its class, whose dispatches stop at their
/// deadlines or up to 12 ticks later. Each `choose` takes the highest class with
/// credit, so none but the control thread while that has it. The CPU idles only while
/// no thread has credit, until the end of the period, after which no deadline comes.
#[test]
fn a_schedule_gives_the_cpu_by_class_and_credit() {
    let mut store = Store::new();
    let mut bench = Bench::new(&mut store, BUDGET, 10);
    let admitted = [(Background, 20), (Interactive, 50), (Control, 20)];
    let admitted = admitted.map(|(class, budget)| (bench.admit(class, budget, 0), budget));
    let (mut draw, mut spent, mut now, mut ends, mut idles) = (Draw(1), [0; 3], 0, 0, 0);
    while now < 40_000 {
        let end = (now / 100 + 1) * 100;
        let first = (0..3).rev().find(|at| spent[*at] < admitted[*at].1);
        let stop = match bench.choose(now, None).expect("no dispatch") {
            Selection::Thread(thread, deadline) => {
                assert_eq!(Some(Ok(thread)), first.map(|at| admitted[at].0), "{now}");
                assert!(deadline <= end, "{now}");
                ends += u32::from(deadline == end);
                let stop = deadline + draw.below(13);
                assert_eq!(bench.preempt(stop), Ok(()));
                stop
            }
            Selection::Idle(wake) => {
                assert_eq!((first, wake), (None, Some(end)), "{now}");
                idles += 1;
                end
            }
        };
        for tick in now + 1..=stop {
            first.into_iter().for_each(|at| spent[at] += 1);
            if tick % 100 == 0 {
                let credited = |at: usize| spent[at].saturating_sub(admitted[at].1);
                spent = [0, 1, 2].map(credited);
            }
        }
        now = stop;
    }
    assert!(ends > 0 && idles > 0, "{ends} {idles}");
}

/// A thread of a higher class that a system call of the current thread
/// makes ready sets the reschedule flag, so it runs at the return of that
/// call, before the deadline; a thread made ready on an idle CPU sets none;
/// and a flag set for a dispatch that stops in the same operation does not
/// reach the next dispatch, whose early preemption is refused.
#[test]
fn a_higher_class_made_ready_by_a_call_runs_at_its_return() {
    let mut store = Store::new();
    let mut bench = Bench::new(&mut store, BUDGET, 10);
    let high = bench.admit(Control, 20, 0).expect("high");
    let low = bench.admit(Background, 20, 0).expect("low");
    bench.runs(0, None, high, 10);
    assert_eq!(bench.block(1), Ok(()));
    bench.runs(1, None, low, 11);
    assert_eq!(bench.enqueue(high, 3), Ok(()));
    assert!(bench.flag());
    assert_eq!(bench.preempt(3), Ok(()));
    assert_eq!((bench.flag(), bench.left(low)), (false, 8));
    bench.runs(3, None, high, 13);
    assert_eq!(bench.block(4), Ok(()));
    assert_eq!(bench.enqueue(high, 4), Ok(()));
    assert!(!bench.flag());
    bench.runs(4, None, high, 14);
    assert_eq!(bench.block(5), Ok(()));
    bench.runs(5, None, low, 13);
    let woken = bench.compose(|queues, ledger, table, buffer| {
        enqueue(queues, ledger, table, buffer, high, 6)?;
        block(queues, ledger, table, buffer, 6)
    });
    assert_eq!(woken, Ok(()));
    bench.runs(6, None, high, 16);
    assert!(!bench.flag());
    bench.refuses(InvalidState, &[high, low], 7, |bench| bench.preempt(7));
}

/// Time makes a thread of a higher class ready at the timer interrupt: the
/// expiry of its sleep at the external deadline of the lower dispatch, and
/// the replenishment of its context at the end of the period, which ends
/// the lower dispatch.
#[test]
fn a_higher_class_made_ready_by_time_runs_at_the_timer_interrupt() {
    let mut store = Store::new();
    let mut bench = Bench::new(&mut store, BUDGET, 10);
    let high = bench.admit(Control, 15, 0).expect("high");
    let low = bench.admit(Interactive, 50, 0).expect("low");
    bench.runs(0, None, high, 10);
    assert_eq!(bench.block(5), Ok(()));
    bench.runs(5, Some(8), low, 8);
    assert_eq!(bench.enqueue(high, 8), Ok(()));
    assert_eq!(bench.preempt(8), Ok(()));
    bench.runs(8, None, high, 18);
    assert_eq!(bench.preempt(18), Ok(()));
    assert_eq!(bench.credit(high, 18), 0);
    bench.runs(18, None, low, 25);
    assert_eq!(bench.block(19), Ok(()));
    bench.idles(19, Some(95), Some(95));
    assert_eq!(bench.enqueue(low, 95), Ok(()));
    bench.runs(95, None, low, 100);
    assert_eq!(bench.preempt(100), Ok(()));
    bench.runs(100, None, high, 110);
}

/// A thread is admitted once: a second admission is refused while it is
/// ready and after its removal, before its slot is released; a new thread
/// is in no run queue and is never chosen.
#[test]
fn a_thread_is_admitted_once_and_a_new_thread_is_never_chosen() {
    let mut store = Store::new();
    let mut bench = Bench::new(&mut store, ROUND_ROBIN, 10);
    let root = bench.root;
    let a = bench.admit(Interactive, PEER, 0).expect("a");
    let again = |bench: &mut Bench<'_>| {
        let budget = amounts(Interactive, 1);
        bench.admit_by(root, a, Interactive, budget, Interactive, 0)
    };
    let error = Refused::Scheduler(InvalidState);
    bench.refuses(error, &[root, a], 0, again);
    assert_eq!(bench.remove(a, 0), Ok(()));
    bench.refuses(error, &[root, a], 0, again);
    let new = bench.occupy();
    let b = bench.admit(Interactive, PEER, 0).expect("b");
    assert_eq!(bench.state(new), RunState::New);
    assert_eq!(bench.queue(Interactive), [b.slot]);
    for now in [0, 1, 2] {
        bench.runs(now, None, b, now + 10);
        assert_eq!(bench.yield_now(now + 1), Ok(()));
    }
    assert_eq!(bench.remove(b, 3), Ok(()));
    bench.idles(3, None, None);
}

/// The composed admission of a thread that is not new gives
/// `InvalidConfiguration` of `ledger::admit` for a budget of 0, which the
/// form of the arguments checks first, and `InvalidState` for a class above
/// the creator's, since the object state comes before the quota; for a new
/// thread, a class or a ceiling above the creator's is `AdmissionRejected`
/// of `admit`, before the holdings of `ledger::admit`.
#[test]
fn the_composed_admission_reports_its_errors_in_order() {
    let mut store = Store::new();
    let mut bench = Bench::new(&mut store, BUDGET, 10);
    let root = bench.root;
    let a = bench.admit(Control, 10, 0).expect("a");
    let x = bench.admit(Background, 5, 0).expect("x");
    let n = bench.occupy();
    let cases = [
        (root, a, Control, amounts(Control, 0), Control),
        (x, a, Interactive, amounts(Interactive, 1), Interactive),
        (x, n, Interactive, amounts(Interactive, 1), Interactive),
        (x, n, Background, amounts(Background, 1), Control),
    ];
    let errors = [
        Refused::Ledger(LedgerError::InvalidConfiguration),
        Refused::Scheduler(InvalidState),
        Refused::Scheduler(AdmissionRejected),
        Refused::Scheduler(AdmissionRejected),
    ];
    for ((creator, thread, class, budget, ceiling), error) in cases.into_iter().zip(errors) {
        bench.refuses(error, &[root, a, x], 0, |bench| {
            bench.admit_by(creator, thread, class, budget, ceiling, 0)
        });
    }
}

/// What `check_class` gives for `creator` at `now`, which leaves the
/// scheduler record and the ledger as before, and what `admit` of the new
/// thread `thread` gives right after on the same state, whose write set is
/// then discarded.
fn checked_and_admitted(
    bench: &mut Bench<'_>,
    creator: ObjectRef,
    thread: ObjectRef,
    class: Class,
    ceiling: Class,
    now: u64,
) -> [Result<(), SchedulerError>; 2] {
    let (queues, ledger) = (&mut bench.queues, &mut bench.ledger);
    let (table, buffer) = (&bench.table, &mut bench.buffer);
    let before = (view(queues), ledger.snapshot());
    let checked = check_class(queues, ledger, table, creator, class, ceiling, now);
    assert!((view(queues), ledger.snapshot()) == before);
    let entry = Call::Admit(Admitter::Creator(creator), thread, class, ceiling);
    let admitted = call(entry, queues, ledger, table, buffer, now);
    buffer.discard();
    ledger.discard();
    queues.discard();
    [checked, admitted]
}

/// For a creator of each class, on its own context and on one that a thread
/// of the class control lends it, which makes its effective class control,
/// and for each of the 9 pairs of a class and a ceiling, the check made
/// alone and `admit` give `AdmissionRejected` when one of the two is above
/// the creator's own class and pass otherwise. For a creator that is not
/// live or of another pool, both give the error of its resolution, with the
/// lowest class and with the highest.
#[test]
fn the_class_checked_alone_gets_the_answer_of_the_admission() {
    let classes = [Control, Interactive, Background];
    for (own, class) in classes.into_iter().enumerate() {
        for lent in [false, true] {
            let mut store = Store::new();
            let mut bench = Bench::new(&mut store, BUDGET, 10);
            let (root, now) = (bench.root, 7);
            let lender = bench.admit(Control, 5, 0).expect("the lender");
            let creator = bench.admit_new(root, class, amounts(class, 5), Control, 0);
            let creator = creator.expect("the creator");
            if lent {
                let moved = bench.compose(|queues, ledger, table, buffer| {
                    let lent = ledger::lend(ledger, table, buffer, lender, creator);
                    lent.map_err(Refused::Ledger)?;
                    requeue(queues, ledger, table, buffer, creator, now).map_err(Refused::Scheduler)
                });
                assert_eq!(moved, Ok(()));
                assert_eq!(bench.available(creator, now).effective, Control);
            }
            let thread = bench.occupy();
            for (asked, first) in classes.into_iter().enumerate() {
                for (limit, ceiling) in classes.into_iter().enumerate() {
                    let expected = match asked < own || limit < own {
                        true => Err(AdmissionRejected),
                        false => Ok(()),
                    };
                    let given =
                        checked_and_admitted(&mut bench, creator, thread, first, ceiling, now);
                    let what = (class, lent, first, ceiling);
                    assert_eq!(given, [expected; 2], "{what:?}");
                }
            }
            let gone = bench.occupy();
            bench.free(gone);
            for (creator, error) in [(gone, StaleReference), (WRONG_POOL, WrongPool)] {
                for class in [Background, Control] {
                    let given =
                        checked_and_admitted(&mut bench, creator, thread, class, class, now);
                    assert_eq!(given, [Err(error); 2]);
                }
            }
        }
    }
}
