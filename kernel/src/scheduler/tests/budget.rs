//! The frozen vectors of the contract with the budget fixture: those of
//! `src/scheduler/budget/` and `abi-clock-1`, each a test named after the
//! prototype's test that asserts the expected output of its row; the cases
//! whose entry belongs to the budget ledger are replayed with its entries.
//!
//! Feature: krepi.kernel.scheduling
//!
//! R is the root's thread, which admits every thread of a case unless the
//! row names another creator. A class that "keeps its spending" is read
//! through the credit of a thread that is admitted with every holding of the
//! class once the threads of the case are reaped.

use super::*;
use Class::{Background, Control, Interactive};
use SchedulerError::{InvalidState, StaleReference};

/// The bench of the budget fixture.
fn budget(store: &mut Store) -> Bench<'_> {
    Bench::new(store, BUDGET, 10)
}

/// The boot of one CPU with `budgets` and the time slice `slice` at the
/// frequency `frequency`: `Ledger::new` and then `validate_parameters`.
fn boot(budgets: Budgets, slice: u64, frequency: u64) -> Result<u64, Refused> {
    let ledger = Ledger::new(budgets, frequency, 0);
    ledger.map_err(Refused::Ledger)?;
    let parameters = Parameters {
        time_slice: slice,
        replenish_period: budgets.replenish_period,
    };
    validate_parameters(parameters, frequency).map_err(Refused::Scheduler)
}

/// `scheduler-budget-1`: with every class loaded, control runs its cap,
/// interactive its cap and background its cap in one period, then every
/// thread is throttled and the CPU idles until the end of the period.
#[test]
fn strict_classes_preserve_background_capacity_and_nominal_kernel_slack() {
    let mut store = Store::new();
    let mut bench = budget(&mut store);
    let b = bench.admit(Background, 20, 0).expect("b");
    let i = bench.admit(Interactive, 50, 0).expect("i");
    let c = bench.admit(Control, 20, 0).expect("c");
    for (round, thread) in [c, c, i, i, i, i, i, b, b].into_iter().enumerate() {
        let now = 10 * round as u64;
        bench.runs(now, None, thread, now + 10);
        assert_eq!(bench.preempt(now + 10), Ok(()));
    }
    bench.idles(90, None, Some(100));
    assert_eq!([c, i, b].map(|thread| bench.cpu_time(thread)), [20, 50, 20]);
    bench.runs(100, None, c, 110);
}

/// `scheduler-budget-2`: two peers rotate within their credit while the
/// lower class waits, and the lower class runs once both are throttled.
#[test]
fn peers_rotate_independently_of_lower_class_cursor() {
    let mut store = Store::new();
    let mut bench = budget(&mut store);
    let low = bench.admit(Background, 20, 0).expect("low");
    let a = bench.admit(Interactive, 25, 0).expect("a");
    let b = bench.admit(Interactive, 25, 0).expect("b");
    let dispatches = [
        (a, 0, 10),
        (b, 10, 20),
        (a, 20, 30),
        (b, 30, 40),
        (a, 40, 45),
        (b, 45, 50),
        (low, 50, 60),
    ];
    for (thread, now, deadline) in dispatches {
        bench.runs(now, None, thread, deadline);
        assert_eq!(bench.preempt(deadline), Ok(()));
    }
}

/// `scheduler-budget-3`: a control thread woken at the end of its sleep
/// preempts the background thread, which keeps the rest of its slice.
#[test]
fn sleeping_control_thread_preempts_lower_class_at_its_wake_deadline() {
    let mut store = Store::new();
    let mut bench = budget(&mut store);
    let high = bench.admit(Control, 20, 0).expect("high");
    let low = bench.admit(Background, 20, 0).expect("low");
    bench.runs(0, None, high, 10);
    assert_eq!(bench.block(2), Ok(()));
    bench.runs(2, Some(7), low, 7);
    assert_eq!(bench.enqueue(high, 7), Ok(()));
    assert!(bench.flag());
    assert_eq!(bench.preempt(7), Ok(()));
    assert_eq!(bench.queue(Background), [low.slot]);
    assert_eq!(bench.left(low), 5);
    assert_eq!(bench.credit(high, 7), 18);
    bench.runs(7, None, high, 17);
}

/// `scheduler-budget-5`: the slice, the credit and the end of the period
/// each end a dispatch.
#[test]
fn quantum_budget_and_period_boundaries_independently_limit_dispatch() {
    let mut store = Store::new();
    let mut bench = budget(&mut store);
    let a = bench.admit(Control, 13, 0).expect("a");
    for (now, deadline) in [(0, 10), (10, 13), (197, 200)] {
        bench.runs(now, None, a, deadline);
        assert_eq!(bench.preempt(deadline), Ok(()));
    }
    assert_eq!(
        (bench.queue(Control), bench.left(a)),
        ([a.slot].to_vec(), 7)
    );
    let given = bench.available(a, 200);
    assert_eq!((given.credit, given.end), (13, 300));
}

/// `scheduler-budget-7`: a cap of 0 refuses the admissions of its class
/// alone.
#[test]
fn zero_class_caps_disable_admission_without_disabling_other_classes() {
    let mut store = Store::new();
    let budgets = Budgets {
        control_cap: 0,
        ..BUDGET
    };
    let mut bench = Bench::new(&mut store, budgets, 10);
    let root = bench.root;
    let error = Refused::Ledger(LedgerError::AdmissionRejected);
    bench.refuses(error, &[root], 0, |bench| bench.admit(Control, 1, 0));
    let a = bench.admit(Background, 1, 0).expect("a");
    bench.runs(0, None, a, 1);
}

/// `scheduler-budget-failures-1`: the period, the time slice and caps beyond
/// the period are refused at boot.
#[test]
fn invalid_configuration_and_sum_overflow_are_rejected() {
    let refused = Err(Refused::Ledger(LedgerError::InvalidConfiguration));
    let cases = [
        (
            Budgets {
                replenish_period: 0,
                ..BUDGET
            },
            10,
            refused,
        ),
        (
            BUDGET,
            0,
            Err(Refused::Scheduler(SchedulerError::InvalidConfiguration)),
        ),
        (
            Budgets {
                control_cap: 30,
                ..BUDGET
            },
            10,
            refused,
        ),
        (
            Budgets {
                background_cap: 31,
                ..BUDGET
            },
            10,
            refused,
        ),
        (
            Budgets {
                control_cap: u64::MAX,
                ..BUDGET
            },
            10,
            refused,
        ),
        (BUDGET, 10, Ok(10)),
    ];
    for (budgets, slice, expected) in cases {
        assert_eq!(boot(budgets, slice, MHZ), expected, "{budgets:?}, {slice}");
    }
}

/// `scheduler-budget-failures-2`: a budget of 0 and a budget beyond the
/// creator's holding are refused and leave no holding carved.
#[test]
fn zero_budget_capacity_and_admission_overflow_leave_no_reservation() {
    let mut store = Store::new();
    let mut bench = budget(&mut store);
    let root = bench.root;
    let error = Refused::Ledger(LedgerError::InvalidConfiguration);
    bench.refuses(error, &[root], 0, |bench| bench.admit(Control, 0, 0));
    let a = bench.admit(Control, 10, 0).expect("a");
    let error = Refused::Ledger(LedgerError::AdmissionRejected);
    bench.refuses(error, &[root, a], 0, |bench| {
        bench.admit(Control, u64::MAX, 0)
    });
    assert_eq!(bench.credit(root, 0), 10);
}

/// `scheduler-budget-failures-4`: a `choose` while the dispatch runs is
/// refused, before, at and after its deadline.
#[test]
fn direct_syscalls_cannot_refresh_an_active_quantum_or_period() {
    let mut store = Store::new();
    let mut bench = budget(&mut store);
    let a = bench.admit(Control, 20, 0).expect("a");
    bench.runs(0, None, a, 10);
    for now in [1, 9, 10, 100, 10_000] {
        bench.refuses(InvalidState, &[a], now, |bench| bench.choose(now, None));
    }
}

/// `scheduler-budget-failures-5`: an early and a repeated preemption are
/// refused and charge no account.
#[test]
fn early_wrong_and_repeated_stops_cannot_charge_any_account() {
    let mut store = Store::new();
    let mut bench = budget(&mut store);
    let a = bench.admit(Control, 20, 0).expect("a");
    let b = bench.admit(Background, 20, 0).expect("b");
    bench.runs(0, None, a, 10);
    bench.refuses(InvalidState, &[a, b], 9, |bench| bench.preempt(9));
    assert_eq!(bench.preempt(10), Ok(()));
    bench.refuses(InvalidState, &[a, b], 100, |bench| bench.preempt(100));
    assert_eq!([a, b].map(|thread| bench.cpu_time(thread)), [10, 0]);
}

/// `scheduler-budget-failures-6`: the removal of the running and of a ready
/// thread, each once.
#[test]
fn active_removal_and_termination_preserve_ownership_and_reservations() {
    let mut store = Store::new();
    let mut bench = budget(&mut store);
    let a = bench.admit(Control, 20, 0).expect("a");
    let b = bench.admit(Background, 20, 0).expect("b");
    bench.runs(0, None, a, 10);
    assert_eq!(bench.remove(a, 3), Ok(()));
    assert_eq!(bench.cpu_time(a), 3);
    bench.refuses(InvalidState, &[a, b], 3, |bench| bench.remove(a, 3));
    assert_eq!(bench.remove(b, 3), Ok(()));
    assert!(bench.queue(Background).is_empty());
}

/// `scheduler-budget-lifecycle-1`: admissions carve the holding of control
/// of R until it is spent, and a refused one keeps every state.
#[test]
fn admission_sums_class_reservations_and_failure_keeps_all_state() {
    let mut store = Store::new();
    let mut bench = budget(&mut store);
    let root = bench.root;
    let error = Refused::Ledger(LedgerError::AdmissionRejected);
    let a = bench.admit(Control, 15, 0).expect("a");
    bench.refuses(error, &[root, a], 0, |bench| bench.admit(Control, 6, 0));
    let b = bench.admit(Control, 5, 0).expect("b");
    bench.refuses(error, &[root, a, b], 0, |bench| bench.admit(Control, 1, 0));
    let c = bench.admit(Background, 20, 0).expect("c");
    assert_eq!(bench.queue(Control), [a.slot, b.slot]);
    assert_eq!(bench.queue(Background), [c.slot]);
}

/// `scheduler-budget-lifecycle-2`: a second admission with another class is
/// refused, and the class of the thread stays.
#[test]
fn rights_aliases_cannot_duplicate_an_admission_or_change_its_class() {
    let mut store = Store::new();
    let mut bench = budget(&mut store);
    let root = bench.root;
    let a = bench.admit(Control, 20, 0).expect("a");
    let error = Refused::Scheduler(InvalidState);
    bench.refuses(error, &[root, a], 0, |bench| {
        let one = amounts(Interactive, 1);
        bench.admit_by(root, a, Interactive, one, Interactive, 0)
    });
    assert_eq!(copies::state_at(&bench.queues, a.slot).class, Control);
    assert_eq!(bench.available(a, 0).effective, Control);
}

/// `scheduler-budget-lifecycle-5`: the removal of a sleeping and of a ready
/// thread leaves no run queue with a thread, and the class keeps its
/// spending.
#[test]
fn ready_and_sleeping_termination_remove_waits_without_spending_changes() {
    let mut store = Store::new();
    let mut bench = budget(&mut store);
    let a = bench.admit(Interactive, 25, 0).expect("a");
    let b = bench.admit(Interactive, 25, 0).expect("b");
    bench.runs(0, None, a, 10);
    assert_eq!(bench.block(3), Ok(()));
    assert_eq!(bench.remove(a, 3), Ok(()));
    assert_eq!(bench.remove(b, 3), Ok(()));
    assert!(
        [Control, Interactive, Background]
            .iter()
            .all(|&class| bench.queue(class).is_empty())
    );
    assert_eq!([a, b].map(|thread| bench.cpu_time(thread)), [3, 0]);
    bench.reap(a, 3);
    bench.reap(b, 3);
    let c = bench.admit(Interactive, 50, 3).expect("c");
    assert_eq!(bench.credit(c, 3), 47);
}

/// `scheduler-budget-lifecycle-6`: the reference of a removed thread whose
/// slot holds a new thread is stale.
#[test]
fn stale_generation_cannot_change_reused_policy_slot() {
    let mut store = Store::new();
    let mut bench = budget(&mut store);
    let old = bench.admit(Control, 20, 0).expect("old");
    assert_eq!(bench.remove(old, 0), Ok(()));
    bench.reap(old, 0);
    let fresh = bench.admit(Control, 20, 0).expect("fresh");
    assert_eq!(fresh.slot, old.slot);
    bench.refuses(StaleReference, &[fresh], 0, |bench| bench.remove(old, 0));
    bench.runs(0, None, fresh, 10);
}

/// `scheduler-budget-lifecycle-8`: sleeps that complete together are
/// completed before the selection, which passes over the throttled one.
#[test]
fn all_sleepers_are_woken_before_throttle_and_priority_selection() {
    let mut store = Store::new();
    let mut bench = budget(&mut store);
    let a = bench.admit(Control, 20, 0).expect("a");
    let b = bench.admit(Background, 20, 0).expect("b");
    bench.runs(0, None, a, 10);
    assert_eq!(bench.block(20), Ok(()));
    assert_eq!((bench.cpu_time(a), bench.credit(a, 20)), (20, 0));
    bench.runs(20, Some(50), b, 30);
    assert_eq!(bench.block(25), Ok(()));
    bench.idles(25, Some(50), Some(50));
    assert_eq!(bench.enqueue(a, 50), Ok(()));
    assert_eq!(bench.enqueue(b, 50), Ok(()));
    bench.runs(50, None, b, 60);
    assert_eq!(bench.queue(Control), [a.slot]);
}

/// `scheduler-budget-waits-4`: the external deadline ends the dispatch, and
/// the thread returns to the head with the rest of its slice.
#[test]
fn external_event_clamps_running_deadline_and_allows_preemption_at_event() {
    let mut store = Store::new();
    let mut bench = budget(&mut store);
    let a = bench.admit(Control, 20, 0).expect("a");
    bench.runs(0, Some(3), a, 3);
    bench.refuses(InvalidState, &[a], 2, |bench| bench.preempt(2));
    assert_eq!(bench.preempt(3), Ok(()));
    assert_eq!((bench.credit(a, 3), bench.left(a)), (17, 7));
    bench.runs(3, Some(99), a, 10);
}

/// `scheduler-budget-waits-5`: the external deadline, the credit, the slice
/// and the end of the period, each the earliest limit once.
#[test]
fn external_deadline_and_sleep_period_and_credit_use_the_earliest_limit() {
    let mut store = Store::new();
    let mut bench = budget(&mut store);
    let a = bench.admit(Control, 20, 0).expect("a");
    let b = bench.admit(Background, 5, 0).expect("b");
    bench.runs(0, None, a, 10);
    assert_eq!(bench.block(1), Ok(()));
    bench.runs(1, Some(4), b, 4);
    assert_eq!(bench.preempt(4), Ok(()));
    assert_eq!(
        (bench.queue(Background), bench.left(b)),
        ([b.slot].to_vec(), 7)
    );
    bench.runs(4, Some(7), b, 6);
    assert_eq!(bench.preempt(6), Ok(()));
    assert_eq!(bench.credit(b, 6), 0);
    bench.idles(6, Some(7), Some(7));
    assert_eq!(bench.enqueue(a, 8), Ok(()));
    bench.runs(8, Some(200), a, 18);
    assert_eq!(bench.block(18), Ok(()));
    bench.runs(199, Some(205), b, 200);
}

/// `scheduler-budget-waits-6`: the sleep completes before the selection, and
/// a `choose` while the dispatch runs is refused.
#[test]
fn invalid_external_deadline_never_advances_period_wakes_sleepers_or_moves_cursor() {
    let mut store = Store::new();
    let mut bench = budget(&mut store);
    let a = bench.admit(Control, 20, 0).expect("a");
    bench.runs(0, None, a, 10);
    assert_eq!(bench.block(1), Ok(()));
    assert_eq!(bench.enqueue(a, 100), Ok(()));
    bench.runs(100, Some(101), a, 101);
    bench.refuses(InvalidState, &[a], 100, |bench| {
        bench.choose(100, Some(102))
    });
}

/// `scheduler-budget-waits-7`: `enqueue` of a ready and of a new thread is
/// refused; that of a blocked one sets the reschedule flag over a lower
/// class.
#[test]
fn failed_external_wakes_are_atomic_including_overflow_after_period_advancement() {
    let mut store = Store::new();
    let mut bench = budget(&mut store);
    let a = bench.admit(Control, 20, 0).expect("a");
    let b = bench.admit(Background, 20, 0).expect("b");
    let u = bench.occupy();
    bench.refuses(InvalidState, &[a, b], 0, |bench| bench.enqueue(a, 0));
    bench.refuses(InvalidState, &[a, b], 0, |bench| bench.enqueue(u, 0));
    bench.runs(0, None, a, 10);
    assert_eq!(bench.block(1), Ok(()));
    bench.runs(1, None, b, 11);
    assert_eq!(bench.enqueue(a, 1), Ok(()));
    assert_eq!(
        (bench.queue(Control), bench.flag()),
        ([a.slot].to_vec(), true)
    );
    bench.refuses(InvalidState, &[a, b], 2, |bench| bench.enqueue(a, 2));
}

/// `scheduler-budget-waits-8`: the removal of a waiting thread with debt;
/// its holding returns to R at its reaping, and the class keeps the debt.
#[test]
fn waiting_termination_releases_reservation_only_on_remove_without_erasing_debt() {
    let mut store = Store::new();
    let mut bench = budget(&mut store);
    let a = bench.admit(Control, 20, 0).expect("a");
    bench.runs(0, None, a, 10);
    assert_eq!(bench.block(45), Ok(()));
    assert_eq!((bench.cpu_time(a), bench.credit(a, 45)), (45, 0));
    assert_eq!(bench.remove(a, 45), Ok(()));
    bench.refuses(InvalidState, &[a], 100, |bench| bench.enqueue(a, 100));
    bench.reap(a, 45);
    let c = bench.admit(Control, 20, 45).expect("c");
    assert_eq!([45, 100, 200].map(|now| bench.credit(c, now)), [0, 0, 15]);
}

/// `scheduler-budget-scopes-admission-1`: nested admissions in one class
/// carve each budget from the creator's, 30 in all.
#[test]
fn nested_reservations_charge_the_class_once_and_inherit_priority() {
    let mut store = Store::new();
    let mut bench = budget(&mut store);
    let a = bench.admit(Interactive, 30, 0).expect("a");
    let twenty = amounts(Interactive, 20);
    let b = bench.admit_new(a, Interactive, twenty, Interactive, 0);
    let b = b.expect("b");
    let ten = amounts(Interactive, 10);
    let c = bench.admit_new(b, Interactive, ten, Interactive, 0);
    let c = c.expect("c");
    let classes = [a, b, c].map(|thread| copies::state_at(&bench.queues, thread.slot).class);
    assert_eq!(classes, [Interactive; 3]);
    assert_eq!([a, b, c].map(|thread| bench.credit(thread, 0)), [10; 3]);
}

/// `scheduler-budget-scopes-admission-4`: a new thread is in no run queue
/// until its admission, which happens once.
#[test]
fn admission_requires_ready_controlled_thread_from_the_exact_owner() {
    let mut store = Store::new();
    let mut bench = budget(&mut store);
    let (root, t) = (bench.root, bench.occupy());
    assert_eq!(bench.state(t), RunState::New);
    bench.idles(0, None, None);
    let budget = amounts(Control, 20);
    let admitted = bench.admit_by(root, t, Control, budget, Control, 0);
    assert_eq!(admitted, Ok(()));
    let error = Refused::Scheduler(InvalidState);
    bench.refuses(error, &[root, t], 0, |bench| {
        let one = amounts(Interactive, 1);
        bench.admit_by(root, t, Interactive, one, Interactive, 0)
    });
}

/// `scheduler-budget-scopes-admission-6`: admissions beyond the holding of a
/// creator are refused and carve nothing.
#[test]
fn parent_and_class_excesses_do_not_consume_capacity_or_generations() {
    let mut store = Store::new();
    let mut bench = budget(&mut store);
    let root = bench.root;
    let p = bench.admit(Control, 20, 0).expect("P");
    let child = bench.admit_new(p, Control, amounts(Control, 15), Control, 0);
    let child = child.expect("a thread of P");
    let error = Refused::Ledger(LedgerError::AdmissionRejected);
    for budget in [6, u64::MAX] {
        bench.refuses(error, &[root, p, child], 0, |bench| {
            bench.admit_new(p, Control, amounts(Control, budget), Control, 0)
        });
    }
    bench.refuses(error, &[root, p, child], 0, |bench| {
        bench.admit(Control, 1, 0)
    });
}

/// `scheduler-budget-scopes-admission-7`: an admission with the budget 0 is
/// refused.
#[test]
fn zero_capacity_and_generation_errors_leave_all_reservations_unchanged() {
    let mut store = Store::new();
    let mut bench = budget(&mut store);
    let root = bench.root;
    let error = Refused::Ledger(LedgerError::InvalidConfiguration);
    bench.refuses(error, &[root], 0, |bench| bench.admit(Background, 0, 0));
}

/// `scheduler-budget-scopes-lifecycle-2`, its one case: the removal of two
/// ready threads.
#[test]
fn release_requires_no_children_no_bindings_and_no_spending() {
    let mut store = Store::new();
    let mut bench = budget(&mut store);
    let a = bench.admit(Control, 10, 0).expect("a");
    let b = bench.admit(Control, 10, 0).expect("b");
    assert_eq!(bench.remove(a, 0), Ok(()));
    assert_eq!(bench.remove(b, 0), Ok(()));
    assert!(bench.queue(Control).is_empty());
}

/// `scheduler-budget-scopes-lifecycle-5`: the removal of the running thread
/// at its fault charges its dispatch.
#[test]
fn dead_and_reaped_owners_keep_accounting_but_cannot_admit_or_delegate() {
    let mut store = Store::new();
    let mut bench = budget(&mut store);
    let t = bench.admit(Control, 20, 0).expect("t");
    bench.runs(0, None, t, 10);
    assert_eq!(bench.remove(t, 3), Ok(()));
    assert_eq!((bench.cpu_time(t), bench.credit(t, 3)), (3, 17));
}

/// `scheduler-budget-scopes-lifecycle-6`: after the reap of P, a thread in
/// its slot is admitted with its holding, and P's reference is stale.
#[test]
fn process_slot_reuse_does_not_rebind_old_scope_or_erase_debt() {
    let mut store = Store::new();
    let mut bench = budget(&mut store);
    let root = bench.root;
    let p = bench.admit(Control, 20, 0).expect("P");
    assert_eq!(bench.remove(p, 0), Ok(()));
    bench.reap(p, 0);
    let fresh = bench.admit(Control, 20, 0).expect("the new thread");
    assert_eq!(fresh.slot, p.slot);
    let error = Refused::Scheduler(StaleReference);
    bench.refuses(error, &[root, fresh], 0, |bench| {
        bench.admit_by(root, p, Control, amounts(Control, 20), Control, 0)
    });
}

/// `abi-clock-1`: the counter frequency 0 and one at which the period does
/// not fit 64 bits are refused; the others pass both checks of the boot.
#[test]
fn frequency_is_nonzero_bounded_and_fixed_for_the_boot() {
    let seconds = Budgets {
        replenish_period: 100_000_000,
        control_cap: 20_000_000,
        interactive_cap: 50_000_000,
        background_cap: 20_000_000,
        kernel_margin: 10_000_000,
    };
    let slice = 10_000_000;
    let error = Refused::Ledger(LedgerError::InvalidConfiguration);
    assert_eq!(boot(seconds, slice, 0), Err(error));
    let error = Refused::Ledger(LedgerError::Overflow);
    assert_eq!(boot(seconds, slice, u64::MAX), Err(error));
    for frequency in [1, 25, 54_000_000, (1 << 32) - 1, 1 << 32] {
        assert_eq!(boot(seconds, slice, frequency), Ok(10 * frequency));
    }
}
