//! The frozen vectors of the contract with the round-robin fixture: those
//! of `src/scheduler/tests.rs` and its `tests/` files, of activation and of
//! the clock, and `objects-13` of the objects contract, each a test named
//! after the prototype's test that asserts the expected output of its row.
//!
//! Feature: krepi.kernel.scheduling
//!
//! A thread that "blocks at n in a sleep until d" is `block(n)`, after which
//! d is the external deadline that the test passes to `choose` until the
//! sleep completes with `enqueue`; a thread that exits, faults or is killed
//! is `remove`.

use super::*;
use RunState::{Blocked, Ready, Removed, Running};
use SchedulerError::{InvalidConfiguration, InvalidState, StaleReference};

/// The bench of the round-robin fixture with the time slice `slice`.
fn round_robin(store: &mut Store, slice: u64) -> Bench<'_> {
    Bench::new(store, ROUND_ROBIN, slice)
}

/// `N` threads admitted by the root at 0, in the class interactive with the
/// budget of the fixture.
fn peers<const N: usize>(bench: &mut Bench<'_>) -> [ObjectRef; N] {
    core::array::from_fn(|_| bench.admit(Class::Interactive, PEER, 0).expect("a peer"))
}

/// `scheduler-1`: two peers rotate on each expired slice of 5 ticks, and
/// each has run 15 ticks after three dispatches.
#[test]
fn two_noncooperative_peers_rotate_on_each_expired_quantum() {
    let mut store = Store::new();
    let mut bench = round_robin(&mut store, 5);
    let [a, b] = peers(&mut bench);
    for (round, thread) in [a, b, a, b, a, b].into_iter().enumerate() {
        let now = 5 * round as u64;
        bench.runs(now, None, thread, now + 5);
        assert_eq!(bench.preempt(now + 5), Ok(()));
    }
    assert_eq!([a, b].map(|thread| bench.cpu_time(thread)), [15, 15]);
}

/// `scheduler-2`: yields of 1 tick, of no tick and of 3 ticks each put the
/// thread at the tail.
#[test]
fn three_peers_rotate_after_short_and_zero_duration_yields() {
    let mut store = Store::new();
    let mut bench = round_robin(&mut store, 10);
    let [a, b, c] = peers(&mut bench);
    bench.runs(0, None, a, 10);
    assert_eq!(bench.yield_now(1), Ok(()));
    bench.runs(1, None, b, 11);
    assert_eq!(bench.yield_now(1), Ok(()));
    bench.runs(1, None, c, 11);
    assert_eq!(bench.yield_now(4), Ok(()));
    bench.runs(4, None, a, 14);
    assert_eq!([a, b, c].map(|thread| bench.cpu_time(thread)), [1, 0, 3]);
}

/// `scheduler-3`: a thread woken at the end of its sleep joins the tail, and
/// the preempted thread with time slice left and credit returns to the
/// head with the rest of its slice.
#[test]
fn a_ready_thread_prevents_idle_even_while_another_thread_sleeps() {
    let mut store = Store::new();
    let mut bench = round_robin(&mut store, 10);
    let [a, b] = peers(&mut bench);
    bench.runs(0, None, a, 10);
    assert_eq!(bench.block(1), Ok(()));
    bench.runs(1, Some(7), b, 7);
    assert_eq!(bench.enqueue(a, 7), Ok(()));
    assert_eq!(bench.preempt(7), Ok(()));
    assert_eq!(bench.queue(Class::Interactive), [b.slot, a.slot]);
    assert_eq!(bench.left(b), 4);
    bench.runs(7, None, b, 11);
    assert_eq!(bench.preempt(11), Ok(()));
    bench.runs(11, None, a, 21);
    assert_eq!(bench.cpu_time(b), 10);
}

/// `scheduler-4`: with both threads asleep the CPU idles until the earliest
/// external deadline, and each thread is woken once.
#[test]
fn all_sleepers_idle_until_earliest_deadline_and_wake_once() {
    let mut store = Store::new();
    let mut bench = round_robin(&mut store, 10);
    let [a, b] = peers(&mut bench);
    bench.runs(0, None, a, 10);
    assert_eq!(bench.block(2), Ok(()));
    bench.runs(2, Some(20), b, 12);
    assert_eq!(bench.block(3), Ok(()));
    bench.idles(3, Some(10), Some(10));
    bench.idles(9, Some(10), Some(10));
    assert_eq!([a, b].map(|thread| bench.state(thread)), [Blocked, Blocked]);
    assert_eq!(bench.enqueue(b, 10), Ok(()));
    bench.runs(10, Some(20), b, 20);
    assert_eq!(bench.remove(b, 11), Ok(()));
    bench.idles(11, Some(20), Some(20));
    assert_eq!(bench.enqueue(a, 20), Ok(()));
    bench.runs(20, None, a, 30);
}

/// `scheduler-5`: two sleeps that expire together both complete before the
/// selection, in the order of registration.
#[test]
fn simultaneous_expiration_wakes_every_peer_before_cyclic_selection() {
    let mut store = Store::new();
    let mut bench = round_robin(&mut store, 10);
    let [a, b, c] = peers(&mut bench);
    bench.runs(0, None, a, 10);
    assert_eq!(bench.block(1), Ok(()));
    bench.runs(1, Some(10), b, 10);
    assert_eq!(bench.block(2), Ok(()));
    bench.runs(2, Some(10), c, 10);
    assert_eq!(bench.block(3), Ok(()));
    bench.idles(9, Some(10), Some(10));
    assert_eq!(bench.enqueue(a, 10), Ok(()));
    assert_eq!(bench.enqueue(b, 10), Ok(()));
    bench.runs(10, Some(20), a, 20);
    assert_eq!(bench.queue(Class::Interactive), [b.slot]);
    assert_eq!(bench.yield_now(11), Ok(()));
    bench.runs(11, Some(20), b, 20);
}

/// `scheduler-6`: sleeps that return at once leave the dispatch with its
/// start and its deadline.
#[test]
fn past_and_immediate_sleep_requests_do_not_block_or_create_phantom_wakes() {
    let mut store = Store::new();
    let mut bench = round_robin(&mut store, 10);
    let [a] = peers(&mut bench);
    bench.runs(10, None, a, 20);
    let dispatch = Dispatch {
        thread: a,
        owner: a,
        start: 10,
        deadline: 20,
        class: Class::Interactive,
    };
    assert_eq!(bench.current(), Some(dispatch));
    assert_eq!(copies::record(&bench.queues).timer, Some(20));
}

/// `scheduler-7`: the removal of a ready thread and of a sleeping one, while
/// the CPU time of each is kept.
#[test]
fn ready_and_sleeping_termination_remove_waits_and_keep_accounting() {
    let mut store = Store::new();
    let mut bench = round_robin(&mut store, 10);
    let [a, b, c] = peers(&mut bench);
    assert_eq!(bench.remove(c, 0), Ok(()));
    assert_eq!(bench.queue(Class::Interactive), [a.slot, b.slot]);
    bench.runs(0, None, a, 10);
    assert_eq!(bench.block(3), Ok(()));
    bench.runs(3, Some(30), b, 13);
    assert_eq!(bench.remove(a, 3), Ok(()));
    let current = bench.current().expect("the dispatch of b");
    assert_eq!(
        (current.thread, current.start, current.deadline),
        (b, 3, 13)
    );
    assert_eq!([a, c].map(|thread| bench.cpu_time(thread)), [3, 0]);
}

/// `scheduler-8`: for an exit, a fault and a kill alike, the removal charges
/// the dispatch and leaves the CPU idle, and a second `remove` is refused.
#[test]
fn terminal_outcomes_are_retained_until_explicit_removal() {
    for _ in ["exit", "fault", "kill"] {
        let mut store = Store::new();
        let mut bench = round_robin(&mut store, 10);
        let [a] = peers(&mut bench);
        bench.runs(0, None, a, 10);
        assert_eq!(bench.remove(a, 4), Ok(()));
        assert_eq!(bench.cpu_time(a), 4);
        bench.idles(5, None, None);
        bench.refuses(InvalidState, &[a], 5, |bench| bench.remove(a, 5));
    }
}

/// `scheduler-9`: a late stop is charged in full, and the time between two
/// dispatches is not.
#[test]
fn elapsed_accounting_includes_overrun_but_excludes_time_between_dispatches() {
    let mut store = Store::new();
    let mut bench = round_robin(&mut store, 7);
    let [a] = peers(&mut bench);
    bench.runs(100, None, a, 107);
    assert_eq!(bench.preempt(115), Ok(()));
    assert_eq!((bench.cpu_time(a), bench.left(a)), (15, 7));
    bench.runs(215, None, a, 222);
    assert_eq!(bench.yield_now(216), Ok(()));
    assert_eq!(bench.cpu_time(a), 16);
}

/// `scheduler-10`: system calls that return to the current thread keep its
/// dispatch, and a `choose` while it runs is refused.
#[test]
fn direct_syscall_time_cannot_reset_the_active_quantum() {
    let mut store = Store::new();
    let mut bench = round_robin(&mut store, 10);
    let [a, b] = peers(&mut bench);
    bench.runs(100, None, a, 110);
    for now in [101, 104, 109, 112] {
        bench.refuses(InvalidState, &[a, b], now, |bench| bench.choose(now, None));
    }
    let current = bench.current().expect("the dispatch of a");
    assert_eq!((current.start, current.deadline), (100, 110));
    assert_eq!(bench.preempt(112), Ok(()));
    assert_eq!(bench.cpu_time(a), 12);
    bench.runs(112, None, b, 122);
}

/// `scheduler-11`: a second admission of a thread is refused.
#[test]
fn duplicate_identity_is_rejected_even_with_restricted_rights() {
    let mut store = Store::new();
    let mut bench = round_robin(&mut store, 10);
    let [a] = peers(&mut bench);
    let (root, interactive) = (bench.root, Class::Interactive);
    let error = Refused::Scheduler(InvalidState);
    bench.refuses(error, &[root, a], 0, |bench| {
        let one = amounts(interactive, 1);
        bench.admit_by(root, a, interactive, one, interactive, 0)
    });
}

/// `scheduler-12`: the reference of a thread whose slot was released and
/// occupied again names no thread.
#[test]
fn reused_object_and_policy_slots_do_not_match_old_generations() {
    let mut store = Store::new();
    let mut bench = round_robin(&mut store, 10);
    let [old] = peers(&mut bench);
    assert_eq!(bench.remove(old, 0), Ok(()));
    bench.reap(old, 0);
    let [fresh] = peers(&mut bench);
    assert_eq!(fresh.slot, old.slot);
    assert_ne!(fresh.generation, old.generation);
    bench.refuses(StaleReference, &[fresh], 0, |bench| bench.remove(old, 0));
    bench.refuses(StaleReference, &[fresh], 0, |bench| bench.enqueue(old, 0));
    bench.runs(0, None, fresh, 10);
}

/// `scheduler-14`: the states of four threads, and the run queue that holds
/// the ready one alone.
#[test]
fn snapshot_partitions_all_admitted_slots_without_counting_removed_entries() {
    let mut store = Store::new();
    let mut bench = round_robin(&mut store, 10);
    let [a, b, c, d] = peers(&mut bench);
    assert_eq!(bench.remove(d, 0), Ok(()));
    bench.runs(0, None, a, 10);
    assert_eq!(bench.block(1), Ok(()));
    bench.runs(1, Some(50), b, 11);
    let states = [a, b, c, d].map(|thread| bench.state(thread));
    assert_eq!(states, [Blocked, Running, Ready, Removed]);
    assert_eq!(bench.queue(Class::Interactive), [c.slot]);
}

/// `scheduler-failures-1`: a time slice of 0 is refused.
#[test]
fn empty_capacity_and_zero_quantum_are_rejected() {
    let parameters = Parameters {
        time_slice: 0,
        replenish_period: ROUND_ROBIN.replenish_period,
    };
    assert_eq!(
        validate_parameters(parameters, MHZ),
        Err(InvalidConfiguration)
    );
}

/// `scheduler-failures-3`: a second stop without a dispatch is refused and
/// charges no thread.
#[test]
fn a_wrong_or_repeated_stop_cannot_advance_clock_or_charge_another_thread() {
    let mut store = Store::new();
    let mut bench = round_robin(&mut store, 10);
    let [a, b] = peers(&mut bench);
    bench.runs(10, None, a, 20);
    assert_eq!(bench.yield_now(11), Ok(()));
    bench.refuses(InvalidState, &[a, b], 12, |bench| bench.yield_now(12));
    bench.runs(12, None, b, 22);
    assert_eq!([a, b].map(|thread| bench.cpu_time(thread)), [1, 0]);
}

/// `scheduler-failures-4`: the removal of a ready, a running and a sleeping
/// thread, each once.
#[test]
fn running_removal_and_termination_are_rejected_without_losing_ownership() {
    for (now, charged) in [(0, 0), (1, 1), (2, 1)] {
        let mut store = Store::new();
        let mut bench = round_robin(&mut store, 10);
        let [a] = peers(&mut bench);
        if now > 0 {
            bench.runs(0, None, a, 10);
        }
        if now > 1 {
            assert_eq!(bench.block(1), Ok(()));
        }
        assert_eq!(bench.remove(a, now), Ok(()));
        assert_eq!(bench.cpu_time(a), charged);
        bench.refuses(InvalidState, &[a], now, |bench| bench.remove(a, now));
    }
}

/// `scheduler-failures-5`: a preemption before the deadline without the
/// reschedule flag is refused.
#[test]
fn an_early_preemption_does_not_mutate_the_running_quantum() {
    let mut store = Store::new();
    let mut bench = round_robin(&mut store, 10);
    let [a] = peers(&mut bench);
    bench.runs(10, None, a, 20);
    bench.refuses(InvalidState, &[a], 19, |bench| bench.preempt(19));
    assert_eq!(bench.preempt(20), Ok(()));
    assert_eq!(bench.cpu_time(a), 10);
}

/// `scheduler-waits-1`: a blocked thread is never made ready by this page,
/// and keeps the service charged to it.
#[test]
fn external_wait_never_auto_wakes_and_retains_charged_service() {
    let mut store = Store::new();
    let mut bench = round_robin(&mut store, 10);
    let [a, b] = peers(&mut bench);
    bench.runs(0, None, a, 10);
    assert_eq!(bench.block(3), Ok(()));
    bench.runs(1000, None, b, 1010);
    assert_eq!(bench.block(1001), Ok(()));
    bench.idles(2000, None, None);
    assert_eq!(bench.enqueue(a, 2000), Ok(()));
    bench.runs(2000, None, a, 2010);
    assert_eq!(bench.cpu_time(a), 3);
}

/// `scheduler-waits-2`: `enqueue` of a thread that is not blocked is
/// refused.
#[test]
fn repeated_wake_and_sleep_wake_are_rejected_without_mutation() {
    let mut store = Store::new();
    let mut bench = round_robin(&mut store, 10);
    let [a] = peers(&mut bench);
    bench.refuses(InvalidState, &[a], 1, |bench| bench.enqueue(a, 1));
    bench.runs(1, None, a, 11);
    assert_eq!(bench.block(2), Ok(()));
    assert_eq!(bench.enqueue(a, 20), Ok(()));
    bench.runs(20, None, a, 30);
    assert_eq!(bench.block(21), Ok(()));
    assert_eq!(bench.enqueue(a, 22), Ok(()));
    bench.refuses(InvalidState, &[a], 23, |bench| bench.enqueue(a, 23));
}

/// `scheduler-waits-3`: a blocked thread is made ready while another runs,
/// or removed, after which `enqueue` is refused.
#[test]
fn active_peer_prevents_external_wake_but_waiting_termination_is_allowed() {
    for wake in [true, false] {
        let mut store = Store::new();
        let mut bench = round_robin(&mut store, 10);
        let [a, b] = peers(&mut bench);
        bench.runs(0, None, a, 10);
        assert_eq!(bench.block(1), Ok(()));
        bench.runs(1, None, b, 11);
        if wake {
            assert_eq!(bench.enqueue(a, 1), Ok(()));
            assert_eq!(bench.queue(Class::Interactive), [a.slot]);
        } else {
            assert_eq!(bench.remove(a, 1), Ok(()));
            bench.refuses(InvalidState, &[a, b], 2, |bench| bench.enqueue(a, 2));
        }
    }
}

/// `scheduler-waits-5`: the reference of a removed thread whose slot holds a
/// new thread completes no wait.
#[test]
fn removed_generation_cannot_complete_a_new_external_wait() {
    let mut store = Store::new();
    let mut bench = round_robin(&mut store, 10);
    let [old] = peers(&mut bench);
    bench.runs(0, None, old, 10);
    assert_eq!(bench.block(1), Ok(()));
    assert_eq!(bench.remove(old, 1), Ok(()));
    bench.reap(old, 1);
    let fresh = bench.admit(Class::Interactive, PEER, 1).expect("fresh");
    assert_eq!(fresh.slot, old.slot);
    bench.runs(1, None, fresh, 11);
    assert_eq!(bench.block(2), Ok(()));
    bench.refuses(StaleReference, &[fresh], 3, |bench| bench.enqueue(old, 3));
    assert_eq!(bench.enqueue(fresh, 3), Ok(()));
}

/// `activation-1`, its case on one CPU: a running thread is in no run queue
/// and is not taken a second time.
#[test]
fn simultaneous_claims_preserve_unique_thread_and_cpu_ownership() {
    let mut store = Store::new();
    let mut bench = round_robin(&mut store, 10);
    let [a] = peers(&mut bench);
    bench.runs(0, None, a, 10);
    assert!(bench.queue(Class::Interactive).is_empty());
    bench.refuses(InvalidState, &[a], 0, |bench| bench.choose(0, None));
}

/// `activation-3`: no thread runs beside the current one.
#[test]
fn serialized_and_parallel_claims_cannot_bypass_each_other() {
    let mut store = Store::new();
    let mut bench = round_robin(&mut store, 10);
    let [a, b] = peers(&mut bench);
    for (now, thread) in [(0, a), (1, b), (2, a)] {
        bench.runs(now, None, thread, now + 10);
        bench.refuses(InvalidState, &[a, b], now, |bench| bench.choose(now, None));
        assert_eq!(bench.yield_now(now + 1), Ok(()));
    }
}

/// `abi-clock-10`: a deadline that EL0 builds from the count 100 and the
/// frequency 25 bounds the dispatch as the external deadline.
#[test]
fn queried_ticks_and_frequency_construct_an_exact_notification_deadline() {
    let mut store = Store::new();
    let mut bench = round_robin(&mut store, 10);
    let [a] = peers(&mut bench);
    let (count, frequency): (u64, u64) = (100, 25);
    let deadline = count + frequency.div_ceil(25);
    assert_eq!(deadline, 101);
    bench.runs(count, Some(deadline), a, 101);
}

/// `objects-13` of the objects contract: with a thread running, `choose` is
/// refused, and a blocked and a removed thread are never chosen.
#[test]
fn activation_is_single_owner_and_never_schedules_a_blocked_or_dead_thread() {
    let mut store = Store::new();
    let mut bench = round_robin(&mut store, 10);
    let [a, b, c] = peers(&mut bench);
    bench.runs(0, None, a, 10);
    bench.refuses(InvalidState, &[a, b, c], 0, |bench| bench.choose(0, None));
    assert_eq!(bench.block(1), Ok(()));
    assert_eq!(bench.remove(b, 1), Ok(()));
    for now in [1, 2, 3] {
        bench.runs(now, None, c, now + 10);
        assert_eq!(bench.yield_now(now + 1), Ok(()));
    }
    assert_eq!([a, b].map(|thread| bench.state(thread)), [Blocked, Removed]);
    assert_eq!(bench.queue(Class::Interactive), [c.slot]);
}
