//! The examples of the feature document `docs/features/kernel/waits.md`, one
//! test for each, named after its number.
//!
//! Feature: krepi.kernel.waits

use super::*;

/// ex1: a call from 3 with the deadline 10 ends with `Timeout`, and a second
/// completion of its generation has no effect.
#[test]
fn ex1_a_call_times_out_once() {
    let mut store = Store::new();
    let (mut bench, [thread]) = Bench::new(&mut store);
    let call = Call::Begin(thread, IpcWait::Call, None, 10, 3);
    assert_eq!(bench.call(call), Ok((None, None)));
    assert_eq!(bench.wait(thread).generation, 1);
    assert_eq!(bench.deadlines(), [(thread.slot, 10)]);
    let timeout = Call::Complete(thread, 1, Outcome::Timeout);
    let (given, results) = bench.call(timeout).expect("a live thread");
    let results = results.map(|results| (results.thread, results.outcome));
    assert_eq!(given, Some(thread));
    assert_eq!(results, Some((thread, Outcome::Timeout)));
    assert_eq!(bench.deadlines(), []);
    let late = Call::Complete(thread, 1, Outcome::Success([1; VALUES]));
    assert_eq!(bench.call(late), Ok((None, None)));
}

/// ex2: the table is in the order of the deadlines and, for equal ones, of the
/// beginnings; a wait without a deadline is not in it.
#[test]
fn ex2_the_deadline_table_is_in_the_order_of_the_deadlines() {
    let mut store = Store::new();
    let (mut bench, [a, b, c, d]) = Bench::new(&mut store);
    for (thread, deadline) in [(a, 20), (b, 10), (c, 20), (d, 0)] {
        bench.begin(thread, deadline);
    }
    assert_eq!(
        bench.deadlines(),
        [(b.slot, 10), (a.slot, 20), (c.slot, 20)]
    );
    assert_eq!(bench.wait(d).kind, WaitKind::Call);
    bench.complete(a, Outcome::Success([0; VALUES]));
    assert_eq!(bench.deadlines(), [(b.slot, 10), (c.slot, 20)]);
}

/// ex3: a receive with the deadline 10 is refused at 10 and begins at 9.
#[test]
fn ex3_a_deadline_that_has_passed_begins_no_wait() {
    let mut store = Store::new();
    let (mut bench, [thread]) = Bench::new(&mut store);
    let receive = |now| Call::Begin(thread, IpcWait::Receive, None, 10, now);
    assert_eq!(bench.call(receive(10)), Err(WaitsError::InvalidState));
    let wait = bench.wait(thread);
    assert_eq!((wait.kind, wait.generation), (WaitKind::None, 0));
    assert_eq!(bench.call(receive(9)), Ok((None, None)));
    assert_eq!(bench.wait(thread).kind, WaitKind::Receive);
}

/// ex4: the second wait of a thread stays pending at a completion of the
/// first and ends at its own.
#[test]
fn ex4_a_completion_of_an_earlier_wait_changes_nothing() {
    let mut store = Store::new();
    let (mut bench, [thread]) = Bench::new(&mut store);
    bench.begin(thread, 0);
    bench.complete(thread, Outcome::PeerClosed);
    bench.begin(thread, 0);
    let late = Call::Complete(thread, 1, Outcome::Timeout);
    assert_eq!(bench.call(late), Ok((None, None)));
    let wait = bench.wait(thread);
    assert_eq!((wait.kind, wait.generation), (WaitKind::Call, 2));
    let (given, _) = bench.complete(thread, Outcome::Timeout);
    assert_eq!(given, Some(thread));
}

/// ex5: a revocation ends the wait of a call without a thread to make ready,
/// and the paused thread begins no wait.
#[test]
fn ex5_a_revocation_pauses_the_thread() {
    let mut store = Store::new();
    let (mut bench, [thread]) = Bench::new(&mut store);
    bench.begin(thread, 0);
    let revoked = Outcome::Revoked(CAPABILITY, NO_POSITION);
    let (given, results) = bench.complete(thread, revoked);
    assert_eq!(given, None);
    assert_eq!(results.map(|results| results.outcome), Some(revoked));
    let call = Call::Begin(thread, IpcWait::Call, None, 0, 0);
    assert_eq!(bench.call(call), Err(WaitsError::InvalidState));
}

/// ex6: the signals 1 and 4 before a wait give it 5 at once, and the next wait
/// blocks.
#[test]
fn ex6_a_wait_takes_the_bits_of_earlier_signals() {
    let mut store = Store::new();
    let (mut bench, [signaller, thread], object, [signals, waits]) = Bench::notified(&mut store);
    let target = SignalTarget::Handle(bench.party(signaller), signals);
    assert_eq!(bench.call(Call::Signal(target, 1)), NOTHING);
    assert_eq!(bench.call(Call::Signal(target, 4)), NOTHING);
    assert_eq!(bench.queues(object).0, 5);
    let taken = bench.wait_on(thread, waits, 0, 1);
    assert_eq!(taken, at_once(Outcome::Success([5, 0, 0, 0, 0])));
    assert_eq!(bench.queues(object).0, 0);
    assert_eq!(bench.wait_on(thread, waits, 0, 1), BLOCKED);
}

/// ex7: of two threads that wait, the first gets the first signal and the
/// second the next one.
#[test]
fn ex7_a_signal_ends_the_first_of_two_waits() {
    let mut store = Store::new();
    let (mut bench, [a, b], object, [_, waits]) = Bench::notified(&mut store);
    assert_eq!(bench.wait_on(a, waits, 0, 1), BLOCKED);
    assert_eq!(bench.wait_on(b, waits, 0, 2), BLOCKED);
    let first = Outcome::Success([2, 0, 0, 0, 0]);
    assert_eq!(bench.signal(object, 2), ended(a, first));
    assert_eq!(bench.queues(object), held(0, &[b]));
    let second = Outcome::Success([4, 0, 0, 0, 0]);
    assert_eq!(bench.signal(object, 4), ended(b, second));
}

/// ex8: a wait until 10 is settled at 10 before the signal of that time, whose
/// bits stay for the next wait.
#[test]
fn ex8_a_signal_at_the_deadline_comes_too_late() {
    let mut store = Store::new();
    let (mut bench, [thread], object, [_, waits]) = Bench::notified(&mut store);
    assert_eq!(bench.wait_on(thread, waits, 10, 3), BLOCKED);
    let first = bench.first().expect("a wait with a deadline");
    assert_eq!((first.thread, first.generation), (thread, 1));
    assert_eq!((first.deadline, first.kind), (10, WaitKind::Notification));
    let settled = bench.call(Call::Complete(thread, 1, Outcome::Timeout));
    assert_eq!(settled, ended(thread, Outcome::Timeout));
    assert_eq!(bench.signal(object, 4), NOTHING);
    let taken = bench.wait_on(thread, waits, 0, 10);
    assert_eq!(taken, at_once(Outcome::Success([4, 0, 0, 0, 0])));
}

/// ex9: a sleep until 10 returns at once at 10, and at 3 it blocks until its
/// completion with success.
#[test]
fn ex9_a_sleep_ends_with_success() {
    let mut store = Store::new();
    let (mut bench, [thread]) = Bench::new(&mut store);
    let slept = Outcome::Success([0, 0, 0, 0, 0]);
    assert_eq!(bench.sleep(thread, 10, 10), at_once(slept));
    assert_eq!(bench.wait(thread).generation, 0);
    assert_eq!(bench.sleep(thread, 10, 3), BLOCKED);
    let first = bench.first().expect("a wait with a deadline");
    assert_eq!((first.thread, first.generation), (thread, 1));
    assert_eq!((first.deadline, first.kind), (10, WaitKind::Sleep));
    let settled = bench.call(Call::Complete(thread, 1, slept));
    assert_eq!(settled, ended(thread, slept));
    assert_eq!(bench.first(), None);
}

/// ex10: the kill of the first of two waiters leaves no result, and the signal
/// after it ends the wait of the second.
#[test]
fn ex10_a_kill_leaves_the_other_waiter() {
    let mut store = Store::new();
    let (mut bench, [a, b], object, [_, waits]) = Bench::notified(&mut store);
    assert_eq!(bench.wait_on(a, waits, 10, 1), BLOCKED);
    assert_eq!(bench.wait_on(b, waits, 0, 2), BLOCKED);
    assert_eq!(bench.call(Call::Cancel(a)), NOTHING);
    assert_eq!(bench.queues(object), held(0, &[b]));
    assert_eq!(bench.deadlines(), []);
    let woken = Outcome::Success([1, 0, 0, 0, 0]);
    assert_eq!(bench.signal(object, 1), ended(b, woken));
}

/// ex11: a signal of the bits 0 and one through a handle without SIGNAL are
/// refused, and the word stays.
#[test]
fn ex11_a_signal_without_bits_or_without_the_right_is_refused() {
    let mut store = Store::new();
    let (mut bench, [thread], object, [signals, waits]) = Bench::notified(&mut store);
    assert_eq!(bench.signal(object, 4), NOTHING);
    let caller = bench.party(thread);
    let signal = |handle, bits| Call::Signal(SignalTarget::Handle(caller, handle), bits);
    let no_bits = bench.call(signal(signals, 0));
    assert_eq!(no_bits, Err(WaitsError::InvalidBits));
    let no_right = bench.call(signal(waits, 1));
    assert_eq!(no_right, Err(WaitsError::PermissionDenied));
    assert_eq!(bench.queues(object).0, 4);
}
