//! The examples of the feature document `docs/features/kernel/waits.md`, one
//! test for each, named after its number.
//!
//! Feature: krepi.kernel.waits

use super::*;
use crate::capabilities::RevokeResult;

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

/// ex12: a signal ends a wait on a wait set with the position of its
/// notification as ready, and the word stays until a wait takes it.
#[test]
fn ex12_a_signal_ends_a_wait_on_a_wait_set() {
    let mut store = Store::new();
    let (mut bench, [thread], a, [_, on_a]) = Bench::notified(&mut store);
    let [(b, on_b)] = bench.more();
    bench.register(thread, [Some((a, on_a)), None, Some((b, on_b)), None]);
    assert_eq!(bench.wait_on_set(thread, 0, NOT_CALLED, 1), BLOCKED);
    let ready = Outcome::Success([4, 0, 0, 0, 0]);
    assert_eq!(bench.signal(b, 8), ended(thread, ready));
    assert_eq!(bench.queues(b).0, 8);
    let again = bench.wait_on_set(thread, 0, NOT_CALLED, 2);
    assert_eq!(again, at_once(ready));
    let taken = bench.wait_on(thread, on_b, 0, 2);
    assert_eq!(taken, at_once(Outcome::Success([8, 0, 0, 0, 0])));
    assert_eq!(bench.wait_on_set(thread, 0, NOT_CALLED, 2), BLOCKED);
}

/// ex13: a wait on an empty wait set is refused, and so are a position beyond
/// the four, a source that another position holds, a position that is taken and
/// the removal at a free one, and the wait set stays.
#[test]
fn ex13_a_refused_registration_changes_nothing() {
    let mut store = Store::new();
    let (mut bench, [thread], a, [_, on_a]) = Bench::notified(&mut store);
    let [(_, on_b)] = bench.more();
    let empty = bench.wait_on_set(thread, 0, NOT_CALLED, 1);
    assert_eq!(empty, Err(WaitsError::EmptyWaitSet));
    let sources = [None, Some((a, on_a)), None, None];
    bench.register(thread, sources);
    let beyond = bench.source(thread, 4, on_b);
    assert_eq!(beyond, Err(WaitsError::InvalidPosition));
    let same = bench.source(thread, 0, on_a).expect("a source");
    let other = bench.source(thread, 1, on_b).expect("a source");
    for (entry, error) in [
        (Call::Add(thread, 0, same), WaitsError::DuplicateSource),
        (Call::Add(thread, 1, other), WaitsError::PositionOccupied),
        (Call::Remove(thread, 2), WaitsError::PositionEmpty),
    ] {
        assert_eq!(bench.call(entry), Err(error));
        assert_eq!(bench.registrations(thread), unlinked(sources));
    }
}

/// ex14: a call that joins the queue of an endpoint ends the wait of its bound
/// thread on its wait set, once, and the next wait finds the call queued.
#[test]
fn ex14_a_call_ends_the_wait_of_the_bound_thread() {
    let mut store = Store::new();
    let (mut bench, [server], a, [_, on_a]) = Bench::notified(&mut store);
    let endpoint = bench.endpoint();
    bench.register(server, [Some((a, on_a)), Some(endpoint), None, None]);
    assert_eq!(bench.wait_on_set(server, 10, NOT_CALLED, 1), BLOCKED);
    let ready = Outcome::Success([2, 0, 0, 0, 0]);
    let called = Call::SourceReady(server);
    assert_eq!(bench.call(called), ended(server, ready));
    assert_eq!(bench.deadlines(), []);
    assert_eq!(bench.call(called), NOTHING);
    let queued = [false, true, false, false];
    let again = bench.wait_on_set(server, 10, queued, 2);
    assert_eq!(again, at_once(ready));
}

/// ex15: a capability that is closed while its thread does not wait is reported
/// as removed by the next wait, beside the source that is ready, and not by the
/// one after it.
#[test]
fn ex15_a_closed_capability_is_reported_once() {
    let mut store = Store::new();
    let (mut bench, [thread], a, [_, on_a]) = Bench::notified(&mut store);
    let [(b, on_b)] = bench.more();
    let sources = [Some((a, on_a)), Some((b, on_b)), None, None];
    bench.register(thread, sources);
    assert_eq!(bench.signal(b, 1), NOTHING);
    bench.close(on_a);
    let first = bench.wait_on_set(thread, 0, NOT_CALLED, 1);
    assert_eq!(first, at_once(Outcome::Success([2, 1, 0, 0, 0])));
    let left = [None, sources[1], None, None];
    assert_eq!(bench.registrations(thread), unlinked(left));
    let second = bench.wait_on_set(thread, 0, NOT_CALLED, 1);
    assert_eq!(second, at_once(Outcome::Success([2, 0, 0, 0, 0])));
}

/// ex16: the drains before the release of a notification end its waits in the
/// order in which they began, and the next notification of the slot is new.
#[test]
fn ex16_a_release_ends_the_waits_on_its_object() {
    let mut store = Store::new();
    let (mut bench, [s, d], object, [_, waits]) = Bench::notified(&mut store);
    bench.register(s, [None, None, None, Some((object, waits))]);
    assert_eq!(bench.wait_on_set(s, 0, NOT_CALLED, 1), BLOCKED);
    assert_eq!(bench.wait_on(d, waits, 0, 2), BLOCKED);
    let drain = Call::Drain(DrainTarget::Notification(object));
    let removed = Outcome::Success([0, 8, 0, 0, 0]);
    assert_eq!(bench.call(drain), ended(s, removed));
    assert_eq!(bench.registrations(s), [None; WAIT_SET_SOURCES]);
    assert_eq!(bench.call(drain), ended(d, Outcome::PeerClosed));
    assert_eq!(bench.call(drain), NOTHING);
    let new = bench.reuse(object);
    let stale = bench.wait_on(d, waits, 0, 3);
    assert_eq!(stale, Err(WaitsError::StaleReference));
    assert_eq!(bench.queues(new), held(0, &[]));
}

/// ex17: a revocation ends a wait on a wait set through a capability below its
/// target, and pauses the thread until the step that removes this capability.
#[test]
fn ex17_a_revocation_pauses_the_thread_until_the_removal() {
    let mut store = Store::new();
    let (mut bench, [thread], a, [_, on_a]) = Bench::notified(&mut store);
    let b = bench.occupy(Pool::Notification);
    let every = Rights(Rights::WAIT.0 | Rights::GRANT.0 | Rights::REVOKE.0);
    let above = bench.grant(3, b, every);
    let below = bench.derive(above, 4);
    let sources = [Some((a, on_a)), Some((b, below)), None, None];
    bench.register(thread, sources);
    assert_eq!(bench.wait_on_set(thread, 10, NOT_CALLED, 1), BLOCKED);
    assert_eq!(bench.revoke(above), RevokeResult::Again);
    let found = bench.revoked(thread, above).expect("a live thread");
    let found = found.expect("a wait through the subtree");
    assert_eq!((found.generation, found.entry), (1, entry_of(below)));
    assert_eq!(found.positions, [false, true, false, false]);
    let revoked = Outcome::Revoked(found.entry, found.positions);
    let end = Call::Complete(thread, found.generation, revoked);
    let (given, results) = bench.call(end).expect("a live thread");
    assert_eq!(given, None);
    let removed = Outcome::Success([0, 2, 0, 0, 0]);
    assert_eq!(results.map(|results| results.outcome), Some(removed));
    let left = [sources[0], None, None, None];
    assert_eq!(bench.registrations(thread), unlinked(left));
    for object in [a, b] {
        assert_eq!(bench.queues(object), held(0, &[]));
    }
    assert_eq!(bench.deadlines(), []);
    let call = Call::Begin(thread, IpcWait::Call, None, 0, 2);
    assert_eq!(bench.call(call), Err(WaitsError::InvalidState));
    assert_eq!(bench.revoke(above), RevokeResult::Complete);
    let other = Call::Unpause(thread, entry_of(on_a));
    assert_eq!(bench.call(other), NOTHING);
    let removal = Call::Unpause(thread, found.entry);
    assert_eq!(bench.call(removal), Ok((Some(thread), None)));
    assert_eq!(bench.call(removal), NOTHING);
    assert_eq!(bench.wait_on_set(thread, 0, NOT_CALLED, 3), BLOCKED);
}
