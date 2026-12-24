//! The examples of the feature document `docs/features/kernel/ipc.md`, one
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
    let revoked = Outcome::Revoked(CAPABILITY);
    let (given, results) = bench.complete(thread, revoked);
    assert_eq!(given, None);
    assert_eq!(results.map(|results| results.outcome), Some(revoked));
    let call = Call::Begin(thread, IpcWait::Call, None, 0, 0);
    assert_eq!(bench.call(call), Err(WaitsError::InvalidState));
}
