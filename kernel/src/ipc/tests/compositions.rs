//! The write sets of the entries of the waits with those of this module, of the
//! scheduler and of the budget ledger, where a thread waits on its wait set or
//! direct and wait-set waiters share a queue: the largest that each composition
//! reaches, with the bound of the contract.
//!
//! Feature: krepi.kernel.ipc

use super::transitions::{NOTIFICATION, On, WAITS};
use super::writes::{around, borrower, items};
use super::*;
use crate::waits::{self, DrainTarget};

/// A new thread that waits on the notification, directly or on its wait set.
fn waiter(bench: &mut Bench, object: ObjectRef, on_set: bool) {
    let party = bench.party();
    let handle = bench.grant(party, 0, NOTIFICATION, object, Rights::WAIT);
    bench.register(party, &[handle]);
    let on = if on_set { On::Set } else { On::Handle(handle) };
    assert_eq!(bench.wait(party, on, 0, 10), WAITS);
}

/// A server that waits on its wait set until 1,000, with a neighbour on each side
/// in the deadline table and in the queues of three notifications. The source at
/// its position 0 is its endpoint, or a notification of which it is the first
/// waiter, before another wait set. Another thread is ready. It gives the server,
/// that source and the handle to it.
fn surrounded(calls: bool) -> (Bench, Party, ObjectRef, u64) {
    let mut bench = Bench::new();
    let ((party, receive), endpoint) = bench.server();
    let objects = [1, 2, 3].map(|slot| bench.waited(party, slot));
    let (object, on_object) = bench.waited(party, 4);
    let (source, first) = if calls {
        (endpoint, receive)
    } else {
        (object, on_object)
    };
    bench.register(party, &[first, objects[0].1, objects[1].1, objects[2].1]);
    let beside = |bench: &mut Bench, until| {
        for (object, _) in objects {
            waiter(bench, object, false);
        }
        let asleep = bench.party();
        assert_eq!(bench.wait(asleep, On::Nothing, until, 10), WAITS);
    };
    beside(&mut bench, 500);
    assert_eq!(bench.wait(party, On::Set, 1_000, 10), WAITS);
    beside(&mut bench, 2_000);
    if !calls {
        waiter(&mut bench, object, true);
    }
    bench.party();
    (bench, party, source, first)
}

/// The signal, the drain and the expiry that end a wait on a wait set of four
/// notifications: the thread, two neighbours in each of the four queues, the
/// notification of the event among them, and two in the deadline table; and for
/// its readiness the last thread of the run queue and the scheduler record. The
/// settlement of a revocation has the first eleven alone, of the 15 of the
/// contract; the end of a delivered call comes nearest to those, with 14.
#[test]
fn the_largest_write_sets_of_the_ends_of_a_wait_on_a_wait_set() {
    let (mut bench, party, object, handle) = surrounded(false);
    let thread = party.thread;
    assert_eq!(bench.stage_signal(object, 1, 20), Some(thread));
    items(&mut bench, 11 + 2, 13);
    let target = DrainTarget::Notification(object);
    assert_eq!(bench.stage_release(target, 20), Some(thread));
    items(&mut bench, 11 + 2, 13);
    let entry = bench.lookup((party, handle), NOTIFICATION, Rights::WAIT);
    let entry = entry.expect("a capability").entry;
    let revoked = Outcome::Revoked(entry, [true, false, false, false]);
    assert_eq!(bench.stage_complete(thread, 1, revoked), None);
    items(&mut bench, 11, 15);
    // The first of the table has the item of the table before it.
    assert_eq!(bench.expire(500).len(), 1);
    let first = bench.first().expect("a wait with a deadline");
    assert_eq!(first.thread, thread);
    bench.stage_expiry(first, 1_000);
    items(&mut bench, 11 + 2, 13);
}

/// A call that queues on an endpoint for which the bound thread waits on its
/// wait set: `source_ready` with the readiness of the thread reaches its bound,
/// and so does the drain of the endpoint that of a set with three notifications.
/// The whole call reaches 17 of the 20 of the contract, which counts a last
/// caller of the queue, though the queue is empty while the thread waits, and
/// twice the slot of the caller and the scheduler record.
#[test]
fn the_largest_write_sets_of_a_call_that_ends_a_wait_on_a_wait_set() {
    let (mut bench, party, endpoint, _) = surrounded(true);
    let thread = party.thread;
    let (waits, copies) = (&bench.waits, &mut bench.w_copies);
    let (table, buffer) = (&mut bench.table, &mut bench.buffer);
    let ready = waits::source_ready(waits, copies, table, buffer, endpoint, thread);
    assert_eq!(ready, Ok(Some(thread)));
    bench.wake(Some(thread), 20);
    items(&mut bench, 9 + 2, 11);
    let target = DrainTarget::Endpoint(endpoint, thread);
    assert_eq!(bench.stage_release(target, 20), Some(thread));
    items(&mut bench, 9 + 2, 13);
    around(&mut bench, 4_000, 6_000);
    let caller = borrower(&mut bench, endpoint);
    assert_eq!(bench.stage_call(caller, [0, 0], 5_000, None, 20), BLOCKED);
    items(&mut bench, 7 + 9 + 1, 20);
}

/// The waits that block a thread on the context of another, with a neighbour on
/// each side in the deadline table: on a wait set of four notifications, each
/// with a last waiter of its own, and on a notification whose last waiter, a wait
/// set, is not its last direct one. Each has three more items: the scheduler
/// record, the owner of the context and its class.
#[test]
fn the_largest_write_sets_of_the_waits_that_block() {
    let mut bench = Bench::new();
    let party = bench.chain(1, 0, 10)[1];
    let objects = [4, 5, 6, 7].map(|slot| bench.waited(party, slot));
    let handles = objects.map(|(_, handle)| handle);
    bench.register(party, &handles);
    for (at, (object, _)) in objects.into_iter().chain([objects[0]]).enumerate() {
        waiter(&mut bench, object, at == 4);
    }
    for until in [1_000, 3_000] {
        let asleep = bench.party();
        assert_eq!(bench.wait(asleep, On::Nothing, until, 10), WAITS);
    }
    bench.run(party, 20);
    assert_eq!(bench.stage_wait(party, On::Set, 2_000, 20), WAITS);
    items(&mut bench, 11 + 3, 14);
    let direct = On::Handle(handles[0]);
    assert_eq!(bench.stage_wait(party, direct, 2_000, 20), WAITS);
    items(&mut bench, 6 + 3, 9);
}
