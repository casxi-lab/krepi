//! The waits on an object before its release: the drains of a notification with
//! waiters of both kinds and of an endpoint whose bound thread waits on its wait
//! set, a signal before and after them, and the release at the last capability,
//! which finds no waiter.
//!
//! Feature: krepi.kernel.ipc

use super::sources::{at_once, report};
use super::transitions::{NOTIFICATION, On, WAITS, bits, caller_of};
use super::*;
use crate::waits::{self, DrainTarget, SignalTarget, WaitsError};

/// The rights to signal a notification and to wait on it.
const BOTH: Rights = Rights(Rights::SIGNAL.0 | Rights::WAIT.0);

impl Bench {
    /// A signal through a handle, in a write set of its own.
    fn signal_through(&mut self, by: Holder, bits: u64) -> Result<Option<ObjectRef>, WaitsError> {
        let (waits, copies, tables) = (&self.waits, &mut self.w_copies, &self.tables);
        let (table, buffer) = (&mut self.table, &mut self.buffer);
        let target = SignalTarget::Handle(caller_of(by.0), by.1);
        let given = waits::signal(waits, copies, tables, table, buffer, target, bits);
        self.end(given.is_ok());
        given
    }
}

/// Direct and wait-set waiters of one notification in turn, in either order. The
/// drains end their waits in the order of their beginnings, not the direct ones
/// first, each in a write set of its own that makes its thread ready: a direct
/// waiter with `PeerClosed`, and a wait set with the report of that position as
/// removed, whose registration is cleared. Then a drain gives none and changes
/// nothing, no queue holds a thread and the object is released.
#[test]
fn the_drains_of_a_notification_follow_its_waiter_queue() {
    for sets in [[false, true, false], [true, false, true]] {
        let mut bench = Bench::new();
        let owner = bench.party();
        let object = bench.notification(owner);
        let parties: [Party; 3] = bench.parties();
        let mut others = Vec::new();
        for (party, set) in parties.into_iter().zip(sets) {
            let (other, on_other) = bench.waited(party, 0);
            let on_object = bench.grant(party, 1, NOTIFICATION, object, Rights::WAIT);
            bench.register(party, &[on_other, on_object]);
            let on = if set { On::Set } else { On::Handle(on_object) };
            assert_eq!(bench.wait(party, on, 90, 1), WAITS);
            others.push(other);
        }
        let target = DrainTarget::Notification(object);
        let given = parties.map(|_| bench.drain(target, 20));
        let threads = parties.map(|party| party.thread);
        assert_eq!(given, threads.map(Some));
        let (queue, _) = bench.queues.ready(Class::Interactive);
        assert!(queue.ends_with(&threads.map(|thread| thread.slot)));
        let before = bench.state();
        assert_eq!(bench.drain(target, 20), None);
        assert_eq!(bench.state().changed(&before), NOTHING);
        for ((party, set), other) in parties.into_iter().zip(sets).zip(others) {
            let (results, left) = if set {
                (report(0, 0b10), None)
            } else {
                (code(CODES.peer_closed), Some(object))
            };
            assert_eq!(bench.registers(party), results);
            assert_eq!(bench.registered(party), [Some(other), left, None, None]);
            for object in [object, other] {
                assert_eq!(bench.queues_of(object), (0, [Vec::new(), Vec::new()]));
            }
        }
        assert_eq!(bench.first(), None);
        bench.release(object, NOTIFICATION);
    }
}

/// The owner of a notification is killed while a server waits on it and on an
/// endpoint of its own. The drain before the release gives the server once, with
/// the position of the notification alone as removed, and clears that
/// registration; the capability of the server is stale after the release. A call
/// then ends the next wait of the server.
#[test]
fn the_death_of_the_owner_removes_a_source_of_a_wait_set() {
    let (mut bench, client, server, endpoint) = pair();
    let (owner, party) = (bench.party(), server.0);
    let object = bench.notification(owner);
    let on_object = bench.grant(party, 1, NOTIFICATION, object, BOTH);
    bench.register(party, &[on_object, server.1]);
    assert_eq!(bench.wait(party, On::Set, 0, 1), WAITS);
    assert_eq!(bench.kill(owner, 20), Ok(SettleResult::None));
    let target = DrainTarget::Notification(object);
    assert_eq!(bench.drain(target, 20), Some(party.thread));
    assert_eq!(bench.registers(party), report(0, 0b01));
    assert!(bench.is_ready(party));
    let left = [None, Some(endpoint), None, None];
    assert_eq!(bench.registered(party), left);
    let before = bench.state();
    assert_eq!(bench.drain(target, 20), None);
    assert_eq!(bench.state().changed(&before), NOTHING);
    bench.release(object, NOTIFICATION);
    let stale = Err(WaitsError::StaleReference);
    assert_eq!(bench.signal_through((party, on_object), 1), stale);
    assert_eq!(bench.wait(party, On::Set, 0, 21), WAITS);
    assert_eq!(bench.call(client, [7, 8], 0, None, 22), BLOCKED);
    assert_eq!(bench.registers(party), report(0b10, 0));
}

/// A signal before the release gives the waiter its bits: the drain finds no
/// waiter, and the result stays. After the drain has ended the wait with
/// `PeerClosed` and the object is released, a signal through its capability is
/// refused. The next notification of the slot has the word 0 and no waiter,
/// whatever the word was before.
#[test]
fn a_signal_and_a_release_end_a_wait_once_in_each_order() {
    for signals in [true, false] {
        let mut bench = Bench::new();
        let [owner, party] = bench.parties();
        let object = bench.notification(owner);
        let on_object = bench.grant(party, 0, NOTIFICATION, object, BOTH);
        let holder = (party, on_object);
        assert_eq!(bench.wait(party, On::Handle(on_object), 0, 1), WAITS);
        let results = if signals {
            assert_eq!(bench.signal_through(holder, 1), Ok(Some(party.thread)));
            bench.wake(Some(party.thread), 10);
            bench.end(true);
            assert_eq!(bench.signal_through(holder, 6), Ok(None));
            bits(1)
        } else {
            code(CODES.peer_closed)
        };
        let given = bench.drain(DrainTarget::Notification(object), 20);
        assert_eq!(given, (!signals).then_some(party.thread));
        assert_eq!(bench.registers(party), results);
        bench.release(object, NOTIFICATION);
        let stale = Err(WaitsError::StaleReference);
        assert_eq!(bench.signal_through(holder, 1), stale);
        assert_eq!(bench.registers(party), results);
        let new = bench.notification(owner);
        assert_eq!(new.generation, object.generation + 1);
        assert_eq!(bench.queues_of(new), (0, [Vec::new(), Vec::new()]));
    }
}

/// An endpoint of another process whose bound thread waits on its wait set with
/// it. The steps of the drain of the calls give the thread, and the drain of the
/// waits ends its wait, once, with the position of the endpoint as removed. When
/// the process of the thread was reaped before, the steps give a reference that
/// is not live, for which the drain gives none and changes nothing.
#[test]
fn the_drain_of_an_endpoint_ends_the_wait_of_its_bound_thread() {
    for reaped in [false, true] {
        let mut bench = Bench::new();
        let [owner, party] = bench.parties();
        let endpoint = bench.endpoint_of(owner, party);
        bench.grant(owner, 0, ObjectKind::Endpoint, endpoint, SEND);
        let receive = bench.grant(party, 0, ObjectKind::Endpoint, endpoint, RECEIVE);
        let object = bench.notification(owner);
        let [_, on_object] =
            [owner, party].map(|party| bench.grant(party, 1, NOTIFICATION, object, Rights::WAIT));
        bench.register(party, &[receive, on_object]);
        assert_eq!(bench.wait(party, On::Set, 90, 1), WAITS);
        if reaped {
            bench.stage_kill(party, 20);
            bench.end(true);
            assert_eq!(bench.teardown(party, 20), []);
            bench.reap(party, 20);
        }
        let drained = Ok(DrainResult::Drained(party.thread));
        assert_eq!(bench.drain_step(endpoint, 20), drained);
        let target = DrainTarget::Endpoint(endpoint, party.thread);
        if !reaped {
            assert_eq!(bench.drain(target, 20), Some(party.thread));
            assert_eq!(bench.registers(party), report(0, 0b01));
            assert!(bench.is_ready(party));
            let left = [None, Some(object), None, None];
            assert_eq!(bench.registered(party), left);
            assert_eq!(bench.queues_of(object), (0, [Vec::new(), Vec::new()]));
        }
        let before = bench.state();
        assert_eq!(bench.drain(target, 20), None);
        assert_eq!(bench.state().changed(&before), NOTHING);
        bench.release(endpoint, ObjectKind::Endpoint);
    }
}

/// The deletion of the last capability of a notification releases it, and no
/// thread waits on it then: the write set has no copy of the waits. The
/// registration of the holder, which does not wait, is reported removed by its
/// next wait.
#[test]
fn a_release_at_the_last_capability_finds_no_waiter() {
    let mut bench = Bench::new();
    let party = bench.party();
    let (object, on_object) = bench.waited(party, 0);
    bench.register(party, &[on_object]);
    assert_eq!(bench.queues_of(object), (0, [Vec::new(), Vec::new()]));
    let before = bench.state();
    let (table, buffer) = (&bench.table, &mut bench.buffer);
    let closed = (bench.tables).close(table, buffer, party.process, Handle(on_object));
    assert_eq!(closed, Ok(()));
    assert_eq!(bench.state().changed(&before), NOTHING);
    bench.end(true);
    let changed = bench.state().changed(&before);
    assert_eq!(changed, "objects entries counts");
    let released = bench.table.resolve(object, NOTIFICATION);
    assert_eq!(released.err(), Some(ObjectError::StaleReference));
    let reported = bench.wait(party, On::Set, 0, 1);
    assert_eq!(reported, at_once(report(0, 0b1)));
    assert_eq!(bench.registered(party), [None; 4]);
}
