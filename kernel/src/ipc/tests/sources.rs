//! The wait on a wait set with an endpoint among its sources: the bound thread
//! alone registers it, a call that queues before or during the wait makes it
//! ready, one event of either source ends the wait, and the expiry of the waits
//! of every kind in one transition.
//!
//! Feature: krepi.kernel.ipc

use super::transitions::{On, WAITS, Waited, bits, caller_of};
use super::writes::whole_or_nothing;
use super::*;
use crate::waits::{self, DrainTarget, WaitReturn, WaitsError};

/// The results of a wait on a wait set with its report: each set the sum of
/// $2^i$ for its positions $i$, the ready one first.
pub(super) const fn report(ready: u64, removed: u64) -> [u64; 6] {
    [CODES.success, ready, removed, 0, 0, 0]
}

/// What a wait gives that ends at once with these results.
pub(super) fn at_once(results: [u64; 6]) -> Waited {
    let [status, values @ ..] = results;
    assert_eq!(status, CODES.success);
    Ok(WaitReturn::Results(Outcome::Success(values)))
}

impl Bench {
    /// The registration of the source of the handle at the position of the wait
    /// set of its holder, on the copies: the check of the source, that of the
    /// receiver for an endpoint, and `wait_set_add`.
    pub(super) fn stage_add(&mut self, holder: Holder, position: u64) -> Result<(), IpcError> {
        let (party, handle) = holder;
        let (tables, table, caller) = (&self.tables, &mut self.table, caller_of(party));
        let source = waits::check_source(tables, table, caller, position, handle);
        let source = source.map_err(IpcError::Waits)?;
        if let Some(endpoint) = source.endpoint() {
            self.check_receiver(endpoint, party.thread)?;
        }
        let (waits, copies) = (&self.waits, &mut self.w_copies);
        let (table, buffer) = (&mut self.table, &mut self.buffer);
        let added = waits::wait_set_add(waits, copies, table, buffer, caller, position, source);
        added.map_err(IpcError::Waits)
    }

    /// The registration of the handles at the positions from 0, each in a write
    /// set of its own.
    pub(super) fn register(&mut self, party: Party, handles: &[u64]) {
        for (position, handle) in (0..).zip(handles) {
            assert_eq!(self.stage_add((party, *handle), position), Ok(()));
            self.end(true);
        }
    }

    /// The objects that the wait set of `party` registers, by position.
    pub(super) fn registered(&self, party: Party) -> [Option<ObjectRef>; 4] {
        self.waits.registered(&self.w_copies, party.thread)
    }
}

/// A server waits on a notification and its endpoint. The first event of either
/// source ends its wait, once, with the position of that source alone, in the
/// write set of the event; the next events, of the same source and of the other
/// one, wake no thread and change no result, and stay for later: the next wait
/// reports both sources at once, and a wait and a receive take the bits and the
/// first call. The registrations stay. A source that is ready before the wait
/// ends it at once.
#[test]
fn one_event_of_either_source_ends_a_wait_on_a_wait_set() {
    for called_first in [false, true] {
        let (mut bench, client, server, endpoint) = pair();
        let party = server.0;
        let next = bench.client(endpoint, 6);
        let [(object, on_object), (early, on_early)] = [1, 2].map(|s| bench.waited(party, s));
        bench.register(party, &[on_object, server.1, on_early]);
        assert_eq!(bench.notify(early, 1, 1), None);
        assert_eq!(bench.wait(party, On::Set, 0, 1), at_once(report(0b100, 0)));
        let taken = bench.wait(party, On::Handle(on_early), 0, 1);
        assert_eq!(taken, at_once(bits(1)));
        assert_eq!(bench.wait(party, On::Set, 0, 1), WAITS);

        for (calls, woken, now) in [(called_first, true, 10), (!called_first, false, 20)] {
            if calls {
                bench.run(client.0, now);
                let waits = "ipc waits ledger scheduler";
                let changed = [waits, "ipc waits ledger scheduler contexts"][woken as usize];
                whole_or_nothing(&mut bench, changed, &|bench| {
                    let called = bench.stage_call(client, [7, 8], 0, None, now + 5);
                    assert_eq!(called, BLOCKED);
                });
                bench.current = None;
                assert_eq!(bench.call(next, [9, 9], 0, None, now + 6), BLOCKED);
            } else {
                let given = woken.then_some(party.thread);
                assert_eq!(bench.notify(object, 1, now), given);
                assert_eq!(bench.notify(object, 2, now), None);
                assert_eq!(bench.queues_of(object), (3, [Vec::new(), Vec::new()]));
            }
            let first = if called_first { 0b010 } else { 0b001 };
            assert_eq!(bench.registers(party), report(first, 0));
            assert!(bench.is_ready(party));
        }
        let sources = [Some(object), Some(endpoint), Some(early), None];
        assert_eq!(bench.registered(party), sources);
        assert_eq!(bench.wait(party, On::Set, 0, 30), at_once(report(0b011, 0)));
        let taken = bench.wait(party, On::Handle(on_object), 0, 30);
        assert_eq!(taken, at_once(bits(3)));
        assert_eq!(bench.wait(party, On::Set, 0, 30), at_once(report(0b010, 0)));
        let received = bench.receive(server, 0, [4, 5], 30);
        let values = [handle(4, 1), 5, 7, 8, 0];
        assert_eq!(received, Ok(Returned::Results(Outcome::Success(values))));
        assert_eq!(bench.has_call(endpoint), Ok(true));
    }
}

/// A server waits on two endpoints that it is bound to. A call on the second and
/// the drain of it each end the wait with the position of that endpoint alone.
#[test]
fn each_endpoint_of_a_wait_set_has_its_own_position() {
    let (mut bench, other, server, first) = pair();
    let party = server.0;
    let second = bench.endpoint(party);
    let receive = bench.grant(party, 1, ObjectKind::Endpoint, second, RECEIVE);
    let client = bench.client(second, 6);
    bench.register(party, &[server.1, receive]);
    assert_eq!(bench.wait(party, On::Set, 0, 1), WAITS);
    assert_eq!(bench.call(client, [7, 8], 0, None, 2), BLOCKED);
    assert_eq!(bench.registers(party), report(0b10, 0));
    assert_eq!(bench.drain_step(second, 3), Ok(DrainResult::More));
    assert_eq!(bench.wait(party, On::Set, 0, 3), WAITS);
    assert_eq!(bench.call(other, [7, 8], 0, None, 3), BLOCKED);
    assert_eq!(bench.registers(party), report(0b01, 0));
    assert_eq!(bench.drain_step(first, 3), Ok(DrainResult::More));
    assert_eq!(bench.wait(party, On::Set, 0, 4), WAITS);
    let target = DrainTarget::Endpoint(second, party.thread);
    assert_eq!(bench.drain(target, 5), Some(party.thread));
    assert_eq!(bench.registers(party), report(0, 0b10));
    assert_eq!(bench.registered(party), [Some(first), None, None, None]);
}

/// A call at 9 ends a wait on a wait set until 10 with the position of the
/// endpoint, and nothing expires at 10. After the expiry at 10 the wait has ended
/// with the timeout and no report; the call of that time queues and wakes no
/// thread. In both orders the next wait reports the endpoint at once.
#[test]
fn a_call_and_an_expiry_end_a_wait_on_a_wait_set_once() {
    for expires in [false, true] {
        let (mut bench, client, server, endpoint) = pair();
        let party = server.0;
        let (_, on_object) = bench.waited(party, 1);
        bench.register(party, &[on_object, server.1]);
        assert_eq!(bench.wait(party, On::Set, 10, 1), WAITS);
        let (at, results) = if expires {
            assert_eq!(bench.expire(10), [party.thread]);
            (10, code(CODES.timeout))
        } else {
            assert_eq!(bench.expire(9), []);
            (9, report(0b10, 0))
        };
        assert_eq!(bench.call(client, [7, 8], 0, None, at), BLOCKED);
        assert_eq!((bench.first(), bench.expire(10)), (None, Vec::new()));
        assert_eq!(bench.registers(party), results);
        assert!(bench.is_ready(party));
        assert_eq!(bench.has_call(endpoint), Ok(true));
        assert_eq!(bench.wait(party, On::Set, 20, 10), at_once(report(0b10, 0)));
    }
}

/// An endpoint is a source for its bound thread alone: another thread that holds
/// RECEIVE to it is refused, after the check of the position and before those of
/// its wait set, and nothing changes. A call that was queued before the wait
/// ends it at once and stays in the queue.
#[test]
fn only_the_bound_thread_registers_an_endpoint() {
    let (mut bench, client, server, endpoint) = pair();
    let other = bench.party();
    let receive = bench.grant(other, 0, ObjectKind::Endpoint, endpoint, RECEIVE);
    let (_, on_object) = bench.waited(other, 1);
    bench.register(other, &[on_object]);
    let beyond = Err(IpcError::Waits(WaitsError::InvalidPosition));
    bench.keeps(beyond, |bench| bench.stage_add((other, receive), 4));
    for position in [0, 1] {
        let refused = Err(IpcError::NotReceiver);
        bench.keeps(refused, |bench| bench.stage_add((other, receive), position));
    }
    bench.register(server.0, &[server.1]);
    let duplicate = Err(IpcError::Waits(WaitsError::DuplicateSource));
    bench.keeps(duplicate, |bench| bench.stage_add(server, 1));
    assert_eq!(bench.call(client, [7, 8], 0, None, 1), BLOCKED);
    bench.run(server.0, 2);
    let before = bench.state();
    let reported = bench.wait(server.0, On::Set, 0, 2);
    assert_eq!(reported, at_once(report(0b1, 0)));
    assert_eq!(bench.state().changed(&before), NOTHING);
    assert_eq!(bench.has_call(endpoint), Ok(true));
}

/// A wait on a notification, a sleep and a wait on a wait set until 10, and a
/// call until 8 that began last, expire in one transition at 12: the call first
/// and then the others in the order in which they began, each in a write set of
/// its own. The run queue has the threads in that order. The sleep ends with
/// success and the others with the timeout.
#[test]
fn the_waits_of_every_kind_expire_in_the_order_of_the_table() {
    for reversed in [false, true] {
        let (mut bench, client, _, _) = pair();
        let [waiter, asleep, set] = bench.parties();
        let (_, on_object) = bench.waited(waiter, 0);
        let (_, source) = bench.waited(set, 0);
        bench.register(set, &[source]);
        let mut waits = [
            (waiter, On::Handle(on_object)),
            (asleep, On::Nothing),
            (set, On::Set),
        ];
        if reversed {
            waits.reverse();
        }
        for (party, on) in waits {
            assert_eq!(bench.wait(party, on, 10, 1), WAITS);
        }
        assert_eq!(bench.call(client, [7, 8], 8, None, 1), BLOCKED);
        let order = [client.0, waits[0].0, waits[1].0, waits[2].0].map(|party| party.thread);
        assert_eq!(bench.expire(12), order);
        assert_eq!(bench.first(), None);
        let slots = order.map(|thread| thread.slot);
        let (queue, _) = bench.queues.ready(Class::Interactive);
        assert!(queue.ends_with(&slots), "{queue:?}");
        for party in [client.0, waiter, set] {
            assert_eq!(bench.registers(party), code(CODES.timeout));
        }
        assert_eq!(bench.registers(asleep), code(CODES.success));
    }
}
