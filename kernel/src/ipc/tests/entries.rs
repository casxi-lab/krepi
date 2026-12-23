//! Each entry once on the paths that the others build on: the creation of an
//! endpoint, a call that finds its receiver, the queue that a receive takes,
//! the calls whose delivery it refuses, the refusals of a call, a write set
//! that fails at its fault-injection point, the reply, the settlements, the
//! deletion of a reply capability and the drain of an endpoint.
//!
//! Feature: krepi.kernel.ipc

use super::*;

/// The rights of the capability of a server to its endpoint.
const RECEIVE: Rights = Rights::RECEIVE;

/// The rights of the capability of a client to an endpoint.
const SEND: Rights = Rights::SEND;

/// Two processes, an endpoint bound to the second, its handle with RECEIVE and
/// the handle of the first with SEND and the badge 5.
fn pair() -> (Bench, Party, Party, ObjectRef, u64, u64) {
    let mut bench = Bench::new();
    let [client, server] = bench.parties();
    let endpoint = bench.endpoint(server);
    let receive = bench.grant(server, 0, ObjectKind::Endpoint, endpoint, RECEIVE);
    let send = bench.badged(client, 1, endpoint, 5);
    (bench, client, server, endpoint, receive, send)
}

/// The results of a delivery without a transfer into the reply slot 2 of a
/// table that it fills for the first time.
fn delivered(badge: u64, message: [u64; 2]) -> Outcome {
    Outcome::Success([handle(2, 1), badge, message[0], message[1], 0])
}

#[test]
fn an_endpoint_is_bound_to_one_live_thread() {
    let (mut bench, client, server, endpoint, ..) = pair();
    assert_eq!(bench.check_receiver(endpoint, server.thread), Ok(()));
    let other = bench.check_receiver(endpoint, client.thread);
    assert_eq!(other, Err(IpcError::NotReceiver));
    assert_eq!(bench.has_call(endpoint), Ok(false));
    let stale = ObjectRef {
        generation: 2,
        ..endpoint
    };
    let wrong = client.thread;
    for (reference, error) in [
        (stale, IpcError::StaleReference),
        (wrong, IpcError::WrongPool),
    ] {
        assert_eq!(bench.has_call(reference), Err(error));
        let checked = bench.check_receiver(reference, server.thread);
        assert_eq!(checked, Err(error));
    }
    let (copies, table) = (&mut bench.copies, &mut bench.table);
    let gone = ObjectRef {
        generation: 9,
        ..server.thread
    };
    let refused = init_endpoint(copies, table, &mut bench.buffer, endpoint, gone);
    assert_eq!(refused, Err(IpcError::StaleReference));
    bench.end(true);
    assert_eq!(bench.check_receiver(endpoint, server.thread), Ok(()));
}

#[test]
fn a_call_is_delivered_at_once_to_the_receiver_that_waits() {
    let (mut bench, client, server, endpoint, receive, send) = pair();
    let signal = bench.notification(client);
    let rights = Rights(Rights::SIGNAL.0 | Rights::GRANT.0);
    let source = bench.grant(client, 3, ObjectKind::Notification, signal, rights);
    let blocked = Ok(Returned::Blocked);
    assert_eq!(bench.receive(server, receive, 0, [2, 3], 10), blocked);
    let transfer = Transfer {
        source,
        rights: 1,
        mode: TransferMode::Move,
    };
    let called = bench.call(client, send, [7, 8], 0, Some(transfer), 20);
    assert_eq!(called, blocked);
    // The receiver has its results, runs on the context of the caller and
    // holds the reply capability and the moved one.
    let (reply, received) = (handle(2, 1), handle(3, 1));
    let results = [CODES.success, reply, 5, 7, 8, received];
    assert_eq!(bench.registers(server), results);
    assert_eq!(bench.registers(client), [UNTOUCHED; 6]);
    assert_eq!(bench.context_owner(server), client.thread);
    let found = bench.lookup(server, reply, ObjectKind::Reply, Rights::REPLY);
    let found = found.expect("the reply capability");
    assert_eq!((found.object, found.badge), (client.thread, 1));
    let found = bench.lookup(server, received, ObjectKind::Notification, Rights::SIGNAL);
    assert_eq!(found.expect("the moved capability").object, signal);
    let gone = bench.lookup(client, source, ObjectKind::Notification, Rights::SIGNAL);
    assert_eq!(gone, Err(CapabilityError::NoCapability));
    // The server serves the call, so it does not receive again.
    assert_eq!(bench.has_call(endpoint), Ok(false));
    let again = bench.receive(server, receive, 0, [4, 5], 30);
    assert_eq!(again, Err(IpcError::ReplyPending));
}

#[test]
fn a_receive_takes_the_first_call_of_the_queue() {
    let (mut bench, client, server, endpoint, receive, send) = pair();
    let [other] = bench.parties();
    let second = bench.badged(other, 1, endpoint, 6);
    let blocked = Ok(Returned::Blocked);
    assert_eq!(bench.call(client, send, [7, 8], 0, None, 10), blocked);
    assert_eq!(bench.call(other, second, [9, 1], 0, None, 20), blocked);
    assert_eq!(bench.has_call(endpoint), Ok(true));
    let taken = bench.receive(server, receive, 0, [2, 3], 30);
    assert_eq!(taken, Ok(Returned::Results(delivered(5, [7, 8]))));
    assert_eq!(bench.context_owner(server), client.thread);
    assert_eq!(bench.context_owner(other), other.thread);
    assert_eq!(bench.has_call(endpoint), Ok(true));
    for party in [client, other, server] {
        assert_eq!(bench.registers(party), [UNTOUCHED; 6]);
    }
}

#[test]
fn a_receive_ends_a_call_whose_source_is_gone_and_takes_the_next() {
    let (mut bench, client, server, endpoint, receive, send) = pair();
    let [other] = bench.parties();
    let second = bench.badged(other, 1, endpoint, 6);
    let signal = bench.notification(server);
    let rights = Rights(Rights::SIGNAL.0 | Rights::GRANT.0);
    let source = bench.grant(client, 3, ObjectKind::Notification, signal, rights);
    let transfer = Transfer {
        source,
        rights: 1,
        mode: TransferMode::Copy,
    };
    let blocked = Ok(Returned::Blocked);
    let called = bench.call(client, send, [7, 8], 0, Some(transfer), 10);
    assert_eq!(called, blocked);
    assert_eq!(bench.call(other, second, [9, 1], 0, None, 20), blocked);
    bench.release(signal);
    let taken = bench.receive(server, receive, 0, [2, 3], 30);
    assert_eq!(taken, Ok(Returned::Results(delivered(6, [9, 1]))));
    assert_eq!(
        bench.registers(client),
        [CODES.stale_reference, 0, 0, 0, 0, 0]
    );
    assert_eq!(bench.has_call(endpoint), Ok(false));
    // The caller of the refused delivery is ready, and calls again.
    assert_eq!(bench.call(client, send, [3, 4], 0, None, 40), blocked);
    assert_eq!(bench.has_call(endpoint), Ok(true));
}

#[test]
fn a_refused_call_or_one_that_ends_at_once_changes_nothing() {
    let (mut bench, client, server, endpoint, receive, send) = pair();
    let own = bench.endpoint(client);
    let own = bench.grant(client, 4, ObjectKind::Endpoint, own, SEND);
    let weak = bench.grant(client, 5, ObjectKind::Endpoint, endpoint, Rights::GRANT);
    let empty = handle(9, 1);
    let transfer = |source, rights| {
        Some(Transfer {
            source,
            rights,
            mode: TransferMode::Move,
        })
    };
    let refusals = [
        (send, transfer(send, 0), IpcError::InvalidRights),
        (send, transfer(send, 1), IpcError::SelfTransfer),
        (send, transfer(own, 1), IpcError::PermissionDenied),
        (empty, None, IpcError::NoCapability),
        (own, None, IpcError::SelfCall),
        (own, transfer(empty, 1), IpcError::NoCapability),
        // Of two failed lookups, the one that resolves no handle decides.
        (weak, transfer(empty, 1), IpcError::NoCapability),
        (weak, transfer(own, 1), IpcError::PermissionDenied),
    ];
    for (called, transfer, error) in refusals {
        let refused = bench.call(client, called, [1, 2], 0, transfer, 10);
        assert_eq!(refused, Err(error));
    }
    let late = bench.call(client, send, [1, 2], 10, None, 10);
    assert_eq!(late, Ok(Returned::Results(Outcome::Timeout)));
    bench.served = false;
    let closed = bench.call(client, send, [1, 2], 0, None, 10);
    assert_eq!(closed, Ok(Returned::Results(Outcome::PeerClosed)));
    let closed = bench.receive(server, receive, 0, [2, 3], 10);
    assert_eq!(closed, Ok(Returned::Results(Outcome::PeerClosed)));
    bench.served = true;
    let late = bench.receive(server, receive, 9, [2, 3], 10);
    assert_eq!(late, Ok(Returned::Results(Outcome::Timeout)));
    let refusals = [
        (receive, [2, 16], IpcError::InvalidSlot),
        (receive, [2, 2], IpcError::SameSlot),
        (receive, [0, 2], IpcError::SlotOccupied),
        (send, [2, 3], IpcError::NoCapability),
    ];
    for (received, slots, error) in refusals {
        let refused = bench.receive(server, received, 0, slots, 10);
        assert_eq!(refused, Err(error));
    }
    assert_eq!(bench.has_call(endpoint), Ok(false));
    for party in [client, server] {
        assert_eq!(bench.registers(party), [UNTOUCHED; 6]);
    }
}

#[test]
fn a_call_that_closes_a_cycle_is_refused() {
    let mut bench = Bench::new();
    let parties: [Party; 3] = bench.parties();
    let endpoints = parties.map(|party| bench.endpoint(party));
    // Each thread holds SEND on the endpoint of the next one of the ring.
    let sends = [0, 1, 2].map(|index: usize| {
        let next = endpoints[(index + 1) % 3];
        bench.grant(parties[index], 0, ObjectKind::Endpoint, next, SEND)
    });
    let blocked = Ok(Returned::Blocked);
    for index in [0, 1] {
        let called = bench.call(parties[index], sends[index], [0, 0], 0, None, 10);
        assert_eq!(called, blocked);
    }
    let closed = bench.call(parties[2], sends[2], [0, 0], 0, None, 10);
    assert_eq!(closed, Err(IpcError::Cycle));
}

#[test]
fn a_write_set_that_fails_leaves_nothing_to_the_next() {
    let (mut bench, client, server, endpoint, receive, send) = pair();
    let staged = bench.stage_call(client, send, [7, 8], 50, None, 10);
    assert_eq!(staged, Ok(Returned::Blocked));
    let fault = Err(IpcError::Object(ObjectError::InjectedFault));
    assert_eq!(bench.finish(true, FaultPoint::armed()), fault);
    // The next write set changes the server alone: the caller still runs, in
    // no queue, and calls as if for the first time.
    let rights = Rights::SEND;
    bench.grant(server, 5, ObjectKind::Endpoint, endpoint, rights);
    assert_eq!(bench.has_call(endpoint), Ok(false));
    assert_eq!(
        bench.call(client, send, [3, 4], 0, None, 20),
        Ok(Returned::Blocked)
    );
    let taken = bench.receive(server, receive, 0, [2, 3], 30);
    assert_eq!(taken, Ok(Returned::Results(delivered(5, [3, 4]))));
}

#[test]
fn a_reply_ends_its_call_once() {
    let (mut bench, client, server, _, receive, send) = pair();
    let blocked = Ok(Returned::Blocked);
    assert_eq!(bench.receive(server, receive, 0, [2, 3], 10), blocked);
    assert_eq!(bench.call(client, send, [7, 8], 0, None, 20), blocked);
    let reply = handle(2, 1);
    let wrong = bench.reply(server, receive, [1, 2], 30);
    assert_eq!(wrong, Err(IpcError::WrongType));
    let success = Ok(Returned::Results(Outcome::Success([0; VALUES])));
    assert_eq!(bench.reply(server, reply, [1, 2], 30), success);
    assert_eq!(bench.registers(client), [CODES.success, 1, 2, 0, 0, 0]);
    assert_eq!(bench.context_owner(server), server.thread);
    let again = bench.reply(server, reply, [3, 4], 40);
    assert_eq!(again, Err(IpcError::NoCapability));
    assert_eq!(bench.registers(client), [CODES.success, 1, 2, 0, 0, 0]);
    // The caller is ready, and the server receives again: the next reply
    // capability has the next generation of the slot and of the caller.
    assert_eq!(bench.call(client, send, [5, 6], 0, None, 50), blocked);
    let taken = bench.receive(server, receive, 0, [2, 3], 60);
    let second = handle(2, 2);
    let results = Outcome::Success([second, 5, 5, 6, 0]);
    assert_eq!(taken, Ok(Returned::Results(results)));
    let found = bench.lookup(server, second, ObjectKind::Reply, Rights::REPLY);
    assert_eq!(found.expect("the reply capability").badge, 2);
    let old = bench.reply(server, reply, [3, 4], 70);
    assert_eq!(old, Err(IpcError::StaleHandle));
}

#[test]
fn a_timeout_withdraws_the_loans_along_the_chain() {
    let (mut bench, client, middle, _, receive, send) = pair();
    let [last] = bench.parties();
    let next = bench.endpoint(last);
    let second = bench.grant(last, 0, ObjectKind::Endpoint, next, RECEIVE);
    let onward = bench.badged(middle, 5, next, 6);
    let blocked = Ok(Returned::Blocked);
    assert_eq!(bench.receive(last, second, 0, [2, 3], 10), blocked);
    assert_eq!(bench.receive(middle, receive, 0, [2, 3], 10), blocked);
    assert_eq!(bench.call(client, send, [7, 8], 50, None, 20), blocked);
    assert_eq!(bench.call(middle, onward, [9, 1], 0, None, 30), blocked);
    bench.run(last, 40);
    assert_eq!(bench.context_owner(last), client.thread);
    let settled = bench.settle(client.thread, SettleOutcome::Timeout, 50);
    assert_eq!(settled, Ok(SettleResult::Settled));
    assert_eq!(bench.registers(client), [CODES.timeout, 0, 0, 0, 0, 0]);
    for party in [client, middle, last] {
        assert_eq!(bench.context_owner(party), party.thread);
    }
    let settled = bench.settle(client.thread, SettleOutcome::Timeout, 50);
    assert_eq!(settled, Ok(SettleResult::None));
    // The call of the middle thread goes on, and its own reply comes too late.
    let reply = handle(2, 1);
    assert!(bench.reply(last, reply, [1, 2], 60).is_ok());
    assert_eq!(bench.registers(middle), [CODES.success, 1, 2, 0, 0, 0]);
    let late = bench.reply(middle, reply, [3, 4], 70);
    assert_eq!(late, Err(IpcError::ReplyGone));
    assert_eq!(bench.registers(client), [CODES.timeout, 0, 0, 0, 0, 0]);
}

#[test]
fn a_kill_and_a_revocation_take_a_call_out_of_the_queue() {
    let (mut bench, client, server, endpoint, receive, send) = pair();
    let [killed, revoked] = bench.parties();
    let blocked = Ok(Returned::Blocked);
    assert_eq!(bench.call(client, send, [7, 8], 0, None, 10), blocked);
    for (party, badge) in [(killed, 6), (revoked, 7)] {
        let send = bench.badged(party, 1, endpoint, badge);
        assert_eq!(bench.call(party, send, [0, 0], 0, None, 20), blocked);
    }
    let kill = SettleOutcome::Cancelled;
    let settled = Ok(SettleResult::Settled);
    assert_eq!(bench.settle(killed.thread, kill, 30), settled);
    assert_eq!(bench.registers(killed), [UNTOUCHED; 6]);
    let send = bench.lookup(revoked, handle(1, 1), ObjectKind::Endpoint, SEND);
    let entry = send.expect("the capability of the call").entry;
    let revocation = SettleOutcome::Revoked(entry);
    assert_eq!(bench.settle(revoked.thread, revocation, 30), settled);
    assert_eq!(bench.registers(revoked), [CODES.revoked, 0, 0, 0, 0, 0]);
    let taken = bench.receive(server, receive, 0, [2, 3], 40);
    assert_eq!(taken, Ok(Returned::Results(delivered(5, [7, 8]))));
    assert_eq!(bench.has_call(endpoint), Ok(false));
    for thread in [killed.thread, revoked.thread, server.thread] {
        assert_eq!(bench.settle(thread, kill, 50), Ok(SettleResult::None));
    }
    let wrong = bench.settle(endpoint, kill, 50);
    assert_eq!(wrong, Err(IpcError::WrongPool));
}

#[test]
fn a_drain_ends_the_waits_on_an_endpoint_one_by_one() {
    let (mut bench, client, server, endpoint, receive, send) = pair();
    let [other] = bench.parties();
    let second = bench.badged(other, 1, endpoint, 6);
    let blocked = Ok(Returned::Blocked);
    let closed = [CODES.peer_closed, 0, 0, 0, 0, 0];
    assert_eq!(bench.receive(server, receive, 0, [2, 3], 10), blocked);
    assert_eq!(bench.drain_step(endpoint, 20), Ok(DrainResult::More));
    assert_eq!(bench.registers(server), closed);
    let drained = Ok(DrainResult::Drained(server.thread));
    assert_eq!(bench.drain_step(endpoint, 20), drained);
    // A served call and a queued one: the queued one ends first.
    assert_eq!(bench.receive(server, receive, 0, [2, 3], 30), blocked);
    assert_eq!(bench.call(client, send, [7, 8], 0, None, 40), blocked);
    assert_eq!(bench.call(other, second, [9, 1], 0, None, 50), blocked);
    assert_eq!(bench.drain_step(endpoint, 60), Ok(DrainResult::More));
    assert_eq!(bench.registers(other), closed);
    assert_eq!(bench.registers(client), [UNTOUCHED; 6]);
    assert_eq!(bench.drain_step(endpoint, 60), Ok(DrainResult::More));
    assert_eq!(bench.registers(client), closed);
    assert_eq!(bench.context_owner(server), server.thread);
    assert_eq!(bench.drain_step(endpoint, 60), drained);
    let wrong = bench.drain_step(server.thread, 60);
    assert_eq!(wrong, Err(IpcError::WrongPool));
}

#[test]
fn a_deleted_reply_capability_ends_its_live_call_alone() {
    let (mut bench, client, server, _, receive, send) = pair();
    let blocked = Ok(Returned::Blocked);
    assert_eq!(bench.receive(server, receive, 0, [2, 3], 10), blocked);
    assert_eq!(bench.call(client, send, [7, 8], 0, None, 20), blocked);
    let reaped = ObjectRef {
        generation: 9,
        ..client.thread
    };
    for (caller, generation) in [(client.thread, 2), (reaped, 1), (server.thread, 1)] {
        let deleted = bench.reply_deleted(caller, generation, 30);
        assert_eq!(deleted, Ok(SettleResult::None));
    }
    assert_eq!(bench.context_owner(server), client.thread);
    let deleted = bench.reply_deleted(client.thread, 1, 30);
    assert_eq!(deleted, Ok(SettleResult::Settled));
    assert_eq!(bench.registers(client), [CODES.peer_closed, 0, 0, 0, 0, 0]);
    assert_eq!(bench.context_owner(server), server.thread);
    let deleted = bench.reply_deleted(client.thread, 1, 30);
    assert_eq!(deleted, Ok(SettleResult::None));
}
