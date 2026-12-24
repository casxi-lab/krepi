//! The transfer of a capability with a call: a copy and a move in both orders
//! of the call and the receive, a source that goes away while the call is
//! queued, and a call that ends after its delivery.
//!
//! Feature: krepi.kernel.ipc

use super::*;

/// The object and the rights that the handle of `party` gives for a
/// notification: whether it signals, and whether it still carries GRANT.
fn held(bench: &Bench, party: Party, handle: u64) -> Result<(ObjectRef, bool), CapabilityError> {
    let kind = ObjectKind::Notification;
    let found = bench.lookup((party, handle), kind, Rights::SIGNAL)?;
    let granting = bench.lookup((party, handle), kind, Rights::GRANT).is_ok();
    Ok((found.object, granting))
}

/// The receiver gets the capability with the requested rights alone, in its
/// transfer slot; a copy leaves the source, and a move deletes it. A queued
/// call has reserved nothing.
#[test]
fn a_call_transfers_its_capability_at_its_delivery() {
    for queued in [false, true] {
        for mode in [TransferMode::Copy, TransferMode::Move] {
            let (mut bench, client, server, _) = pair();
            let (object, source) = bench.signal(client.0, 3);
            let transfer = signal(source, mode);
            if queued {
                bench.run(client.0, 5);
                let before = bench.state();
                assert_eq!(bench.call(client, [7, 8], 50, transfer, 10), BLOCKED);
                let changed = bench.state().changed(&before);
                assert_eq!(changed, "ipc waits ledger scheduler");
                assert_eq!(bench.settle(client.0.thread, TIMEOUT, 50), SETTLED);
                assert_eq!(held(&bench, client.0, source), Ok((object, true)));
            }
            let got = bench.deliver(queued, client, server, [7, 8], transfer, [2, 3], 60);
            let received = handle(3, 1);
            assert_eq!(got, [CODES.success, handle(2, 1), 5, 7, 8, received]);
            assert_eq!(held(&bench, server.0, received), Ok((object, false)));
            let left = match mode {
                TransferMode::Copy => Ok((object, true)),
                TransferMode::Move => Err(CapabilityError::NoCapability),
            };
            assert_eq!(held(&bench, client.0, source), left);
        }
    }
}

/// An endpoint capability keeps its badge in the table of the receiver, also
/// when it is a copy of the capability of the call.
#[test]
fn a_transferred_capability_keeps_its_badge() {
    for queued in [false, true] {
        let mut bench = Bench::new();
        let (server, endpoint) = bench.server();
        let client = bench.party();
        let all = Rights(SEND.0 | Rights::GRANT.0);
        let root = bench.grant(client, 0, ObjectKind::Endpoint, endpoint, all);
        let send = bench.derive((client, root), 1, all, 5);
        let own = signal(send, TransferMode::Copy);
        let got = bench.deliver(queued, (client, send), server, [0, 0], own, [2, 3], 10);
        let received = bench.lookup((server.0, got[5]), ObjectKind::Endpoint, SEND);
        let received = received.expect("the received capability");
        assert_eq!((received.object, received.badge), (endpoint, 5));
    }
}

/// The source of a queued call goes with its object: the receive ends the call
/// with `StaleReference`, whose words and capability no one gets, and takes the
/// next.
#[test]
fn a_receive_ends_a_call_whose_source_has_no_object_and_takes_the_next() {
    for mode in [TransferMode::Copy, TransferMode::Move] {
        let (mut bench, first, server, endpoint) = pair();
        let second = bench.client(endpoint, 6);
        let (object, source) = bench.signal(first.0, 3);
        let transfer = signal(source, mode);
        assert_eq!(bench.call(first, [7, 8], 0, transfer, 10), BLOCKED);
        bench.release(object, ObjectKind::Notification);
        let got = bench.deliver(true, second, server, [9, 1], None, [2, 3], 20);
        assert_eq!(got, [CODES.success, handle(2, 1), 6, 9, 1, 0]);
        assert_eq!(bench.registers(first.0), code(CODES.stale_reference));
        assert_eq!(bench.context_owner(first.0), first.0.thread);
        assert!(bench.is_ready(first.0));
        // The source stays in its entry until its holder closes it.
        let stale = Err(CapabilityError::StaleReference);
        assert_eq!(held(&bench, first.0, source), stale);
        // A refused delivery is no end of a delivered call.
        assert!(bench.reply(server.0, got[1], [0, 0], 30).is_ok());
        let got = bench.deliver(true, first, server, [3, 4], None, [2, 3], 40);
        assert_eq!(bench.answers(server.0, got[1]).1, 1);
    }
}

/// A receive that ends every call of the queue blocks on the empty queue, and
/// the next call finds it waiting.
#[test]
fn a_receive_that_refuses_every_call_of_the_queue_blocks() {
    let (mut bench, first, server, endpoint) = pair();
    let callers = [first, bench.client(endpoint, 6)];
    for caller in callers {
        let (object, source) = bench.signal(caller.0, 3);
        let copy = signal(source, TransferMode::Copy);
        assert_eq!(bench.call(caller, [0, 0], 0, copy, 10), BLOCKED);
        bench.release(object, ObjectKind::Notification);
    }
    assert_eq!(bench.receive(server, 0, [2, 3], 20), BLOCKED);
    for (caller, _) in callers {
        assert_eq!(bench.registers(caller), code(CODES.stale_reference));
        assert!(bench.is_ready(caller));
    }
    assert_eq!(bench.has_call(endpoint), Ok(false));
    assert_eq!(bench.call(first, [7, 8], 0, None, 30), BLOCKED);
    let delivered = [CODES.success, handle(2, 1), 5, 7, 8, 0];
    assert_eq!(bench.registers(server.0), delivered);
}

/// The revocation of the source of a queued call: its pending transition ends
/// the call, and the caller is paused with the result `Revoked`.
#[test]
fn the_revocation_of_the_source_of_a_queued_call_ends_it() {
    let (mut bench, client, server, endpoint) = pair();
    let all = Rights(GIVEN.0 | Rights::REVOKE.0);
    let object = bench.notification(client.0);
    let kind = ObjectKind::Notification;
    let parent = bench.grant(client.0, 3, kind, object, all);
    let source = bench.derive((client.0, parent), 4, GIVEN, 0);
    let entry = bench.lookup((client.0, source), kind, Rights::GRANT);
    let entry = entry.expect("the source").entry;
    let transfer = signal(source, TransferMode::Move);
    assert_eq!(bench.call(client, [7, 8], 0, transfer, 10), BLOCKED);
    bench.mark(client.0, parent);
    let revoked = SettleOutcome::Revoked(entry);
    assert_eq!(bench.settle(client.0.thread, revoked, 20), SETTLED);
    assert_eq!(bench.registers(client.0), code(CODES.revoked));
    assert!(!bench.is_ready(client.0));
    assert_eq!(bench.has_call(endpoint), Ok(false));
    assert_eq!(bench.receive(server, 0, [2, 3], 30), BLOCKED);
}

#[test]
fn the_end_of_a_delivered_call_leaves_the_received_capability() {
    for (queued, outcome) in [
        (false, TIMEOUT),
        (true, TIMEOUT),
        (true, SettleOutcome::Cancelled),
    ] {
        let (mut bench, client, server, _) = pair();
        let (object, source) = bench.signal(client.0, 3);
        let transfer = signal(source, TransferMode::Move);
        let got = bench.deliver(queued, client, server, [7, 8], transfer, [2, 3], 10);
        assert_eq!(bench.settle(client.0.thread, outcome, 20), SETTLED);
        assert_eq!(held(&bench, server.0, got[5]), Ok((object, false)));
        let gone = Err(CapabilityError::NoCapability);
        assert_eq!(held(&bench, client.0, source), gone);
    }
}
