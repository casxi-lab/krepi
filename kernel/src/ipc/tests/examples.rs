//! The examples of calls, receives and replies of the feature document
//! `docs/features/kernel/ipc.md`, one test for each, named after its number.
//!
//! Feature: krepi.kernel.ipc

use super::*;

/// ex6: a server that waits gets the call with the badge and a reply
/// capability, and its one reply ends the call.
#[test]
fn ex6_a_call_ends_with_its_one_reply() {
    let (mut bench, client, server, _) = pair();
    assert_eq!(bench.receive(server, 0, [2, 3], 10), BLOCKED);
    assert_eq!(bench.call(client, [7, 8], 0, None, 20), BLOCKED);
    let reply = handle(2, 1);
    let delivered = [CODES.success, reply, 5, 7, 8, 0];
    assert_eq!(bench.registers(server.0), delivered);
    assert!(bench.reply(server.0, reply, [1, 2], 30).is_ok());
    let replied = [CODES.success, 1, 2, 0, 0, 0];
    assert_eq!(bench.registers(client.0), replied);
    let again = bench.reply(server.0, reply, [3, 4], 40);
    assert_eq!(again, Err(IpcError::NoCapability));
    assert_eq!(bench.registers(client.0), replied);
}

/// ex7: two calls that find no receiver queue, and two receives take them in
/// the order in which they were made, without blocking.
#[test]
fn ex7_a_receive_takes_the_first_call() {
    let (mut bench, client, server, endpoint) = pair();
    let other = bench.client(endpoint, 6);
    assert_eq!(bench.call(client, [7, 8], 0, None, 10), BLOCKED);
    assert_eq!(bench.call(other, [9, 1], 0, None, 20), BLOCKED);
    assert_eq!(bench.has_call(endpoint), Ok(true));
    let first = Outcome::Success([handle(2, 1), 5, 7, 8, 0]);
    let taken = bench.receive(server, 0, [2, 3], 30);
    assert_eq!(taken, Ok(Returned::Results(first)));
    assert!(bench.reply(server.0, handle(2, 1), [0, 0], 40).is_ok());
    let next = Outcome::Success([handle(2, 2), 6, 9, 1, 0]);
    let taken = bench.receive(server, 0, [2, 3], 50);
    assert_eq!(taken, Ok(Returned::Results(next)));
    assert_eq!(bench.has_call(endpoint), Ok(false));
}

/// ex8: a call back to a thread that is blocked in a call to the caller, and
/// one to an endpoint of the caller, are refused, and the caller goes on.
#[test]
fn ex8_a_call_that_closes_a_cycle_is_refused() {
    let (mut bench, client, server, endpoint) = pair();
    let kind = ObjectKind::Endpoint;
    let back = bench.endpoint(client.0);
    let back = bench.grant(server.0, 4, kind, back, SEND);
    let own = bench.grant(server.0, 5, kind, endpoint, SEND);
    assert_eq!(bench.call(client, [7, 8], 0, None, 10), BLOCKED);
    let refused = bench.call((server.0, back), [0, 0], 0, None, 20);
    assert_eq!(refused, Err(IpcError::Cycle));
    let refused = bench.call((server.0, own), [0, 0], 0, None, 20);
    assert_eq!(refused, Err(IpcError::SelfCall));
    let taken = bench.receive(server, 0, [2, 3], 30);
    let results = Outcome::Success([handle(2, 1), 5, 7, 8, 0]);
    assert_eq!(taken, Ok(Returned::Results(results)));
}

/// ex9: the capability that a call moves is in the table of the receiver with
/// the message, and no longer in that of the caller.
#[test]
fn ex9_a_capability_moves_with_the_message() {
    let (mut bench, client, server, _) = pair();
    let kind = ObjectKind::Notification;
    let (object, source) = bench.signal(client.0, 3);
    let transfer = signal(source, TransferMode::Move);
    assert_eq!(bench.receive(server, 0, [2, 3], 10), BLOCKED);
    assert_eq!(bench.call(client, [7, 8], 0, transfer, 20), BLOCKED);
    let received = handle(3, 1);
    assert_eq!(bench.registers(server.0)[5], received);
    let found = bench.lookup((server.0, received), kind, Rights::SIGNAL);
    assert_eq!(found.expect("the moved capability").object, object);
    let gone = bench.lookup((client.0, source), kind, Rights::SIGNAL);
    assert_eq!(gone, Err(CapabilityError::NoCapability));
}

/// ex10: the timeout of a call that the server serves withdraws the loan of
/// the caller's budget, and the reply comes too late.
#[test]
fn ex10_a_reply_after_the_timeout_is_too_late() {
    let (mut bench, client, server, _) = pair();
    assert_eq!(bench.receive(server, 0, [2, 3], 10), BLOCKED);
    assert_eq!(bench.call(client, [7, 8], 50, None, 20), BLOCKED);
    assert_eq!(bench.context_owner(server.0), client.0.thread);
    assert_eq!(bench.settle(client.0.thread, TIMEOUT, 50), SETTLED);
    assert_eq!(bench.registers(client.0), code(CODES.timeout));
    assert_eq!(bench.context_owner(server.0), server.0.thread);
    let late = bench.reply(server.0, handle(2, 1), [1, 2], 60);
    assert_eq!(late, Err(IpcError::ReplyGone));
    assert_eq!(bench.registers(client.0), code(CODES.timeout));
    // The old reply capability keeps its slot until the server closes it.
    let again = bench.receive(server, 0, [2, 3], 70);
    assert_eq!(again, Err(IpcError::SlotOccupied));
    assert_eq!(bench.receive(server, 0, [4, 3], 70), BLOCKED);
}
