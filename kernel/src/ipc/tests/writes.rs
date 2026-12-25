//! The write sets: the largest one that each entry reaches, a write set that
//! fails at its fault-injection point, and the calls that a receive refuses,
//! each in a write set of its own.
//!
//! Feature: krepi.kernel.ipc
//!
//! The contract counts the slot of a thread twice where two components name it
//! and takes a deletion with every neighbour, so an entry reaches at most the
//! first number of `items` and never the second, its bound in the contract.

use super::*;

/// Checks the items of the write set in progress, which it discards.
pub(super) fn items(bench: &mut Bench, reached: usize, bound: usize) {
    assert_eq!(bench.items(), reached);
    assert!(reached <= bound);
}

/// Two servers that wait until the deadlines, so a wait until a time between
/// them has a neighbour on each side in the deadline table.
pub(super) fn around(bench: &mut Bench, before: u64, after: u64) {
    for deadline in [before, after] {
        let (server, _) = bench.server();
        assert_eq!(bench.receive(server, deadline, [2, 3], 10), BLOCKED);
    }
}

/// A capability of `party` to a notification with every neighbour that the
/// commit of a move writes: a parent, a sibling on each side and two children.
fn surrounded(bench: &mut Bench, party: Party) -> u64 {
    let (_, parent) = bench.signal(party, 4);
    let siblings = [5, 6, 7].map(|slot| bench.derive((party, parent), slot, GIVEN, 0));
    for slot in [8, 9] {
        bench.derive((party, siblings[1]), slot, GIVEN, 0);
    }
    siblings[1]
}

/// A caller that runs on the context of another thread, with a handle of the
/// endpoint in the slot 10 of its table.
pub(super) fn borrower(bench: &mut Bench, endpoint: ObjectRef) -> Holder {
    let caller = bench.chain(1, 0, 10)[1];
    let send = bench.grant(caller, 10, ObjectKind::Endpoint, endpoint, SEND);
    (caller, send)
}

#[test]
fn an_endpoint_and_an_operation_that_ends_at_once_write_little() {
    let (mut bench, client, server, endpoint) = pair();
    let (copies, table) = (&mut bench.copies, &mut bench.table);
    let created = init_endpoint(copies, table, &mut bench.buffer, endpoint, client.0.thread);
    assert_eq!(created, Ok(()));
    items(&mut bench, 1, 1);
    let ended = bench.stage_call(client, [0, 0], 10, None, 10);
    assert!(ended.is_ok());
    items(&mut bench, 0, 0);
    let ended = bench.stage_receive(server, 10, [2, 3], 10);
    assert!(ended.is_ok());
    items(&mut bench, 0, 0);
}

/// The caller, the endpoint, the former last caller, the two neighbours of the
/// deadline, the scheduler record, the owner of the context and its class.
#[test]
fn the_largest_write_set_of_a_call_that_queues() {
    let (mut bench, client, _, endpoint) = pair();
    around(&mut bench, 1_000, 3_000);
    let caller = borrower(&mut bench, endpoint);
    assert_eq!(bench.call(client, [0, 0], 0, None, 10), BLOCKED);
    assert_eq!(bench.stage_call(caller, [0, 0], 2_000, None, 20), BLOCKED);
    items(&mut bench, 8, 9);
}

/// The caller, the receiver and the endpoint; the neighbours of the deadline of
/// the receive and of that of the call; the reply capability and the process of
/// the receiver; the received capability with its object, the source with its
/// two siblings, its parent, its first and its last child and the process of
/// the caller; the last thread of the queue that the receiver joins and the
/// scheduler record; the owner of the context and its class.
#[test]
fn the_largest_write_set_of_a_call_delivered_at_once() {
    let (mut bench, _, server, endpoint) = pair();
    around(&mut bench, 1_000, 3_000);
    around(&mut bench, 5_000, 7_000);
    let caller = borrower(&mut bench, endpoint);
    let source = signal(surrounded(&mut bench, caller.0), TransferMode::Move);
    assert_eq!(bench.receive(server, 2_000, [2, 3], 10), BLOCKED);
    assert_eq!(bench.stage_call(caller, [0, 0], 6_000, source, 20), BLOCKED);
    items(&mut bench, 22, 25);
}

/// The receiver, which runs on its own context, the endpoint, the neighbours of
/// the deadline, the scheduler record and the class.
#[test]
fn the_largest_write_set_of_a_receive_that_blocks() {
    let (mut bench, _, server, _) = pair();
    around(&mut bench, 1_000, 3_000);
    assert_eq!(bench.stage_receive(server, 2_000, [2, 3], 10), BLOCKED);
    items(&mut bench, 6, 8);
}

/// The receiver, the caller, the endpoint and the next caller; the capabilities
/// as at a call; the scheduler record and the class.
#[test]
fn the_largest_write_set_of_a_receive_that_takes_a_call() {
    let (mut bench, next, server, endpoint) = pair();
    let caller = borrower(&mut bench, endpoint);
    let source = signal(surrounded(&mut bench, caller.0), TransferMode::Move);
    for (holder, transfer) in [(caller, source), (next, None)] {
        assert_eq!(bench.call(holder, [0, 0], 0, transfer, 10), BLOCKED);
    }
    let taken = bench.stage_receive(server, 0, [2, 3], 20);
    assert!(matches!(taken, Ok(Returned::Results(_))));
    items(&mut bench, 17, 19);
}

/// The replier, the caller, the neighbours of its deadline, the scheduler
/// record, the owner of the context and its class, the reply capability and the
/// process of the replier, and the last thread of the queue that the caller
/// joins. A reply capability has no neighbour, so its deletion adds two items.
#[test]
fn the_largest_write_set_of_a_reply() {
    let (mut bench, _, server, endpoint) = pair();
    around(&mut bench, 1_000, 3_000);
    let caller = borrower(&mut bench, endpoint);
    assert_eq!(bench.receive(server, 0, [2, 3], 10), BLOCKED);
    assert_eq!(bench.call(caller, [0, 0], 2_000, None, 10), BLOCKED);
    let replied = bench.stage_reply(server.0, handle(2, 1), [0, 0], 20);
    assert!(replied.is_ok());
    items(&mut bench, 10, 16);
}

/// The caller, the endpoint and the callers before and after it; the neighbours
/// of its deadline; the last thread of the queue that it joins and the scheduler
/// record, which a kill leaves alone.
#[test]
fn the_largest_write_set_of_the_end_of_a_queued_call() {
    let (mut bench, before, _, endpoint) = pair();
    around(&mut bench, 1_000, 3_000);
    let (caller, after) = (bench.client(endpoint, 6), bench.client(endpoint, 7));
    bench.party();
    for (holder, deadline) in [(before, 0), (caller, 2_000), (after, 0)] {
        assert_eq!(bench.call(holder, [0, 0], deadline, None, 10), BLOCKED);
    }
    for (outcome, reached) in [(TIMEOUT, 8), (SettleOutcome::Cancelled, 6)] {
        assert_eq!(bench.stage_settle(caller.0.thread, outcome, 20), SETTLED);
        items(&mut bench, reached, 9);
    }
}

/// The receiver, the endpoint, the neighbours of the deadline, the last thread
/// of the queue that the receiver joins and the scheduler record.
#[test]
fn the_largest_write_set_of_the_end_of_a_receive() {
    let (mut bench, _, server, endpoint) = pair();
    around(&mut bench, 1_000, 3_000);
    assert_eq!(bench.receive(server, 2_000, [2, 3], 10), BLOCKED);
    assert_eq!(bench.stage_settle(server.0.thread, TIMEOUT, 20), SETTLED);
    items(&mut bench, 6, 7);
    let drained = bench.stage_drain(endpoint, 20);
    assert_eq!(drained, Ok(DrainResult::More));
    items(&mut bench, 6, 17);
}

/// The caller and the eight threads that hold its context; for the last of
/// them, which is ready and falls back to its own class, the thread before it
/// in its queue, the last thread of the queue of that class and the scheduler
/// record; the neighbours of the deadline; and the last thread of the queue that
/// the caller joins. A kill and a revocation make no thread ready, and the bound
/// of a settlement of a pending revocation, 15, is that of such an end.
#[test]
fn the_largest_write_set_of_the_end_of_a_delivered_call() {
    let mut bench = Bench::new();
    let last = bench.party_of(Class::Background, 10_000);
    let endpoint = bench.endpoint(last);
    let receive = bench.grant(last, 0, ObjectKind::Endpoint, endpoint, RECEIVE);
    // A thread of the class background runs while no other is ready.
    assert_eq!(bench.receive((last, receive), 0, [2, 3], 10), BLOCKED);
    bench.party_of(Class::Background, 10_000);
    around(&mut bench, 1_000, 3_000);
    let chain = bench.chain(7, 2_000, 10);
    bench.party();
    let send = bench.grant(chain[7], 1, ObjectKind::Endpoint, endpoint, SEND);
    assert_eq!(bench.call((chain[7], send), [0, 0], 0, None, 10), BLOCKED);
    bench.party();
    let caller = chain[0].thread;
    assert_eq!(bench.context_owner(last), caller);
    let entry = bench.found((chain[0], handle(1, 1)), SEND).entry;
    for (outcome, reached, bound) in [
        (TIMEOUT, 15, 17),
        (SettleOutcome::Cancelled, 14, 15),
        (SettleOutcome::Revoked(entry), 14, 15),
    ] {
        assert_eq!(bench.stage_settle(caller, outcome, 20), SETTLED);
        items(&mut bench, reached, bound);
    }
    assert_eq!(bench.stage_deleted(caller, 1, 20), SETTLED);
    items(&mut bench, 15, 17);
    let first = bench.found((chain[1], handle(0, 1)), RECEIVE).object;
    assert_eq!(bench.stage_drain(first, 20), Ok(DrainResult::More));
    items(&mut bench, 15, 17);
}

/// An entry that stages a write set on the copies.
type Stage<'a> = dyn Fn(&mut Bench) + 'a;

/// Checks that the write set of `stage` changes the components `changed` when
/// it is written back, and nothing when it fails at an armed point or when an
/// entry of it has failed; the next write set carries nothing of it either.
pub(super) fn whole_or_nothing(bench: &mut Bench, changed: &str, stage: &Stage<'_>) {
    let before = bench.state();
    let failures = [
        (true, FaultPoint::armed(), FAULT),
        (false, FaultPoint::NONE, Ok(())),
    ];
    for (passed, point, ended) in failures {
        stage(bench);
        assert_ne!(bench.state().changed(&before), NOTHING);
        assert_eq!(bench.finish(passed, point), ended);
        assert_eq!(bench.state().changed(&before), NOTHING);
        bench.end(true);
        assert_eq!(bench.state().changed(&before), NOTHING);
    }
    stage(bench);
    bench.end(true);
    assert_eq!(bench.state().changed(&before), changed);
}

/// The write sets of the operations of threads: the copy of a capability
/// changes the count of its object, and the call that is delivered at once
/// changes every component.
#[test]
fn a_write_set_of_an_operation_is_written_whole_or_not_at_all() {
    let copied = |bench: &mut Bench, client: Holder| {
        let (_, source) = bench.signal(client.0, 3);
        signal(source, TransferMode::Copy)
    };
    let waits = "ipc waits ledger scheduler";
    // A call that queues, the receive that takes it, and its reply.
    let (mut bench, client, server, _) = pair();
    let copy = copied(&mut bench, client);
    bench.run(client.0, 10);
    whole_or_nothing(&mut bench, waits, &|bench| {
        assert_eq!(bench.stage_call(client, [7, 8], 50, copy, 20), BLOCKED);
    });
    bench.current = None;
    bench.run(server.0, 30);
    let taken = "objects entries counts ipc waits ledger scheduler";
    whole_or_nothing(&mut bench, taken, &|bench| {
        let taken = bench.stage_receive(server, 0, [2, 3], 40);
        assert!(matches!(taken, Ok(Returned::Results(_))));
    });
    let replied = "objects entries ipc waits ledger scheduler contexts";
    whole_or_nothing(&mut bench, replied, &|bench| {
        let replied = bench.stage_reply(server.0, handle(2, 1), [1, 2], 45);
        assert!(replied.is_ok());
    });
    // A receive that blocks, and a call that is delivered at once.
    let (mut bench, client, server, _) = pair();
    let copy = copied(&mut bench, client);
    bench.run(server.0, 10);
    whole_or_nothing(&mut bench, waits, &|bench| {
        assert_eq!(bench.stage_receive(server, 50, [2, 3], 20), BLOCKED);
    });
    bench.current = None;
    bench.run(client.0, 30);
    let every = "objects entries counts ipc waits ledger scheduler contexts";
    whole_or_nothing(&mut bench, every, &|bench| {
        assert_eq!(bench.stage_call(client, [7, 8], 50, copy, 40), BLOCKED);
    });
}

/// The write sets of the entries that no thread calls: the binding, and the
/// ends of a queued call, of a delivered one and of a receive.
#[test]
fn a_write_set_of_a_composer_is_written_whole_or_not_at_all() {
    let (mut bench, client, _, endpoint) = pair();
    let caller = client.0.thread;
    whole_or_nothing(&mut bench, "ipc", &|bench| {
        let (copies, table) = (&mut bench.copies, &mut bench.table);
        let created = init_endpoint(copies, table, &mut bench.buffer, endpoint, caller);
        assert_eq!(created, Ok(()));
    });
    let settle: &Stage<'_> = &|bench| {
        assert_eq!(bench.stage_settle(caller, TIMEOUT, 20), SETTLED);
    };
    let delete: &Stage<'_> = &|bench| {
        assert_eq!(bench.stage_deleted(caller, 1, 20), SETTLED);
    };
    let drain: &Stage<'_> = &|bench| {
        assert_eq!(bench.stage_drain(endpoint, 20), Ok(DrainResult::More));
    };
    let ended = "ipc waits scheduler contexts";
    let withdrawn = "ipc waits ledger scheduler contexts";
    for (receives, calls, stage) in [
        (false, true, settle),
        (true, false, drain),
        (true, true, settle),
        (true, true, delete),
        (true, true, drain),
    ] {
        let (mut bench, client, server, _) = pair();
        if receives {
            assert_eq!(bench.receive(server, 0, [2, 3], 10), BLOCKED);
        }
        if calls {
            assert_eq!(bench.call(client, [7, 8], 0, None, 10), BLOCKED);
        }
        let changed = if receives && calls { withdrawn } else { ended };
        whole_or_nothing(&mut bench, changed, stage);
    }
}

/// A receive that refuses two calls and takes the third: a fault at its write
/// set leaves the ends of the two calls, each in a write set of its own, and
/// the third call in the queue, which the same receive then takes.
#[test]
fn a_fault_of_a_receive_leaves_the_calls_that_it_refused_ended() {
    let (mut bench, first, server, endpoint) = pair();
    let callers = [first, bench.client(endpoint, 6), bench.client(endpoint, 7)];
    for (at, caller) in callers.into_iter().enumerate() {
        let (object, source) = bench.signal(caller.0, 3);
        let copy = signal(source, TransferMode::Copy);
        assert_eq!(bench.call(caller, [0, 0], 0, copy, 10), BLOCKED);
        if at < 2 {
            bench.release(object, ObjectKind::Notification);
        }
    }
    let taken = bench.stage_receive(server, 0, [2, 3], 20);
    let values = [handle(2, 1), 7, 0, 0, handle(3, 1)];
    assert_eq!(taken, Ok(Returned::Results(Outcome::Success(values))));
    assert_eq!(bench.finish(true, FaultPoint::armed()), FAULT);
    let refused = code(CODES.stale_reference);
    for ((caller, _), result) in callers.into_iter().zip([refused, refused, NO_RESULT]) {
        assert_eq!(bench.registers(caller), result);
        assert_eq!(bench.is_ready(caller), result == refused);
        assert_eq!(bench.context_owner(caller), caller.thread);
    }
    assert_eq!(bench.has_call(endpoint), Ok(true));
    assert_eq!(bench.context_owner(server.0), server.0.thread);
    assert_eq!(bench.receive(server, 0, [2, 3], 20), taken);
    assert_eq!(bench.context_owner(server.0), callers[2].0.thread);
}
