//! Calls and receives: the binding of an endpoint, a call with its reply in
//! both orders of the call and the receive, the badge, the deadlines, the
//! operations that end at once, the order of the queue and the largest wait
//! generation.
//!
//! Feature: krepi.kernel.ipc

use super::*;
use crate::waits::{self, IpcWait};

#[test]
fn an_endpoint_is_bound_to_one_live_thread() {
    let (mut bench, client, server, endpoint) = pair();
    assert_eq!(bench.check_receiver(endpoint, server.0.thread), Ok(()));
    assert_eq!(bench.has_call(endpoint), Ok(false));
    let other = bench.check_receiver(endpoint, client.0.thread);
    assert_eq!(other, Err(IpcError::NotReceiver));
    // The binding names the thread, not the owner of the endpoint.
    let lent = bench.endpoint_of(client.0, server.0);
    assert_eq!(bench.check_receiver(lent, server.0.thread), Ok(()));
    let owner = bench.check_receiver(lent, client.0.thread);
    assert_eq!(owner, Err(IpcError::NotReceiver));
}

/// The bound thread of an endpoint is the one of its creation, not that of its
/// owner, also once its slot has the thread of another process. An endpoint without
/// a record has none, and a reading changes nothing.
#[test]
fn the_bound_thread_of_an_endpoint_stays_that_of_its_creation() {
    let (mut bench, client, ..) = pair();
    let bound = bench.party();
    let endpoint = bench.endpoint_of(client.0, bound);
    bench.kill(bound, 10).expect("a live thread");
    bench.teardown(bound, 10);
    bench.reap(bound, 10);
    let next = bench.party().thread;
    assert_eq!((next.slot, next.generation), (bound.thread.slot, 2));
    let (mut later, before) = (endpoint, bench.state());
    later.generation = 2;
    let read = [endpoint, later].map(|at| bound_thread(&bench.ipc, &bench.copies, at));
    assert_eq!(bench.state().changed(&before), NOTHING);
    assert_eq!((read[0], read[1].generation), (bound.thread, 0));
}

/// The receiver gets a reply capability with the caller and its generation,
/// the badge, the words and no capability, and runs on the context of the
/// caller; the reply gives the caller its two words, wakes it and takes the
/// context back.
#[test]
fn a_call_ends_with_its_reply_in_either_order_of_the_call_and_the_receive() {
    for queued in [false, true] {
        let (mut bench, client, server, endpoint) = pair();
        for round in 1..=2 {
            let now = 10 * round;
            let got = bench.deliver(queued, client, server, [7, round], None, [2, 3], now);
            let reply = handle(2, round);
            assert_eq!(got, [CODES.success, reply, 5, 7, round, 0]);
            assert_eq!(bench.has_call(endpoint), Ok(false));
            assert_eq!(bench.context_owner(server.0), client.0.thread);
            assert!(bench.is_ready(server.0) && !bench.is_ready(client.0));
            assert_eq!(bench.answers(server.0, reply), (client.0.thread, round));
            let replied = bench.reply(server.0, reply, [round, 9], now + 5);
            let success = Outcome::Success([0; VALUES]);
            assert_eq!(replied, Ok(Returned::Results(success)));
            let results = [CODES.success, round, 9, 0, 0, 0];
            assert_eq!(bench.registers(client.0), results);
            assert_eq!(bench.context_owner(server.0), server.0.thread);
            assert!(bench.is_ready(server.0) && bench.is_ready(client.0));
            assert_eq!(bench.idle(client.0), Some(round + 1));
            assert_eq!(bench.idle(server.0), Some(1));
        }
        // The results of a receive that takes a call are those of its return.
        assert_eq!(bench.registers(server.0) == NO_RESULT, queued);
    }
}

/// The server runs on the context of its caller from the delivery to the reply,
/// also when it runs at the delivery, and on its own before and after them.
#[test]
fn the_time_of_a_server_is_charged_to_its_caller() {
    for queued in [false, true] {
        let (mut bench, client, server, _) = pair();
        let credit = |bench: &Bench, party: Party| {
            let available = ledger::available(&bench.ledger, &bench.table, party.thread, 100);
            available.expect("a live thread").credit
        };
        assert_eq!(bench.next(0), Some(server.0.thread));
        bench.deliver(queued, client, server, [0, 0], None, [2, 3], 10);
        bench.run(server.0, 10);
        assert!(bench.reply(server.0, handle(2, 1), [0, 0], 50).is_ok());
        assert_eq!(credit(&bench, client.0), 50_000 - 40);
        assert_eq!(credit(&bench, server.0), 50_000 - 10);
        assert_eq!(bench.next(70), Some(client.0.thread));
        assert_eq!(credit(&bench, server.0), 50_000 - 30);
    }
}

#[test]
fn the_receiver_gets_the_badge_of_the_capability_of_the_call() {
    for badge in [0, 1, u64::MAX] {
        for queued in [false, true] {
            let mut bench = Bench::new();
            let (server, endpoint) = bench.server();
            let client = bench.client(endpoint, badge);
            let got = bench.deliver(queued, client, server, [7, 8], None, [2, 3], 10);
            assert_eq!(got, [CODES.success, handle(2, 1), badge, 7, 8, 0]);
        }
    }
}

/// A caller whose words are the badge and a handle of another client.
#[test]
fn the_words_of_a_call_claim_no_badge() {
    for queued in [false, true] {
        let (mut bench, client, server, endpoint) = pair();
        let other = bench.client(endpoint, 9);
        let got = bench.deliver(queued, client, server, [9, other.1], None, [2, 3], 10);
        assert_eq!(got, [CODES.success, handle(2, 1), 5, 9, other.1, 0]);
    }
}

/// The begin of a wait of `holder`, through its capability with the rights, by
/// the waits component alone.
fn begin(
    bench: &mut Bench,
    kind: IpcWait,
    (party, handle): Holder,
    rights: Rights,
    transfer: Option<EntryRef>,
    deadline: u64,
) {
    let found = bench.found((party, handle), rights);
    let (thread, endpoint, entry) = (party.thread, found.object, found.entry);
    let (waits, copies, table) = (&bench.waits, &mut bench.w_copies, &mut bench.table);
    let buffer = &mut bench.buffer;
    let begun = waits::begin(
        waits, copies, table, buffer, thread, kind, endpoint, entry, transfer, deadline, 10,
    );
    assert_eq!(begun, Ok(()));
    bench.end(true);
}

/// The wait records and the deadline table are those of a second bench, on
/// which the waits component alone begins and ends the waits of the contract,
/// with the same deadlines: a call that is delivered waits on, with its
/// deadline and without the source of its transfer.
#[test]
fn a_wait_keeps_the_deadline_and_the_capabilities_of_its_operation() {
    let same = |bench: &Bench, model: &Bench| {
        bench.waits.snapshot(&bench.w_copies) == model.waits.snapshot(&model.w_copies)
    };
    let (calls, receives) = (IpcWait::Call, IpcWait::Receive);
    for deadline in [0, 11, 1 << 32, u64::MAX] {
        let ((mut bench, client, server, _), (mut model, ..)) = (pair(), pair());
        let (_, source) = bench.signal(client.0, 3);
        let _ = model.signal(client.0, 3);
        let found = bench.lookup((client.0, source), ObjectKind::Notification, Rights::GRANT);
        let entry = found.expect("the source").entry;
        let copy = signal(source, TransferMode::Copy);
        assert_eq!(bench.call(client, [7, 8], deadline, copy, 10), BLOCKED);
        begin(&mut model, calls, client, SEND, Some(entry), deadline);
        assert!(same(&bench, &model), "a queued call until {deadline}");
        assert!(bench.receive(server, 0, [2, 3], 10).is_ok());
        let (waits, copies, table) = (&model.waits, &mut model.w_copies, &mut model.table);
        let delivered = waits::deliver(waits, copies, table, &mut model.buffer, client.0.thread);
        assert_eq!(delivered, Ok(()));
        model.end(true);
        assert!(same(&bench, &model), "a call taken from the queue");

        let ((mut bench, client, server, _), (mut model, ..)) = (pair(), pair());
        let (_, source) = bench.signal(client.0, 3);
        let copy = signal(source, TransferMode::Copy);
        assert_eq!(bench.receive(server, deadline, [2, 3], 10), BLOCKED);
        begin(&mut model, receives, server, RECEIVE, None, deadline);
        assert!(same(&bench, &model), "a receive until {deadline}");
        assert_eq!(bench.call(client, [7, 8], deadline, copy, 10), BLOCKED);
        let (waits, copies, table) = (&model.waits, &mut model.w_copies, &mut model.table);
        let (buffer, outcome) = (&mut model.buffer, Outcome::Success([0; VALUES]));
        let ended = waits::complete(waits, copies, table, buffer, server.0.thread, 1, outcome);
        assert_eq!(ended, Ok(Some(server.0.thread)));
        model.end(true);
        begin(&mut model, calls, client, SEND, None, deadline);
        assert!(same(&bench, &model), "a delivered call until {deadline}");
    }
}

/// The operations at the time 10 that end at once: the deadline, whether the
/// endpoint is served, and the outcome.
const ENDED: [(u64, bool, Outcome); 5] = [
    (1, true, Outcome::Timeout),
    (10, true, Outcome::Timeout),
    (10, false, Outcome::Timeout),
    (0, false, Outcome::PeerClosed),
    (11, false, Outcome::PeerClosed),
];

#[test]
fn a_call_that_ends_at_once_changes_nothing() {
    for waits in [false, true] {
        let (mut bench, client, server, _) = pair();
        if waits {
            assert_eq!(bench.receive(server, 0, [2, 3], 10), BLOCKED);
        }
        bench.run(client.0, 10);
        for (deadline, served, outcome) in ENDED {
            bench.served = served;
            bench.keeps(Ok(Returned::Results(outcome)), |bench| {
                bench.stage_call(client, [1, 2], deadline, None, 10)
            });
        }
    }
}

#[test]
fn a_receive_that_ends_at_once_takes_no_call() {
    for waits in [false, true] {
        let (mut bench, client, server, endpoint) = pair();
        if waits {
            assert_eq!(bench.call(client, [1, 2], 0, None, 10), BLOCKED);
        }
        bench.run(server.0, 10);
        for (deadline, served, outcome) in ENDED {
            bench.served = served;
            bench.keeps(Ok(Returned::Results(outcome)), |bench| {
                bench.stage_receive(server, deadline, [2, 3], 10)
            });
        }
        assert_eq!(bench.has_call(endpoint), Ok(waits));
    }
}

/// Five calls, of which the third, the first and the last end by other
/// outcomes; the third and the last caller then call again.
#[test]
fn the_queue_keeps_the_order_of_the_calls_that_remain() {
    let (mut bench, first, server, endpoint) = pair();
    let mut callers = std::vec![first];
    for badge in 2..=5 {
        callers.push(bench.client(endpoint, badge * 10));
    }
    let call = |bench: &mut Bench, at: usize| {
        assert_eq!(bench.call(callers[at], [0, 0], 0, None, 10), BLOCKED);
    };
    for at in 0..5 {
        call(&mut bench, at);
    }
    for (at, outcome) in [(2, TIMEOUT), (0, SettleOutcome::Cancelled), (4, TIMEOUT)] {
        assert_eq!(bench.settle(callers[at].0.thread, outcome, 20), SETTLED);
    }
    call(&mut bench, 2);
    call(&mut bench, 4);
    let mut badges = Vec::new();
    while bench.has_call(endpoint) == Ok(true) {
        let taken = bench.receive(server, 0, [2, 3], 30);
        let Ok(Returned::Results(Outcome::Success([reply, badge, ..]))) = taken else {
            panic!("{taken:?}");
        };
        badges.push(badge);
        assert!(bench.reply(server.0, reply, [0, 0], 30).is_ok());
    }
    assert_eq!(badges, [20, 40, 30, 50]);
}

#[test]
fn one_receive_takes_one_call_and_leaves_the_others_waiting() {
    for queued in [false, true] {
        let (mut bench, first, server, endpoint) = pair();
        let others = [6, 7].map(|badge| bench.client(endpoint, badge));
        if !queued {
            assert_eq!(bench.receive(server, 0, [2, 3], 10), BLOCKED);
        }
        for caller in [first, others[0], others[1]] {
            assert_eq!(bench.call(caller, [0, 0], 0, None, 10), BLOCKED);
        }
        if queued {
            let taken = bench.receive(server, 0, [2, 3], 10);
            assert!(matches!(taken, Ok(Returned::Results(_))));
        }
        assert_eq!(bench.context_owner(server.0), first.0.thread);
        assert_eq!(bench.has_call(endpoint), Ok(true));
        for (caller, _) in others {
            assert_eq!(bench.context_owner(caller), caller.thread);
            assert_eq!(bench.registers(caller), NO_RESULT);
            assert!(!bench.is_ready(caller));
        }
    }
}

/// A thread that waits in a receive from one of its endpoints is no receiver of
/// the other: a call to the other queues, and the drain of the other ends that
/// call and leaves the receive.
#[test]
fn a_receive_takes_the_calls_of_its_endpoint_alone() {
    let (mut bench, client, server, _) = pair();
    let second = bench.endpoint(server.0);
    let other = bench.client(second, 9);
    assert_eq!(bench.receive(server, 0, [2, 3], 10), BLOCKED);
    assert_eq!(bench.call(other, [1, 2], 0, None, 20), BLOCKED);
    assert_eq!(bench.registers(server.0), NO_RESULT);
    assert_eq!(bench.has_call(second), Ok(true));
    assert_eq!(bench.drain_step(second, 30), Ok(DrainResult::More));
    assert_eq!(bench.registers(other.0), code(CODES.peer_closed));
    let drained = Ok(DrainResult::Drained(server.0.thread));
    assert_eq!(bench.drain_step(second, 30), drained);
    assert_eq!(bench.call(client, [7, 8], 0, None, 40), BLOCKED);
    let delivered = [CODES.success, handle(2, 1), 5, 7, 8, 0];
    assert_eq!(bench.registers(server.0), delivered);
}

/// A call and a receive of a thread at the largest wait generation, which
/// would block, are refused; one below it they block for the last time.
#[test]
fn a_wait_that_would_block_needs_a_next_generation() {
    let exhausted = Err(IpcError::WaitGenerationExhausted);
    let (mut bench, client, server, _) = pair();
    for party in [client.0, server.0] {
        bench.waits.set_generation(party.thread, u64::MAX);
    }
    bench.run(client.0, 10);
    bench.keeps(exhausted, |bench| {
        bench.stage_call(client, [1, 2], 0, None, 10)
    });
    bench.run(server.0, 10);
    bench.keeps(exhausted, |bench| {
        bench.stage_receive(server, 11, [2, 3], 10)
    });
    // One that ends at once needs none.
    for (deadline, served, outcome) in ENDED {
        bench.served = served;
        bench.keeps(Ok(Returned::Results(outcome)), |bench| {
            bench.stage_receive(server, deadline, [2, 3], 10)
        });
        bench.run(client.0, 10);
        bench.keeps(Ok(Returned::Results(outcome)), |bench| {
            bench.stage_call(client, [1, 2], deadline, None, 10)
        });
        bench.run(server.0, 10);
    }
    bench.served = true;
    bench.waits.set_generation(server.0.thread, u64::MAX - 1);
    assert_eq!(bench.receive(server, 0, [2, 3], 10), BLOCKED);
    bench.run(client.0, 10);
    bench.keeps(exhausted, |bench| {
        bench.stage_call(client, [1, 2], 0, None, 10)
    });
}

/// At the largest wait generation a receive that finds a call whose delivery
/// passes does not block. It is refused, and ends no call, when none passes.
#[test]
fn a_receive_without_a_next_generation_takes_a_call_that_passes() {
    for passing in [None, Some(0), Some(1), Some(2)] {
        let (mut bench, first, server, endpoint) = pair();
        let callers = [first, bench.client(endpoint, 6), bench.client(endpoint, 7)];
        for (at, caller) in callers.into_iter().enumerate() {
            let (object, source) = bench.signal(caller.0, 3);
            let copy = signal(source, TransferMode::Copy);
            assert_eq!(bench.call(caller, [0, 0], 0, copy, 10), BLOCKED);
            if passing != Some(at) {
                bench.release(object, ObjectKind::Notification);
            }
        }
        bench.waits.set_generation(server.0.thread, u64::MAX);
        bench.run(server.0, 20);
        let Some(at) = passing else {
            bench.keeps(Err(IpcError::WaitGenerationExhausted), |bench| {
                bench.stage_receive(server, 0, [2, 3], 20)
            });
            continue;
        };
        let taken = bench.receive(server, 0, [2, 3], 20);
        let values = [handle(2, 1), [5, 6, 7][at], 0, 0, handle(3, 1)];
        assert_eq!(taken, Ok(Returned::Results(Outcome::Success(values))));
        // A call before the one that passes has ended; one after it waits on.
        assert_eq!(bench.has_call(endpoint), Ok(at < 2));
    }
}
