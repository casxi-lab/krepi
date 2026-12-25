//! The ends of waits: the result of each outcome and the readiness of its
//! thread, the later events that find no wait, a saved context that takes no
//! result, the context of a caller before a wake, the drain of an endpoint and
//! the death of a server.
//!
//! Feature: krepi.kernel.ipc

use super::*;
use crate::waits;

/// The three waits of the component.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Wait {
    /// A call in the queue.
    Queued,
    /// A delivered call.
    Delivered,
    /// A receive.
    Receive,
}

/// Every outcome of every wait: its code with five zeros in the saved context
/// and the thread ready, for a kill nothing and the thread not ready, and for a
/// revocation the code and the thread paused. No thread holds the context of
/// another afterwards, and every other event, at the same time already, finds no
/// wait.
#[test]
fn a_wait_ends_once_with_the_result_of_its_outcome() {
    for wait in [Wait::Queued, Wait::Delivered, Wait::Receive] {
        for (end, result, ready) in ENDS {
            let (mut bench, client, server, endpoint) = pair();
            if wait != Wait::Queued {
                assert_eq!(bench.receive(server, 0, [2, 3], 10), BLOCKED);
            }
            if wait != Wait::Receive {
                assert_eq!(bench.call(client, [7, 8], 0, None, 10), BLOCKED);
            }
            let (ended, rights) = match wait {
                Wait::Receive => (server, RECEIVE),
                _ => (client, SEND),
            };
            let entry = bench.found(ended, rights).entry;
            bench.end_wait(end, ended, rights, 20);
            assert_eq!(bench.registers(ended.0), result, "{wait:?}");
            assert_eq!(bench.is_ready(ended.0), ready, "{wait:?} {result:?}");
            for party in [client.0, server.0] {
                assert_eq!(bench.context_owner(party), party.thread);
            }
            let generation = if wait == Wait::Delivered { 2 } else { 1 };
            assert_eq!(bench.idle(client.0), Some(generation), "{wait:?}");
            assert_eq!(bench.idle(server.0), Some(1), "{wait:?}");
            assert_eq!(bench.has_call(endpoint), Ok(false));
            let thread = ended.0.thread;
            let revoked = SettleOutcome::Revoked(entry);
            for outcome in [TIMEOUT, SettleOutcome::Cancelled, revoked] {
                bench.keeps(Ok(SettleResult::None), |bench| {
                    bench.stage_settle(thread, outcome, 20)
                });
            }
            bench.keeps(Ok(SettleResult::None), |bench| {
                bench.stage_deleted(thread, 1, 20)
            });
            let drained = Ok(DrainResult::Drained(server.0.thread));
            bench.keeps(drained, |bench| bench.stage_drain(endpoint, 20));
            // The endpoint has no receiver, so the next call joins its queue.
            let next = bench.client(endpoint, 6);
            assert_eq!(bench.call(next, [0, 0], 0, None, 40), BLOCKED);
            assert_eq!(bench.has_call(endpoint), Ok(true));
            assert_eq!(bench.drain_step(endpoint, 40), Ok(DrainResult::More));
            assert_eq!(bench.drain_step(endpoint, 40), drained);
        }
    }
}

/// A queued call whose loan would be the ninth: the receive ends it with
/// `LoanDepth`, its caller keeps the context that it borrowed, and the receive
/// takes the next call.
#[test]
fn a_receive_ends_a_call_whose_loan_would_be_too_deep() {
    let mut bench = Bench::new();
    let chain = bench.chain(8, 0, 10);
    let (first, last) = (chain[0], chain[8]);
    let (server, endpoint) = bench.server();
    let send = bench.grant(last, 1, ObjectKind::Endpoint, endpoint, SEND);
    assert_eq!(bench.call((last, send), [7, 8], 0, None, 20), BLOCKED);
    let next = bench.client(endpoint, 6);
    let got = bench.deliver(true, next, server, [9, 1], None, [2, 3], 30);
    assert_eq!(got, [CODES.success, handle(2, 1), 6, 9, 1, 0]);
    assert_eq!(bench.registers(last), code(CODES.loan_depth));
    assert!(bench.is_ready(last));
    assert_eq!(bench.context_owner(last), first.thread);
    assert_eq!(bench.context_owner(server.0), next.0.thread);
}

/// A saved context that `validate` refuses takes no result; the wait ends all
/// the same, that of a caller by its deadline and that of a receiver by a
/// delivery.
#[test]
fn a_refused_context_takes_no_result_and_its_wait_ends() {
    let (mut bench, client, server, _) = pair();
    let saved_of = |bench: &Bench, party: Party| {
        let context = &bench.contexts[party.thread.slot as usize];
        saved(context)
    };
    for party in [client.0, server.0] {
        bench.contexts[party.thread.slot as usize].elr = CODE - 4;
    }
    let before = [client.0, server.0].map(|party| saved_of(&bench, party));
    let got = bench.deliver(false, client, server, [7, 8], None, [2, 3], 10);
    assert_eq!(got, NO_RESULT);
    assert!(bench.is_ready(server.0));
    assert_eq!(bench.context_owner(server.0), client.0.thread);
    assert_eq!(bench.settle(client.0.thread, TIMEOUT, 20), SETTLED);
    assert!(bench.is_ready(client.0));
    let after = [client.0, server.0].map(|party| saved_of(&bench, party));
    assert_eq!(after, before);
}

/// A server of the class background, which borrows the class interactive with
/// the context of its caller. The delivery lends before it wakes the server,
/// which passes a thread of its own class that was ready before it; the end
/// takes the context back before it wakes the caller, which then runs first,
/// and the server waits behind the thread of its class.
#[test]
fn a_context_changes_hands_before_its_thread_wakes() {
    for replies in [false, true] {
        let mut bench = Bench::new();
        let server = bench.party_of(Class::Background, 10_000);
        let endpoint = bench.endpoint(server);
        let receive = bench.grant(server, 0, ObjectKind::Endpoint, endpoint, RECEIVE);
        assert_eq!(bench.receive((server, receive), 0, [2, 3], 10), BLOCKED);
        let other = bench.party_of(Class::Background, 10_000);
        let client = bench.client(endpoint, 5);
        assert_eq!(bench.next(10), Some(client.0.thread));
        assert_eq!(bench.call(client, [7, 8], 0, None, 10), BLOCKED);
        if replies {
            assert_eq!(bench.next(20), Some(server.thread));
            assert!(bench.reply(server, handle(2, 1), [0, 0], 20).is_ok());
        } else {
            assert_eq!(bench.settle(client.0.thread, TIMEOUT, 20), SETTLED);
        }
        assert_eq!(bench.next(30), Some(client.0.thread));
        assert_eq!(bench.call(client, [7, 8], 0, None, 30), BLOCKED);
        assert_eq!(bench.next(30), Some(other.thread));
        assert_eq!(bench.next(30), Some(server.thread));
    }
}

/// A server that waits in the run queue goes to the tail of the queue of its
/// own class before its caller becomes ready, so it runs first of the two.
#[test]
fn a_server_is_requeued_before_its_caller_wakes() {
    let (mut bench, client, server, _) = pair();
    bench.deliver(false, client, server, [7, 8], None, [2, 3], 10);
    assert_eq!(bench.settle(client.0.thread, TIMEOUT, 20), SETTLED);
    assert_eq!(bench.next(30), Some(server.0.thread));
    assert_eq!(bench.next(30), Some(client.0.thread));
}

/// The end of a call in the middle of a chain: the context of the first caller
/// returns to the thread that made that call, and every thread after it runs on
/// its own again. The calls after it go on.
#[test]
fn a_timeout_withdraws_the_loans_after_its_call() {
    let mut bench = Bench::new();
    let chain = bench.chain(4, 0, 10);
    for party in &chain {
        assert_eq!(bench.context_owner(*party), chain[0].thread);
    }
    assert_eq!(bench.settle(chain[1].thread, TIMEOUT, 20), SETTLED);
    assert_eq!(bench.registers(chain[1]), code(CODES.timeout));
    for (at, party) in chain.iter().enumerate() {
        let owner = chain[if at < 2 { 0 } else { at }];
        assert_eq!(bench.context_owner(*party), owner.thread);
    }
    let reply = handle(2, 1);
    for (server, caller) in [(4, 3), (3, 2)] {
        assert!(bench.reply(chain[server], reply, [1, 2], 30).is_ok());
        let results = [CODES.success, 1, 2, 0, 0, 0];
        assert_eq!(bench.registers(chain[caller]), results);
    }
    let late = bench.reply(chain[2], reply, [1, 2], 40);
    assert_eq!(late, Err(IpcError::ReplyGone));
    assert!(bench.reply(chain[1], reply, [1, 2], 40).is_ok());
    assert_eq!(bench.registers(chain[0]), [CODES.success, 1, 2, 0, 0, 0]);
}

/// The chain from A to E of the contract: the end of the call of B returns C
/// and D to their own contexts, and D then lends its own to E. The end of the
/// call of C to D, which holds no loan any more, leaves that of D to E.
#[test]
fn a_loan_made_after_the_end_upstream_stays() {
    let mut bench = Bench::new();
    let chain = bench.chain(3, 0, 10);
    let (b, c, d) = (chain[1], chain[2], chain[3]);
    assert_eq!(bench.settle(b.thread, TIMEOUT, 20), SETTLED);
    let ((e, receive), _) = bench.server();
    bench.lend_to(d, (e, receive), 0, 30);
    for (party, owner) in [(b, chain[0]), (c, c), (d, d), (e, d)] {
        assert_eq!(bench.context_owner(party), owner.thread);
    }
    assert_eq!(bench.settle(c.thread, TIMEOUT, 40), SETTLED);
    assert!(bench.is_ready(c) && !bench.is_ready(d));
    assert_eq!(bench.context_owner(e), d.thread);
    assert!(bench.reply(e, handle(2, 1), [1, 2], 50).is_ok());
    assert_eq!(bench.context_owner(e), e.thread);
    assert!(bench.is_ready(d));
}

/// A server whose own call is in the queue of a thread that serves another
/// caller: the end of the call that it serves withdraws its loan alone, and the
/// loan of the other caller stays.
#[test]
fn a_queued_call_of_a_server_is_no_part_of_its_chain() {
    let (mut bench, client, server, _) = pair();
    let (busy, endpoint) = bench.server();
    let other = bench.client(endpoint, 7);
    bench.deliver(false, other, busy, [0, 0], None, [2, 3], 10);
    bench.deliver(false, client, server, [0, 0], None, [2, 3], 10);
    let send = bench.grant(server.0, 1, ObjectKind::Endpoint, endpoint, SEND);
    assert_eq!(bench.call((server.0, send), [0, 0], 0, None, 10), BLOCKED);
    assert_eq!(bench.settle(client.0.thread, TIMEOUT, 20), SETTLED);
    assert_eq!(bench.context_owner(server.0), server.0.thread);
    assert_eq!(bench.context_owner(busy.0), other.0.thread);
}

/// The wait records are those of a second bench, on which the waits component
/// alone ends the wait with the same entry: the pause of the thread names it.
#[test]
fn a_revocation_pauses_the_thread_through_its_entry() {
    let ((mut bench, client, ..), (mut model, ..)) = (pair(), pair());
    let entry = bench.found(client, SEND).entry;
    let (thread, revoked) = (client.0.thread, SettleOutcome::Revoked(entry));
    for bench in [&mut bench, &mut model] {
        assert_eq!(bench.call(client, [7, 8], 0, None, 10), BLOCKED);
    }
    assert_eq!(bench.settle(thread, revoked, 20), SETTLED);
    let (waits, copies, table) = (&model.waits, &mut model.w_copies, &mut model.table);
    let (buffer, outcome) = (
        &mut model.buffer,
        Outcome::Revoked(entry, waits::NO_POSITION),
    );
    let ended = waits::complete(waits, copies, table, buffer, thread, 1, outcome);
    assert_eq!(ended, Ok(None));
    model.end(true);
    assert!(bench.waits.snapshot(&bench.w_copies) == model.waits.snapshot(&model.w_copies));
}

/// The steps of the drain of an endpoint: the queued calls in their order, then
/// the call that the bound thread serves. A call made between the steps ends at
/// once, and the calls to another endpoint of the same thread wait on.
#[test]
fn a_drain_ends_the_waits_on_its_endpoint_one_by_one() {
    let (mut bench, served, server, endpoint) = pair();
    let queued = [6, 7].map(|badge| bench.client(endpoint, badge));
    let late = bench.client(endpoint, 8);
    let second = bench.endpoint(server.0);
    let other = bench.client(second, 9);
    bench.deliver(false, served, server, [0, 0], None, [2, 3], 10);
    for caller in [queued[0], queued[1], other] {
        assert_eq!(bench.call(caller, [0, 0], 0, None, 10), BLOCKED);
    }
    bench.served = false;
    let closed = code(CODES.peer_closed);
    let parties = [queued[0].0, queued[1].0, served.0];
    for at in 0..3 {
        assert_eq!(bench.drain_step(endpoint, 20), Ok(DrainResult::More));
        for (index, &party) in parties.iter().enumerate() {
            let result = if index <= at { closed } else { NO_RESULT };
            assert_eq!(bench.registers(party), result, "the step {at}");
        }
        bench.run(late.0, 20);
        bench.keeps(Ok(Returned::Results(Outcome::PeerClosed)), |bench| {
            bench.stage_call(late, [0, 0], 0, None, 20)
        });
    }
    let drained = Ok(DrainResult::Drained(server.0.thread));
    assert_eq!(bench.drain_step(endpoint, 20), drained);
    assert_eq!(bench.context_owner(server.0), server.0.thread);
    assert_eq!(bench.registers(other.0), NO_RESULT);
    // The server serves a call to the first endpoint while the second drains.
    bench.served = true;
    bench.deliver(true, served, server, [0, 0], None, [4, 5], 30);
    assert_eq!(bench.drain_step(second, 40), Ok(DrainResult::More));
    assert_eq!(bench.registers(other.0), closed);
    assert_eq!(bench.drain_step(second, 40), drained);
    assert_eq!(bench.context_owner(server.0), served.0.thread);
}

/// The death of a server that serves a call to an endpoint of another process,
/// waits in a call of its own and has two calls in the queue of that endpoint
/// and one in that of its own. The kill ends its call without a result; the
/// drain and the release of its endpoint, the drain of the other one, which
/// stays, and the teardown of its table end the calls to it with `PeerClosed`,
/// whichever of the last two comes first.
#[test]
fn the_death_of_a_server_ends_every_call_to_it() {
    let closed = Ok(Returned::Results(Outcome::PeerClosed));
    for drains_first in [true, false] {
        let mut bench = Bench::new();
        let (owner, server) = (bench.party(), bench.party());
        let (endpoint, own) = (bench.endpoint_of(owner, server), bench.endpoint(server));
        let receive = bench.grant(server, 0, ObjectKind::Endpoint, endpoint, RECEIVE);
        let [served, first, second, late] = [5, 6, 7, 8].map(|b| bench.client(endpoint, b));
        let third = bench.client(own, 9);
        bench.deliver(false, served, (server, receive), [0, 0], None, [2, 3], 10);
        let (onward, _) = bench.server();
        bench.lend_to(server, onward, 0, 10);
        for caller in [first, second, third] {
            assert_eq!(bench.call(caller, [0, 0], 0, None, 10), BLOCKED);
        }
        let results = bench.registers(server);
        assert_eq!(bench.kill(server, 20), SETTLED);
        assert_eq!(bench.registers(server), results);
        assert_eq!(bench.context_owner(onward.0), onward.0.thread);
        assert_eq!(bench.context_owner(server), served.0.thread);
        // A call to the endpoint between the steps ends at once.
        bench.served = false;
        let step = |bench: &mut Bench, endpoint, drained| {
            assert_eq!(bench.drain_step(endpoint, 20), Ok(drained));
            bench.run(late.0, 20);
            bench.keeps(closed, |bench| bench.stage_call(late, [0, 0], 0, None, 20));
        };
        let drained = DrainResult::Drained(server.thread);
        step(&mut bench, own, DrainResult::More);
        step(&mut bench, own, drained);
        bench.release(own, ObjectKind::Endpoint);
        if !drains_first {
            assert_eq!(bench.teardown(server, 20), [SettleResult::Settled]);
        }
        step(&mut bench, endpoint, DrainResult::More);
        step(&mut bench, endpoint, DrainResult::More);
        if drains_first {
            step(&mut bench, endpoint, DrainResult::More);
        }
        step(&mut bench, endpoint, drained);
        if drains_first {
            assert_eq!(bench.teardown(server, 20), [SettleResult::None]);
        }
        for (caller, _) in [served, first, second, third] {
            assert_eq!(bench.registers(caller), code(CODES.peer_closed));
            assert_eq!(bench.context_owner(caller), caller.thread);
            assert!(bench.is_ready(caller));
        }
        // The binding holds back no reclamation, and goes stale with it.
        bench.reap(server, 30);
        step(&mut bench, endpoint, drained);
        bench.run(third.0, 30);
        bench.keeps(Err(IpcError::StaleReference), |bench| {
            bench.stage_call(third, [0, 0], 0, None, 30)
        });
    }
}

/// The drain of an endpoint whose bound thread has been killed and reaped while
/// a call was in its queue: the call ends as with a live thread, and the last
/// step names the thread that is gone.
#[test]
fn a_drain_ends_the_queue_of_a_thread_that_has_been_reaped() {
    let mut bench = Bench::new();
    let (owner, server) = (bench.party(), bench.party());
    let endpoint = bench.endpoint_of(owner, server);
    let client = bench.client(endpoint, 5);
    assert_eq!(bench.call(client, [7, 8], 0, None, 10), BLOCKED);
    assert_eq!(bench.kill(server, 20), Ok(SettleResult::None));
    bench.reap(server, 20);
    assert_eq!(bench.drain_step(endpoint, 30), Ok(DrainResult::More));
    assert_eq!(bench.registers(client.0), code(CODES.peer_closed));
    assert!(bench.is_ready(client.0));
    let drained = Ok(DrainResult::Drained(server.thread));
    assert_eq!(bench.drain_step(endpoint, 30), drained);
}

/// The death of the owner of an endpoint whose bound thread, of another
/// process, waits in a receive: the drain ends the receive, and the released
/// endpoint takes neither a receive nor a call.
#[test]
fn the_death_of_the_owner_of_an_endpoint_ends_the_receive_from_it() {
    let mut bench = Bench::new();
    let (owner, server) = (bench.party(), bench.party());
    let endpoint = bench.endpoint_of(owner, server);
    let receive = bench.grant(server, 0, ObjectKind::Endpoint, endpoint, RECEIVE);
    let (server, client) = ((server, receive), bench.client(endpoint, 5));
    assert_eq!(bench.receive(server, 0, [2, 3], 10), BLOCKED);
    assert_eq!(bench.kill(owner, 20), Ok(SettleResult::None));
    assert_eq!(bench.drain_step(endpoint, 20), Ok(DrainResult::More));
    assert_eq!(bench.registers(server.0), code(CODES.peer_closed));
    let drained = Ok(DrainResult::Drained(server.0.thread));
    assert_eq!(bench.drain_step(endpoint, 20), drained);
    bench.release(endpoint, ObjectKind::Endpoint);
    assert_eq!(bench.teardown(owner, 20), []);
    bench.reap(owner, 20);
    let stale = Err(IpcError::StaleReference);
    bench.run(server.0, 30);
    bench.keeps(stale, |bench| bench.stage_receive(server, 0, [2, 3], 30));
    bench.run(client.0, 30);
    bench.keeps(stale, |bench| bench.stage_call(client, [0, 0], 0, None, 30));
}
