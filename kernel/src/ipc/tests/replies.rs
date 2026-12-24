//! Replies: a reply once, a reply after each end of its call, the deletion of
//! a live and of an old reply capability, a caller that has been reaped, and
//! the largest reply generation.
//!
//! Feature: krepi.kernel.ipc

use super::*;

/// What a reply gives the replier.
const REPLIED: Operated = Ok(Returned::Results(Outcome::Success([0; VALUES])));

#[test]
fn a_second_reply_with_the_same_handle_changes_nothing() {
    let (mut bench, client, server, _) = pair();
    bench.deliver(false, client, server, [7, 8], None, [2, 3], 10);
    let reply = handle(2, 1);
    assert_eq!(bench.reply(server.0, reply, [1, 2], 20), REPLIED);
    bench.keeps(Err(IpcError::NoCapability), |bench| {
        bench.stage_reply(server.0, reply, [3, 4], 20)
    });
    // Also once the slot holds the reply capability of the next call.
    bench.deliver(false, client, server, [7, 8], None, [2, 3], 30);
    bench.run(server.0, 40);
    bench.keeps(Err(IpcError::StaleHandle), |bench| {
        bench.stage_reply(server.0, reply, [3, 4], 40)
    });
    assert_eq!(bench.registers(client.0), [CODES.success, 1, 2, 0, 0, 0]);
}

/// The ends of a delivered call other than its reply: the reply capability
/// stays in the table of the server, and the next delivery has the next
/// generation.
#[test]
fn a_reply_after_the_end_of_its_call_is_gone() {
    for (end, result, ready) in ENDS {
        let (mut bench, client, server, _) = pair();
        bench.deliver(false, client, server, [7, 8], None, [2, 3], 10);
        bench.end_wait(end, client, SEND, 20);
        assert_eq!(bench.registers(client.0), result);
        bench.run(server.0, 20);
        let old = handle(2, 1);
        bench.keeps(Err(IpcError::ReplyGone), |bench| {
            bench.stage_reply(server.0, old, [1, 2], 20)
        });
        assert_eq!(bench.answers(server.0, old).1, 1);
        if !ready {
            continue;
        }
        bench.deliver(false, client, server, [7, 8], None, [4, 5], 30);
        assert_eq!(bench.answers(server.0, handle(4, 1)).1, 2);
        // The caller waits for the reply to its second call, not to its first.
        bench.run(server.0, 40);
        bench.keeps(Err(IpcError::ReplyGone), |bench| {
            bench.stage_reply(server.0, old, [1, 2], 40)
        });
        assert_eq!(bench.reply(server.0, handle(4, 1), [1, 2], 40), REPLIED);
    }
}

/// The caller is killed while the server serves its call: the context returns,
/// the caller gets no result and is not ready, and the server goes on.
#[test]
fn the_kill_of_a_caller_ends_its_delivered_call_without_a_result() {
    let (mut bench, client, server, _) = pair();
    bench.deliver(false, client, server, [7, 8], None, [2, 3], 10);
    assert_eq!(bench.kill(client.0, 20), SETTLED);
    assert_eq!(bench.registers(client.0), NO_RESULT);
    assert!(!bench.is_ready(client.0) && bench.is_ready(server.0));
    assert_eq!(bench.context_owner(server.0), server.0.thread);
    assert_eq!(bench.receive(server, 0, [4, 5], 30), BLOCKED);
}

/// The server holds the old reply capability of one call and the live one of
/// the next: the deletion of the old one ends nothing, and that of the live one
/// ends its call.
#[test]
fn the_deletion_of_a_reply_capability_ends_its_live_call_alone() {
    let served = || {
        let (mut bench, client, server, _) = pair();
        bench.deliver(false, client, server, [7, 8], None, [2, 3], 10);
        assert_eq!(bench.settle(client.0.thread, TIMEOUT, 20), SETTLED);
        bench.deliver(false, client, server, [7, 8], None, [4, 5], 30);
        (bench, client.0, server.0)
    };
    let (old, live) = (handle(2, 1), handle(4, 1));
    let ended = |bench: &mut Bench, client: Party, server: Party| {
        assert_eq!(bench.registers(client), code(CODES.peer_closed));
        assert_eq!(bench.context_owner(server), server.thread);
        assert!(bench.is_ready(client));
    };
    // By `close`, the old one first.
    let (mut bench, client, server) = served();
    assert_eq!(bench.close_reply(server, old, 40), SettleResult::None);
    assert_eq!(bench.context_owner(server), client.thread);
    assert!(!bench.is_ready(client));
    assert_eq!(bench.close_reply(server, live, 40), SettleResult::Settled);
    ended(&mut bench, client, server);
    // By the teardown of the table that holds both.
    let (mut bench, client, server) = served();
    let ends = bench.teardown(server, 40);
    assert_eq!(ends, [SettleResult::None, SettleResult::Settled]);
    ended(&mut bench, client, server);
    // The generation is that of the badge, whatever the state of the caller.
    let (mut bench, client, server) = served();
    for generation in [1, 3] {
        let deleted = bench.reply_deleted(client.thread, generation, 40);
        assert_eq!(deleted, Ok(SettleResult::None));
    }
    assert_eq!(bench.reply_deleted(client.thread, 2, 40), SETTLED);
    ended(&mut bench, client, server);
}

/// A reply capability names its caller by its reference: with the caller
/// reaped it is stale, also when a new thread in the same slot waits for the
/// reply to a call of its own at the same generation.
#[test]
fn a_reply_to_a_caller_that_has_been_reaped_is_refused() {
    let (mut bench, client, server, endpoint) = pair();
    bench.deliver(false, client, server, [7, 8], None, [2, 3], 10);
    assert_eq!(bench.kill(client.0, 20), SETTLED);
    assert_eq!(bench.teardown(client.0, 20), []);
    bench.reap(client.0, 20);
    let next = bench.client(endpoint, 6);
    assert_eq!(next.0.thread.slot, client.0.thread.slot);
    bench.deliver(false, next, server, [7, 8], None, [4, 5], 30);
    assert_eq!(bench.answers(server.0, handle(4, 1)).1, 1);
    bench.run(server.0, 40);
    bench.keeps(Err(IpcError::StaleReference), |bench| {
        bench.stage_reply(server.0, handle(2, 1), [1, 2], 40)
    });
    let deleted = bench.reply_deleted(client.0.thread, 1, 40);
    assert_eq!(deleted, Ok(SettleResult::None));
    assert_eq!(bench.reply(server.0, handle(4, 1), [1, 2], 40), REPLIED);
}

/// The generation of a reply record rises at the end of a delivery alone, and
/// a thread at the largest one makes no more calls.
#[test]
fn a_thread_retires_its_replies_at_the_largest_generation() {
    let (mut bench, client, server, endpoint) = pair();
    let other = bench.client(endpoint, 6);
    bench.set_replies(client.0.thread, u64::MAX - 1);
    // The end of a queued call keeps the generation.
    assert_eq!(bench.call(client, [7, 8], 0, None, 10), BLOCKED);
    assert_eq!(bench.settle(client.0.thread, TIMEOUT, 10), SETTLED);
    bench.deliver(false, client, server, [7, 8], None, [2, 3], 20);
    let reply = handle(2, 1);
    assert_eq!(bench.answers(server.0, reply).1, u64::MAX - 1);
    assert_eq!(bench.reply(server.0, reply, [1, 2], 20), REPLIED);
    bench.run(client.0, 30);
    bench.keeps(Err(IpcError::ReplyExhausted), |bench| {
        bench.stage_call(client, [7, 8], 0, None, 30)
    });
    let got = bench.deliver(false, other, server, [7, 8], None, [2, 3], 40);
    assert_eq!(got[..3], [CODES.success, handle(2, 2), 6]);
}
