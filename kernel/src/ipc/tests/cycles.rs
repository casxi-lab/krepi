//! The walk of the call graph: rings of every length, closed through queued
//! calls, delivered calls and both, and the edges of calls that have ended.
//!
//! Feature: krepi.kernel.ipc
//!
//! A ring of N threads is N - 1 calls, each accepted, and a last one that is
//! refused. A context is lent through at most eight deliveries, so a longer
//! path of delivered calls begins with the call of a thread outside the ring
//! that is killed once eight threads have borrowed its context: the ninth
//! lends its own from then on.

use super::*;

/// A thread of a ring with its receive handle and its handle of the endpoint
/// of the next thread.
struct Member {
    /// The thread with its receive handle.
    server: Holder,
    /// Its handle with SEND.
    send: u64,
}

/// The members of a ring of the parties.
fn ring(bench: &mut Bench, parties: &[Party]) -> Vec<Member> {
    let endpoints: Vec<ObjectRef> = parties.iter().map(|&p| bench.endpoint(p)).collect();
    let member = |(at, &party): (usize, &Party)| {
        let next = endpoints[(at + 1) % parties.len()];
        let kind = ObjectKind::Endpoint;
        let receive = bench.grant(party, 0, kind, endpoints[at], RECEIVE);
        let send = bench.grant(party, 1, kind, next, SEND);
        Member {
            server: (party, receive),
            send,
        }
    };
    parties.iter().enumerate().map(member).collect()
}

/// The calls of a ring but the last: the call of the member `at` is delivered
/// when `delivered(at)`, and joins the queue otherwise.
fn calls(bench: &mut Bench, ring: &[Member], delivered: impl Fn(usize) -> bool) {
    for at in 0..ring.len() - 1 {
        let (caller, next) = (ring[at].server.0, ring[at + 1].server);
        if delivered(at) {
            assert_eq!(bench.receive(next, 0, [2, 3], 10), BLOCKED);
        }
        let called = bench.call((caller, ring[at].send), [0, 0], 0, None, 10);
        assert_eq!(called, BLOCKED, "the call {at} of {}", ring.len());
        assert_eq!(bench.registers(next.0) != NO_RESULT, delivered(at));
    }
}

/// The last call of the ring is refused, and accepted once the call of the
/// thread in the middle of its path has timed out.
fn closes(bench: &mut Bench, ring: &[Member]) {
    let last = &ring[ring.len() - 1];
    let last = (last.server.0, last.send);
    bench.run(last.0, 20);
    bench.keeps(Err(IpcError::Cycle), |bench| {
        bench.stage_call(last, [0, 0], 0, None, 20)
    });
    let middle = ring[(ring.len() - 1) / 2].server.0.thread;
    assert_eq!(bench.settle(middle, TIMEOUT, 20), SETTLED);
    let called = bench.call(last, [0, 0], 0, None, 20);
    assert_eq!(called, BLOCKED, "a path of {} threads", ring.len());
}

/// The parties of a ring of `len` threads, for the longest one with the root's
/// thread, which runs first and calls first.
fn members(bench: &mut Bench, len: usize) -> Vec<Party> {
    let others = (1..len).map(|_| bench.party()).collect::<Vec<_>>();
    let first = if len == PARTIES {
        bench.root_party()
    } else {
        bench.party()
    };
    [std::vec![first], others].concat()
}

#[test]
fn a_ring_of_queued_calls_is_refused_at_every_length() {
    for len in 2..=PARTIES {
        let mut bench = Bench::new();
        let parties = members(&mut bench, len);
        let ring = ring(&mut bench, &parties);
        calls(&mut bench, &ring, |_| false);
        closes(&mut bench, &ring);
    }
}

#[test]
fn a_ring_of_queued_and_delivered_calls_is_refused_at_every_length() {
    for len in 3..=PARTIES {
        let mut bench = Bench::new();
        let parties = members(&mut bench, len);
        let ring = ring(&mut bench, &parties);
        calls(&mut bench, &ring, |at| at % 2 == 1);
        closes(&mut bench, &ring);
    }
}

/// With one thread outside the ring, and so without one of the greatest
/// length.
#[test]
fn a_ring_of_delivered_calls_is_refused_at_every_length() {
    for len in 2..PARTIES {
        let mut bench = Bench::new();
        let parties: Vec<Party> = (0..len).map(|_| bench.party()).collect();
        let ring = ring(&mut bench, &parties);
        let (first, eighth) = (ring[0].server, ring.get(7).map(|member| member.server.0));
        assert_eq!(bench.receive(first, 0, [2, 3], 10), BLOCKED);
        let outside = bench.root_party();
        let endpoint = bench.found(first, RECEIVE).object;
        let send = bench.grant(outside, 1, ObjectKind::Endpoint, endpoint, SEND);
        assert_eq!(bench.call((outside, send), [0, 0], 0, None, 10), BLOCKED);
        let split = ring.len().min(8);
        calls(&mut bench, &ring[..split], |_| true);
        if let Some(eighth) = eighth {
            assert_eq!(bench.context_owner(eighth), outside.thread);
        }
        assert_eq!(bench.kill(outside, 10), SETTLED);
        calls(&mut bench, &ring[split - 1..], |_| true);
        closes(&mut bench, &ring);
    }
}

/// A server that has replied calls its former client.
#[test]
fn a_call_that_has_got_its_reply_is_no_edge() {
    let mut bench = Bench::new();
    let parties = bench.parties::<2>();
    let ring = ring(&mut bench, &parties);
    calls(&mut bench, &ring, |_| true);
    let server = (ring[1].server.0, ring[1].send);
    bench.run(server.0, 10);
    bench.keeps(Err(IpcError::Cycle), |bench| {
        bench.stage_call(server, [0, 0], 0, None, 10)
    });
    assert!(bench.reply(server.0, handle(2, 1), [0, 0], 20).is_ok());
    assert_eq!(bench.call(server, [0, 0], 0, None, 20), BLOCKED);
}
