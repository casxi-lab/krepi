//! The calls between processes: the two registers that encode the transfer of a
//! `call`, whether an endpoint is served, an endpoint in a wait set, and the `close` of a
//! reply capability.
//!
//! Feature: krepi.kernel.dispatch
//!
//! Each thread makes the system calls of its program. Only the end of a process, whose
//! operations the module `lifecycle` tests, and a stale binding are written by the tests.

use super::bench::{Bench, Given, PENDING, handle, svc};
use super::results::*;
use super::*;
use crate::creation::tests::THREAD;
use crate::lifecycle::states;
use crate::objects::Pool;
use std::vec::Vec;

/// The rights to send, to receive and to grant, each by the value of its bit, and the bit
/// of a move in `rights_and_mode`.
const SEND: u64 = 1;
const RECEIVES: u64 = 2;
const GRANT: u64 = 4;
const MOVE: u64 = 1 << 32;

/// The state in which the root is in a receive, with the slots 8 and 9 for the reply
/// and for a transfer, and one client runs. The client has a send capability of the
/// badge 77 in the slot 1 of its table, with `GRANT`, and every right on a notification
/// in the slot 2; its other slots are empty.
fn serving() -> Bench {
    let (mut bench, [client]) = Bench::parties();
    bench.endpoint(4, THREAD);
    bench.notification(5);
    let minted = bench.makes(7, DERIVE, &[handle(4), SEND | GRANT, 6, 77], 7);
    assert_eq!(minted, [0, handle(6), 0, 0, 0, 0]);
    bench.grant(6, SEND | GRANT, client.slot, 1);
    bench.grant(5, 15, client.slot, 2);
    bench.makes(7, RECEIVE, &[handle(4), 0, 8, 9], client.slot);
    bench
}

/// A call without a transfer has 0 in both registers, and its receiver gets 0 for the
/// handle and an empty slot. With a source, the rights are the low bits: the receiver
/// gets a new capability with exactly these, and the client keeps the source of a copy
/// and has lost that of a move. A call can copy the capability that it is made through.
/// The receiver gets the badge and the words, which the time of the delivery does not
/// change, and the client the two words of the reply.
#[test]
fn a_call_transfers_nothing_a_copy_or_its_source() {
    for (source, rights_and_mode, left, given) in [
        (0, 0, Some(15), None),
        (handle(2), 2 | GRANT, Some(15), Some(2 | GRANT)),
        (handle(2), MOVE | 2 | GRANT, None, Some(2 | GRANT)),
        (handle(1), SEND, Some(15), Some(SEND)),
    ] {
        for queued in [false, true] {
            let mut bench = serving();
            if queued {
                // The root answers another call and is then not in a receive.
                bench.makes(0, CALL, &[handle(1), 0, 0, 0, 0, 0], 7);
                bench.makes(7, REPLY, &[handle(8), 0, 0], 7);
                bench.makes(7, YIELD, &[], 0);
            }
            let reply = handle(8) + (u64::from(queued) << 16);
            let call = [handle(1), 21, 22, 0, source, rights_and_mode];
            bench.makes(0, CALL, &call, 7);
            if queued {
                bench.makes(7, RECEIVE, &[handle(4), 0, 8, 9], 7);
            }
            let moved = given.map_or(0, |_| handle(9));
            assert_eq!(bench.results(7), [0, reply, 77, 21, 22, moved]);
            assert_eq!((bench.rights(0, 2), bench.rights(3, 9)), (left, given));
            assert_eq!(bench.borrowed(), Some((0, 1)));
            assert_eq!(bench.makes(7, REPLY, &[reply, 31, 32], 7), [0; 6]);
            assert_eq!((bench.ready(), bench.borrowed()), (Vec::from([0]), None));
            assert_eq!(bench.results(0), [0, 31, 32, 0, 0, 0]);
        }
    }
}

/// The form of a transfer that a call refuses, before it looks up a handle and without a
/// change: with a source each bit that is no right and not that of a move, and no right
/// at all, by a copy and by a move; and the move of the capability of the call itself.
/// Without a source, a right asks for the capability of the handle 0, which no slot has,
/// whether the slot 0 is empty or not.
#[test]
fn a_call_refuses_a_malformed_transfer() {
    let mut bench = serving();
    let call = |source, rights_and_mode| [handle(1), 1, 2, 0, source, rights_and_mode];
    let stray: Vec<u64> = (5..64).filter(|bit| *bit != 32).collect();
    assert_eq!(stray.len(), 58);
    for bit in stray {
        bench.refuses(0, CALL, &call(handle(2), 1 << bit | 2), 3);
    }
    for rights_and_mode in [0, MOVE] {
        bench.refuses(0, CALL, &call(handle(2), rights_and_mode), 3);
    }
    bench.refuses(0, CALL, &call(handle(1), MOVE | SEND), 3);
    for filled in [false, true] {
        if filled {
            bench.grant(5, 15, 0, 0);
        }
        bench.refuses(0, CALL, &call(0, 1), 2);
        bench.refuses(0, CALL, &call(0, 1 << 5 | 1), 3);
    }
}

/// A call and a receive end at once with `PEER_CLOSED`, and change nothing, while the
/// process that owns the endpoint or that of its bound thread is dying or dead. A handle
/// that the operation refuses keeps its error then. With both alive the receive blocks
/// and the call is delivered.
#[test]
fn an_endpoint_is_served_while_both_processes_are_alive() {
    let (mut bench, [server, client]) = Bench::parties();
    bench.endpoint(4, server);
    bench.notification(5);
    bench.grant(4, 2, server.slot, 1);
    for (from, rights, to) in [(4, SEND, 1), (4, GRANT, 2), (5, 15, 3)] {
        bench.grant(from, rights, client.slot, to);
    }
    let receive = [handle(1), 300, 2, 3];
    let call = |endpoint| [endpoint, 1, 2, 300, 0, 0];
    bench.makes(7, YIELD, &[], 0);
    // The root, in the process slot 3, owns the endpoint.
    for gone in [3, server.slot] {
        for end in [states::set_dying, states::set_dead] {
            end(&mut bench.fixture.root.slots.records, gone);
            bench.refuses(0, RECEIVE, &receive, 13);
            bench.refuses(0, RECEIVE, &[handle(9), 300, 2, 3], 2);
            bench.makes(0, YIELD, &[], 1);
            bench.refuses(1, CALL, &call(handle(1)), 13);
            for (endpoint, status) in [(handle(9), 2), (handle(2), 1), (handle(3), 10)] {
                bench.refuses(1, CALL, &call(endpoint), status);
            }
            bench.makes(1, YIELD, &[], 7);
            bench.makes(7, YIELD, &[], 0);
            states::set_alive(&mut bench.fixture.root.slots.records, gone);
        }
    }
    bench.makes(0, RECEIVE, &receive, 1);
    bench.makes(1, CALL, &call(handle(1)), 7);
    assert_eq!(bench.results(0), [0, handle(2), 0, 1, 2, 0]);
}

/// An endpoint whose binding has gone stale is not served, though another thread of a
/// process that is alive has the slot of the bound thread: a call with a later deadline
/// ends at once and joins no queue. An endpoint that is bound to that thread is served.
#[test]
fn a_stale_binding_is_not_served_by_the_next_thread_of_its_slot() {
    let mut bench = Bench::booted();
    let bound = bench.object(Pool::Thread);
    bench.endpoint(4, bound);
    bench.release(bound);
    let [next, client] = [(); 2].map(|()| bench.party());
    assert_eq!((next.slot, next.generation), (bound.slot, 2));
    let live = bench.endpoint(5, next);
    bench.grant(4, SEND, client.slot, 1);
    bench.grant(5, SEND, client.slot, 2);
    assert_eq!(bench.start(bench.now), Ok(260));
    bench.makes(7, YIELD, &[], next.slot);
    bench.makes(next.slot, YIELD, &[], client.slot);
    bench.refuses(client.slot, CALL, &[handle(1), 1, 2, 300, 0, 0], 13);
    bench.makes(client.slot, CALL, &[handle(2), 1, 2, 300, 0, 0], 7);
    assert!(!bench.fixture.root.calls.ipc.is_quiet(live));
}

/// An endpoint joins the wait set of its bound thread, and of no other, which is refused
/// though its capability has the right to receive. While a call is queued on the endpoint,
/// a wait on the wait set ends at once with its position, as often as it is made: it takes
/// no call, and the receive after it does. Without one the wait blocks, and the next call
/// ends it with the same position.
#[test]
fn a_wait_set_reports_the_queued_call_of_an_endpoint_to_its_bound_thread() {
    let (mut bench, [server, client]) = Bench::parties();
    bench.endpoint(4, server);
    bench.grant(4, RECEIVES, server.slot, 1);
    bench.grant(4, SEND, client.slot, 1);
    bench.makes(7, YIELD, &[], 0);
    assert_eq!(bench.makes(0, WAIT_SET_ADD, &[3, handle(1)], 0), [0; 6]);
    bench.makes(0, YIELD, &[], 1);
    bench.makes(1, CALL, &[handle(1), 21, 22, 300, 0, 0], 7);
    bench.refuses(7, WAIT_SET_ADD, &[3, handle(4)], 1);
    bench.makes(7, YIELD, &[], 0);
    let reported = [0, 1 << 3, 0, 0, 0, 0];
    for _ in 0..2 {
        assert_eq!(bench.makes(0, WAIT_SET_WAIT, &[300], 0), reported);
    }
    let got = bench.makes(0, RECEIVE, &[handle(1), 0, 2, 3], 0);
    assert_eq!(got, [0, handle(2), 0, 21, 22, 0]);
    assert_eq!(bench.makes(0, REPLY, &[handle(2), 31, 32], 0), [0; 6]);
    bench.makes(0, WAIT_SET_WAIT, &[300], 7);
    bench.makes(7, YIELD, &[], 1);
    assert_eq!(bench.ready(), [7]);
    bench.makes(1, CALL, &[handle(1), 23, 24, 300, 0, 0], 7);
    assert_eq!(
        (bench.results(0), bench.ready()),
        (reported, Vec::from([0]))
    );
}

/// The `close` of a live reply capability ends its call with `PEER_CLOSED`: in the same
/// write set the capability goes, the root gets its own budget back, and the client is
/// ready. When that write set fails, the capability, the call and the loan stay.
#[test]
fn the_close_of_a_live_reply_capability_ends_its_call() {
    let mut bench = serving();
    bench.makes(0, CALL, &[handle(1), 1, 2, 300, 0, 0], 7);
    bench.load(7, CLOSE, &[handle(8)]);
    bench.keeps(7, 6, |bench| bench.enter_at_fault(svc(0), bench.now));
    assert_eq!(bench.rights(3, 8).zip(bench.borrowed()), Some((1, (0, 1))));
    assert_eq!(bench.makes(7, CLOSE, &[handle(8)], 7), [0; 6]);
    assert_eq!((bench.rights(3, 8), bench.borrowed()), (None, None));
    assert_eq!(bench.results(0), [13, 0, 0, 0, 0, 0]);
    assert_eq!(bench.ready(), [0]);
    assert_eq!(bench.first_deadline(), None);
}

/// The `close` of the reply capability of a call that has timed out deletes it and does
/// nothing else: the client keeps its result and is ready once.
#[test]
fn the_close_of_an_old_reply_capability_only_deletes_it() {
    let mut bench = serving();
    bench.makes(0, CALL, &[handle(1), 1, 2, 251, 0, 0], 7);
    bench.now = 251;
    assert!(matches!(bench.enter(PENDING, 251), Given::Returns(7, _)));
    assert_eq!(bench.results(0), [11, 0, 0, 0, 0, 0]);
    bench.refuses(7, REPLY, &[handle(8), 3, 4], 7);
    let (before, records) = (bench.fixture.state().contexts, bench.records());
    // The entries but that of the slot 8 of the root, whose process slot is the last.
    let others = |bench: &Bench| {
        let mut entries = bench.fixture.root.objects.entries().to_vec();
        entries.remove(3 * 16 + 8);
        entries
    };
    let entries = others(&bench);
    assert_eq!(bench.makes(7, CLOSE, &[handle(8)], 7), [0; 6]);
    assert!(bench.records() == records && others(&bench) == entries);
    assert_eq!(bench.fixture.state().contexts[..7], before[..7]);
    assert_eq!((bench.rights(3, 8), bench.ready()), (None, Vec::from([0])));
}
