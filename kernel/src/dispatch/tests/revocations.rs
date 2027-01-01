//! The revocations and the threads that wait through the capabilities that they
//! withdraw: the settlement of each wait in the transition of the mark, and the pause
//! of its thread until the step that removes the capability of the wait.
//!
//! Feature: krepi.kernel.dispatch
//!
//! Each thread makes the system calls of its program, and the thread of the root the
//! calls of each `revoke`: the mark, and then steps of at most four capabilities.

use super::bench::{Bench, NOW, SVC, handle, svc};
use super::results::*;
use super::*;
use crate::capabilities::Handle;
use crate::creation::tests::{ROOT, THREAD};
use crate::ledger::Class;
use crate::objects::Pool;
use crate::waits::WaitKind;
use operations::Ending::{Again, Marked, Success};
use std::vec::Vec;

/// The right to wait on a notification and to receive from an endpoint, and that to send
/// to one, each by the value of its bit.
const WAITS: u64 = 2;
const SENDS: u64 = 1;

/// The result of a wait that a revocation ends.
const REVOKED: [u64; 6] = [15, 0, 0, 0, 0, 0];

/// Makes a call of the revocation of the capability in the slot of the root, which goes
/// on, so that the root makes it again; or which is complete.
fn revokes(bench: &mut Bench, slot: u64, complete: bool) {
    bench.context(7).elr = SVC + 4;
    let [first, ..] = bench.makes(7, REVOKE, &[handle(slot)], 7);
    let expected = [(handle(slot), SVC), (0, SVC + 4)][usize::from(complete)];
    assert_eq!((first, bench.context(7).elr), expected);
}

/// The process slot and the table slot of the capability at which the thread is paused.
fn pause(bench: &Bench, thread: ObjectRef) -> Option<(u32, u16)> {
    let (_, (_, pause)) = bench.wait(thread);
    pause.map(|entry| (entry.process, entry.slot))
}

/// Checks that the wait of the thread, the only one, has ended with `REVOKED`, and that
/// the thread is paused at the slot 1 of its process, in no run queue.
fn withdrawn(bench: &mut Bench, thread: ObjectRef) {
    assert_eq!(bench.results(thread.slot), REVOKED);
    let process = bench.fixture.root.slots.processes[thread.slot as usize];
    let process = process.expect("a process").slot;
    assert_eq!(pause(bench, thread), Some((process, 1)));
    assert!(bench.ready().is_empty() && bench.first_deadline().is_none());
}

/// Three waits go through the subtree of one notification, each in a process of its own:
/// a queued call by the source of its transfer, a wait, and a wait on a wait set. When
/// the write set of the mark fails, nothing has changed. The transition of the mark
/// settles all three: the call and the wait with `REVOKED`, the wait set with `OK` and
/// the withdrawn position. Their threads have left every queue and the deadlines and are
/// in no run queue until the step that removes their capabilities. The wait of a fourth
/// thread through the target itself does not change and ends with the next signal; the
/// bits of a later one stay. The wait set has lost that registration alone.
#[test]
fn the_mark_ends_every_wait_through_the_subtree_and_no_other() {
    let (mut bench, parties) = Bench::parties::<3>();
    let outside = bench.thread(Class::Control, 2);
    let [target, other] = [4, 5].map(|slot| bench.notification(slot));
    let endpoint = bench.endpoint(6, THREAD);
    bench.grant(6, SENDS, 0, 0);
    bench.grant(5, WAITS, 2, 2);
    for process in 0..3 {
        bench.grant(4, WAITS | 4, process, 1);
    }
    bench.all(&[
        (7, YIELD, &[], 0),
        (0, CALL, &[handle(0), 1, 2, 270, handle(1), WAITS], 1),
        (1, WAIT, &[handle(1), 280], 2),
        (2, WAIT_SET_ADD, &[1, handle(1)], 2),
        (2, WAIT_SET_ADD, &[2, handle(2)], 2),
        (2, WAIT_SET_WAIT, &[290], outside.slot),
        (outside.slot, WAIT, &[handle(4), 300], 7),
    ]);
    let context = |bench: &Bench| bench.fixture.state().contexts[3].clone();
    let kept = (context(&bench), bench.wait(outside));
    bench.load(7, REVOKE, &[handle(4)]);
    bench.keeps(7, 6, |bench| bench.enter_at_fault(svc(0), NOW));

    revokes(&mut bench, 4, false);
    let results = [0, 1, 2].map(|slot| bench.results(slot));
    assert_eq!(results, [REVOKED, REVOKED, [0, 0, 0b10, 0, 0, 0]]);
    let pauses = |bench: &Bench| parties.map(|thread| pause(bench, thread));
    assert_eq!(pauses(&bench), [0, 1, 2].map(|process| Some((process, 1))));
    assert!(bench.ready().is_empty());
    assert!(bench.fixture.root.calls.ipc.is_quiet(endpoint));
    let alone = Vec::from([outside.slot]);
    assert_eq!(bench.notified(target), (0, [alone.clone(), alone]));
    assert_eq!(bench.notified(other), (0, [Vec::new(), Vec::new()]));
    assert_eq!(bench.first_deadline(), Some(300));
    assert!((context(&bench), bench.wait(outside)) == kept);

    revokes(&mut bench, 4, true);
    assert_eq!(pauses(&bench), [None; 3]);
    assert_eq!(bench.ready(), [0, 1, 2]);
    bench.makes(7, SIGNAL, &[handle(4), 5], 7);
    assert_eq!(bench.results(outside.slot), [0, 5, 0, 0, 0, 0]);
    assert_eq!(bench.ready(), [0, 1, 2, outside.slot]);
    bench.makes(7, SIGNAL, &[handle(4), 8], 7);
    assert_eq!(bench.notified(target), (8, [Vec::new(), Vec::new()]));
    bench.all(&[(7, YIELD, &[], 0), (0, YIELD, &[], 1), (1, YIELD, &[], 2)]);
    bench.refuses(2, WAIT_SET_REMOVE, &[1], 7);
    assert_eq!(bench.makes(2, WAIT_SET_REMOVE, &[2], 2), [0; 6]);
}

/// A wait on a wait set through two capabilities of the subtree ends with both positions
/// as withdrawn, and a position that is ready by then as ready: here another wait set
/// had the first place for the signal, which took no bits. A wait through the same
/// subtree ends with it. No two positions register one object, so the test gives the
/// second capability that of another notification.
#[test]
fn a_wait_set_reports_every_withdrawn_position_and_the_ready_ones() {
    let (mut bench, [_, setter, _]) = Bench::parties();
    let [_, changed, _] = [4, 5, 6].map(|slot| bench.notification(slot));
    for (from, process, to) in [(6, 0, 1), (4, 1, 1), (4, 1, 2), (6, 1, 3), (4, 2, 1)] {
        bench.grant(from, WAITS, process, to);
    }
    // The count of that notification does not hold the changed capability, whose removal
    // takes one from it: with a second capability it is not released.
    bench.grant(5, WAITS, 0, 2);
    bench.edit(1, 2, |words| {
        words[4..7].copy_from_slice(&[changed.pool, changed.slot as u64, changed.generation]);
    });
    bench.all(&[
        (7, YIELD, &[], 0),
        (0, WAIT_SET_ADD, &[0, handle(1)], 0),
        (0, WAIT_SET_WAIT, &[0], 1),
        (1, WAIT_SET_ADD, &[0, handle(1)], 1),
        (1, WAIT_SET_ADD, &[2, handle(2)], 1),
        (1, WAIT_SET_ADD, &[3, handle(3)], 1),
        (1, WAIT_SET_WAIT, &[0], 2),
        (2, WAIT, &[handle(1), 0], 7),
        (7, SIGNAL, &[handle(6), 1], 7),
    ]);
    assert_eq!(bench.results(0), [0, 0b1, 0, 0, 0, 0]);
    assert_eq!(bench.wait(setter).0.kind, WaitKind::WaitSet);

    revokes(&mut bench, 4, false);
    assert_eq!(bench.results(1), [0, 0b1000, 0b0101, 0, 0, 0]);
    assert_eq!(bench.results(2), REVOKED);
    assert_eq!(pause(&bench, setter), Some((1, 1)));
    assert_eq!(bench.ready(), [0]);
    revokes(&mut bench, 4, true);
    assert_eq!(bench.ready(), [0, 1, 2]);
    bench.all(&[(7, YIELD, &[], 0), (0, YIELD, &[], 1)]);
    for (position, status) in [(0, 7), (2, 7), (3, 0)] {
        let removed = bench.makes(1, WAIT_SET_REMOVE, &[position], 1);
        assert_eq!(removed, [status, 0, 0, 0, 0, 0]);
    }
}

/// The revocation of the capability of a call ends a queued one, which leaves its queue,
/// and a delivered one: its server gets its own budget back at once, and the reply that
/// it sends later is refused. That reply capability does not answer the next call of the
/// same client either.
#[test]
fn a_call_through_a_withdrawn_endpoint_ends_queued_or_delivered() {
    for (delivered, before) in [(false, YIELD), (true, RECEIVE)] {
        let (mut bench, [client]) = Bench::parties();
        let endpoint = bench.endpoint(4, THREAD);
        bench.grant(4, SENDS, 0, 1);
        let receive = [handle(4), 0, 8, 9];
        bench.makes(7, before, &receive[..4 * usize::from(delivered)], 0);
        bench.makes(0, CALL, &[handle(1), 1, 2, 300], 7);
        let quiet = |bench: &Bench| bench.fixture.root.calls.ipc.is_quiet(endpoint);
        let found = [quiet(&bench), bench.borrowed().is_some()];
        assert_eq!(found, [delivered; 2]);

        revokes(&mut bench, 4, false);
        withdrawn(&mut bench, client);
        assert_eq!((quiet(&bench), bench.borrowed()), (true, None));
        if delivered {
            bench.refuses(7, REPLY, &[handle(8), 3, 4], 7);
        }
        revokes(&mut bench, 4, true);
        assert_eq!((bench.results(0), bench.ready()), (REVOKED, Vec::from([0])));
        if delivered {
            bench.grant(4, SENDS, 0, 2);
            bench.makes(7, RECEIVE, &[handle(4), 0, 10, 11], 0);
            bench.makes(0, CALL, &[handle(2), 1, 2], 7);
            bench.refuses(7, REPLY, &[handle(8), 3, 4], 7);
            bench.makes(7, REPLY, &[handle(10), 5, 6], 7);
            assert_eq!(bench.results(0), [0, 5, 6, 0, 0, 0]);
        }
    }
}

/// The revocation of the capability of a receive leaves its endpoint without a receiver
/// and both slots of the receive empty: the next call, of the root through the target,
/// is queued and not delivered.
#[test]
fn a_receive_through_a_withdrawn_endpoint_takes_no_later_call() {
    let (mut bench, [server]) = Bench::parties();
    let endpoint = bench.endpoint(4, server);
    bench.grant(4, WAITS, 0, 1);
    bench.makes(7, YIELD, &[], 0);
    bench.makes(0, RECEIVE, &[handle(1), 300, 2, 3], 7);
    revokes(&mut bench, 4, false);
    withdrawn(&mut bench, server);
    let quiet = |bench: &Bench| bench.fixture.root.calls.ipc.is_quiet(endpoint);
    assert!(quiet(&bench));
    revokes(&mut bench, 4, true);
    assert_eq!(bench.ready(), [0]);
    bench.makes(7, CALL, &[handle(4), 1, 2, 0], 0);
    assert_eq!((bench.results(0), quiet(&bench)), (REVOKED, false));
    assert_eq!([1, 2, 3].map(|slot| bench.rights(0, slot)), [None; 3]);
}

/// A step that removes four of five capabilities, at the last three of which a thread is
/// paused, makes the threads ready in the order of the removals, that of the derivations,
/// and not in that of the thread slots, and not only once the revocation is complete. When
/// its write set fails, the capabilities and the pauses stay and no thread is ready.
#[test]
fn a_step_wakes_in_the_order_of_its_removals() {
    let (mut bench, _) = Bench::parties::<3>();
    bench.notification(4);
    bench.makes(7, DERIVE, &[handle(4), WAITS, 5, 0], 7);
    for process in [2, 0, 1] {
        bench.grant(4, WAITS, process, 1);
    }
    bench.makes(7, DERIVE, &[handle(4), WAITS, 6, 0], 7);
    bench.makes(7, YIELD, &[], 0);
    for (process, next) in [(0, 1), (1, 2), (2, 7)] {
        bench.makes(process, WAIT, &[handle(1), 0], next);
    }
    revokes(&mut bench, 4, false);
    assert_eq!([0, 1, 2].map(|slot| bench.results(slot)), [REVOKED; 3]);
    bench.load(7, REVOKE, &[handle(4)]);
    bench.keeps(7, 6, |bench| bench.enter_at_fault(svc(0), NOW));
    assert!(bench.ready().is_empty());
    for complete in [false, true] {
        revokes(&mut bench, 4, complete);
        assert_eq!(bench.ready(), [2, 0, 1]);
    }
}

/// The last of six capabilities is that of a wait. Its thread, in the slot 6 and of the
/// process in the slot 0, is in no run queue after the mark and after the first step, which
/// removes four others, one of them of the same process. The deadline of its wait, which
/// passes in between, gives it no second result, and the step that removes its capability
/// makes it ready, once.
#[test]
fn a_pause_lasts_until_the_step_that_removes_its_capability() {
    let mut bench = Bench::booted();
    for _ in 0..6 {
        bench.object(Pool::Thread);
    }
    let waiter = bench.party();
    assert_eq!(waiter.slot, 6);
    assert_eq!(bench.start(NOW), Ok(260));
    bench.notification(4);
    bench.grant(4, WAITS, waiter.slot, 2);
    for slot in 5..9 {
        bench.makes(7, DERIVE, &[handle(4), WAITS, slot, 0], 7);
    }
    bench.grant(4, WAITS, waiter.slot, 1);
    bench.makes(7, YIELD, &[], waiter.slot);
    bench.makes(waiter.slot, WAIT, &[handle(1), 252], 7);
    for (now, left) in [(NOW, [true; 5]), (253, [false, false, false, false, true])] {
        bench.now = now;
        revokes(&mut bench, 4, false);
        withdrawn(&mut bench, waiter);
        let others = [(0, 2), (3, 5), (3, 6), (3, 7), (3, 8)];
        let kept = others.map(|(process, slot)| bench.rights(process, slot).is_some());
        assert_eq!(kept, left);
    }
    revokes(&mut bench, 4, true);
    assert_eq!(bench.ready(), [waiter.slot]);
    assert_eq!(pause(&bench, waiter), None);
    bench.makes(7, YIELD, &[], waiter.slot);
    assert_eq!(bench.results(waiter.slot), REVOKED);
    assert_eq!(bench.ready(), [7]);
}

/// Of the three calls of a revocation of six capabilities the first alone is the mark,
/// after which the waits are settled. A program sees no difference between it and the
/// step after it, so the test reads the ends that the operation gives the transition.
#[test]
fn only_the_first_call_of_a_revocation_is_its_mark() {
    let (mut bench, []) = Bench::parties();
    bench.notification(4);
    for slot in 5..11 {
        bench.makes(7, DERIVE, &[handle(4), WAITS, slot, 0], 7);
    }
    let endings = [(); 3].map(|()| {
        bench.write(|root, cpu| {
            let (objects, tables) = (&mut root.objects, &mut root.capabilities);
            let (processes, waits) = (&root.slots.processes, &root.calls.waits);
            let (pool, target) = (root.first_pool, Handle(handle(4)));
            revocation::revoke(
                objects, tables, processes, waits, cpu, pool, ROOT, target, NOW,
            )
        })
    });
    let [Ok(Marked(target)), Ok(Again), Ok(Success(none))] = endings else {
        panic!("another order of the ends");
    };
    assert_eq!((target.process, target.slot, none), (3, 4, [0; 5]));
}
