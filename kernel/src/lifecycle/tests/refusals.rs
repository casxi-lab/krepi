//! The host tests of the errors of the entries, of the order of their checks and of their
//! fault-injection points.
//!
//! Feature: krepi.kernel.process-lifecycle

use super::LifecycleError as E;
use super::memory::until;
use super::*;
use crate::capabilities::TransferMode::Move;
use crate::objects::{AllocClass, QuotaItem};
use crate::scheduler;
use std::vec::Vec;

/// The errors of a lookup, in the order of its checks.
const LOOKUP: [E; 8] = [
    E::InvalidHandle,
    E::NoCapability,
    E::StaleHandle,
    E::WrongType,
    E::StaleReference,
    E::PermissionDenied,
    E::RevocationPending,
    E::TransferPending,
];

/// The root with its children P and Q, and handles of Q to P, to the notification of the
/// root in the slot 12, and to P once more, for the calls that need OBSERVE, SIGNAL and
/// CONTROL: for each error of a lookup one that breaks its check and the next one, if a
/// handle can, and one that breaks none. The handle without the needed right has CONTROL,
/// WAIT and OBSERVE alone, and the last one the needed right alone.
fn offered() -> (World, [Party; 2], [[u64; 9]; 3]) {
    let (mut world, [p, q, spare]) = World::new::<3>();
    let root = world.root;
    world.notification(root, 12);
    // The object, a part of its capabilities to be revoked, and an object of another kind.
    let columns = [(2, 20, 3, 4, 1), (12, 21, 2, 10, 1), (2, 22, 3, 16, 2)];
    let handles = columns.map(|(object, part, other, first, right)| {
        let [object, other] = [object, other].map(handle);
        let part = world.give([root; 2], object, 15, part);
        let sources = [other, part, part, part, object, object];
        let rights = [3 - right, 3 - right, 3 - right, right | 4, right | 4, right];
        let [other, gone, weak, marked, moving, good] = core::array::from_fn(|n| {
            let slot = first + n as u64;
            let made = world.give([root, q], sources[n], rights[n], slot);
            if rights[n] > 4 {
                world.reserve([q, spare], made, right, slot, Move);
            }
            made
        });
        world.stale(q, first as u32);
        world.stale(q, first as u32 + 1);
        let (beyond, empty, old) = (handle(32), 2 << 16 | 31, other + handle(0));
        [beyond, empty, old, other, gone, weak, marked, moving, good]
    });
    for part in 20..23 {
        world.starts(root, REVOKE, &[handle(part)]);
    }
    (world, [p, q], handles)
}

/// Each error of a lookup refuses a query, with either selector, a watch, for either handle,
/// a kill and a reap. CONTROL alone is enough for a kill.
#[test]
fn each_error_of_a_lookup_refuses_the_call() {
    let (mut world, [_, q], [first, second, third]) = offered();
    for (place, error) in LOOKUP.into_iter().enumerate() {
        let given = [0, 1].map(|selector| world.query(q, first[place], selector));
        assert_eq!(given, [Err(error); 2]);
        let watches = [[first[place], second[8]], [first[8], second[place]]];
        let given = watches.map(|handles| world.watch(q, handles, 1));
        assert_eq!(given, [Err(error); 2]);
        assert_eq!(world.kill(q, third[place]), Err(error));
        assert_eq!(world.reap(q, third[place]), Err(error));
    }
    assert!(world.query(q, first[8], 0).is_ok());
    assert_eq!(world.watch(q, [first[8], second[8]], 1), Ok(()));
    assert_eq!(world.kill(q, third[8]), Ok(Step::Again));
}

/// An exit code of more than 32 bits, a selector above 1, bits of 0 and a registration
/// beside those of the slots 1 to 3 are refused, and so are the reap of a process that is not
/// dead and a step for one that is not dying, the root among them.
#[test]
fn each_other_error_refuses_the_call() {
    let (mut world, [p, q]) = World::new::<2>();
    let root = world.root;
    let process = world.give([root, q], handle(2), 1, 2);
    let watches = [12, 13, 14, 15].map(|slot| {
        world.notification(root, slot);
        [process, world.give([root, q], handle(slot), 1, slot)]
    });
    world.run(p);
    let given = [1 << 32, u64::MAX].map(|code| world.exit(p, code));
    assert_eq!(given, [Err(E::InvalidExitCode); 2]);
    let given = [2, 1 << 32].map(|selector| world.query(q, process, selector));
    assert_eq!(given, [Err(E::InvalidSelector); 2]);
    assert_eq!(world.watch(q, watches[0], 0), Err(E::InvalidBits));
    let given = watches.map(|handles| world.watch(q, handles, 1));
    assert_eq!(given, [Ok(()), Ok(()), Ok(()), Err(E::WatchCapacity)]);
    let given = [p, root].map(|who| world.destroy(who.process));
    assert_eq!(given, [Err(E::InvalidState); 2]);
    assert_eq!(world.reap(root, handle(2)), Err(E::InvalidState));
    assert_eq!(world.exit(p, 1), Ok(Step::NoReturn));
    assert_eq!(world.reap(root, handle(2)), Err(E::InvalidState));
}

/// Of two checks that a call breaks the earlier gives the error, for each two neighbours
/// in the order of an entry; the last call of an entry breaks none. Those of the lookup of a
/// kill and of a reap are in the test above. Three pairs have no such call. A slot beyond the
/// table has no entry, so `InvalidHandle` excludes `NoCapability`. A watch without OBSERVE has
/// the same error as one without SIGNAL. Its `WatchCapacity` needs an alive target, and its
/// `InvalidState` one that is not.
#[test]
fn of_two_failed_checks_the_first_gives_the_error() {
    let (mut world, [p, q], [first, second, third]) = offered();
    let root = world.root;
    // Every position of P is taken.
    for slot in 13..17 {
        world.notification(root, slot);
        assert_eq!(world.watch(root, [handle(2), handle(slot)], 1), Ok(()));
    }
    // No state of the kernel has a process without a thread.
    let thread = p.thread.slot as usize;
    world.fixture.root.slots.processes[thread] = None;
    assert_eq!(world.exit(root, 1 << 32), Err(E::InvalidExitCode));
    assert_eq!(world.exit(root, 1), Ok(Step::Halt));
    assert_eq!(world.exit(p, 1 << 32), Err(E::InvalidExitCode));
    assert_eq!(world.exit(p, 1), Err(E::InvalidState));
    assert_eq!(world.query(q, first[0], 2), Err(E::InvalidSelector));
    for (process, error) in first.into_iter().zip(LOOKUP) {
        assert_eq!(world.query(q, process, 0), Err(error));
    }
    assert_eq!(world.query(q, first[8], 0), Err(E::InvalidState));
    assert!(world.query(q, first[8], 1).is_ok());
    assert_eq!(world.kill(q, third[7]), Err(E::TransferPending));
    assert_eq!(world.reap(q, third[7]), Err(E::TransferPending));
    assert_eq!(world.kill(q, third[8]), Err(E::InvalidState));
    assert_eq!(world.reap(q, third[8]), Err(E::NotOwner));
    assert_eq!(world.reap(root, handle(2)), Err(E::InvalidState));
    world.fixture.root.slots.processes[thread] = Some(p.process);
    assert!(world.query(q, first[8], 0).is_ok());

    assert_eq!(
        world.watch(q, [first[0], second[0]], 0),
        Err(E::InvalidBits)
    );
    // The places of the two handles and of the error of each call.
    let processes = [0, 1, 2, 3, 4, 5, 5, 5, 5, 5, 5, 6, 6, 7, 8, 8];
    let notifications = [0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 5, 6, 6, 6, 7];
    let errors = [0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 5, 5, 6, 7, 6, 7];
    for ((p, n), error) in processes.into_iter().zip(notifications).zip(errors) {
        let given = world.watch(q, [first[p], second[n]], 1);
        assert_eq!(given, Err(LOOKUP[error]), "{p} {n}");
    }
    let good = [first[8], second[8]];
    assert_eq!(world.watch(q, good, 1), Err(E::WatchCapacity));
    world.ok(root, CLOSE, &[handle(16)]);
    assert_eq!(world.watch(q, good, 1), Ok(()));
    world.kills(q, third[8], p.process);
    assert_eq!(world.reap(root, handle(2)), Ok(()));
}

/// The first write set of an exit, of a fault and of each branch of a watch fails at the
/// armed point with the state unchanged, and the same call then passes as in a world whose
/// point was never armed. A call that is refused or writes nothing does not meet the point.
#[test]
fn each_fault_point_leaves_the_state() {
    let (point, record) = (E::InjectedFault, FaultRecord::Undefined);
    let worlds = [false, true].map(|armed| {
        let (mut world, [p, q]) = World::new::<2>();
        let root = world.root;
        let notification = world.notification(root, 12);
        let watch = |w: &mut World, process, bits| {
            let given = w.watch(root, [handle(process), handle(12)], bits);
            given.map(|()| Step::Done)
        };
        let failed = Ok(Step::Failed(point));
        type Call<'c> = &'c dyn Fn(&mut World) -> Made<Step>;
        let calls: [(Call<'_>, _, _); 5] = [
            (&|w| watch(w, 2, 1), Err(point), Step::Done),
            (&|w| watch(w, 4, 2), Err(point), Step::Done),
            (&|w| w.exit(p, 7), Err(point), Step::NoReturn),
            (&|w| Ok(w.fault(q.process, record)), failed, Step::NoReturn),
            (&|w| watch(w, 2, 4), Err(point), Step::Done),
        ];
        world.run(p);
        for (call, failed, passed) in calls {
            world.armed = armed;
            if armed {
                assert_eq!(world.unchanged(call), failed);
            }
            world.armed = false;
            assert_eq!(call(&mut world), Ok(passed));
        }
        assert_eq!(world.notified(notification).0, 7);
        world.armed = armed;
        for (who, step) in [(root, Step::Halt), (p, Step::NoReturn)] {
            assert_eq!(world.exit(who, 1), Ok(step));
            assert_eq!(world.fault(who.process, record), step);
        }
        assert_eq!(world.exit(root, 1 << 32), Err(E::InvalidExitCode));
        assert_eq!(watch(&mut world, 2, 0), Err(E::InvalidBits));
        (world.fixture.state(), world.fixture.records())
    });
    assert_eq!(worlds[0].0, worlds[1].0);
    assert!(worlds[0].1 == worlds[1].1, "a record differs");
}

/// Each execution of a kill of P, with an object in each phase and the child C, fails at the
/// armed point with the state unchanged, and the next one passes as in a world whose point was
/// never armed. The release of an object and the steps that return frames have no point, nor
/// has a call that finds P dead or its reference stale, but for the reap.
#[test]
fn each_fault_point_of_a_destruction_leaves_the_state() {
    let worlds = [false, true].map(|armed| {
        let (mut world, [a, b, q]) = World::new::<3>();
        let (root, own, never) = (world.root, handle(8), u64::MAX);
        let p = world.spawn(root, 8, [1, 1, 1, 1, 0, 3, 0]);
        let c = world.spawn(p, 4, [0, 0, 0, 0, 0, 1, 0]);
        world.ok(p, CREATE_ENDPOINT, &[handle(0), handle(1), 2]);
        let thread = world.give([root, b], handle(9), 15, 9);
        world.ok(b, CREATE_ENDPOINT, &[handle(0), thread, 2]);
        for (server, caller) in [(p, a), (b, q)] {
            let send = world.give([server, caller], handle(2), 1, 5);
            world.starts(caller, CALL, &[send, 0, 0, never, 0, 0]);
        }
        world.notification(p, 3);
        world.give([p, b], handle(3), 2, 4);
        world.starts(b, WAIT, &[handle(4), never]);
        let start = world.ok(p, RESERVE, &[0, 1]);
        world.ok(p, COMMIT_PAGES, &[start, 1]);
        world.run(root);
        let (mut steps, mut without) = (Vec::new(), Vec::new());
        while steps.last() != Some(&Step::Done) {
            assert!(steps.len() < 100, "no end");
            let phases = [c, p].map(|who| world.phase(who.process));
            let phase = phases.into_iter().find(|phase| *phase != Phase::None);
            world.armed = armed;
            let mut given = world.kill(root, own);
            world.armed = false;
            match given {
                Err(E::InjectedFault) => given = world.kill(root, own),
                _ => without.extend(phase),
            }
            steps.push(given.expect("a step"));
            world.follows(p.process);
        }
        if armed {
            let (endpoint, notification) = (Phase::Endpoints(0), Phase::Notifications(0));
            let frames = Phase::Frames;
            assert_eq!(without, [endpoint, notification, frames, frames, frames]);
        }
        world.armed = armed;
        assert_eq!(world.unchanged(|w| w.kill(root, own)), Ok(Step::Done));
        for reaped in [Ok(()), Err(E::StaleReference)] {
            world.armed = armed;
            assert_eq!(world.unchanged(|w| w.exit(p, 1)), Ok(Step::NoReturn));
            let given = world.unchanged(|w| w.fault(p.process, FaultRecord::Undefined));
            assert_eq!(given, Step::NoReturn);
            if armed && reaped.is_ok() {
                assert_eq!(world.reap(root, own), Err(E::InjectedFault));
            }
            world.armed = false;
            assert_eq!(world.reap(root, own), reaped);
        }
        (steps, world.fixture.state(), world.fixture.records())
    });
    assert_eq!(worlds[0].0, worlds[1].0);
    assert_eq!(worlds[0].1, worlds[1].1);
    assert!(worlds[0].2 == worlds[1].2, "a record differs");
}

/// An error of a component below that no rule names is `InvalidState`. Before the first
/// write-back nothing changes. A death notification that fails ends those that follow, and
/// phase 0 before it stays. A step fails in the same way once it has found an object of the
/// process drained, or that the usages and the chain of its frames disagree. No operation
/// makes the four states: a thread that the scheduler does not know, a registration with the
/// bits 0, a waiter that the run queue holds, and a usage of a page without a frame.
#[test]
fn an_error_that_no_rule_names_is_an_invalid_state() {
    let (mut world, [p, q, late, lost, last]) = World::new::<5>();
    let (root, now, record) = (world.root, world.now, FaultRecord::Undefined);
    let failed = Step::Failed(E::InvalidState);
    let notifications = [12, 13].map(|slot| {
        let notification = world.notification(root, slot);
        assert_eq!(world.watch(root, [handle(2), handle(slot)], 1), Ok(()));
        notification
    });
    let wait = world.give([root, q], handle(12), 2, 2);
    world.starts(q, WAIT, &[wait, u64::MAX]);
    assert_eq!(world.watch(root, [handle(6), handle(12)], 1), Ok(()));
    world.notification(late, 2);
    world.give([late, last], handle(2), 2, 2);
    world.starts(last, WAIT, &[handle(2), u64::MAX]);
    world.fixture.root.slots.records[late.process.slot as usize].watches[0].bits = 0;
    assert_eq!(world.fault(late.process, record), failed);
    world.run(p);
    world.write(|f| {
        let (queues, ledger) = (&mut f.queues, &mut f.ledger);
        let (objects, buffer) = (&mut f.root.objects, &mut f.buffers.buffer);
        scheduler::remove(queues, ledger, objects, buffer, lost.thread, now)?;
        scheduler::enqueue(queues, ledger, objects, buffer, last.thread, now)?;
        scheduler::enqueue(queues, ledger, objects, buffer, q.thread, now)
    });
    assert_eq!(world.exit(lost, 1), Err(E::InvalidState));
    assert_eq!(world.kill(root, handle(8)), Err(E::InvalidState));
    assert_eq!(world.unchanged(|w| w.fault(lost.process, record)), failed);
    let given = world.watch(root, [handle(6), handle(12)], 1);
    assert_eq!(given, Err(E::InvalidState));
    assert_eq!(world.exit(p, 7), Ok(failed));
    let record = &world.fixture.root.slots.records[p.process.slot as usize];
    let left = (record.state, record.reason, record.code);
    assert_eq!(left, (State::Dying, Reason::Exited, 7));
    assert_eq!(notifications.map(|n| world.notified(n).0), [0; 2]);
    let (by, drained) = ((root, handle(6)), Phase::Notifications(0));
    until(&mut world, by, [late; 2], drained);
    assert_eq!(world.unchanged(|w| w.kill(root, handle(6))), Ok(failed));
    until(&mut world, (root, handle(2)), [p; 2], Phase::Frames);
    world.fixture.quota(p.process, |record| {
        let charged = record.charge(QuotaItem::CommittedPages, 1, AllocClass::Ordinary);
        assert_eq!(charged, Ok(()));
    });
    assert_eq!(world.kill(root, handle(2)), Ok(failed));
}

/// Each execution of a kill makes its checks again. A revocation by the root marks and then
/// removes the capability with which Q has killed P up to phase 4, where P stays until the
/// root goes on. After the reap the other capability of Q is stale.
#[test]
fn a_kill_fails_once_its_capability_or_its_target_is_gone() {
    let (mut world, [p, q]) = World::new::<2>();
    let root = world.root;
    let part = world.give([root; 2], handle(2), 15, 20);
    let first = world.give([root, q], part, 2, 2);
    let second = world.give([root, q], handle(2), 2, 3);
    world.run(q);
    until(&mut world, (q, first), [p; 2], Phase::Notifications(0));
    world.starts(root, REVOKE, &[part]);
    assert_eq!(world.kill(q, first), Err(E::RevocationPending));
    world.ok(root, REVOKE, &[part]);
    assert_eq!(world.kill(q, first), Err(E::NoCapability));
    assert_eq!(world.phase(p.process), Phase::Notifications(0));
    world.removes(handle(2));
    assert_eq!(world.kill(q, second), Err(E::StaleReference));
}
