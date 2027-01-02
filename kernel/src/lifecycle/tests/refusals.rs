//! The host tests of the errors of the entries, of the order of their checks and of their
//! fault-injection points.
//!
//! Feature: krepi.kernel.process-lifecycle

use super::LifecycleError as E;
use super::*;
use crate::capabilities::TransferMode::Move;
use crate::scheduler;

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

/// The root with its children P and Q, and handles of Q to P and to the notification of the
/// root in the slot 12: for each error of a lookup one that breaks its check and the next
/// one, if a handle can, and one that breaks none. The handle without the needed right has
/// CONTROL or WAIT alone, and the last one OBSERVE or SIGNAL alone.
fn offered() -> (World, [Party; 2], [[u64; 9]; 2]) {
    let (mut world, [p, q, spare]) = World::new::<3>();
    let root = world.root;
    world.notification(root, 12);
    // The object, a part of its capabilities to be revoked, and an object of another kind.
    let columns = [(2, 20, 3, 4), (12, 21, 2, 10)];
    let handles = columns.map(|(object, part, other, first)| {
        let [object, other] = [object, other].map(handle);
        let part = world.give([root; 2], object, 15, part);
        let sources = [other, part, part, part, object, object];
        let rights = [2, 2, 2, 5, 5, 1];
        let [other, gone, weak, marked, moving, good] = core::array::from_fn(|n| {
            let slot = first + n as u64;
            let made = world.give([root, q], sources[n], rights[n], slot);
            if rights[n] == 5 {
                world.reserve([q, spare], made, 1, slot, Move);
            }
            made
        });
        world.stale(q, first as u32);
        world.stale(q, first as u32 + 1);
        let (beyond, empty, old) = (handle(32), 2 << 16 | 31, other + handle(0));
        [beyond, empty, old, other, gone, weak, marked, moving, good]
    });
    world.starts(root, REVOKE, &[handle(20)]);
    world.starts(root, REVOKE, &[handle(21)]);
    (world, [p, q], handles)
}

/// Each error of a lookup refuses a query, with either selector, and a watch, for either
/// handle.
#[test]
fn each_error_of_a_lookup_refuses_the_call() {
    let (mut world, [_, q], [first, second]) = offered();
    for (place, error) in LOOKUP.into_iter().enumerate() {
        let given = [0, 1].map(|selector| world.query(q, first[place], selector));
        assert_eq!(given, [Err(error); 2]);
        let watches = [[first[place], second[8]], [first[8], second[place]]];
        let given = watches.map(|handles| world.watch(q, handles, 1));
        assert_eq!(given, [Err(error); 2]);
    }
    assert!(world.query(q, first[8], 0).is_ok());
    assert_eq!(world.watch(q, [first[8], second[8]], 1), Ok(()));
}

/// An exit code of more than 32 bits, a selector above 1, bits of 0 and a registration
/// beside those of the slots 1 to 3 are refused.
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
}

/// Of two checks that a call breaks the earlier gives the error, for each two neighbours
/// in the order of an entry; the last call of an entry breaks none. Three pairs have no
/// such call. A slot beyond the table has no entry, so `InvalidHandle` excludes
/// `NoCapability`. A watch without OBSERVE has the same error as one without SIGNAL. Its
/// `WatchCapacity` needs an alive target, and its `InvalidState` one that is not.
#[test]
fn of_two_failed_checks_the_first_gives_the_error() {
    let (mut world, [p, q], [first, second]) = offered();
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

/// An error of a component below that no rule names is `InvalidState`. Before the first
/// write-back nothing changes. A death notification that fails ends those that follow, and
/// phase 0 before it stays. No operation makes the three states: a thread that the scheduler
/// does not know, a registration with the bits 0, and a waiter that the run queue holds.
#[test]
fn an_error_that_no_rule_names_is_an_invalid_state() {
    let (mut world, [p, q, late, lost]) = World::new::<4>();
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
    world.fixture.root.slots.records[late.process.slot as usize].watches[0].bits = 0;
    assert_eq!(world.fault(late.process, record), failed);
    world.run(p);
    world.write(|f| {
        let (queues, ledger) = (&mut f.queues, &mut f.ledger);
        let (objects, buffer) = (&mut f.root.objects, &mut f.buffers.buffer);
        scheduler::remove(queues, ledger, objects, buffer, lost.thread, now)?;
        scheduler::enqueue(queues, ledger, objects, buffer, q.thread, now)
    });
    assert_eq!(world.exit(lost, 1), Err(E::InvalidState));
    assert_eq!(world.unchanged(|w| w.fault(lost.process, record)), failed);
    let given = world.watch(root, [handle(6), handle(12)], 1);
    assert_eq!(given, Err(E::InvalidState));
    assert_eq!(world.exit(p, 7), Ok(failed));
    let record = &world.fixture.root.slots.records[p.process.slot as usize];
    let left = (record.state, record.reason, record.code);
    assert_eq!(left, (State::Dying, Reason::Exited, 7));
    assert_eq!(notifications.map(|n| world.notified(n).0), [0; 2]);
}
