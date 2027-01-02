//! The host tests of the registrations for a death notification: their positions, their
//! signals and their order, and a registration that comes after the death.
//!
//! Feature: krepi.kernel.process-lifecycle

use super::*;
use crate::capabilities::TransferMode::Move;
use crate::ledger::Class;
use crate::objects::Pool;

/// Q, S and P itself take the positions 1 to 3 of P. A fourth observer finds none, and the
/// owner takes the position 0, but no second one. The bits of a notification that has a
/// position are joined to those there, whoever adds them, and also when another position is
/// free. The release of a notification frees its position, which the owner takes when it has
/// the position 0; a new notification in the same slot does not get the earlier bits.
#[test]
fn the_registrations_take_their_positions() {
    let (mut world, [p, q, s]) = World::new::<3>();
    let root = world.root;
    let [a, b, c, d, e] = [12, 13, 14, 15, 16].map(|slot| world.notification(root, slot));
    for who in [p, q, s] {
        for slot in [2, 12, 13, 14, 15, 16] {
            world.give([root, who], handle(slot), 1, slot);
        }
    }
    let mut new = b;
    new.generation += 1;
    let notifications = [a, b, c, d, e, new];
    let number = |bits: u64| bits.trailing_zeros() as usize / 4;
    let (done, full) = (Ok(()), Err(LifecycleError::WatchCapacity));
    // The bits of the notification n are those from 4n on. Each step has the observer, its
    // bits, the result, the bits at each position, and the notification to release then.
    let steps = [
        (q, 0x10, done, [0, 0x10, 0, 0], 0),
        (s, 0x100, done, [0, 0x10, 0x100, 0], 0),
        (root, 0x200, done, [0, 0x10, 0x300, 0], 0),
        (p, 0x1000, done, [0, 0x10, 0x300, 0x1000], 0),
        (q, 0x1_0000, full, [0, 0x10, 0x300, 0x1000], 0),
        (root, 0x1, done, [0x1, 0x10, 0x300, 0x1000], 0),
        (root, 0x1_0000, full, [0x1, 0x10, 0x300, 0x1000], 0),
        (s, 0x2, done, [0x3, 0x10, 0x300, 0x1000], 2),
        (q, 0x2000, done, [0x3, 0x10, 0x300, 0x3000], 0),
        (q, 0x1_0000, done, [0x3, 0x10, 0x1_0000, 0x3000], 1),
        (root, 0x20_0000, done, [0x3, 0x20_0000, 0x1_0000, 0x3000], 0),
    ];
    for (who, bits, result, held, released) in steps {
        if number(bits) == 5 {
            assert_eq!(world.notification(root, 17), new);
        }
        let handles = [handle(2), handle(12 + number(bits) as u64)];
        assert_eq!(world.watch(who, handles, bits), result);
        let watches = world.fixture.root.slots.records[0].watches;
        assert_eq!(watches.map(|watch| watch.bits), held);
        for watch in watches.iter().filter(|watch| watch.bits != 0) {
            assert_eq!(watch.notification, notifications[number(watch.bits)]);
        }
        for who in [p, q, s, root].into_iter().filter(|_| released != 0) {
            world.ok(who, CLOSE, &[handle(12 + released)]);
        }
    }
}

/// The position 0 is for the owner with its generation, and not for another process in the
/// same slot, whether the owner is of a later generation or of an earlier one. No operation
/// makes the targets, whose owner has another generation than the root.
#[test]
fn another_process_in_the_slot_of_the_owner_is_not_the_owner() {
    let (mut world, []) = World::new::<0>();
    let root = world.root.process;
    world.notification(world.root, 12);
    for (slot, generation) in [(13, root.generation + 1), (14, root.generation - 1)] {
        let owner = ObjectRef { generation, ..root };
        let fixture = &mut world.fixture;
        let target = fixture.object(Pool::Process, ObjectOwner::Process(owner));
        set_alive(&mut fixture.root.slots.records, target.slot);
        let process = world.write(|f| {
            let (tables, buffer) = (&mut f.root.capabilities, &mut f.buffers.buffer);
            let kind = ObjectKind::Process;
            tables.install(&f.root.objects, buffer, root, slot, kind, target, 1, 0)
        });
        let handles = [process.0, handle(12)];
        assert_eq!(world.watch(world.root, handles, 1), Ok(()));
        let watches = world.fixture.root.slots.records[target.slot as usize].watches;
        assert_eq!(watches.map(|watch| watch.bits), [0, 1, 0, 0]);
    }
}

/// ex7: a fault of P signals its four notifications, each once with its bits, in the order
/// of their positions, which is not that of their slots. At the position 0 the first of two
/// waiters gets the bits. At 1 a wait set reports its source 3, and the bits stay. At 2 they
/// join those of an earlier signal. At 3 P itself has waited: that wait has ended, so the
/// bits stay and P gets no result. The two threads are ready in the order of the positions.
/// A later cause signals nothing.
#[test]
fn ex7_a_death_signals_each_registration_once_in_position_order() {
    let (mut world, [p, a, b, c]) = World::new::<4>();
    let root = world.root;
    let [last, set, word, first] = [12, 13, 14, 15].map(|slot| world.notification(root, slot));
    for (slot, bits) in [(15, 1), (13, 2), (14, 4), (12, 8)] {
        assert_eq!(world.watch(root, [handle(2), handle(slot)], bits), Ok(()));
    }
    world.ok(root, SIGNAL, &[handle(14), 16]);
    for (who, slot) in [(c, 15), (b, 15), (p, 12), (a, 13)] {
        world.give([root, who], handle(slot), 2, 2);
    }
    for who in [c, b, p] {
        world.starts(who, WAIT, &[handle(2), u64::MAX]);
    }
    world.ok(a, WAIT_SET_ADD, &[3, handle(2)]);
    world.starts(a, WAIT_SET_WAIT, &[u64::MAX]);
    let registers = world.registers(p);
    let given = world.fault(p.process, FaultRecord::Undefined);
    assert_eq!((given, world.ready()), (Step::NoReturn, [4, 2].into()));
    assert_eq!(world.registers(c), [0, 1, 0, 0, 0, 0]);
    assert_eq!(world.registers(a), [0, 1 << 3, 0, 0, 0, 0]);
    assert_eq!(world.registers(p), registers);
    let given = world.unchanged(|world| world.exit(p, 1));
    assert_eq!(given, Ok(Step::NoReturn));
    assert_eq!(world.notified(first), (0, [[3].into(), [3].into()]));
    let words = [set, word, last].map(|n| world.notified(n).0);
    assert_eq!(words, [2, 16 | 4, 8]);
}

/// The notification of S is released by the close of its last capability, and a new one
/// takes its slot. Q closes its capability to P, and the root revokes that of Q to the
/// notification, which the root keeps. The death of P signals the notification of Q and not
/// the new one of S.
#[test]
fn a_registration_outlives_its_capabilities_and_lapses_with_its_notification() {
    let (mut world, [p, q, s]) = World::new::<3>();
    let root = world.root;
    let lapsed = world.notification(s, 3);
    let kept = world.notification(root, 12);
    world.give([root, q], handle(12), 1, 3);
    for who in [s, q] {
        world.give([root, who], handle(2), 1, 2);
        assert_eq!(world.watch(who, [handle(2), handle(3)], 4), Ok(()));
    }
    world.ok(s, CLOSE, &[handle(3)]);
    let new = world.notification(s, 3);
    assert_eq!(new.slot, lapsed.slot);
    world.ok(q, CLOSE, &[handle(2)]);
    world.starts(root, REVOKE, &[handle(12)]);
    world.ok(root, REVOKE, &[handle(12)]);
    let given = world.fault(p.process, FaultRecord::Undefined);
    assert_eq!(given, Step::NoReturn);
    assert_eq!([new, kept].map(|n| world.notified(n).0), [0, 4]);
}

/// A watch of P after its exit, while P is dying and once it is dead, signals the
/// notification at once: without a waiter the bits stay, and Q, which waits, gets them and
/// is ready. The record of P does not change, so nothing is registered.
#[test]
fn a_watch_after_the_death_signals_at_once() {
    let (mut world, [p, q]) = World::new::<2>();
    let root = world.root;
    let notification = world.notification(root, 12);
    world.give([root, q], handle(12), 2, 2);
    assert_eq!(world.exit(p, 7), Ok(Step::NoReturn));
    for state in [State::Dying, State::Dead] {
        world.fixture.root.slots.records[0].state = state;
        let record = world.fixture.state().records[0].clone();
        assert_eq!(world.watch(root, [handle(2), handle(12)], 4), Ok(()));
        assert_eq!(world.notified(notification), (4, Default::default()));
        assert_eq!(world.ok(q, WAIT, &[handle(2), u64::MAX]), 4);
        world.starts(q, WAIT, &[handle(2), u64::MAX]);
        assert_eq!(world.watch(root, [handle(2), handle(12)], 8), Ok(()));
        assert_eq!(world.registers(q), [0, 8, 0, 0, 0, 0]);
        assert_eq!(world.notified(notification), (0, Default::default()));
        let ready = world.fixture.queues.ready(Class::Control);
        assert_eq!(ready, ([2].into(), false));
        assert_eq!(world.fixture.state().records[0], record);
    }
}

/// A death notification readies its waiter at the time of the call, whether P dies then or
/// its observer S comes late. Q, which waits, has the class control, whose ticks of the
/// period from 200 to 300 the root has used. So at 299 it has no credit, and the reschedule
/// flag stays clear. At 300 it has, and the flag is set, since S, which runs, has the class
/// interactive.
#[test]
fn a_death_notification_readies_its_waiter_at_the_time_of_the_call() {
    for (now, flag) in [(299, false), (300, true)] {
        for late in [false, true] {
            let (mut world, [p, q]) = World::new::<2>();
            let root = world.root;
            let s = world.spawn(root, 6, [0, 0, 0, 0, 0, 0, 9]);
            world.notification(root, 12);
            for (who, source, rights, slot) in [(s, 2, 1, 2), (s, 12, 1, 3), (q, 12, 2, 2)] {
                world.give([root, who], handle(source), rights, slot);
            }
            world.starts(q, WAIT, &[handle(2), u64::MAX]);
            let step = |world: &mut World, dies: bool| {
                if dies {
                    let given = world.fault(p.process, FaultRecord::Undefined);
                    assert_eq!(given, Step::NoReturn);
                } else {
                    assert_eq!(world.watch(s, [handle(2), handle(3)], 1), Ok(()));
                }
            };
            step(&mut world, late);
            world.run(root);
            world.now += 20;
            world.run(s);
            world.now = now;
            step(&mut world, !late);
            let ready = world.fixture.queues.ready(Class::Control);
            assert_eq!(ready, ([12, 2].into(), flag));
        }
    }
}

/// Q watches with each pair of a handle of a process and one of a notification, of which a
/// handle passes, has a slot beyond the table, names an object that is gone, lacks the
/// right, or is the source of a pending move. The error of the earlier place decides, and
/// at the same place that of the process.
#[test]
fn of_two_failed_lookups_the_earlier_place_decides() {
    use LifecycleError::*;
    let (mut world, [_, q]) = World::new::<2>();
    let root = world.root;
    world.notification(root, 12);
    let [processes, notifications] = [(2, 2), (12, 6)].map(|(source, slot)| {
        for (number, rights) in [5, 5, 2, 5].into_iter().enumerate() {
            world.give([root, q], handle(source), rights, slot + number as u64);
        }
        world.stale(q, slot as u32 + 1);
        world.reserve([q, root], handle(slot + 3), 1, slot + 20, Move);
        [slot, 32, slot + 1, slot + 2, slot + 3].map(handle)
    });
    let [i, s] = [InvalidHandle, StaleReference].map(Err);
    let [p, t] = [PermissionDenied, TransferPending].map(Err);
    let expected = [
        [Ok(()), i, s, p, t],
        [i, i, i, i, i],
        [s, s, s, s, s],
        [p, i, s, p, p],
        [t, i, s, p, t],
    ];
    for (process, expected) in processes.into_iter().zip(expected) {
        let given = notifications.map(|n| world.watch(q, [process, n], 1));
        assert_eq!(given, expected);
    }
}
