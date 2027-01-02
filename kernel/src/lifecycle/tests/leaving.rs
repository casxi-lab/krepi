//! The host tests of a process that leaves Alive: the first cause of several, the end of
//! its thread in each of its states, its exit, and the end of the root.
//!
//! Feature: krepi.kernel.process-lifecycle

use super::faults::seen;
use super::*;
use crate::lifecycle::faults::NO_FAULT;
use crate::lifecycle::records::End;
use crate::scheduler::{self, SchedulerError};
use crate::waits::{self, WaitKind};

/// A deadline of the thread of P, a time at which it has passed, and the deadline of a
/// wait that no test lets expire.
const DEADLINE: u64 = 253;
const LATE: u64 = 254;
const NEVER: u64 = u64::MAX;

/// Ends the process by the cause.
fn ends(world: &mut World, who: Party, cause: End) -> Step {
    match cause {
        End::Exit(code) => world.exit(who, code as u64).expect("a code of 32 bits"),
        End::Fault(record) => world.fault(who.process, record),
    }
}

/// What the thread of the process waits for.
fn kind(world: &World, who: Party) -> WaitKind {
    let waits = &world.fixture.root.calls.waits;
    waits.waiting(world.fixture.waits, who.thread).kind
}

/// ex4: of an exit and a fault, in both orders and each twice, the first decides what a
/// query gives, and the observer takes its bits. The second changes nothing, so it signals
/// nothing, and its thread does not return either.
#[test]
fn ex4_the_first_cause_to_arrive_decides_and_a_later_one_changes_nothing() {
    let fault = FaultRecord::DataPermission(0x5000);
    let causes = [
        (End::Exit(7), [[1, 1, 7, 0], [0; 4]]),
        (End::Fault(fault), [[1, 3, 0, 0], [2, 3, 0x24, 0x5000]]),
    ];
    for (first, expected) in causes {
        for second in [End::Exit(9), End::Fault(FaultRecord::Breakpoint)] {
            let (mut world, [p, q]) = World::new::<2>();
            world.notification(q, 2);
            let target = world.give([world.root, q], handle(2), 1, 3);
            assert_eq!(world.watch(q, [target, handle(2)], 4), Ok(()));
            world.run(p);
            assert_eq!(ends(&mut world, p, first), Step::NoReturn);
            assert_eq!(seen(&mut world, q, target), expected);
            assert_eq!(world.ok(q, WAIT, &[handle(2), NEVER]), 4);
            let given = world.unchanged(|world| ends(world, p, second));
            assert_eq!(given, Step::NoReturn);
            assert_eq!(seen(&mut world, q, target), expected);
        }
    }
}

/// The end writes every field of the record but the links. Before it each field has a value
/// that no entry gives an alive process: the cause takes their place, the destruction stands
/// at its first phase, and no registration is left.
#[test]
fn the_end_writes_each_field_of_the_record_but_the_links() {
    let fault = Fault {
        cause: 2,
        flags: 3,
        ec: 0x24,
        address: 0x5000,
    };
    let record = FaultRecord::DataPermission(0x5000);
    for (cause, reason, code, fault) in [
        (End::Exit(7), Reason::Exited, 7, NO_FAULT),
        (End::Fault(record), Reason::Faulted, 0, fault),
    ] {
        let (mut world, [p]) = World::new::<1>();
        fill(&mut world.fixture.root.slots.records, p.process.slot);
        set_alive(&mut world.fixture.root.slots.records, p.process.slot);
        assert_eq!(ends(&mut world, p, cause), Step::NoReturn);
        let expected = Record {
            state: State::Dying,
            reason,
            code,
            fault,
            watches: [NO_REGISTRATION; WATCH_SLOTS],
            progress: Progress {
                phase: Phase::Devices,
            },
            first_child: 1,
            last_child: 2,
            previous_sibling: 3,
            next_sibling: 4,
        };
        assert_eq!(world.fixture.root.slots.records[0], expected);
    }
}

/// Ends P, whose thread is not current and waits for `state`, by a fault. The thread then
/// waits for nothing, is not paused, and cannot be made ready. After the time at which its
/// deadline passes, the deadlines hold none but those that never pass, and its registers
/// are as before the fault.
fn taken(world: &mut World, p: Party, state: WaitKind) {
    assert_eq!(kind(world, p), state);
    let (registers, now) = (world.registers(p), world.now);
    let given = world.fault(p.process, FaultRecord::Undefined);
    assert_eq!((given, kind(world, p)), (Step::NoReturn, WaitKind::None));
    let (woken, _) = world.counts(|f| {
        let (objects, buffer) = (&f.root.objects, &mut f.buffers.buffer);
        scheduler::enqueue(&mut f.queues, &f.ledger, objects, buffer, p.thread, now)
    });
    assert_eq!(woken, Err(SchedulerError::InvalidState));
    world.run(world.root);
    world.now = LATE;
    world.returns();
    let (waits, copies) = (&world.fixture.root.calls.waits, &*world.fixture.waits);
    assert_eq!(waits.limits(copies, p.thread).1, None);
    let first = waits::first_deadline(waits, copies);
    assert!(first.is_none_or(|first| first.deadline == NEVER));
    assert_eq!(world.registers(p), registers);
}

/// A fault takes the thread of P, in the thread slot 2, out of each state in which it is
/// not current. In each queue it stands between the threads 1 and 3 of A and B, which stay
/// in their order. The servers of its call run on their own contexts again.
#[test]
fn a_thread_is_taken_out_of_each_of_its_states() {
    // Ready.
    let (mut world, [_, p, ..]) = World::new::<5>();
    taken(&mut world, p, WaitKind::None);
    assert_eq!(world.ready(), [1, 3, 4, 5]);
    // In a receive.
    let (mut world, [_, p, ..]) = World::new::<5>();
    world.ok(p, CREATE_ENDPOINT, &[handle(0), handle(1), 2]);
    world.starts(p, RECEIVE, &[handle(2), DEADLINE, 3, 4]);
    taken(&mut world, p, WaitKind::Receive);
    let endpoint = object(&world.fixture, p.process.slot, 2);
    assert!(world.fixture.root.calls.ipc.is_quiet(endpoint));
    // In a queued call. The server then receives the calls of A and B, and no other.
    let (mut world, [a, p, b, s, _]) = World::new::<5>();
    world.ok(s, CREATE_ENDPOINT, &[handle(0), handle(1), 2]);
    for (who, message, deadline) in [(a, 1, NEVER), (p, 2, DEADLINE), (b, 3, NEVER)] {
        let send = world.give([s, who], handle(2), 1, 2);
        world.starts(who, CALL, &[send, message, 0, deadline, 0, 0]);
    }
    taken(&mut world, p, WaitKind::Call);
    for message in [1, 3] {
        let received = world.call(s, RECEIVE, &[handle(2), NEVER, 3, 4]);
        assert_eq!((received[0], received[3]), (0, message));
        world.ok(s, REPLY, &[received[1], 0, 0]);
    }
    // In a delivered call. Its server S calls Q, which runs on the context of P for 2
    // ticks. After the fault the reply of Q reaches S, and that of S finds no call.
    let (mut world, [_, p, _, s, q]) = World::new::<5>();
    for (who, server, deadline) in [(p, s, DEADLINE), (s, q, NEVER)] {
        world.ok(server, CREATE_ENDPOINT, &[handle(0), handle(1), 2]);
        let send = world.give([server, who], handle(2), 1, 5);
        world.starts(who, CALL, &[send, 0, 0, deadline, 0, 0]);
        world.ok(server, RECEIVE, &[handle(2), NEVER, 3, 4]);
    }
    world.now += 2;
    taken(&mut world, p, WaitKind::Call);
    let accounts = [p, s, q].map(|who| world.fixture.ledger.account(who.thread));
    let left = accounts.map(|account| (account.remaining, account.source));
    assert_eq!(left, [(1, None), (3, None), (3, None)]);
    world.ok(q, REPLY, &[handle(3), 0, 0]);
    assert_eq!(world.call(s, REPLY, &[handle(3), 0, 0])[0], 7);
    // In a wait for a notification, directly and by its wait set. Of three signals A and B
    // get the first two, and the bits of the third stay.
    for state in [WaitKind::Notification, WaitKind::WaitSet] {
        let (mut world, [a, p, b, _, q]) = World::new::<5>();
        let notification = world.notification(q, 2);
        for who in [a, p, b] {
            world.give([q, who], handle(2), 2, 2);
        }
        world.starts(a, WAIT, &[handle(2), NEVER]);
        if state == WaitKind::WaitSet {
            world.ok(p, WAIT_SET_ADD, &[3, handle(2)]);
            world.starts(p, WAIT_SET_WAIT, &[DEADLINE]);
        } else {
            world.starts(p, WAIT, &[handle(2), DEADLINE]);
        }
        world.starts(b, WAIT, &[handle(2), NEVER]);
        taken(&mut world, p, state);
        for bits in [1, 2, 4] {
            world.ok(q, SIGNAL, &[handle(2), bits]);
        }
        assert_eq!([a, b].map(|who| world.registers(who)[1]), [1, 2]);
        assert_eq!(world.notified(notification), (4, Default::default()));
    }
    // In a sleep that ends between those of A and B.
    let (mut world, [a, p, b, ..]) = World::new::<5>();
    for (who, deadline) in [(a, DEADLINE - 1), (p, DEADLINE), (b, LATE)] {
        world.starts(who, SLEEP, &[deadline]);
    }
    taken(&mut world, p, WaitKind::Sleep);
    assert_eq!(world.ready(), [4, 5, 1, 3]);
    // Paused by a revocation, whose last step then wakes no thread.
    let (mut world, [_, p, _, _, q]) = World::new::<5>();
    world.notification(q, 2);
    world.give([q, p], handle(2), 2, 2);
    world.starts(p, WAIT, &[handle(2), DEADLINE]);
    world.starts(q, REVOKE, &[handle(2)]);
    let waits = &world.fixture.root.calls.waits;
    assert!(waits.limits(world.fixture.waits, p.thread).1.is_some());
    taken(&mut world, p, WaitKind::None);
    world.ok(q, REVOKE, &[handle(2)]);
    assert!(!world.ready().contains(&2));
}

/// ex5: a code of 33 bits is refused, and P stays alive. Each other code ends the current
/// thread after 3 ticks. No thread is current until the next one returns, and a query gives
/// the code and the time. The ticks are charged to P, or to the root when P runs on the
/// context that the root has lent with its call, which goes on.
#[test]
fn ex5_an_exit_ends_the_current_thread_and_charges_its_dispatch() {
    for code in [0, 1, 2, 255, u32::MAX as u64, 3] {
        let (mut world, [p, _]) = World::new::<2>();
        let (root, lent) = (world.root, code == 3);
        if lent {
            world.ok(p, CREATE_ENDPOINT, &[handle(0), handle(1), 2]);
            let send = world.give([p, root], handle(2), 1, 12);
            world.starts(root, CALL, &[send, 0, 0, NEVER, 0, 0]);
            world.ok(p, RECEIVE, &[handle(2), NEVER, 3, 4]);
        }
        world.run(p);
        world.now += 3;
        assert_eq!(world.exit(p, 1 << 32), Err(LifecycleError::InvalidExitCode));
        assert_eq!(seen(&mut world, root, handle(2)), [[0; 4]; 2]);
        assert_eq!(world.exit(p, code), Ok(Step::NoReturn));
        assert!(scheduler::running(&world.fixture.queues).is_none());
        assert_eq!(seen(&mut world, root, handle(2)), [[1, 1, code, 3], [0; 4]]);
        let left = [p, root].map(|who| world.fixture.ledger.account(who.thread).remaining);
        assert_eq!(left, if lent { [6, 5] } else { [3, 8] });
        assert_eq!(kind(&world, root) == WaitKind::Call, lent);
        assert_eq!(world.returns(), Some(2));
    }
}

/// An exit and a fault of the root give the halt and change nothing, whether the
/// fault-injection point is armed or not. The root stays alive, and neither its own
/// registration nor that of P is signalled. No process owns the root, so the position 0
/// stays free.
#[test]
fn the_end_of_the_root_halts_and_writes_nothing() {
    let (mut world, [p]) = World::new::<1>();
    let root = world.root;
    let notifications = [12, 13].map(|slot| world.notification(root, slot));
    let target = world.give([root, p], handle(0), 1, 2);
    let signal = world.give([root, p], handle(13), 1, 3);
    assert_eq!(world.watch(root, [handle(0), handle(12)], 1), Ok(()));
    assert_eq!(world.watch(p, [target, signal], 1), Ok(()));
    let watches = world.fixture.root.slots.records[root.process.slot as usize].watches;
    assert_eq!(watches.map(|watch| watch.bits), [0, 1, 1, 0]);
    for armed in [false, true] {
        world.armed = armed;
        for cause in [End::Exit(0), End::Fault(FaultRecord::Undefined)] {
            let given = world.unchanged(|world| ends(world, root, cause));
            assert_eq!(given, Step::Halt);
        }
    }
    assert_eq!(notifications.map(|n| world.notified(n).0), [0, 0]);
    assert_eq!(seen(&mut world, p, target), [[0; 4]; 2]);
}
