//! The host tests of a process that leaves Alive: the first cause of several, the end of
//! its thread in each of its states, its exit, the end of the root, and the kill by a
//! process of itself and by the server of the killed one.
//!
//! Feature: krepi.kernel.process-lifecycle

use super::faults::seen;
use super::*;
use crate::ledger::Class;
use crate::lifecycle::faults::NO_FAULT;
use crate::lifecycle::records::End;
use crate::scheduler::{self, SchedulerError};
use crate::waits::{self, WaitKind};

/// A deadline of the thread of P, a time at which it has passed, and the deadline of a
/// wait that no test lets expire.
const DEADLINE: u64 = 253;
const LATE: u64 = 254;
const NEVER: u64 = u64::MAX;

/// Ends the process by the cause. A kill is one by the root, of itself or of a child.
fn ends(world: &mut World, who: Party, cause: End) -> Step {
    match cause {
        End::Exit(code) => world.exit(who, code as u64).expect("a code of 32 bits"),
        End::Fault(record) => world.fault(who.process, record),
        End::Kill => {
            // The root has itself in its slot 0 and its child n in its slot 2n + 2.
            let own = handle((2 * who.process.slot as u64 + 2) % 24);
            let given = world.kill(world.root, own);
            given.expect("a handle with CONTROL")
        }
    }
}

/// What the thread of the process waits for.
fn kind(world: &World, who: Party) -> WaitKind {
    let waits = &world.fixture.root.calls.waits;
    waits.waiting(world.fixture.waits, who.thread).kind
}

/// ex4: of an exit, a fault, a kill by Q and the destruction of its owner, which kills it in
/// turn, the first to arrive at P decides what a query gives until P is dead, and the observer
/// Q takes its bits. None of the four changes that or signals again when it comes second. An
/// exit or a fault then changes nothing at all, and its thread does not return either.
#[test]
fn ex4_the_first_cause_to_arrive_decides_and_a_later_one_changes_nothing() {
    let fault = FaultRecord::DataPermission(0x5000);
    let by_kill = [[1, 2, 0, 0], [0; 4]];
    // The destruction of the owner stands without a cause.
    let firsts = [
        (Some(End::Exit(7)), [[1, 1, 7, 0], [0; 4]]),
        (
            Some(End::Fault(fault)),
            [[1, 3, 0, 0], [2, 3, 0x24, 0x5000]],
        ),
        (Some(End::Kill), by_kill),
        (None, by_kill),
    ];
    let breakpoint = End::Fault(FaultRecord::Breakpoint);
    let seconds = [Some(End::Exit(9)), Some(breakpoint), Some(End::Kill), None];
    for (first, second) in firsts
        .map(|first| seconds.map(|second| (first, second)))
        .concat()
    {
        let (mut world, [q]) = World::new::<1>();
        let (root, (first, mut expected)) = (world.root, first);
        let owner = world.spawn(root, 4, [1, 0, 0, 0, 0, 4, 0]);
        let p = world.spawn(owner, 2, [0, 0, 0, 0, 0, 2, 0]);
        let notification = world.notification(q, 2);
        let target = world.give([owner, q], handle(2), 3, 3);
        assert_eq!(world.watch(q, [target, handle(2)], 4), Ok(()));
        // The steps of a kill of P by Q, or of its owner by the root, until P has the state.
        let killed = |world: &mut World, cause: Option<End>, state| {
            let (who, process, victim) = match cause {
                Some(_) => (q, target, p.process),
                None => (root, handle(4), owner.process),
            };
            world.run(who);
            let mut reached = |_: &u32| {
                world.step(who, process, victim);
                world.fixture.root.slots.records[p.process.slot as usize].state == state
            };
            (0..100).find(&mut reached).expect("a step that reaches P");
        };
        match first {
            Some(End::Kill) | None => killed(&mut world, first, State::Dying),
            Some(cause) => {
                world.run(p);
                assert_eq!(ends(&mut world, p, cause), Step::NoReturn);
            }
        }
        assert_eq!(seen(&mut world, q, target), expected);
        assert_eq!(world.ok(q, WAIT, &[handle(2), NEVER]), 4);
        match second {
            Some(End::Kill) | None => {
                killed(&mut world, second, State::Dead);
                expected[0][0] = 2;
            }
            Some(cause) => {
                let given = world.unchanged(|world| ends(world, p, cause));
                assert_eq!(given, Step::NoReturn);
            }
        }
        assert_eq!(seen(&mut world, q, target), expected);
        assert_eq!(world.notified(notification).0, 0);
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
    for (cause, reason, code, fault, step) in [
        (End::Exit(7), Reason::Exited, 7, NO_FAULT, Step::NoReturn),
        (
            End::Fault(record),
            Reason::Faulted,
            0,
            fault,
            Step::NoReturn,
        ),
        (End::Kill, Reason::Killed, 0, NO_FAULT, Step::Again),
    ] {
        let (mut world, [p]) = World::new::<1>();
        fill(&mut world.fixture.root.slots.records, p.process.slot);
        set_alive(&mut world.fixture.root.slots.records, p.process.slot);
        assert_eq!(ends(&mut world, p, cause), step);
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
    let fault = End::Fault(FaultRecord::Undefined);
    taken_by(world, p, (fault, Step::NoReturn), state);
}

/// The same by the cause, which gives the step.
fn taken_by(world: &mut World, p: Party, (cause, step): (End, Step), state: WaitKind) {
    assert_eq!(kind(world, p), state);
    let (registers, now) = (world.registers(p), world.now);
    let given = ends(world, p, cause);
    assert_eq!((given, kind(world, p)), (step, WaitKind::None));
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
/// not current, and so does a kill, which ends it in the same way. In each queue it stands
/// between the threads 1 and 3 of A and B, which stay in their order. The servers of its
/// call run on their own contexts again.
#[test]
fn a_thread_is_taken_out_of_each_of_its_states() {
    // Ready, for a fault and for a kill, whose caller goes on.
    let fault = End::Fault(FaultRecord::Undefined);
    for by in [(fault, Step::NoReturn), (End::Kill, Step::Again)] {
        let (mut world, [_, p, ..]) = World::new::<5>();
        taken_by(&mut world, p, by, WaitKind::None);
        assert_eq!(world.ready(), [1, 3, 4, 5]);
    }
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
/// context that the root has lent with its call, which goes on with that loan.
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
        let source = |world: &World| world.fixture.ledger.account(p.thread).source;
        assert_eq!(source(&world), lent.then_some((root.thread, 1)));
        assert_eq!(world.exit(p, code), Ok(Step::NoReturn));
        assert_eq!(source(&world), lent.then_some((root.thread, 1)));
        assert!(scheduler::running(&world.fixture.queues).is_none());
        assert_eq!(seen(&mut world, root, handle(2)), [[1, 1, code, 3], [0; 4]]);
        let left = [p, root].map(|who| world.fixture.ledger.account(who.thread).remaining);
        assert_eq!(left, if lent { [6, 5] } else { [3, 8] });
        assert_eq!(kind(&world, root) == WaitKind::Call, lent);
        assert_eq!(world.returns(), Some(2));
    }
}

/// An exit, a fault and a kill of the root, by itself or by P, give the halt and change
/// nothing, whether the fault-injection point is armed or not. A kill by P without CONTROL
/// fails at the lookup, which comes first. The root stays alive, and neither its own
/// registration nor that of P is signalled. No process owns the root, so the position 0
/// stays free.
#[test]
fn the_end_of_the_root_halts_and_writes_nothing() {
    let (mut world, [p]) = World::new::<1>();
    let root = world.root;
    let notifications = [12, 13].map(|slot| world.notification(root, slot));
    let target = world.give([root, p], handle(0), 1, 2);
    let signal = world.give([root, p], handle(13), 1, 3);
    let control = world.give([root, p], handle(0), 2, 4);
    assert_eq!(world.watch(root, [handle(0), handle(12)], 1), Ok(()));
    assert_eq!(world.watch(p, [target, signal], 1), Ok(()));
    let watches = world.fixture.root.slots.records[root.process.slot as usize].watches;
    assert_eq!(watches.map(|watch| watch.bits), [0, 1, 1, 0]);
    for armed in [false, true] {
        world.armed = armed;
        let fault = End::Fault(FaultRecord::Undefined);
        for cause in [End::Exit(0), fault, End::Kill] {
            let given = world.unchanged(|world| ends(world, root, cause));
            assert_eq!(given, Step::Halt);
        }
        assert_eq!(world.unchanged(|w| w.kill(p, control)), Ok(Step::Halt));
        assert_eq!(world.kill(p, target), Err(LifecycleError::PermissionDenied));
    }
    assert_eq!(notifications.map(|n| world.notified(n).0), [0, 0]);
    assert_eq!(seen(&mut world, p, target), [[0; 4]; 2]);
}

/// P, the current thread, kills its own process, for which it has CONTROL. The kill has no
/// result, and no thread is current until the next one returns. P stands at the first phase
/// of its destruction, which the next step makes.
#[test]
fn a_kill_of_the_own_process_gives_no_result() {
    let (mut world, [p, _]) = World::new::<2>();
    let root = world.root;
    world.run(p);
    world.now += 3;
    assert_eq!(world.kill(p, handle(0)), Ok(Step::NoReturn));
    assert!(scheduler::running(&world.fixture.queues).is_none());
    assert_eq!(seen(&mut world, root, handle(2)), [[1, 2, 0, 3], [0; 4]]);
    assert_eq!(world.phase(p.process), Phase::Devices);
    assert_eq!(world.returns(), Some(2));
    assert_eq!(world.destroy(p.process), Ok(Step::Again));
    assert_eq!(world.phase(p.process), Phase::Endpoints(0));
}

/// Q serves the call of P and kills it after 4 ticks on the context that P has lent. P is
/// charged for them, and Q goes on at once on its own context, which pays for the 2 ticks
/// after the kill. Its reply finds no call.
#[test]
fn the_kill_of_a_caller_takes_its_context_from_the_killer() {
    let (mut world, [p, q]) = World::new::<2>();
    let root = world.root;
    world.ok(q, CREATE_ENDPOINT, &[handle(0), handle(1), 2]);
    let send = world.give([q, p], handle(2), 1, 12);
    world.starts(p, CALL, &[send, 0, 0, NEVER, 0, 0]);
    world.ok(q, RECEIVE, &[handle(2), NEVER, 3, 4]);
    let control = world.give([root, q], handle(2), 2, 5);
    let left = |world: &World| {
        let accounts = [p, q].map(|who| world.fixture.ledger.account(who.thread));
        accounts.map(|account| (account.remaining, account.source))
    };
    world.run(q);
    assert_eq!(left(&world), [(6, None), (6, Some((p.thread, 1)))]);
    world.now += 4;
    assert_eq!(world.kill(q, control), Ok(Step::Again));
    assert_eq!(left(&world), [(2, None), (6, None)]);
    let running = scheduler::running(&world.fixture.queues).expect("a dispatch");
    assert_eq!(running.thread, q.thread);
    assert!(world.fixture.queues.ready(Class::Control).1);
    world.now += 2;
    world.run(root);
    assert_eq!(left(&world), [(2, None), (4, None)]);
    assert_eq!(world.call(q, REPLY, &[handle(3), 0, 0])[0], 7);
}

/// Q, a server that did not create P, kills P to the end after 2 ticks on the context that P has
/// lent, which P pays, as Q does the 3 after them. Each context is then its owner's again. The
/// root, which created both, reaps P and has every tick of each class that it had before P. Q
/// has those that it had, and the call that it served is gone.
#[test]
fn a_caller_that_its_server_has_killed_returns_its_holdings_to_its_creator() {
    let (mut world, [q]) = World::new::<1>();
    let root = world.root;
    let p = world.spawn(root, 4, [0, 0, 0, 0, 0, 4, 3]);
    world.ok(q, CREATE_ENDPOINT, &[handle(0), handle(1), 2]);
    let send = world.give([q, p], handle(2), 1, 12);
    world.starts(p, CALL, &[send, 0, 0, NEVER, 0, 0]);
    world.ok(q, RECEIVE, &[handle(2), NEVER, 3, 4]);
    let control = world.give([root, q], handle(4), 2, 5);
    // The holdings by class, the ticks left in the own context and the source of each.
    let contexts = |world: &World| {
        let ledger = &world.fixture.ledger;
        let held = ledger.admitted().0;
        [root, q, p].map(|who| {
            let held = held[who.thread.slot as usize].2;
            let account = ledger.account(who.thread);
            let held = [held.control, held.interactive, held.background];
            (held, account.remaining, account.source)
        })
    };
    let (own, kept) = ([6, 47, 25], [10, 0, 0]);
    world.run(q);
    let lent = (kept, 10, Some((p.thread, 1)));
    assert_eq!(
        contexts(&world),
        [(own, 6, None), lent, ([4, 3, 0], 4, None)]
    );
    world.now += 2;
    assert_eq!(world.step(q, control, p.process), Step::Again);
    let ended = [(own, 6, None), (kept, 10, None), ([4, 3, 0], 2, None)];
    assert_eq!(contexts(&world), ended);
    world.now += 3;
    world.kills(q, control, p.process);
    world.run(root);
    let dead = [(own, 6, None), (kept, 7, None), ([4, 3, 0], 2, None)];
    assert_eq!(contexts(&world), dead);
    assert_eq!(world.reap(root, handle(4)), Ok(()));
    let reaped = [([10, 50, 25], 10, None), (kept, 7, None), ([0; 3], 0, None)];
    assert_eq!(contexts(&world), reaped);
    let replied = world.call(q, REPLY, &[handle(3), 0, 0]);
    assert_eq!(replied[0], CODES.stale_reference);
}
