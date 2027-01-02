//! The host tests of the operations on processes, of the user faults and of the refused
//! contexts through the dispatch: the registers of each call, the plans and the executions of
//! a kill, the calls without a result, and the thread that returns after the end of another.
//!
//! Feature: krepi.kernel.process-lifecycle
//! Feature: krepi.kernel.dispatch

use super::*;
use crate::dispatch::Event;
use crate::scheduler;
use crate::waits::{self, WaitKind};

/// A time that does not come.
const NEVER: u64 = u64::MAX;

/// The codes of the statuses, beside those of [`CODES`].
const PERMISSION_DENIED: u64 = 1;
const INVALID_HANDLE: u64 = 2;
const INVALID_ARGUMENT: u64 = 3;
const NO_CAPACITY: u64 = 6;
const INVALID_STATE: u64 = 7;
const OBJECT_GONE: u64 = 8;
const OVERFLOW: u64 = 9;
const WRONG_TYPE: u64 = 10;
const REVOKED: u64 = 15;

/// An interrupt before a return, after which the same thread returns or another one.
const PENDING: Event = Event::Pending { interrupt: None };

/// The shares of a process that has the ticks of the class control alone.
const fn leaf(ticks: u64) -> [u64; 7] {
    [0, 0, 0, 0, 0, ticks, 0]
}

/// Makes the call as a program does, which executes the `SVC` again while the call is to be
/// made again, and gives its results with the number of the executions. Each but the last
/// leaves the registers and moves `elr` back to the `SVC`. Where one has changed what is in
/// use, the list of the plans gets an entry of its own with that.
fn completes(world: &mut World, who: Party, number: u64, arguments: &[u64]) -> ([u64; 6], usize) {
    world.run(who);
    let slot = who.thread.slot;
    let elr = world.context(slot).elr;
    let mut next = world.svc(slot, number, arguments);
    let called = [arguments, &[0; 6][arguments.len()..], &[0, 1, number]].concat();
    for executions in 1..1000 {
        let uses = world.uses();
        if world.ran.last().is_none_or(|(.., before)| *before != uses) {
            world.ran.push(("then", 0, uses));
        }
        assert_eq!(next, Some(slot), "{number:#x}");
        let context = world.context(slot);
        if context.elr == elr {
            return (world.registers(who), executions);
        }
        assert_eq!((&context.x[..9], context.elr), (&called[..], elr - 4));
        context.elr = elr;
        next = world.enter(SVC);
    }
    panic!("no end")
}

/// What the two queries of the process give in `x1` to `x4`.
fn queried(world: &mut World, who: Party, process: u64) -> [[u64; 4]; 2] {
    [0, 1].map(|selector| {
        let [status, values @ .., last] = world.call(who, QUERY, &[process, selector]);
        assert_eq!((status, last), (0, 0));
        values
    })
}

/// Each of the five operations gives `OK` with its results and zeros, and the exit, which has
/// none, writes nothing. P runs for 3 ticks until its exit. Its code and the bits of the watch
/// arrive whole, and a watch that comes after the exit signals at once. The reap charges the
/// root for the 2 ticks that it has run.
#[test]
fn each_operation_gives_its_results_in_the_registers() {
    for code in [0, 1, 2, 255, 0xffff_ffff] {
        let (mut world, [_, p]) = World::new::<2>();
        let (root, own, bits) = (world.root, handle(4), 1 << 63 | 1);
        let notification = world.notification(root, 20);
        assert_eq!(world.call(root, WATCH, &[own, handle(20), bits]), [0; 6]);
        assert_eq!(queried(&mut world, root, own), [[0; 4]; 2]);
        world.run(p);
        world.now += 3;
        let next = world.svc(p.thread.slot, EXIT, &[code]);
        assert_eq!(next, Some(root.thread.slot));
        assert_eq!(world.registers(p), [code, 0, 0, 0, 0, 0]);
        assert_eq!(world.notified(notification).0, bits);
        assert_eq!(world.call(root, WATCH, &[own, handle(20), 6]), [0; 6]);
        assert_eq!(world.notified(notification).0, bits | 6);
        assert_eq!(queried(&mut world, root, own), [[1, 1, code, 3], [0; 4]]);
        assert_eq!(completes(&mut world, root, KILL, &[own]).0, [0; 6]);
        assert_eq!(queried(&mut world, root, own), [[2, 1, code, 3], [0; 4]]);
        assert_eq!(completes(&mut world, root, KILL, &[own]), ([0; 6], 1));
        assert_eq!(queried(&mut world, root, handle(0))[0], [0; 4]);
        world.now += 2;
        assert_eq!(world.call(root, REAP, &[own]), [0; 6]);
        assert_eq!(queried(&mut world, root, handle(0))[0], [0, 0, 0, 2]);
    }
}

/// Makes the calls of the process, each of which gives its status with 0 in the other result
/// registers. None changes a record, another register or anything else of the state.
fn refuses(world: &mut World, who: Party, calls: &[(u64, &[u64], u64)]) {
    world.run(who);
    let (slot, records) = (who.thread.slot, world.fixture.records());
    for (number, arguments, status) in calls {
        world.load(slot, *number, arguments);
        let mut state = world.fixture.state();
        state.contexts[slot as usize].0[..6].copy_from_slice(&[*status, 0, 0, 0, 0, 0]);
        assert_eq!(world.enter(SVC), Some(slot), "{number:#x}");
        assert_eq!(world.fixture.state(), state, "{number:#x} {arguments:x?}");
        assert!(world.fixture.records() == records, "{number:#x}");
    }
}

/// Every refusal of the contract that a program gets, by the operation: first the form of each
/// argument with the values next to its limit, whatever the handle is, then the handle, and then
/// the state.
#[test]
fn each_refusal_has_its_status_and_changes_nothing() {
    let (mut world, [q, _, _]) = World::new::<3>();
    let root = world.root;
    // Q has P with OBSERVE, with CONTROL and with both, a notification of its own, and one
    // without SIGNAL and one that is gone. R, in its slot 9, is gone as well.
    world.notification(root, 20);
    let signal = world.ok(q, CREATE_NOTIFICATION, &[handle(0), 2]);
    let mut slot = 3;
    let mut given = |source, rights| {
        slot += 1;
        world.give([root, q], handle(source), rights, slot)
    };
    let [see, control, both] = [1, 2, 3].map(|rights| given(4, rights));
    let (mute, lost, gone) = (given(20, 2), given(20, 3), given(6, 3));
    world.stale(q, 8);
    world.removes(handle(6));
    // A slot without a capability, the one beyond the table, and another generation of a slot.
    let (empty, beyond, old, thread) = (handle(10), handle(32), 2 << 16 | 4, handle(1));
    for (handle, status) in [
        (empty, INVALID_HANDLE),
        (beyond, INVALID_HANDLE),
        (old, INVALID_HANDLE),
        (thread, WRONG_TYPE),
        (gone, OBJECT_GONE),
    ] {
        let calls: [(u64, &[u64], u64); 4] = [
            (KILL, &[handle], status),
            (QUERY, &[handle, 0], status),
            (REAP, &[handle], status),
            (WATCH, &[handle, signal, 1], status),
        ];
        refuses(&mut world, q, &calls);
    }
    let calls: [(u64, &[u64], u64); 27] = [
        (EXIT, &[1 << 32], INVALID_ARGUMENT),
        (EXIT, &[NEVER], INVALID_ARGUMENT),
        (EXIT, &[0, 1], INVALID_ARGUMENT),
        (KILL, &[empty, 1], INVALID_ARGUMENT),
        (QUERY, &[empty, 2], INVALID_ARGUMENT),
        (QUERY, &[see, 1 << 63], INVALID_ARGUMENT),
        (QUERY, &[see, 0, 1], INVALID_ARGUMENT),
        (REAP, &[empty, 1], INVALID_ARGUMENT),
        (WATCH, &[empty, empty, 0], INVALID_ARGUMENT),
        (WATCH, &[see, signal, 1, 1], INVALID_ARGUMENT),
        (KILL, &[0], INVALID_HANDLE),
        (KILL, &[see], PERMISSION_DENIED),
        (QUERY, &[control, 0], PERMISSION_DENIED),
        (QUERY, &[control, 1], PERMISSION_DENIED),
        (REAP, &[see], PERMISSION_DENIED),
        // Another than the owner, whose process is alive.
        (REAP, &[both], PERMISSION_DENIED),
        (WATCH, &[control, signal, 1], PERMISSION_DENIED),
        // The second handle alone; and both, where the resolution of a handle comes before the
        // rights, and that of the process first.
        (WATCH, &[see, empty, 1], INVALID_HANDLE),
        (WATCH, &[see, beyond, 1], INVALID_HANDLE),
        (WATCH, &[see, old, 1], INVALID_HANDLE),
        (WATCH, &[see, see, 1], WRONG_TYPE),
        (WATCH, &[see, lost, 1], OBJECT_GONE),
        (WATCH, &[see, mute, 1], PERMISSION_DENIED),
        (WATCH, &[gone, beyond, 1], OBJECT_GONE),
        (WATCH, &[control, lost, 1], OBJECT_GONE),
        (WATCH, &[thread, empty, 1], WRONG_TYPE),
        (WATCH, &[control, see, 1], WRONG_TYPE),
    ];
    refuses(&mut world, q, &calls);
    // Three positions are for every process, and one is for the owner alone.
    for slot in 21..25 {
        world.notification(root, slot);
    }
    for slot in 21..24 {
        let signal = world.give([root, q], handle(slot), 1, slot);
        world.ok(q, WATCH, &[see, signal, 1]);
    }
    refuses(&mut world, q, &[(WATCH, &[see, signal, 1], NO_CAPACITY)]);
    world.ok(root, WATCH, &[handle(4), handle(20), 1]);
    let calls: [(u64, &[u64], u64); 3] = [
        (WATCH, &[handle(4), handle(24), 1], NO_CAPACITY),
        (REAP, &[handle(0)], PERMISSION_DENIED),
        (REAP, &[handle(4)], INVALID_STATE),
    ];
    refuses(&mut world, root, &calls);
    world.starts(root, KILL, &[handle(4)]);
    refuses(&mut world, root, &calls[2..]);
}

/// A watch gives one status for either of its two handles, and a query of the process tells of
/// which it is. Each is broken alone, by a right, by the end of its object and by a revocation.
#[test]
fn a_query_tells_which_handle_of_a_watch_is_refused() {
    for status in [PERMISSION_DENIED, OBJECT_GONE, REVOKED] {
        for broken in [0, 1] {
            let (mut world, [q, _]) = World::new::<2>();
            let (root, sources) = (world.root, [handle(4), handle(20)]);
            world.notification(root, 20);
            let [process, notification] = [0, 1].map(|place| {
                // OBSERVE and SIGNAL, which a watch needs, or CONTROL and WAIT.
                let weak = status == PERMISSION_DENIED && place == broken;
                let rights = if weak { 2 } else { 1 };
                world.give([root, q], sources[place], rights, 4 + place as u64)
            });
            match (status, broken) {
                (OBJECT_GONE, 0) => world.removes(sources[0]),
                (OBJECT_GONE, _) => world.stale(q, 5),
                (REVOKED, _) => world.starts(root, REVOKE, &[sources[broken]]),
                _ => {}
            }
            let watch = [process, notification, 1];
            refuses(&mut world, q, &[(WATCH, &watch, status)]);
            if broken == 0 {
                refuses(&mut world, q, &[(QUERY, &[process, 0], status)]);
            } else {
                assert_eq!(queried(&mut world, q, process), [[0; 4]; 2]);
            }
        }
    }
}

/// A watch that comes after the end of P wakes W, of a class above that of its caller Q, whose
/// budget of the period is spent. At the last tick of the period Q goes on, with no charge of its
/// dispatch. At the first tick of the next one W has its budget again and returns at once.
#[test]
fn a_late_watch_is_made_at_the_time_of_its_call() {
    for (starts, now, goes_on) in [(298, 299, true), (300, 300, false)] {
        let (mut world, [w, _]) = World::new::<2>();
        let root = world.root;
        let q = world.spawn(root, 6, [0, 0, 0, 0, 0, 0, 9]);
        world.notification(root, 20);
        let waits = world.give([root, w], handle(20), 2, 5);
        let [sees, signals] = [4, 20].map(|slot| world.give([root, q], handle(slot), 1, slot));
        world.starts(root, KILL, &[handle(4)]);
        world.run(w);
        world.now += 6;
        world.svc(w.thread.slot, WAIT, &[waits, NEVER]);
        world.starts(root, SLEEP, &[1000]);
        world.starts(q, SLEEP, &[starts]);
        world.now = starts;
        assert_eq!(world.returns(), Some(q.thread.slot));
        world.now = now;
        let next = world.svc(q.thread.slot, WATCH, &[sees, signals, 4]);
        assert_eq!(next, Some([w, q][goes_on as usize].thread.slot), "{now}");
        if goes_on {
            assert_eq!(queried(&mut world, q, handle(0))[0], [0; 4]);
        }
    }
}

/// The ASID of each process slot.
fn asids(world: &World) -> [Option<u16>; PROCESSES] {
    let root = &world.fixture.root;
    let plan = |space| root.asids.release_plan(&space).expect("a held ASID");
    root.slots
        .spaces
        .map(|space| space.map(|space| plan(space).asid()))
}

/// The root kills P, whose child W holds two pages and P itself one, so that the caller, the
/// target and the process at work are three, none of them in the slot 0. The board gets each
/// plan once, for the process at work: the ASID, the tables, the frames. The frames are free
/// before the ASID is, and that before the reap; the next child then has the slots and the
/// ASID of P. Each pair that changes its place changes this list.
#[test]
fn a_kill_goes_through_its_plans_and_executions_to_its_result() {
    let (mut world, [_]) = World::new::<1>();
    let root = world.root;
    let p = world.spawn(root, 4, [1, 0, 0, 3, 0, 4, 0]);
    let w = world.spawn(p, 2, [0, 0, 0, 2, 0, 2, 0]);
    for (who, pages) in [(p, 1), (w, 2)] {
        let start = world.ok(who, RESERVE, &[0, pages]);
        world.ok(who, COMMIT_PAGES, &[start, pages]);
    }
    let held = asids(&world)[p.process.slot as usize];
    let [own, below] = [p, w].map(|who| world.frames_of(who.process.slot));
    world.ran.clear();
    let given = completes(&mut world, root, KILL, &[handle(4)]);
    // Of each of the two phase 0, one step of the grants, of the three scans and of each four
    // slots of the table, and six for 6a to 6d; the death of W, its reap, and that of P.
    assert_eq!(given, ([0; 6], 2 * (1 + 1 + 3 + 8 + 5) + 3));
    assert_eq!(queried(&mut world, root, handle(4)), [[2, 2, 0, 0], [0; 4]]);
    assert_eq!(world.call(root, REAP, &[handle(4)]), [0; 6]);
    assert_eq!(world.uses(), [2, 0, 2]);
    let [p, w] = [p, w].map(|who| who.process.slot as u64);
    assert_eq!((p, w, own.len(), below.len()), (1, 2, 1, 2));
    let expected = [
        ("then", 0, [4, 3, 4]),
        ("release", p, [4, 3, 4]),
        ("reset", p, [4, 3, 4]),
        ("zero", own[0], [4, 3, 4]),
        ("then", 0, [4, 2, 4]),
        ("then", 0, [4, 2, 3]),
        ("release", w, [4, 2, 3]),
        ("reset", w, [4, 2, 3]),
        ("zero", below[0], [4, 2, 3]),
        ("zero", below[1], [4, 1, 3]),
        ("then", 0, [4, 0, 3]),
        ("then", 0, [4, 0, 2]),
        ("then", 0, [3, 0, 2]),
    ];
    assert_eq!(world.ran, expected);
    for slot in [4, 5] {
        world.ok(root, CLOSE, &[handle(slot)]);
    }
    let next = world.spawn(root, 4, leaf(4));
    assert_eq!((next.process.slot as u64, next.process.generation), (p, 2));
    assert_eq!(asids(&world)[next.process.slot as usize], held);
}

/// The dispatch of Q ends between two executions of its kill of P, at one without a plan and at
/// one with a plan, which is composed at the time of the call: before its deadline Q returns, and
/// at it another thread. The kill goes on from there. Once its capability is revoked, a kill by
/// Q has the error of its handle, and P stays where it is until the root goes on.
#[test]
fn a_kill_stops_between_two_steps() {
    for (phase, next) in [
        (Phase::Devices, Phase::Endpoints(0)),
        (Phase::Asid(false), Phase::Tables(false)),
    ] {
        for stops in [false, true] {
            let (mut world, []) = World::new::<0>();
            let root = world.root;
            let spawned = [(2, 1), (4, 12), (6, 1)];
            let [_, q, p] = spawned.map(|(slot, ticks)| world.spawn(root, slot, leaf(ticks)));
            let slot = q.thread.slot;
            let control = world.give([root, q], handle(6), 2, 5);
            world.run(q);
            while world.phase(p.process) != phase {
                assert_eq!(world.svc(slot, KILL, &[control]), Some(slot));
            }
            let running = scheduler::running(&world.fixture.queues).expect("a dispatch");
            world.now = running.deadline - !stops as u64;
            let returned = world.svc(slot, KILL, &[control]);
            assert_eq!(returned == Some(slot), !stops);
            assert_eq!(world.phase(p.process), next);
            assert_eq!(world.registers(q), [control, 0, 0, 0, 0, 0]);
            if stops {
                assert_eq!(completes(&mut world, q, KILL, &[control]).0, [0; 6]);
                continue;
            }
            assert_eq!(completes(&mut world, root, REVOKE, &[handle(6)]).0, [0; 6]);
            refuses(&mut world, q, &[(KILL, &[control], INVALID_HANDLE)]);
            assert_eq!(completes(&mut world, root, KILL, &[handle(6)]).0, [0; 6]);
        }
    }
}

/// The root kills P, which sleeps, in the transition at the deadline of that sleep, and one tick
/// before. At the deadline the sleep ends first, with its result, and the kill takes a ready
/// thread; before it the kill ends the sleep, without one. Nothing else tells the two apart: the
/// deadlines have A alone, which sleeps for a tick longer, and the run queue B. No result comes
/// later, when that time has passed and when P is dead.
#[test]
fn a_sleep_that_ends_at_the_time_of_a_kill_ends_before_it() {
    const DEADLINE: u64 = 253;
    for (now, result) in [(DEADLINE, 0), (DEADLINE - 1, DEADLINE)] {
        let (mut world, [a, p, b]) = World::new::<3>();
        let (root, slot) = (world.root, world.root.thread.slot);
        for (who, deadline) in [(a, DEADLINE + 1), (p, DEADLINE)] {
            world.starts(who, SLEEP, &[deadline]);
        }
        // What P waits for, the first deadline, the ready threads and the registers of P.
        let left = |world: &World| {
            let (waits, copies) = (&world.fixture.root.calls.waits, &*world.fixture.waits);
            let first = waits::first_deadline(waits, copies);
            let first = first.map(|first| (first.thread, first.deadline));
            let kind = waits.waiting(copies, p.thread).kind;
            (kind, first, world.ready(), world.registers(p))
        };
        let (none, written) = (WaitKind::None, [result, 0, 0, 0, 0, 0]);
        world.run(root);
        world.now = now;
        assert_eq!(world.svc(slot, KILL, &[handle(4)]), Some(slot));
        let (first, ready) = (Some((a.thread, DEADLINE + 1)), [b.thread.slot].to_vec());
        assert_eq!(left(&world), (none, first, ready, written), "{now}");
        assert_eq!(world.phase(p.process), Phase::Devices);
        world.now = DEADLINE + 1;
        assert_eq!(world.returns(), Some(slot));
        let ready = [b, a].map(|who| who.thread.slot).to_vec();
        assert_eq!(left(&world), (none, None, ready.clone(), written), "{now}");
        assert_eq!(completes(&mut world, root, KILL, &[handle(4)]).0, [0; 6]);
        assert_eq!(left(&world), (none, None, ready, written), "{now}");
        assert_eq!(queried(&mut world, root, handle(4)), [[2, 2, 0, 0], [0; 4]]);
    }
}

/// A call without a result writes no register, and its thread returns no more: an exit, a kill
/// of the own process, and one of the owner, whose descent comes to the caller. C, the child of
/// P, has run for 3 ticks, which the record of its end holds. Q observes it.
#[test]
fn a_call_that_ends_its_caller_writes_nothing_and_does_not_return() {
    for (number, source, reason, code) in [(EXIT, 7, 1, 7), (KILL, 0, 2, 0), (KILL, 4, 2, 0)] {
        let (mut world, [q]) = World::new::<1>();
        let root = world.root;
        let p = world.spawn(root, 4, [1, 0, 0, 0, 0, 8, 0]);
        let c = world.spawn(p, 2, leaf(5));
        let observe = world.give([p, q], handle(2), 1, 5);
        let argument = match (number, source) {
            (KILL, 0) => handle(0),
            (KILL, _) => world.give([root, c], handle(source), 2, 5),
            _ => source,
        };
        let slot = c.thread.slot;
        world.run(c);
        world.now += 3;
        let elr = world.context(slot).elr;
        while world.svc(slot, number, &[argument]) == Some(slot) {
            world.context(slot).elr = elr;
        }
        assert_eq!(world.registers(c), [argument, 0, 0, 0, 0, 0]);
        assert_eq!(world.context(slot).elr, elr);
        let ended = [[1, reason, code, 3], [0; 4]];
        assert_eq!(queried(&mut world, q, observe), ended);
        for _ in 0..4 {
            let next = world.returns().expect("a thread");
            assert_ne!(next, slot);
            world.svc(next, YIELD, &[]);
        }
        assert_eq!(completes(&mut world, root, KILL, &[handle(4)]).0, [0; 6]);
    }
}

/// A user fault of each class ends its process alone, with the record of its cause, in a
/// transition that has the address of the access: the eleven cases of the contract, `EC` 0x26
/// among them, which QEMU never gives, a trapped `WFI`, a floating-point exception, and a
/// trap of a floating-point instruction, which no thread can cause. P has run for 3 ticks. The
/// root gets the bits of its watch in the same transition, and Q returns and goes on.
#[test]
fn a_user_fault_ends_its_process_and_no_other() {
    const AT: u64 = 0x40_2000_1006;
    for (class, syndrome, record) in [
        (0x24, 0x07, [1, 3, 0x24, AT]),
        (0x24, 0x4f, [2, 3, 0x24, AT]),
        (0x20, 0x07, [3, 3, 0x20, AT]),
        (0x20, 0x0f, [4, 3, 0x20, AT]),
        (0x22, 0, [5, 3, 0x22, AT]),
        (0x26, 0, [5, 1, 0x26, 0]),
        (0x00, 0, [6, 1, 0, 0]),
        (0x18, 0x30_e41b, [7, 1, 0x18, 0]),
        (0x01, 0, [7, 1, 0x01, 0]),
        (0x3c, 0x76, [8, 1, 0x3c, 0]),
        (0x32, 0x22, [9, 1, 0x32, 0]),
        (0x07, 0, [9, 1, 0x07, 0]),
        (0x2c, 0, [9, 1, 0x2c, 0]),
    ] {
        let (mut world, [q, p]) = World::new::<2>();
        let root = world.root;
        world.notification(root, 20);
        world.ok(root, WATCH, &[handle(4), handle(20), 4]);
        world.starts(root, WAIT, &[handle(20), NEVER]);
        world.run(p);
        world.now += 3;
        let before = world.fixture.state().contexts;
        let next = world.enter(synchronous(class, syndrome, AT));
        assert_eq!(next, Some(q.thread.slot), "{class:#x}");
        let after = world.fixture.state().contexts;
        let [p, q] = [p, q].map(|who| who.thread.slot as usize);
        assert_eq!([&after[p], &after[q]], [&before[p], &before[q]]);
        assert_eq!(world.registers(root), [0, 4, 0, 0, 0, 0]);
        assert_eq!(queried(&mut world, root, handle(4)), [[1, 3, 0, 3], record]);
        assert_eq!(queried(&mut world, root, handle(2)), [[0; 4]; 2]);
    }
}

/// A saved context that `validate` refuses, for its SP, its PC or its processor state, ends its
/// process with the cause `Other` and nothing more, and the next thread returns in the same
/// transition: the root after those of all thirteen other processes, the first of which has run
/// for a tick. With the root asleep the CPU waits, and that first one makes a call, as a program
/// that has moved its SP can: the call takes effect, and its result is not written. The refused
/// context of the root gives the halt.
#[test]
fn a_refused_context_ends_its_process_and_the_next_thread_returns() {
    for sleeps in [false, true] {
        let (mut world, []) = World::with([14, 15, 8, 8, 1, 32, 3, 1, 1, 0, 0, 0]);
        let root = world.root;
        let ticks = [2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1];
        let all = ticks.map(|ticks| world.spawn(root, 2 * world.uses()[0], leaf(ticks)));
        if sleeps {
            world.starts(root, SLEEP, &[300]);
        }
        world.run(all[0]);
        for (place, who) in all.iter().enumerate() {
            let context = world.context(who.thread.slot);
            *[&mut context.sp, &mut context.elr, &mut context.spsr][place % 3] = 0x1000;
        }
        world.now += 1;
        world.load(all[0].thread.slot, CLOSE, &[handle(1)]);
        let next = (!sleeps).then_some(root.thread.slot);
        assert_eq!(world.enter([PENDING, SVC][sleeps as usize]), next);
        assert_eq!(world.registers(all[0]), [handle(1), 0, 0, 0, 0, 0]);
        assert_eq!(world.is_empty(all[0].process.slot, 1), sleeps);
        let phases = all.map(|who| world.phase(who.process));
        assert_eq!(phases, [Phase::Devices; 13]);
        if sleeps {
            world.now = 300;
        }
        for place in 0..13 {
            let ended = [[1, 3, 0, (place == 0) as u64], [9, 0, 0, 0]];
            let given = queried(&mut world, root, handle(2 * place + 2));
            assert_eq!(given, ended, "{place}");
        }
        world.context(root.thread.slot).elr = 0x1000;
        world.unchanged(|world| assert!(world.halts(PENDING)));
    }
}

/// No registration has bits of 0, whose signal fails: the test writes them. So the end of P for
/// its refused context fails after its first write-back, and the system halts although the root
/// is ready.
#[test]
fn a_refused_context_whose_end_fails_halts() {
    let (mut world, [_, p]) = World::new::<2>();
    world.notification(world.root, 20);
    world.ok(world.root, WATCH, &[handle(4), handle(20), 1]);
    world.run(p);
    world.fixture.root.slots.records[p.process.slot as usize].watches[0].bits = 0;
    world.context(p.thread.slot).sp = 8;
    assert!(world.halts(PENDING));
}

/// P runs although it is dying. The end of a process takes its thread out of scheduling, so
/// no dying process has a dispatch: the test writes this state. The exit and the fault of
/// such a thread change nothing, and the system halts in the place of their return. Its
/// refused context comes back in each round of a return, and the system halts at the bound
/// of the rounds.
#[test]
fn a_thread_with_a_dispatch_after_its_end_halts() {
    let (mut world, [_, p]) = World::new::<2>();
    world.run(p);
    set_dying(&mut world.fixture.root.slots.records, p.process.slot);
    world.load(p.thread.slot, EXIT, &[0]);
    for event in [SVC, synchronous(0x3c, 0, 0)] {
        world.unchanged(|world| assert!(world.halts(event), "{event:?}"));
    }
    world.context(p.thread.slot).elr = 2;
    world.unchanged(|world| assert!(world.halts(PENDING)));
}

/// The end of the root halts the system and changes nothing: its exit, its kill by itself and by
/// P, which has CONTROL, and its fault. What comes before the state is checked first.
#[test]
fn the_end_of_the_root_halts() {
    let (mut world, [_, p]) = World::new::<2>();
    let root = world.root;
    let [see, control] =
        [(1, 5), (2, 6)].map(|(rights, slot)| world.give([root, p], handle(0), rights, slot));
    refuses(&mut world, root, &[(EXIT, &[1 << 32], INVALID_ARGUMENT)]);
    refuses(&mut world, p, &[(KILL, &[see], PERMISSION_DENIED)]);
    for (who, number, argument) in [(root, EXIT, 0), (root, KILL, handle(0)), (p, KILL, control)] {
        world.run(who);
        world.load(who.thread.slot, number, &[argument]);
        world.unchanged(|world| assert!(world.halts(SVC), "{number:#x}"));
    }
    world.run(root);
    world.unchanged(|world| assert!(world.halts(synchronous(0x3c, 2, 0))));
}

/// A call to an endpoint of the root, whose bound thread was that of P, ends at once: once P is
/// dead, and when the next child has its slots. The thread of that child gets no call and may
/// not receive on the endpoint, which stays.
#[test]
fn a_call_to_the_slot_of_a_dead_server_ends_at_once() {
    let (mut world, [q, p]) = World::new::<2>();
    let root = world.root;
    world.ok(root, CREATE_ENDPOINT, &[handle(0), handle(5), 20]);
    let send = world.give([root, q], handle(20), 1, 5);
    let call = (CALL, &[send, 1, 2, NEVER, 0, 0][..], CODES.peer_closed);
    assert_eq!(completes(&mut world, root, KILL, &[handle(4)]).0, [0; 6]);
    refuses(&mut world, q, &[call]);
    world.ok(root, REAP, &[handle(4)]);
    for slot in [4, 5] {
        world.ok(root, CLOSE, &[handle(slot)]);
    }
    let next = world.spawn(root, 4, leaf(6));
    let slots = [p, next].map(|who| (who.process.slot, who.thread.slot));
    assert_eq!(slots[0], slots[1]);
    refuses(&mut world, q, &[call]);
    let receive = world.give([root, next], handle(20), 2, 5);
    let call = (RECEIVE, &[receive, NEVER, 6, 7][..], PERMISSION_DENIED);
    refuses(&mut world, next, &[call]);
    assert_eq!(world.fixture.state().counts[2].allocated, 1);
}

/// Every process slot, every thread slot and every ASID is in use, and with them the quota of
/// the root, so a creation is refused. So it is when another child is dead. After the reap it
/// passes, and the new child has the slot and the ASID of that one; one more is refused.
#[test]
fn a_reap_in_a_full_kernel_makes_room_for_one_process() {
    let (mut world, _) = World::new::<8>();
    let root = world.root;
    let [_, p, _] = [20, 22, 24].map(|slot| world.spawn(root, slot, leaf(1)));
    let (full, [processes, threads, ..]) = (asids(&world), world.fixture.state().counts);
    assert_eq!([processes.free, threads.free], [0, 0]);
    assert_eq!(world.uses(), [12, 0, 12]);
    let begin = [handle(0), 26 | 27 << 16, 0, 0, 1];
    let refused = [(SPAWN_BEGIN, &begin[..], OVERFLOW)];
    refuses(&mut world, root, &refused);
    assert_eq!(completes(&mut world, root, KILL, &[handle(22)]).0, [0; 6]);
    assert_eq!(world.uses(), [12, 0, 11]);
    refuses(&mut world, root, &refused);
    world.ok(root, REAP, &[handle(22)]);
    let next = world.spawn(root, 28, leaf(1)).process;
    assert_eq!((next.slot, next.generation), (p.process.slot, 2));
    assert_eq!(asids(&world), full);
    refuses(&mut world, root, &refused);
}
