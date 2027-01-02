//! The host tests of the phases of a destruction: a whole kill, the ends of the waits on what
//! the process owns or serves, the order of the scans, and the replies of its table.
//!
//! Feature: krepi.kernel.process-lifecycle

use super::*;
use crate::ledger::Class;
use crate::objects::Pool;
use Phase::{Asid, Bindings, Children, Devices, Endpoints, Frames, Notifications, Table, Tables};
use std::vec::Vec;

/// A deadline that does not pass, and the registers of a wait that the end of its peer ends.
const NEVER: u64 = u64::MAX;
const PEER_CLOSED: [u64; 6] = [13, 0, 0, 0, 0, 0];

/// The state of [`World::with`] on pools of `slots` endpoints and notifications, and P, the last
/// child of the root, with its shares of these two. P may have a child and 3 pages.
fn with_p<const N: usize>(slots: u32, own: [u64; 2]) -> (World, Party, [Party; N]) {
    let (mut world, others) = World::with([12, 13, slots, slots, 1, 32, 3, 1, 1, 0, 0, 0]);
    let shares = [1, own[0], own[1], 3, 0, 3, 0];
    let p = world.spawn(world.root, 2 * N as u64 + 2, shares);
    (world, p, others)
}

/// Makes an endpoint of the process, for the slot of its table, bound to the thread of `bound`,
/// a child of the root.
fn endpoint(world: &mut World, who: Party, slot: u64, bound: Party) {
    let thread = handle(2 * bound.process.slot as u64 + 3);
    let thread = world.give([world.root, who], thread, 15, slot + 10);
    world.ok(who, CREATE_ENDPOINT, &[handle(0), thread, slot]);
}

/// Lets `who` call the endpoint in the slot of the table of `owner`, which gives it the
/// capability, with its process slot as the message.
fn calls(world: &mut World, owner: Party, slot: u64, who: Party) {
    let (send, word) = (handle(20), who.process.slot as u64);
    world.give([owner, who], handle(slot), 1, 20);
    world.starts(who, CALL, &[send, word, 0, NEVER, 0, 0]);
}

/// Checks that a call of the process to the endpoint in the slot of its table ends at once.
fn is_closed(world: &mut World, who: Party, slot: u64) {
    let given = world.call(who, CALL, &[handle(slot), 0, 0, NEVER, 0, 0]);
    assert_eq!(given, PEER_CLOSED);
}

/// The endpoints and the notifications that the quota of the process counts.
fn usage(world: &World, who: Party) -> [u64; 2] {
    let items = world.fixture.state().slots[0][who.process.slot as usize].2;
    [items[1].ordinary, items[2].ordinary]
}

/// Makes one execution of the kill of a child of the root by the root. It leaves the phase
/// `phase` and makes the threads of `woken` ready, in this order, and no other.
pub(super) fn step(world: &mut World, who: Party, phase: Phase, woken: &[Party]) {
    let process = handle(2 * who.process.slot as u64 + 2);
    let mut ready = world.ready();
    ready.retain(|slot| *slot != who.thread.slot);
    ready.extend(woken.iter().map(|who| who.thread.slot));
    let given = world.step(world.root, process, who.process);
    let after = (given, world.phase(who.process), world.ready());
    assert_eq!(after, (Step::Again, phase, ready));
}

/// Makes such an execution for each of the phases, without a thread that it makes ready.
pub(super) fn passes(world: &mut World, who: Party, phases: &[Phase]) {
    for phase in phases {
        step(world, who, *phase, &[]);
    }
}

/// Kills P, which has an endpoint, a notification, 3 pages and a child, and whose thread is to
/// serve an endpoint of Q. The root does, or, when `shared` is set, the root and Q in turn, and
/// then S signals, calls and sleeps in between. It gives the phase of the process at work before
/// each execution and the number of its plans.
fn killed(shared: bool) -> (World, Vec<(Phase, usize)>) {
    let (mut world, p, [q, s]) = with_p(8, [1, 1]);
    let (root, mut made) = (world.root, Vec::new());
    let child = world.spawn(p, 2, [0, 0, 0, 0, 0, 1, 0]);
    endpoint(&mut world, p, 4, p);
    endpoint(&mut world, q, 2, p);
    world.notification(p, 5);
    world.notification(s, 2);
    let start = world.ok(p, RESERVE, &[0, 3]);
    world.ok(p, COMMIT_PAGES, &[start, 3]);
    world.give([q, s], handle(2), 1, 3);
    let control = world.give([root, q], handle(6), 2, 6);
    let killers = [(root, handle(6)), (q, control)];
    for n in 0..100 {
        let (killer, process) = killers[if shared { n % 2 } else { 0 }];
        if shared && n % 9 == 4 {
            world.ok(s, SIGNAL, &[handle(2), 1]);
            is_closed(&mut world, s, 3);
            world.starts(s, SLEEP, &[world.now + 1]);
            world.now += 1;
        }
        world.run(killer);
        let below = world.phase(p.process) == Children && !world.chain(p.process.slot).is_empty();
        let phase = world.phase(if below { child } else { p }.process);
        let given = world.kill(killer, process).expect("a step");
        let plans = world.follows(p.process);
        made.push((phase, plans));
        if given == Step::Done {
            let again = killers.map(|(who, p)| world.unchanged(|w| w.kill(who, p)));
            assert_eq!(again, [Ok(Step::Done); 2]);
            return (world, made);
        }
        assert_eq!(given == Step::Again, plans == 0);
    }
    panic!("no end")
}

/// ex8: each execution of the kill of P makes one step, through the phases of P and then those
/// of its child, up to the death of P. Two callers in turn make the same steps and leave the
/// same objects, records and frames. One more kill gives the result again and changes nothing.
#[test]
fn ex8_a_kill_goes_through_its_phases_in_the_steps_of_the_contract() {
    let [(one, alone), (two, in_turn)] = [false, true].map(killed);
    let table = [0, 4, 8, 12, 16, 20, 24, 28].map(Table);
    let phases = [
        &[Phase::None, Devices, Endpoints(0), Endpoints(1)][..],
        &[Bindings(0), Bindings(2)],
        &[Notifications(0), Notifications(1)],
        &table,
        &[Asid(false), Tables(false), Frames, Frames, Phase::Release],
        // The child, which has nothing, its death and its reap, and the death of P.
        &[Phase::None, Devices, Endpoints(0)],
        &[Bindings(0), Notifications(0)],
        &table,
        &[Asid(false), Tables(false), Frames, Phase::Release],
        &[Children, Phase::None, Children],
    ];
    let made: Vec<_> = alone.iter().map(|(phase, _)| *phase).collect();
    assert_eq!(made, phases.concat());
    let plans: Vec<_> = alone.iter().filter(|(_, plans)| *plans != 0).collect();
    let space = [&(Asid(false), 1), &(Tables(false), 1)];
    assert_eq!(plans, [&space[..], &[&(Frames, 3)], &space].concat());
    assert_eq!(in_turn, alone);
    let [one, two] = [one, two].map(|world| {
        let state = world.fixture.state();
        (state.slots, state.counts, state.records, state.pool)
    });
    assert_eq!(one, two);
    assert_eq!(one.3.1[3], 128);
}

/// P, which owns three endpoints, exits. It serves A on the first, on which B and C are queued;
/// Q is in a receive on the second; S serves D on the third and waits for it at the position 3
/// of its wait set. The exit ends no wait, leaves P the context of A and makes a new call end at
/// once. The others wait until phase 2 comes to them, and X and Y, on the objects of S, go on.
#[test]
fn the_waits_on_the_endpoints_of_a_dead_server_end_with_peer_closed() {
    let (mut world, p, [q, s, a, b, c, d, x, y]) = with_p(16, [3, 0]);
    let root = world.root;
    for (slot, bound) in [(2, p), (3, q), (4, s)] {
        endpoint(&mut world, p, slot, bound);
        world.give([p, root], handle(slot), 1, slot + 20);
    }
    endpoint(&mut world, s, 2, s);
    let notification = world.notification(s, 3);
    for (owner, slot, who) in [(p, 2, a), (p, 2, b), (p, 2, c), (p, 4, d), (s, 2, x)] {
        calls(&mut world, owner, slot, who);
    }
    for (owner, slot, who) in [(p, 3, q), (p, 4, s), (s, 3, y)] {
        world.give([owner, who], handle(slot), 2, 5);
    }
    world.ok(p, RECEIVE, &[handle(2), NEVER, 20, 21]);
    world.starts(q, RECEIVE, &[handle(5), NEVER, 20, 21]);
    world.ok(s, RECEIVE, &[handle(5), NEVER, 20, 21]);
    world.ok(s, WAIT_SET_ADD, &[3, handle(5)]);
    world.starts(s, WAIT_SET_WAIT, &[NEVER]);
    world.starts(y, WAIT, &[handle(5), NEVER]);
    world.run(p);
    let waits = |world: &World| {
        let (calls, copies) = (&world.fixture.root.calls, &*world.fixture.waits);
        (calls.ipc.snapshot(), calls.waits.snapshot(copies))
    };
    let source = |world: &World| world.fixture.ledger.account(p.thread).source;
    let before = waits(&world);
    assert_eq!(world.exit(p, 0), Ok(Step::NoReturn));
    (22..25).for_each(|slot| is_closed(&mut world, root, slot));
    assert!(waits(&world) == before, "a wait has ended");
    assert_eq!(source(&world), Some((a.thread, 1)));

    step(&mut world, p, Endpoints(0), &[]);
    for who in [b, c, a] {
        step(&mut world, p, Endpoints(0), &[who]);
    }
    step(&mut world, p, Endpoints(1), &[]);
    step(&mut world, p, Endpoints(1), &[q]);
    step(&mut world, p, Endpoints(2), &[]);
    step(&mut world, p, Endpoints(2), &[d]);
    step(&mut world, p, Endpoints(3), &[s]);
    let ended = [a, b, c, d, q].map(|who| world.registers(who));
    assert_eq!(ended, [PEER_CLOSED; 5]);
    assert_eq!(world.registers(s), [0, 0, 1 << 3, 0, 0, 0]);
    assert_eq!((source(&world), usage(&world, p)), (None, [0, 0]));
    let own = object(&world.fixture, s.process.slot, 2);
    assert!(!world.fixture.root.calls.ipc.is_quiet(own));
    assert_eq!(world.notified(notification).1[0], [y.thread.slot]);
}

/// The thread of P serves A on an endpoint of Q, on which B is queued, and was bound to another
/// one, whose slot is free by now. Phase 3 ends the two calls and leaves the endpoint as it was.
/// A new call ends at once before it and after it, and the call of C to Q goes on.
#[test]
fn an_endpoint_bound_to_the_dead_thread_is_drained_and_stays() {
    let (mut world, q, [p, a, b, c]) = with_p(8, [3, 0]);
    for (slot, bound) in [(2, p), (3, p), (4, q)] {
        endpoint(&mut world, q, slot, bound);
    }
    world.ok(q, CLOSE, &[handle(2)]);
    for (slot, who) in [(3, a), (3, b), (4, c)] {
        calls(&mut world, q, slot, who);
    }
    let root = world.root;
    world.give([q, root], handle(3), 1, 20);
    world.give([q, p], handle(3), 2, 5);
    world.ok(p, RECEIVE, &[handle(5), NEVER, 20, 21]);
    world.run(root);
    let bound = |world: &World| world.fixture.state().slots[2][1];
    let before = bound(&world);
    step(&mut world, p, Devices, &[]);
    is_closed(&mut world, root, 20);
    passes(&mut world, p, &[Endpoints(0), Bindings(0)]);
    step(&mut world, p, Bindings(1), &[b]);
    step(&mut world, p, Bindings(1), &[a]);
    passes(&mut world, p, &[Bindings(2), Notifications(0)]);
    assert_eq!([a, b].map(|who| world.registers(who)), [PEER_CLOSED; 2]);
    assert_eq!((bound(&world), usage(&world, q)), (before, [2, 0]));
    is_closed(&mut world, root, 20);
    let received = world.call(q, RECEIVE, &[handle(4), NEVER, 20, 21]);
    assert_eq!((received[0], received[3]), (0, c.process.slot as u64));
}

/// A, B and C wait in this order on the first of two notifications of P, B with its wait set,
/// which has the first at the position 1 and the second at the position 3. The release of the
/// first ends the three waits, and that of the second none: the next wait of B finds the
/// position 3 removed. D waits on a notification of Q and goes on.
#[test]
fn the_waits_on_its_notifications_end_before_their_release() {
    let (mut world, p, [q, a, b, c, d]) = with_p(8, [0, 2]);
    let [_, _, other] = [(p, 2), (p, 3), (q, 2)].map(|(who, slot)| world.notification(who, slot));
    for (owner, slot, who) in [(p, 2, a), (p, 2, b), (p, 3, b), (p, 2, c), (q, 2, d)] {
        world.give([owner, who], handle(slot), 2, slot);
    }
    world.ok(b, WAIT_SET_ADD, &[1, handle(2)]);
    world.ok(b, WAIT_SET_ADD, &[3, handle(3)]);
    world.starts(a, WAIT, &[handle(2), NEVER]);
    world.starts(b, WAIT_SET_WAIT, &[NEVER]);
    world.starts(c, WAIT, &[handle(2), NEVER]);
    world.starts(d, WAIT, &[handle(2), NEVER]);
    world.run(world.root);
    passes(&mut world, p, &[Devices, Endpoints(0), Bindings(0)]);
    passes(&mut world, p, &[Notifications(0)]);
    step(&mut world, p, Notifications(1), &[a, b, c]);
    let removed = |position: u64| [0, 0, 1 << position, 0, 0, 0];
    let ended = [a, b, c].map(|who| world.registers(who));
    assert_eq!(ended, [PEER_CLOSED, removed(1), PEER_CLOSED]);
    assert_eq!(usage(&world, p), [0, 1]);
    passes(&mut world, p, &[Notifications(2), Table(0)]);
    assert_eq!(usage(&world, p), [0, 0]);
    assert_eq!(world.notified(other).1[0], [d.thread.slot]);
    assert_eq!(world.call(b, WAIT_SET_WAIT, &[NEVER]), removed(3));
}

/// The cursor after each step of a scan: in pools of 130 slots for P, which owns the objects in
/// the slots 5, 9, 63 and 64, with a call of A to the second endpoint, and the notification in the
/// last slot, in which the endpoint of Q is bound to its thread, and for A, which has nothing;
/// and in pools of 64 slots, where one step ends each scan.
#[test]
fn a_scan_examines_64_slots_in_order() {
    let (mut world, p, [q, a]) = with_p(130, [4, 5]);
    for slot in 0..129 {
        if let Some(own) = [5, 9, 63, 64].iter().position(|own| *own == slot) {
            endpoint(&mut world, p, own as u64 + 2, p);
            world.notification(p, own as u64 + 6);
        } else {
            let (fixture, kernel) = (&mut world.fixture, ObjectOwner::Kernel);
            fixture.object(Pool::Endpoint, kernel);
            fixture.object(Pool::Notification, kernel);
        }
    }
    endpoint(&mut world, q, 2, p);
    world.notification(p, 10);
    calls(&mut world, p, 3, a);
    world.run(world.root);
    passes(&mut world, p, &[Devices, Endpoints(0), Endpoints(6)]);
    step(&mut world, p, Endpoints(9), &[a]);
    passes(&mut world, p, &[10, 64, 65, 129].map(Endpoints));
    passes(&mut world, p, &[0, 64, 128, 130].map(Bindings));
    let cursors = [0, 6, 10, 64, 65, 129, 130];
    passes(&mut world, p, &cursors.map(Notifications));
    step(&mut world, p, Table(0), &[]);
    step(&mut world, a, Devices, &[]);
    for phase in [Endpoints, Bindings, Notifications] {
        passes(&mut world, a, &[0, 64, 128].map(phase));
    }
    step(&mut world, a, Table(0), &[]);

    let (mut world, p, []) = with_p(64, [0, 0]);
    passes(&mut world, p, &[Devices, Endpoints(0), Bindings(0)]);
    passes(&mut world, p, &[Notifications(0), Table(0)]);
}

/// A step of phase 5 deletes the four replies of P, or three and an empty slot, and ends the call
/// of the one that is live. The others are those of calls of A that have timed out. The next
/// step deletes the last capability of an endpoint of Q, which is released. Phase 2 ends the call
/// that P serves, so no kill comes to a live reply: the test writes phase 5 into the record.
#[test]
fn a_step_of_the_teardown_ends_the_calls_of_its_reply_capabilities() {
    for (live, empty) in [(4, 0), (5, 0), (6, 0), (7, 0), (7, 5)] {
        let (mut world, p, [q, a]) = with_p(8, [1, 0]);
        endpoint(&mut world, p, 2, p);
        endpoint(&mut world, q, 2, q);
        world.give([q, p], handle(2), 15, 8);
        world.ok(q, CLOSE, &[handle(2)]);
        world.give([p, a], handle(2), 1, 2);
        for slot in (4..8).filter(|slot| *slot != live).chain([live]) {
            let deadline = if slot == live { NEVER } else { world.now + 1 };
            world.starts(a, CALL, &[handle(2), 0, 0, deadline, 0, 0]);
            world.ok(p, RECEIVE, &[handle(2), NEVER, slot, 21]);
            world.now += 1;
        }
        if empty != 0 {
            world.ok(p, CLOSE, &[handle(empty)]);
        }
        world.run(world.root);
        step(&mut world, p, Devices, &[]);
        let records = &mut world.fixture.root.slots.records;
        records::set_phase(records, p.process.slot, Table(4));
        let source = |world: &World| world.fixture.ledger.account(p.thread).source;
        assert_eq!(source(&world), Some((a.thread, 1)));
        step(&mut world, p, Table(8), &[a]);
        assert_eq!((world.registers(a), source(&world)), (PEER_CLOSED, None));
        assert_eq!(usage(&world, q), [1, 0]);
        step(&mut world, p, Table(12), &[]);
        assert_eq!(usage(&world, q), [0, 0]);
    }
}

/// A step readies the thread whose wait it ends at the time of its call: in phase 2 at the end of
/// a call and of the wait of a bound thread, in phase 3 of a call, in phase 4 of a wait, and in
/// phase 5 of a pause and of the call of a live reply, at each place of a step. A waits and has the
/// class control, whose ticks up to 300 the root has used; S runs and has the class interactive.
/// So the reschedule flag stays clear at 299 and is set at 300. The test writes the phase of P.
#[test]
fn a_step_readies_a_thread_at_the_time_of_its_call() {
    let first = [Endpoints(0), Endpoints(0), Bindings(0), Notifications(0)];
    let phases = [&first[..], &[8, 4, 3, 2, 1].map(Table)].concat();
    for (now, flag) in [(299, false), (300, true)] {
        for (case, phase) in phases.iter().enumerate() {
            let (mut world, p, [a]) = with_p(8, [1, 1]);
            let root = world.root;
            let s = world.spawn(root, 6, [0, 0, 0, 0, 0, 0, 9]);
            let (owner, bound) = [(p, p), (p, a), (root, p), (p, p)][case.min(3)];
            endpoint(&mut world, owner, 8, bound);
            world.notification(p, 9);
            if [1, 3, 4].contains(&case) {
                world.give([p, a], handle(if case == 1 { 8 } else { 9 }), 2, 20);
                world.ok(a, WAIT_SET_ADD, &[0, handle(20)]);
                world.starts(a, WAIT_SET_WAIT, &[NEVER]);
            } else {
                calls(&mut world, owner, 8, a);
            }
            match case {
                4 => world.starts(p, REVOKE, &[handle(9)]),
                5.. => _ = world.ok(p, RECEIVE, &[handle(8), NEVER, 4, 21]),
                _ => {}
            }
            world.run(root);
            assert_eq!(world.kill(root, handle(4)), Ok(Step::Again));
            world.now += 20;
            world.run(s);
            let records = &mut world.fixture.root.slots.records;
            records::set_phase(records, p.process.slot, *phase);
            world.now = now;
            assert_eq!(world.destroy(p.process), Ok(Step::Again));
            let (ready, set) = world.fixture.queues.ready(Class::Control);
            assert_eq!((ready.last(), set), (Some(&a.thread.slot), flag), "{case}");
        }
    }
}
