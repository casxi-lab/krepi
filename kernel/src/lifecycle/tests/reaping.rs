//! The host tests of the reap of a dead process by its owner: what returns to the owner, the
//! dispatch that it charges, who may make it, and what the next process of the slots finds.
//!
//! Feature: krepi.kernel.process-lifecycle

use super::LifecycleError as E;
use super::faults::seen;
use super::*;
use crate::objects::SlotState;
use crate::scheduler;

/// The number of the operation `spawn_abort`.
const SPAWN_ABORT: u64 = 0x0026;

/// The shares of a process that only ends.
const LEAF: [u64; 7] = [0, 0, 0, 0, 0, 2, 0];

/// The root with its child O, which has the slots of a process 0 and of a thread 1, and the
/// children of O from the slots of its table on, which O has killed when `dead` is set.
pub(super) fn owner_of<const N: usize>(slots: [u64; N], dead: bool) -> (World, Party, [Party; N]) {
    let (mut world, []) = World::new::<0>();
    let o = world.spawn(world.root, 2, [N as u64 + 1, 1, 0, 1, 0, 10, 0]);
    let children = slots.map(|slot| world.spawn(o, slot, LEAF));
    world.run(o);
    for (slot, child) in slots.into_iter().zip(children).filter(|_| dead) {
        world.kills(o, handle(slot), child.process);
    }
    (world, o, children)
}

/// ex10: O gives P a share of each of its limits and of its ticks. A reap of P is refused
/// until P is dead. It then gives O back the five limits, one child process and the 2 ticks,
/// and the two slots are free for a next generation, so the handles to both are stale.
#[test]
fn ex10_a_reap_returns_the_five_limits_the_holdings_and_the_two_slots() {
    let (mut world, []) = World::new::<0>();
    let o = world.spawn(world.root, 2, [2, 3, 5, 8, 12, 10, 0]);
    let has = |world: &World| {
        let state = world.fixture.state();
        let [children, endpoints, notifications, _, committed, loaded, _] = state.slots[0][0].2;
        let split = [children, endpoints, notifications, committed, loaded];
        let allocated = [0, 1].map(|pool| state.counts[pool].allocated);
        let held = (children.ordinary, state.holdings.0[1].2.control);
        (split.map(|item| item.limit), held, allocated)
    };
    let before = ([2, 3, 5, 8, 12], (0, 10), [2, 3]);
    assert_eq!(has(&world), before);
    let (p, own) = (world.spawn(o, 4, [1, 2, 3, 5, 7, 2, 0]), handle(4));
    let between = ([1, 1, 2, 3, 5], (1, 8), [3, 4]);
    world.run(o);
    // P is alive at the first reap and dying at the others, at the last ones without a usage.
    let dies = (0..100).any(|_| {
        assert_eq!(world.reap(o, own), Err(E::InvalidState));
        world.step(o, own, p.process) == Step::Done
    });
    assert!(dies);
    assert_eq!(seen(&mut world, o, own)[0], [2, 2, 0, 0]);
    assert_eq!(has(&world), between);
    assert_eq!(world.reap(o, own), Ok(()));
    assert_eq!(has(&world), before);
    let slots = world.fixture.state().slots;
    let freed = [slots[0][1], slots[1][2]].map(|slot| (slot.0, slot.1));
    assert_eq!(freed, [(SlotState::Free, 2); 2]);
    assert_eq!(world.query(o, own, 0), Err(E::StaleReference));
    assert_eq!(world.kill(o, own), Err(E::StaleReference));
    assert_eq!(world.reap(o, own), Err(E::StaleReference));
    let bound = world.call(o, CREATE_ENDPOINT, &[handle(0), handle(5), 6]);
    assert_eq!(bound[0], CODES.stale_reference);
}

/// O runs from 250 to 303 with 8 ticks for each period of 100, and the reap returns 2. Its
/// dispatch is charged before: of the 50 ticks up to 300 O owes 42 beyond its 8, and with the
/// next 3 it has spent 45 of the new period. With the 2 ticks back first it would be 43. The
/// dispatch goes on, and the next return chooses again. On the context that the root has lent
/// O with its call, the reap charges neither of them, but the account of O gets its period.
#[test]
fn a_reap_charges_the_dispatch_before_the_holdings_return() {
    for (lent, now) in [(false, 303), (true, 303), (true, 299)] {
        let (spent, cpu) = if lent { (0, 0) } else { (45, 53) };
        let (mut world, o, _) = owner_of([4], true);
        let root = world.root;
        if lent {
            world.ok(o, CREATE_ENDPOINT, &[handle(0), handle(1), 6]);
            let send = world.give([o, root], handle(6), 1, 9);
            world.starts(root, CALL, &[send, 0, 0, u64::MAX, 0, 0]);
            world.ok(o, RECEIVE, &[handle(6), u64::MAX, 7, 8]);
        }
        let charged = |world: &World| {
            let running = scheduler::running(&world.fixture.queues).expect("a dispatch");
            assert_eq!(running.thread, o.thread);
            let accounts = [o, root].map(|who| world.fixture.ledger.account(who.thread));
            let accounts = accounts.map(|account| (account.spent, account.cpu, account.source));
            (accounts, running.deadline, running.flag)
        };
        let mut expected = charged(&world);
        assert_eq!(expected.0[0].2.is_some(), lent);
        (expected.0[0].0, expected.0[0].1, expected.2) = ((spent, now / 100), cpu, !lent);
        world.now = now;
        assert_eq!(world.reap(o, handle(4)), Ok(()));
        assert_eq!(charged(&world), expected);
    }
}

/// Q, a child of the root with CONTROL on P, a child of O, cannot reap it in any state. O has
/// closed its capability and gets it back to reap P, and its other child goes with O itself.
/// No process owns the root, and one of another generation than the owner is not the owner,
/// which no operation makes.
#[test]
fn a_reap_is_of_the_owner_alone() {
    let (mut world, o, [p, other]) = owner_of([4, 6], false);
    let root = world.root;
    let q = world.spawn(root, 4, LEAF);
    let control = world.give([o, q], handle(4), 6, 4);
    let observe = world.give([o, q], handle(6), 1, 5);
    let above = world.give([root, q], handle(0), 2, 6);
    for (who, process) in [(root, handle(0)), (q, above), (q, control)] {
        assert_eq!(world.reap(who, process), Err(E::NotOwner));
    }
    world.ok(o, CLOSE, &[handle(4)]);
    world.ok(o, CLOSE, &[handle(6)]);
    world.run(q);
    assert_eq!(world.kill(q, control), Ok(Step::Again));
    assert_eq!(world.reap(q, control), Err(E::NotOwner));
    world.kills(q, control, p.process);
    assert_eq!(world.reap(q, control), Err(E::NotOwner));
    assert_eq!(world.reap(o, handle(4)), Err(E::NoCapability));
    let again = world.give([q, o], control, 2, 8);
    assert_eq!(world.reap(o, again), Ok(()));
    assert_eq!(world.chain(0), [other.process.slot]);
    world.removes(handle(2));
    assert_eq!(world.query(q, observe, 0), Err(E::StaleReference));

    let (kind, root) = (ObjectKind::Process, root.process);
    for (slot, generation) in [(13, root.generation + 1), (14, root.generation - 1)] {
        let owner = ObjectOwner::Process(ObjectRef { generation, ..root });
        let dead = world.fixture.object(Pool::Process, owner);
        let process = world.write(|f| {
            let (tables, buffer) = (&mut f.root.capabilities, &mut f.buffers.buffer);
            tables.install(&f.root.objects, buffer, root, slot, kind, dead, 2, 0)
        });
        assert_eq!(world.reap(world.root, process.0), Err(E::NotOwner));
    }
}

/// P has staged a child, holds a region with a page and a registration, exits with 5 and is
/// reaped. Its slots and the next process of them are then as if P had never lived: nothing is
/// staged, and the first region starts where the window does. No call writes the registers `q`
/// and `tpidr` of P, so the test writes them.
#[test]
fn the_next_process_of_a_slot_finds_nothing_of_the_one_before() {
    let found = |lived: bool| {
        let (mut world, [_]) = World::new::<1>();
        let root = world.root;
        if lived {
            let p = world.spawn(root, 6, [1, 0, 0, 4, 0, 2, 0]);
            let begin = [handle(0), 8 | 9 << 16 | 31 << 32 | 15 << 37, 0, 0, 1];
            world.ok(p, SPAWN_BEGIN, &begin);
            let start = world.ok(p, RESERVE, &[0, 1]);
            world.ok(p, COMMIT_PAGES, &[start, 1]);
            world.notification(root, 12);
            assert_eq!(world.watch(root, [handle(6), handle(12)], 1), Ok(()));
            let context = &mut world.fixture.root.slots.contexts[2];
            (context.q, context.tpidr) = ([7; 32], 7);
            world.run(p);
            assert_eq!(world.exit(p, 5), Ok(Step::NoReturn));
            world.removes(handle(6));
        }
        // The rows of the process slot 1 and of the thread slot 2, and the ASID.
        let rows = |world: &World| {
            let (state, root) = (world.fixture.state(), &world.fixture.root);
            let asid = root.slots.spaces[1].map(|space| {
                let plan = root.asids.release_plan(&space);
                plan.expect("a held ASID").asid()
            });
            let threads = (root.slots.processes[2].is_some(), &state.contexts[2]);
            let of_process = (&state.staged[1], &state.records[1], &state.regions[1]);
            std::format!("{:?}", (of_process, threads, asid))
        };
        let empty = rows(&world);
        let next = world.spawn(root, 4, [1, 0, 0, 4, 0, 2, 0]);
        let (new, tables) = (rows(&world), world.fixture.state().tables[1]);
        let calls = [(SPAWN_ABORT, &[][..]), (RESERVE, &[0, 1])];
        let given = calls.map(|(number, arguments)| world.call(next, number, arguments));
        (empty, new, tables, given)
    };
    assert_eq!(found(true), found(false));
}

/// O reaps the second of its four children, then the first, then the last. Its chain keeps the
/// order of the others, a new child in the lowest slot is the last, and in the end it is empty.
#[test]
fn a_reap_closes_the_chain() {
    let (mut world, o, _) = owner_of([4, 6, 8, 10], true);
    for (slot, left) in [
        (6, &[1, 3, 4][..]),
        (4, &[3, 4]),
        (10, &[3]),
        (8, &[1]),
        (12, &[]),
    ] {
        if slot == 8 {
            let new = world.spawn(o, 12, LEAF);
            assert_eq!(world.chain(0), [3, 1]);
            world.kills(o, handle(12), new.process);
        }
        assert_eq!(world.reap(o, handle(slot)), Ok(()));
        assert_eq!(world.chain(0), left);
    }
}
