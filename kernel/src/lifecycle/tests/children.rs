//! The host tests of the destruction of a tree of processes: the order in which the
//! processes end and are reaped, and a kill by a process below its target.
//!
//! Feature: krepi.kernel.process-lifecycle

use super::*;
use crate::scheduler;
use std::fmt::Debug;
use std::vec::Vec;

/// The places of the processes of a [`tree`].
const T: usize = 0;
const C: usize = 1;
const D: usize = 2;
const E: usize = 3;
const F: usize = 4;
const G: usize = 5;

/// The shares of a process without a child.
const LEAF: [u64; 7] = [0, 0, 0, 0, 0, 1, 0];

/// The process T of the root, in its slot 8. T has created C, D and E in this order, and C
/// has created F and then G. C holds two pages, and D has exited with the code 5. Q has the
/// capabilities to the six processes with OBSERVE and CONTROL in the order of their places
/// from its slot 10 on, and the root one to F in its slot 12. D and G have taken the slots of
/// reaped processes, so each of them is in a lower slot than the sibling before it.
fn tree() -> (World, Party, [Party; 6]) {
    let (mut world, []) = World::new::<0>();
    let root = world.root;
    let [.., q] = [2, 4, 6].map(|slot| world.spawn(root, slot, LEAF));
    let t = world.spawn(root, 8, [5, 0, 0, 2, 0, 9, 0]);
    let c = world.spawn(t, 2, [2, 0, 0, 2, 0, 4, 0]);
    let f = world.spawn(c, 2, LEAF);
    world.removes(handle(2));
    let d = world.spawn(t, 4, LEAF);
    world.removes(handle(4));
    let g = world.spawn(c, 4, LEAF);
    let e = world.spawn(t, 6, LEAF);
    let six = [t, c, d, e, f, g];
    assert_eq!(six.map(|who| who.process.slot), [3, 4, 0, 6, 5, 1]);
    let owned = [(root, 8), (t, 2), (t, 4), (t, 6), (c, 2), (c, 4)];
    for (slot, (creator, own)) in (10..).zip(owned) {
        world.give([creator, q], handle(own), 3, slot);
    }
    world.give([c, root], handle(2), 2, 12);
    let start = world.ok(c, RESERVE, &[0, 2]);
    world.ok(c, COMMIT_PAGES, &[start, 2]);
    world.run(d);
    assert_eq!(world.exit(d, 5), Ok(Step::NoReturn));
    (world, q, six)
}

/// What the queries of Q give of the six: the state, the exit reason and the exit code, or
/// none for a process that has been reaped.
fn queried(world: &mut World, q: Party) -> [Option<[u64; 3]>; 6] {
    core::array::from_fn(|place| {
        let (f, process) = (&mut *world.fixture, Handle(handle(10 + place as u64)));
        match query(&mut f.root, &f.ledger, q, process, 0) {
            Ok(Status::State {
                state,
                reason,
                code,
                ..
            }) => Some([state, reason, code]),
            Err(LifecycleError::StaleReference) => None,
            given => panic!("{given:?}"),
        }
    })
}

/// Kills the process at the place by the capability of Q until it is dead, and gives the
/// places of the processes that leave Alive and of those that are reaped, each in its order.
/// The kill ends with its target and not before, and each process that is reaped was dead
/// with its own exit reason and code. Once F is dying, the root makes the next two steps of
/// its destruction, and the kill goes on from there. The dispatch of Q is not charged
/// before its end: no kill and no reap here changes the context on which it runs.
fn orders(world: &mut World, q: Party, six: [Party; 6], place: usize) -> [Vec<usize>; 2] {
    let (process, f) = (handle(10 + place as u64), six[F].process);
    let target = six[place].process;
    world.run(q);
    world.now += 1;
    let credit = |world: &World| world.fixture.ledger.account(q.thread).remaining;
    let (mut ended, mut reaped, left) = (Vec::new(), Vec::new(), credit(world));
    let mut before = queried(world, q);
    for _ in 0..200 {
        let given = world.step(q, process, target);
        let after = queried(world, q);
        for (n, pair) in before.into_iter().zip(after).enumerate() {
            match pair {
                (Some([0, ..]), Some([1, ..])) => ended.push(n),
                (Some(last), None) => {
                    assert_eq!(last, if n == D { [2, 1, 5] } else { [2, 2, 0] });
                    reaped.push(n);
                }
                (before, after) => assert_eq!(before.is_some(), after.is_some()),
            }
        }
        let dead = after[place] == Some([2, 2, 0]);
        assert_eq!(given, if dead { Step::Done } else { Step::Again });
        if dead {
            assert_eq!(credit(world), left);
            return [ended, reaped];
        }
        if ended.last() == Some(&F) && world.phase(f) == Phase::Devices {
            for phase in [Phase::Endpoints(0), Phase::Bindings(0)] {
                assert_eq!(world.kill(world.root, handle(12)), Ok(Step::Again));
                assert_eq!(world.phase(f), phase);
            }
            assert_eq!(world.step(q, process, target), Step::Again);
            assert_eq!(world.phase(f), Phase::Notifications(0));
        }
        before = after;
    }
    panic!("no end")
}

/// What the root has: the limit and the usages of each of its items but the capability slots,
/// the holdings of its thread, and the counts of the pools with the free frames.
fn held(world: &World) -> impl PartialEq + Debug + use<> {
    let mut state = world.fixture.state();
    let root = &mut state.slots[0][11].2;
    root[3] = root[0];
    (*root, state.holdings.0[12].2, state.counts, state.pool.1[3])
}

/// ex9: a kill of T ends T, C, F, G and E in this order and has F, G, C, D and E reaped in
/// this order, each child by its dying creator. D keeps its exit and its code. The reap of T
/// then leaves the root with what it has in a world in which it has spawned Q alone. A kill of
/// C ends C, F and G alone, and T, which stays alive, reaps C out of the front of its chain.
#[test]
fn ex9_a_tree_is_destroyed_children_first_in_the_order_of_their_creation() {
    let (mut world, q, six) = tree();
    assert_eq!(world.chain(3), [4, 0, 6]);
    assert_eq!(world.chain(4), [5, 1]);
    let [ended, reaped] = orders(&mut world, q, six, T);
    assert_eq!(ended, [T, C, F, G, E]);
    assert_eq!(reaped, [F, G, C, D, E]);
    assert_eq!(world.reap(world.root, handle(8)), Ok(()));
    assert_eq!(world.chain(11), [2]);
    let (mut other, []) = World::new::<0>();
    other.spawn(other.root, 2, LEAF);
    assert_eq!(held(&world), held(&other));

    let (mut world, q, six) = tree();
    world.now = 300;
    let [ended, reaped] = orders(&mut world, q, six, C);
    assert_eq!((ended, reaped), ([C, F, G].into(), [F, G].into()));
    let (alive, dead, exited) = (Some([0; 3]), Some([2, 2, 0]), Some([1, 1, 5]));
    let expected = [alive, dead, exited, alive, None, None];
    assert_eq!(queried(&mut world, q), expected);
    assert_eq!(world.fixture.ledger.account(six[C].thread).spent.1, 3);
    assert_eq!(world.reap(six[T], handle(2)), Ok(()));
    assert_eq!(world.chain(3), [0, 6]);
}

/// G, the last child of a child of T, kills T. Each execution ends with the next one to come
/// until the descent reaches G itself, which that execution ends without a result. T is then
/// dying and is not reaped, and the kill by the root goes on to the end.
#[test]
fn a_caller_below_its_target_ends_without_a_result() {
    let (mut world, q, six) = tree();
    let (root, g, t) = (world.root, six[G], six[T].process);
    let control = world.give([root, g], handle(8), 2, 2);
    world.run(g);
    world.now += 3;
    let mut ended = |_: &u32| {
        let given = world.step(g, control, t);
        assert!([Step::Again, Step::NoReturn].contains(&given), "{given:?}");
        given == Step::NoReturn
    };
    (0..200).find(&mut ended).expect("a step that reaches G");
    assert!(scheduler::running(&world.fixture.queues).is_none());
    assert_eq!(world.fixture.ledger.account(g.thread).cpu, 3);
    let (dying, alive) = (Some([1, 2, 0]), Some([0; 3]));
    let expected = [dying, dying, Some([1, 1, 5]), alive, None, dying];
    assert_eq!(queried(&mut world, q), expected);
    assert_eq!(world.phase(t), Phase::Children);
    assert_eq!(
        world.reap(root, handle(8)),
        Err(LifecycleError::InvalidState)
    );
    world.removes(handle(8));
    assert_eq!(queried(&mut world, q), [None; 6]);
}
