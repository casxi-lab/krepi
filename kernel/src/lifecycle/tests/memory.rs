//! The host tests of phase 6 of a destruction: its four sub-steps for a process below the
//! target, the frames that a step returns, and the calls that come around a plan.
//!
//! Feature: krepi.kernel.process-lifecycle

use super::LifecycleError as E;
use super::*;
use crate::KERNEL_TABLES;
use crate::page_tables::{ENTRIES, Tables};
use crate::vm::FramePlan;
use std::vec::Vec;

/// The number of the operation `release`.
const RELEASE: u64 = 0x0054;

/// The root with its child P and the child W of P, each from the slot 2 of the table of its
/// creator on. W holds the 2 pages of its stack and then 3 that it has committed, P none.
fn nested() -> (World, [Party; 2]) {
    let (mut world, []) = World::new::<0>();
    let p = world.spawn(world.root, 2, [1, 0, 0, 3, 2, 8, 0]);
    world.fixture.root.limits.image_stack_pages = 2;
    let w = world.spawn(p, 2, [0, 0, 0, 3, 2, 4, 0]);
    let start = world.ok(w, RESERVE, &[0, 3]);
    world.ok(w, COMMIT_PAGES, &[start, 3]);
    world.run(world.root);
    (world, [p, w])
}

/// Makes executions of the kill of the target by the process and its handle until `who`
/// stands at the phase.
pub(super) fn until(
    world: &mut World,
    (by, process): (Party, u64),
    [target, who]: [Party; 2],
    phase: Phase,
) {
    let mut stands = |_: &u32| {
        assert_eq!(world.step(by, process, target.process), Step::Again);
        world.phase(who.process) == phase
    };
    (0..100).find(&mut stands).expect("the phase");
}

/// The root kills P, and the four sub-steps are those of W. Its ASID stays held until the last
/// of them. Its tables alone are reset, and then its frames return in the order of their
/// chain, each at the acknowledgement of its plan. No acknowledgement ends the kill.
#[test]
fn the_four_sub_steps_in_order_for_a_working_process() {
    let (mut world, [p, w]) = nested();
    let (root, own, target) = (world.root, handle(2), p.process);
    until(&mut world, (root, own), [p, w], Phase::Asid(false));
    let space = world.fixture.root.slots.spaces[1].expect("an address space");
    let plan = world.fixture.root.asids.release_plan(&space);
    let plan = plan.expect("a held ASID");
    let at = |world: &World| {
        let held = world.fixture.root.asids.release_plan(&space) == Ok(plan);
        (world.phase(w.process), held, world.fixture.root.pool.free())
    };
    assert_eq!(plan.asid(), 3);
    assert_eq!(world.kill(root, own), Ok(Step::Release(plan)));
    assert_eq!(world.follows(target), 1);
    assert_eq!(at(&world), (Phase::Tables(false), true, 123));

    let mut tables = world.fixture.state().tables;
    let given = world.kill(root, own);
    assert!(matches!(given, Ok(Step::Reset(reset, 1)) if reset.zero_tables == 5));
    assert_eq!(world.follows(target), 1);
    tables[1] = Tables::<KERNEL_TABLES, false>::new([[0; ENTRIES]; _]).snapshot();
    assert_eq!(world.fixture.state().tables, tables);

    assert_eq!(at(&world), (Phase::Frames, true, 123));
    let (base, ..) = world.fixture.root.pool.range();
    let mut given = world.kill(root, own);
    for (free, frame) in (123..).zip([4, 3, 2, 1, 0]) {
        let frame = base + 0x1000 * frame;
        assert_eq!(given, Ok(Step::Zero(FramePlan::Zero { frame })));
        world.execute();
        assert_eq!(at(&world), (Phase::Frames, true, free));
        given = world.acknowledge(target);
    }
    assert_eq!(given, Ok(Step::Again));
    assert_eq!(world.step(root, own, target), Step::Again);
    assert_eq!(at(&world), (Phase::Release, true, 128));
    assert_eq!(world.step(root, own, target), Step::Again);
    assert_eq!(at(&world), (Phase::Children, false, 128));
    assert!(world.fixture.root.slots.spaces[1].is_none());
}

/// A step returns at most 64 frames, whether the process has committed or loaded them, and
/// one more step finds none. A process in the middle of a release of 70 pages has 6 left, and
/// then a VM head without a region. The fixture, and no call, has each process take the most
/// tables, which one reset zeroes.
#[test]
fn sixty_four_frames_take_one_step_and_65_two() {
    let (mut world, []) = World::new::<0>();
    let root = world.root;
    world.fixture.root.limits.image_private_pages = 65;
    for (slot, committed, loaded, expected) in [
        (2, 0, 0, &[0][..]),
        (4, 64, 0, &[64, 0]),
        (6, 65, 0, &[64, 1, 0]),
        (8, 0, 64, &[64, 0]),
        (10, 0, 65, &[64, 1, 0]),
        (12, 40, 25, &[64, 1, 0]),
        (14, 70, 0, &[6, 0]),
    ] {
        world.fixture.root.limits.image_stack_pages = loaded as u32;
        let p = world.spawn(root, slot, [0, 0, 0, committed, loaded, 1, 0]);
        if committed != 0 {
            let start = world.ok(p, RESERVE, &[0, committed]);
            world.ok(p, COMMIT_PAGES, &[start, committed]);
            if committed == 70 {
                world.starts(p, RELEASE, &[start]);
            }
        }
        world.run(root);
        let (own, target) = (handle(slot), p.process);
        until(&mut world, (root, own), [p; 2], Phase::Tables(false));
        world.fixture.crowd(target.slot, 32);
        world.frames.fill(7);
        let given = world.kill(root, own);
        assert!(matches!(given, Ok(Step::Reset(plan, _)) if plan.zero_tables == 32));
        world.follows(target);
        let step = |_| {
            let frames = world.phase(target) == Phase::Frames;
            frames.then(|| world.kill(root, own).map(|_| world.follows(target)))
        };
        let plans: Result<Vec<_>, _> = (0..9).map_while(step).collect();
        assert_eq!(plans.as_deref(), Ok(expected), "{committed} {loaded}");
        let zeroed = world.frames.iter().filter(|byte| **byte == 0).count();
        assert_eq!(zeroed, expected.iter().sum());
        assert_eq!(world.fixture.state().regions[target.slot as usize], None);
        world.removes(own);
        assert_eq!(world.fixture.root.pool.free(), 128);
    }
}

/// 6a gives no plan while the CPU has the address space of the process loaded. No operation leaves
/// the thread of a dying process current, so the test writes the state of P into its record.
#[test]
fn a_loaded_address_space_keeps_its_asid() {
    let (mut world, [p]) = World::new::<1>();
    world.run(p);
    let (records, slot) = (&mut world.fixture.root.slots.records, p.process.slot);
    set_dying(records, slot);
    records::set_phase(records, slot, Phase::Asid(false));
    assert_eq!(world.destroy(p.process), Err(E::InvalidState));
    world.run(world.root);
    assert!(matches!(world.destroy(p.process), Ok(Step::Release(_))));
}

/// While a plan is in flight no step is made, and without one nothing is acknowledged, in
/// every state of P and of W below it. The thread of P, in the slot 1, keeps its saved context.
/// The reference of P is stale after the reap, and that of a thread is of another pool.
#[test]
fn an_acknowledgement_needs_a_plan_and_a_step_none() {
    let (mut world, [p, _]) = nested();
    let (root, own, target, mut plans) = (world.root, handle(2), p.process, 0);
    let refused = Err(E::InvalidState);
    let saved = world.fixture.state().contexts;
    let mut dead = |_: &u32| {
        assert_eq!(world.acknowledge(target), refused);
        let given = world.kill(root, own);
        while world.held.is_some() {
            plans += 1;
            assert_eq!([world.kill(root, own), world.destroy(target)], [refused; 2]);
            world.execute();
            assert!(world.acknowledge(target).is_ok());
        }
        given == Ok(Step::Done)
    };
    (0..100).find(&mut dead).expect("an end");
    assert_eq!(world.fixture.state().contexts[1], saved[1]);
    // The two of each process and those of the frames.
    assert_eq!(plans, 2 + 2 + 5);
    assert_eq!(
        [world.acknowledge(target), world.destroy(target)],
        [refused; 2]
    );
    assert_eq!(world.reap(root, own), Ok(()));
    for (target, error) in [(p.thread, E::WrongPool), (target, E::StaleReference)] {
        let given = [world.acknowledge(target), world.destroy(target)];
        assert_eq!(given, [Err(error); 2]);
    }
}
