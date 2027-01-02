//! The host tests of the number of the items in each write set, and the function that stages one.
//!
//! Feature: krepi.kernel.process-lifecycle

use super::reaping::owner_of;
use super::*;
use crate::creation::tests::items;
use crate::lifecycle::{drains, leaving, reaping, table, transaction};
use crate::objects::WriteKey;
use crate::waits::{self, DrainTarget};
use std::ops::Range;
use std::vec::Vec;

/// A call or a wait without a deadline.
const NONE: u64 = u64::MAX;

/// A write set: of phase 0, of a step of the drain of an endpoint, of the end of the first wait on
/// a notification, of a release, of a step of the teardown of a table from a slot on, of a death
/// notification, and of the reap of a child of the second process by it or by its destruction.
pub(super) enum Set {
    Leave(Party),
    Drain(Party, ObjectRef),
    Wake(ObjectRef),
    Release(Party, Pool, ObjectRef),
    Table(Party, u64),
    Signal(ObjectRef, u64),
    Reap(Party, Party, bool),
}

/// The number of the items of the write set on the state of the world, and the keys of the slots
/// and of the capabilities that it holds. It is then discarded.
pub(super) fn staged(world: &mut World, kind: Set) -> (usize, Vec<WriteKey>) {
    use Pool::{Endpoint, Notification, Process, Thread};
    let (now, f) = (world.now, &mut *world.fixture);
    let (root, ledger, queues) = (&mut f.root, &mut f.ledger, &mut f.queues);
    let (objects, tables, calls) = (&mut root.objects, &mut root.capabilities, &root.calls);
    let (slots, set) = (&*root.slots, &mut f.buffers.buffer);
    let (copies, waits, threads) = (&mut *f.copies, &mut *f.waits, &slots.processes);
    let works = match kind {
        Set::Leave(who) => {
            let who = leaving::leaver(objects, slots, queues, who.process).expect("a process");
            leaving::stage_phase_zero(objects, calls, ledger, queues, set, copies, waits, who, now)
                .map(|()| true)
        }
        Set::Drain(Party { process, .. }, endpoint) => drains::stage_drain(
            objects, calls, ledger, queues, set, copies, waits, process, endpoint, now,
        )
        .map(|quiet| quiet.is_none()),
        Set::Wake(target) => {
            let target = DrainTarget::Notification(target);
            drains::stage_wake(objects, calls, ledger, queues, set, waits, target, now)
        }
        Set::Release(who, pool, object) => {
            drains::stage_release(objects, set, who.process, pool, object).map(|()| true)
        }
        Set::Table(Party { process, .. }, next) => table::stage_teardown(
            objects, tables, threads, calls, ledger, queues, set, copies, waits, process, next, now,
        )
        .map(|_| true),
        Set::Signal(to, bits) => transaction::stage_signal(
            objects, tables, calls, ledger, queues, set, waits, to, bits, now,
        )
        .map(|()| true),
        Set::Reap(child, owner, calls) => {
            let parties = reaping::parties(objects, slots, child.process, owner.process);
            let child = parties.expect("a child");
            reaping::stage_reap(objects, ledger, queues, set, child, calls, now).map(|()| true)
        }
    };
    assert_eq!(works, Ok(true), "a write set without its work");
    let pools = [Process, Thread, Endpoint, Notification].into_iter();
    let slots = pools.flat_map(|pool| (0..16).map(move |slot| WriteKey::Slot(pool, slot)));
    let held = slots.filter(|key| set.record(*key).is_some());
    let entries = (0..12).flat_map(|process| (0..32).map(move |slot| (process, slot)));
    let entries = entries.filter(|(process, slot)| set.entry(*process, *slot).is_some());
    let held = held.chain(entries.map(|(process, slot)| WriteKey::Entry(process, slot)));
    let held: Vec<WriteKey> = held.collect();
    let count = items(objects, set);
    assert_eq!(f.finish(false, FaultPoint::NONE), Ok(()));
    (count, held)
}

/// The root beside 11 children, the most of a world. Those from 2 to 9 have the share of
/// an endpoint.
fn crowd() -> (World, [Party; 11]) {
    let (mut world, []) = World::new::<0>();
    let children = core::array::from_fn(|n| {
        let shares = [0, (2..10).contains(&n) as u64, 0, 0, 0, 1, 0];
        world.spawn(world.root, 2 * n as u64 + 2, shares)
    });
    (world, children)
}

/// The process waits on the notifications that the root has in the slots: on one alone,
/// or on its wait set with several.
fn waits_on(world: &mut World, who: Party, slots: Range<u64>, deadline: u64) {
    let (root, one) = (world.root, slots.end - slots.start == 1);
    for (position, slot) in (0..).zip(slots) {
        let source = world.give([root, who], handle(slot), 2, slot);
        if one {
            return world.starts(who, WAIT, &[source, deadline]);
        }
        world.ok(who, WAIT_SET_ADD, &[position, source]);
    }
    world.starts(who, WAIT_SET_WAIT, &[deadline]);
}

/// The largest write set of phase 0 for each state of the thread, of a death notification
/// and of a registration: every neighbour in a queue and in the deadline table is an item
/// of its own.
#[test]
fn each_write_set_has_at_most_the_items_of_the_contract() {
    // P is queued between two callers of the root, and its deadline lies between those of
    // the receiver R and of the sleeper S. A revocation then pauses it.
    let (mut world, [r, a, p, b, s]) = World::new::<5>();
    let root = world.root;
    world.ok(root, CREATE_ENDPOINT, &[handle(0), handle(1), 12]);
    world.ok(r, CREATE_ENDPOINT, &[handle(0), handle(1), 2]);
    world.starts(r, RECEIVE, &[handle(2), 900, 3, 4]);
    world.starts(s, SLEEP, &[902]);
    for (caller, deadline) in [(a, NONE), (p, 901), (b, NONE)] {
        let send = world.give([root, caller], handle(12), 1, 2);
        world.starts(caller, CALL, &[send, 0, 0, deadline, 0, 0]);
    }
    // The contracts allow 6 and 8 for the first two: they count the slot of the thread once
    // more with its deadline.
    let count = |world: &mut World, set| world.unchanged(|world| staged(world, set)).0;
    let zero = |world: &mut World, who| count(world, Set::Leave(who));
    assert_eq!([r, p, s].map(|who| zero(&mut world, who)), [5, 7, 4]);
    world.starts(root, REVOKE, &[handle(12)]);
    assert_eq!(zero(&mut world, p), 2);
    // The step of the revocation at its target ends the three pauses.
    assert_eq!(count(&mut world, Set::Table(root, 12)), 13);

    // P waits on its wait set between two others in each of four queues, and D on the
    // first notification alone between two in each of its two queues.
    let (mut world, [p, d, w, a1, a2, b1, b2, c1, c2, d1, d2]) = crowd();
    let (root, now) = (world.root, world.now);
    let target = [24, 25, 26, 27].map(|slot| world.notification(root, slot))[0];
    for (who, slots, deadline) in [
        (a1, 24..25, NONE),
        (b1, 25..26, 902),
        (c1, 26..27, NONE),
        (d1, 27..28, NONE),
        (p, 24..28, 900),
        (d, 24..25, 903),
        (b2, 25..26, NONE),
        (w, 24..26, NONE),
        (a2, 24..25, 901),
        (c2, 26..27, 904),
        (d2, 27..28, NONE),
    ] {
        waits_on(&mut world, who, slots, deadline);
    }
    assert_eq!([p, d].map(|who| zero(&mut world, who)), [12, 8]);
    // Three signals end the waits on the first notification alone. P is then its first
    // waiter, and A1 follows it in the deadline table.
    for _ in 0..3 {
        world.ok(root, SIGNAL, &[handle(24), 1]);
    }
    world.starts(a1, SLEEP, &[901]);
    let release = Set::Release(root, Pool::Notification, target);
    let sets = [Set::Signal(target, 1), Set::Wake(target), release];
    let [signal, wake, release] = sets.map(|set| world.unchanged(|world| staged(world, set)));
    assert_eq!([signal.0, wake.0, release.0], [13, 13, 3]);
    let own = WriteKey::Slot(Pool::Process, root.process.slot);
    let freed = WriteKey::Slot(Pool::Notification, target.slot);
    let sets = [&signal, &wake, &release];
    assert!(sets.iter().all(|set| set.1.contains(&freed)));
    assert!(release.1.contains(&own));
    // A registration passes with room for one item and not with none.
    for (room, given) in [(0, Err(LifecycleError::InvalidState)), (1, Ok(()))] {
        world.fixture.fill(None, room);
        assert_eq!(world.watch(root, [handle(2), handle(24)], 1), given);
    }

    // P has lent its context to the longest chain of calls. The last server T runs on it
    // and then is ready between two others.
    let (mut world, all) = crowd();
    let (chain, p, t) = (&all[1..10], all[1], all[9]);
    for pair in chain.windows(2) {
        world.ok(pair[1], CREATE_ENDPOINT, &[handle(0), handle(1), 2]);
        world.give([pair[1], pair[0]], handle(2), 1, 5);
    }
    for pair in chain.windows(2) {
        let deadline = if pair[0] == p { 901 } else { NONE };
        world.starts(pair[0], CALL, &[handle(5), 0, 0, deadline, 0, 0]);
        world.ok(pair[1], RECEIVE, &[handle(2), NONE, 3, 4]);
    }
    assert_eq!(zero(&mut world, t), 5);
    world.run(world.root);
    // The deadline after that of P is of the thread of the kernel domain, since no process
    // is left for it. The entry of the waits makes this sleep, and no program can.
    let mut thread = p.thread;
    thread.slot = 0;
    world.write(|f| {
        let (waits, objects) = (&f.root.calls.waits, &mut f.root.objects);
        let (buffer, caller) = (&mut f.buffers.buffer, Party { thread, ..p });
        waits::sleep(waits, f.waits, objects, buffer, caller, 902, now)
    });
    // The contract allows 16 for the second: the slot of P, once more, is the same item.
    assert_eq!([t, p].map(|who| zero(&mut world, who)), [4, 15]);
    // The server of P ends this call with a step at its endpoint, or with its reply.
    let server = all[2];
    let endpoint = object(&world.fixture, server.process.slot, 2);
    let drain = world.unchanged(|world| staged(world, Set::Drain(server, endpoint)));
    let own = WriteKey::Slot(Pool::Process, server.process.slot);
    assert!(drain.1.contains(&own), "the slot of the server");
    let table = count(&mut world, Set::Table(server, 0));
    assert_eq!([drain.0, table], [15, 23]);
}

/// A reap has the most items at a child between two others, and that by a dying owner at its
/// first. Each other step of the destruction passes with the room of its items and not with
/// less, and each acknowledgement with the room of its own.
#[test]
fn a_reap_and_each_phase_have_at_most_the_items_of_the_contract() {
    let (mut world, o, children) = owner_of([4, 6, 8], true);
    let root = world.root;
    for (child, calls, items) in [(1, true, 10), (0, false, 7)] {
        let reap = Set::Reap(children[child], o, calls);
        let (count, keys) = world.unchanged(|world| staged(world, reap));
        let next = WriteKey::Slot(Pool::Process, children[child + 1].process.slot);
        assert!(keys.contains(&next), "the next sibling");
        assert_eq!(count, items);
    }
    // The steps are those of another process, whose slot is not 0.
    let o = world.spawn(root, 4, [0, 0, 0, 1, 0, 2, 0]);
    let own = WriteKey::Slot(Pool::Process, o.process.slot);
    let start = world.ok(o, RESERVE, &[0, 1]);
    world.ok(o, COMMIT_PAGES, &[start, 1]);
    world.run(root);
    let mut tries = Vec::new();
    while world.phase(o.process) != Phase::Children {
        let table = matches!(world.phase(o.process), Phase::Table(_));
        // Each room comes alone and then beside the slot of the process.
        let mut passes = |n: &usize| {
            world.fixture.fill((n % 2 == 1).then_some(own), n / 2);
            let given = world.kill(root, handle(4));
            !matches!(given, Err(_) | Ok(Step::Failed(_)))
        };
        let first = (0..128).find(&mut passes).expect("a step");
        tries.extend((!table).then_some(first));
        while let Some(plan) = world.held {
            world.execute();
            let room = matches!(plan, Step::Zero(_)) as usize;
            world.fixture.fill(Some(own), room);
            assert_eq!(world.acknowledge(o.process), Ok(Step::Again));
        }
    }
    // The slot of the process alone, but in 6c the VM head alone and then both. The stages of
    // the scheduler in phase 0 come with no check.
    assert_eq!(tries, [1, 1, 1, 1, 1, 1, 1, 2, 3, 1]);
}
