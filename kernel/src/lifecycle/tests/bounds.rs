//! The host tests of the number of the items in each write set.
//!
//! Feature: krepi.kernel.process-lifecycle

use super::reaping::owner_of;
use super::*;
use crate::lifecycle::{drains, leaving, reaping, table, transaction};
use crate::objects::WriteKey;
use crate::waits::{self, DrainTarget};
use std::ops::Range;
use std::vec::Vec;

/// A call or a wait without a deadline.
const NONE: u64 = u64::MAX;

/// The number of the items of phase 0 of the process.
fn phase_zero(world: &mut World, who: Party) -> usize {
    let now = world.now;
    let (made, count) = world.counts(|f| {
        let (root, ledger, queues) = (&mut f.root, &mut f.ledger, &mut f.queues);
        let (objects, calls, buffer) = (&mut root.objects, &root.calls, &mut f.buffers.buffer);
        let leaver = leaving::leaver(objects, root.slots, queues, who.process)?;
        leaving::stage_phase_zero(
            objects, calls, ledger, queues, buffer, f.copies, f.waits, leaver, now,
        )
    });
    assert_eq!(made, Ok(()));
    count
}

/// The number of the items of a step of the teardown of the table of the process from the
/// slot `next` on.
fn torn(world: &mut World, who: Party, next: u64) -> usize {
    let (now, process) = (world.now, who.process);
    let (made, count) = world.counts(|f| {
        let (root, ledger, queues) = (&mut f.root, &mut f.ledger, &mut f.queues);
        let (objects, tables, calls) = (&mut root.objects, &mut root.capabilities, &root.calls);
        let (buffer, processes) = (&mut f.buffers.buffer, &root.slots.processes);
        let (copies, waits) = (&mut *f.copies, &mut *f.waits);
        table::stage_teardown(
            objects, tables, processes, calls, ledger, queues, buffer, copies, waits, process,
            next, now,
        )
    });
    assert!(made.is_ok());
    count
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
    assert_eq!([r, p, s].map(|who| phase_zero(&mut world, who)), [5, 7, 4]);
    world.starts(root, REVOKE, &[handle(12)]);
    assert_eq!(phase_zero(&mut world, p), 2);
    // The step of the revocation at its target ends the three pauses.
    assert_eq!(torn(&mut world, root, 12), 13);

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
    assert_eq!([p, d].map(|who| phase_zero(&mut world, who)), [12, 8]);
    // Three signals end the waits on the first notification alone. P is then its first
    // waiter, and A1 follows it in the deadline table.
    for _ in 0..3 {
        world.ok(root, SIGNAL, &[handle(24), 1]);
    }
    world.starts(a1, SLEEP, &[901]);
    let signal = world.counts(|f| {
        let (root, buffer, waits) = (&mut f.root, &mut f.buffers.buffer, &mut *f.waits);
        let (objects, tables, calls) = (&mut root.objects, &root.capabilities, &root.calls);
        let (ledger, queues) = (&f.ledger, &mut f.queues);
        transaction::stage_signal(
            objects, tables, calls, ledger, queues, buffer, waits, target, 1, now,
        )
    });
    assert_eq!(signal, (Ok(()), 13));
    let wake = world.counts(|f| {
        let (root, buffer, waits) = (&mut f.root, &mut f.buffers.buffer, &mut *f.waits);
        let (objects, calls) = (&mut root.objects, &root.calls);
        let (ledger, queues, target) =
            (&f.ledger, &mut f.queues, DrainTarget::Notification(target));
        drains::stage_wake(objects, calls, ledger, queues, buffer, waits, target, now)
    });
    assert_eq!(wake, (Ok(true), 13));
    let release = world.counts(|f| {
        let (objects, buffer) = (&mut f.root.objects, &mut f.buffers.buffer);
        drains::stage_release(objects, buffer, root.process, Pool::Notification, target)
    });
    assert_eq!(release, (Ok(()), 3));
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
    assert_eq!(phase_zero(&mut world, t), 5);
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
    assert_eq!([t, p].map(|who| phase_zero(&mut world, who)), [4, 15]);
    // The server of P ends this call with a step at its endpoint, or with its reply.
    let (server, process) = (all[2], all[2].process);
    let endpoint = object(&world.fixture, process.slot, 2);
    let (drain, count) = world.counts(|f| {
        let (root, ledger, queues) = (&mut f.root, &mut f.ledger, &mut f.queues);
        let (objects, calls, buffer) = (&mut root.objects, &root.calls, &mut f.buffers.buffer);
        let (copies, waits) = (&mut *f.copies, &mut *f.waits);
        let drain = drains::stage_drain(
            objects, calls, ledger, queues, buffer, copies, waits, process, endpoint, now,
        );
        let own = WriteKey::Slot(Pool::Process, process.slot);
        drain.map(|_| buffer.stage(objects, own).expect("the slot of the server"))
    });
    assert!(drain.is_ok());
    assert_eq!([count, torn(&mut world, server, 0)], [15, 23]);
}

/// A reap has the most items at a child between two others, and that by a dying owner at its
/// first. Each other step of the destruction passes with the room of its items and not with
/// less, and each acknowledgement with the room of its own.
#[test]
fn a_reap_and_each_phase_have_at_most_the_items_of_the_contract() {
    let (mut world, o, children) = owner_of([4, 6, 8], true);
    let (root, now) = (world.root, world.now);
    for (child, requeues, items) in [(children[1], true, 10), (children[0], false, 7)] {
        let reap = world.counts(|f| {
            let (root, ledger, queues) = (&mut f.root, &mut f.ledger, &mut f.queues);
            let (objects, buffer) = (&mut root.objects, &mut f.buffers.buffer);
            let reaping = reaping::parties(objects, root.slots, child.process, o.process)?;
            let next = WriteKey::Slot(Pool::Process, children[requeues as usize + 1].process.slot);
            reaping::stage_reap(objects, ledger, queues, buffer, reaping, requeues, now)
                .map(|()| buffer.stage(objects, next).expect("the next sibling"))
        });
        assert_eq!(reap, (Ok(()), items));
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
