//! The host tests of a destruction that meets a revocation which the process has begun, and of
//! the threads that it has paused.
//!
//! Feature: krepi.kernel.process-lifecycle

use super::phases::{passes, step};
use super::*;
use crate::capabilities::TeardownResult;
use crate::objects::{Pool, WriteKey};
use Phase::{Asid, Bindings, Devices, Endpoints, Notifications, Table};

/// The deadline of the waits, and a time at which it has passed.
const DEADLINE: u64 = 253;
const LATE: u64 = 254;

/// The processes A, B, C, D, E and Q, and the root. The capability of A in its slot 6, which Q
/// has given it, is one to a notification. It has a child in the table of the process of each
/// letter of `children`, in this order, `r` being the root. The thread of a process with a
/// capital letter waits through this child.
fn family(children: &str) -> (World, [Party; 7]) {
    let (mut world, [a, b, c, d, e, q]) = World::new::<6>();
    let all = [a, b, c, d, e, q, world.root];
    world.notification(q, 2);
    world.give([q, a], handle(2), 15, 6);
    for (slot, letter) in (20..).zip(children.chars()) {
        let place = "abcdeqr".find(letter.to_ascii_lowercase());
        let who = all[place.expect("a process")];
        let source = world.give([a, who], handle(6), 2, slot);
        if letter.is_ascii_uppercase() {
            world.starts(who, WAIT, &[source, DEADLINE]);
        }
    }
    (world, all)
}

/// The same after A has begun to revoke the children, which pauses the threads, and the root
/// has killed A up to the step that meets the revocation. None of these makes a thread ready.
fn met(children: &str) -> (World, [Party; 7]) {
    let (mut world, all) = family(children);
    world.starts(all[0], REVOKE, &[handle(6)]);
    world.run(world.root);
    passes(&mut world, all[0], &[Devices, Endpoints(0), Bindings(0)]);
    passes(&mut world, all[0], &[Notifications(0), Table(0), Table(4)]);
    (world, all)
}

/// The first step of the revocation makes the threads of D and of C ready, in the order of the
/// removals, and not that of A, whose capability it removes too, or that of B, which waits for
/// the second. Both leave the slots of A as they are, and the next step closes them. The
/// deadline passes before and gives no second result.
#[test]
fn the_kill_of_a_revoker_ends_the_pauses_of_its_revocation() {
    let (mut world, [a, b, c, d, ..]) = met("DbaCcBd");
    world.now = LATE;
    world.returns();
    step(&mut world, a, Table(4), &[d, c]);
    step(&mut world, a, Table(4), &[b]);
    let revoked = [b, c, d].map(|who| world.registers(who));
    assert_eq!(revoked, [[15, 0, 0, 0, 0, 0]; 3]);
    let held = |world: &World| object(&world.fixture, a.process.slot, 6).pool != 0;
    assert!(held(&world));
    step(&mut world, a, Table(8), &[]);
    assert!(!held(&world));
}

/// The revocation of the capability of Q removes that of A with its children and ends the
/// pauses. The kill of A then finds no revocation: it makes no thread ready and closes the table
/// in one step for four slots.
#[test]
fn a_revocation_from_above_leaves_the_teardown_no_target() {
    let (mut world, [a, b, c, d, _, q, root]) = family("DbCcBd");
    world.starts(a, REVOKE, &[handle(6)]);
    world.starts(q, REVOKE, &[handle(2)]);
    let mut ready = world.ready();
    world.starts(q, REVOKE, &[handle(2)]);
    world.ok(q, REVOKE, &[handle(2)]);
    ready.extend([d, c, b].map(|who| who.thread.slot));
    assert_eq!(world.ready(), ready);
    world.run(root);
    passes(&mut world, a, &[Devices, Endpoints(0), Bindings(0)]);
    passes(&mut world, a, &[Notifications(0)]);
    passes(&mut world, a, &[0, 4, 8, 12, 16, 20, 24, 28].map(Table));
    passes(&mut world, a, &[Asid(false)]);
}

/// A waits through its capability when Q begins to revoke, and the kill of A ends its pause. The
/// step of Q that removes the capability then makes the thread of D ready and not that of A.
#[test]
fn a_capability_of_the_dying_process_gives_no_thread() {
    let (mut world, [a, _, _, d, _, q, root]) = family("D");
    world.starts(a, WAIT, &[handle(6), DEADLINE]);
    world.starts(q, REVOKE, &[handle(2)]);
    world.run(root);
    step(&mut world, a, Devices, &[]);
    world.run(q);
    let mut ready = world.ready();
    world.ok(q, REVOKE, &[handle(2)]);
    ready.push(d.thread.slot);
    assert_eq!(world.ready(), ready);
}

/// A step that removes four capabilities of five makes four threads ready, in the order of the
/// removals. The last is one of the root, whose thread is not paused. At its fault-injection
/// point or for a full write set the step fails and changes nothing. The write set has room for
/// one item less than the removals take with the slot of the process: these report a full one,
/// and the ends of the pauses do not.
#[test]
fn a_full_step_that_is_not_the_last_wakes_four_threads_in_order() {
    let (mut world, [a, b, c, d, e, _, root]) = met("DBECr");
    world.armed = true;
    let injected = world.kill(root, handle(2));
    world.armed = false;
    let (_, count) = world.counts(|f| {
        let (objects, buffer) = (&f.root.objects, &mut f.buffers.buffer);
        let torn = (f.root.capabilities).teardown_step(objects, buffer, a.process, 4);
        assert_eq!(torn, Ok(TeardownResult::Next(4)));
        buffer.stage(objects, WriteKey::Slot(Pool::Process, a.process.slot))
    });
    world.fixture.fill(None, count - 1);
    let errors = [injected, world.kill(root, handle(2))].map(Result::err);
    let [fault, full] = [LifecycleError::InjectedFault, LifecycleError::InvalidState];
    assert_eq!(errors, [Some(fault), Some(full)]);
    step(&mut world, a, Table(4), &[d, b, e, c]);
    passes(&mut world, a, &[Table(4), Table(8)]);
}
