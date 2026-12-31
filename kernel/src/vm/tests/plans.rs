//! The plans of a commit, an `mprotect` and a decommit in their order, and the refusals
//! while one of them, or a zero plan of a revocation, is in flight.
//!
//! Feature: krepi.kernel.private-memory
//!
//! The fixture reads each plan. It takes only one of `Store` and `Invalidate` for an
//! unmap.

use super::rig::*;
use super::*;
use Call::*;
use Kind::{UserReadOnly as RO, UserReadWrite as RW};
use Outcome::*;
use std::vec;

/// The frame of the first page has held the bytes of another process.
#[test]
fn ex2_a_commit_maps_zeroed_frames_page_by_page() {
    let mut rig = Rig::new(4, 8, 4, 4);
    rig.region(B, 0, 1, 1);
    rig.fill(B, at(0), 1, 0xb6);
    rig.complete(B, Release(at(0)));
    rig.complete(A, Reserve(0x40_4000_0000, 2));
    let first = rig.call(A, Commit(0x40_4000_0000, 2));
    assert_eq!(first, Ok(Map(0x40_4000_0000, 0, RW)));
    assert_eq!(rig.acknowledge(A), Ok(Map(0x40_4000_1000, 1, RW)));
    assert_eq!(rig.acknowledge(A), Ok(Done));
    assert!(rig.frames[..2] == [[0; 4096]; 2]);
}

/// The frames 0 and 1, which another process has given back, are at the top of the free
/// stack in the other order, so the frames of the pages are not in their order.
#[test]
fn the_plans_of_512_pages_come_page_by_page_in_address_order() {
    let mut rig = Rig::new(514, 8, 512, 512);
    rig.region(B, 0, 2, 2);
    rig.complete(B, Release(at(0)));
    let frames = [1, 0].into_iter().chain(2..512);
    let pages = || (0..).map(at).zip(frames.clone());
    rig.complete(A, Reserve(at(0), 512));

    let maps = pages().map(|(page, frame)| Map(page, frame, RW));
    let commit = rig.run(A, Commit(at(0), 512));
    assert_eq!(commit, (maps.collect(), Done));

    let changes = pages().flat_map(|(page, frame)| [Unmap(page), Map(page, frame, RO)]);
    let mprotect = rig.run(A, Mprotect(at(0), 512, 1));
    assert_eq!(mprotect, (changes.collect(), Done));

    let returns = pages().flat_map(|(page, frame)| [Unmap(page), Zero(frame)]);
    let decommit = rig.run(A, Decommit(at(0), 512));
    assert_eq!(decommit, (returns.collect(), Done));
}

/// An `mprotect` of pages that all have the kind is done at once. It has no write phase,
/// so an armed fault-injection point does not stop it.
#[test]
fn ex3_an_mprotect_passes_over_the_pages_that_have_the_kind() {
    let mut rig = Rig::new(4, 8, 4, 4);
    rig.region(A, 0, 3, 3);
    rig.complete(A, Mprotect(at(0), 1, 1));
    rig.complete(A, Mprotect(at(2), 1, 1));
    let writable = Mprotect(at(0), 3, 3);
    let plans = [
        Unmap(at(0)),
        Map(at(0), 0, RW),
        Unmap(at(2)),
        Map(at(2), 2, RW),
    ];
    assert_eq!(rig.run(A, writable), (plans.to_vec(), Done));
    let before = rig.snapshot();
    for armed in [false, true] {
        let given = rig.enter(rig.processes[A], writable, armed);
        assert_eq!(given, Ok(Done));
        rig.unchanged(&before, "no page to change");
    }
}

/// Checks that every operation of A and its revocation are refused, before and after
/// the execution of its plan in flight, which it executes.
fn refuses_all(rig: &mut Rig) {
    for executed in [false, true] {
        if executed {
            rig.execute(A);
        }
        for call in [
            Reserve(at(0), 1),
            Reserve(0, 1),
            Commit(at(3), 1),
            Decommit(at(1), 1),
            Mprotect(at(1), 1, 1),
            Release(at(0)),
            Release(at(16)),
            Revoke,
        ] {
            rig.refuses(A, call, Error::InvalidState);
        }
    }
}

/// The plans of a commit, a decommit and an `mprotect` in a live region. Until the end
/// the frame of each plan is off the pool and its page in the usage.
#[test]
fn a_plan_in_flight_refuses_every_call_of_its_process() {
    for (call, plans, frame, usage) in [
        (Commit(at(2), 1), vec![Map(at(2), 2, RW)], 2, [3, 3]),
        (Decommit(at(0), 1), vec![Unmap(at(0)), Zero(0)], 0, [2, 1]),
        (
            Mprotect(at(0), 1, 1),
            vec![Unmap(at(0)), Map(at(0), 0, RO)],
            0,
            [2, 2],
        ),
    ] {
        let mut rig = Rig::new(8, 8, 8, 8);
        rig.region(A, 0, 4, 2);
        rig.region(A, 16, 1, 0);
        let mut given = rig.call(A, call);
        for plan in plans {
            assert_eq!(given, Ok(plan));
            refuses_all(&mut rig);
            assert_eq!(rig.seen(A).usage, [usage[0], 0]);
            assert!(!rig.stack().contains(&frame));
            given = rig.acknowledge(A);
        }
        assert_eq!(given, Ok(Done));
        assert_eq!(rig.seen(A).usage, [usage[1], 0]);
    }
}

/// The first zero plan of the revocation of a process with two frames.
#[test]
fn a_zero_plan_of_a_revocation_in_flight_refuses_the_next_step() {
    let mut rig = Rig::new(4, 8, 4, 4);
    rig.region(A, 0, 4, 2);
    rig.region(A, 16, 1, 0);
    rig.reset(A);
    assert_eq!(rig.call(A, Revoke), Ok(Zero(1)));
    for executed in [false, true] {
        if executed {
            rig.execute(A);
        }
        rig.refuses(A, Revoke, Error::InvalidState);
        assert_eq!((rig.seen(A).usage, rig.stack()), ([2, 0], vec![2, 3]));
    }
    assert_eq!(rig.acknowledge(A), Ok(Zero(0)));
    assert_eq!((rig.seen(A).usage, rig.stack()), ([1, 0], vec![1, 2, 3]));
    assert_eq!(rig.acknowledge(A), Ok(Again));
    assert_eq!(rig.call(A, Revoke), Ok(Done));
}
