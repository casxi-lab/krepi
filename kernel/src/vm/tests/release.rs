//! The release of a region: a plan held before its execution and before its
//! acknowledgement, and the steps of a region of more than 64 pages.
//!
//! Feature: krepi.kernel.private-memory

use super::rig::*;
use super::*;
use Call::*;
use Kind::UserReadWrite as RW;
use Outcome::*;
use std::vec;

/// The first page of a release held: its unmap before (0) and after (1) the execution,
/// and then its zero plan before (2) and after (3).
///
/// A has the committed pages 0 to 2, whose region it releases, filled with 0xa5, on the
/// frames 0 to 2, and a region of the pages 16 and 17, of which 16 is committed on the
/// frame 3. B has a region of 2 pages, and 12 frames are free.
fn held(hold: usize) -> Rig {
    let mut rig = Rig::new(16, 8, 16, 16);
    rig.region(A, 0, 3, 3);
    rig.region(A, 16, 2, 1);
    rig.region(B, 0, 2, 0);
    rig.fill(A, at(0), 3, 0xa5);
    assert_eq!(rig.call(A, Release(at(0))), Ok(Unmap(at(0))));
    if hold > 0 {
        rig.execute(A);
    }
    if hold > 1 {
        assert_eq!(rig.acknowledge(A), Ok(Zero(0)));
    }
    if hold > 2 {
        rig.execute(A);
    }
    rig
}

/// The state while the first page is held. The region is pending with its progress at
/// its end from the first call on. The count, the usage and the pool stay; only the
/// execution of the unmap removes the page, and only that of the zero plan its bytes.
fn first_page_held(hold: usize) -> Seen {
    let mut pages = vec![(at(0), 0, RW), (at(1), 1, RW), (at(2), 2, RW)];
    pages.push((at(16), 3, RW));
    if hold > 0 {
        pages.remove(0);
    }
    Seen {
        regions: vec![(at(0), 3, 3, Some(3)), (at(16), 2, 1, None)],
        slots: vec![0],
        busy: true,
        usage: [4, 0],
        chain: vec![3, 2, 1, 0],
        loaded: vec![],
        pages,
        tables: 2,
    }
}

/// While a plan is held, the calls of A in the region are pending and its others refused
/// for the plan, and B takes frames that are not those of A.
#[test]
fn a_held_plan_keeps_its_frame_off_the_pool_and_its_page_in_the_usage() {
    for hold in 0..4 {
        let mut rig = held(hold);
        let zeroed = if hold == 3 { 0 } else { 0xa5 };
        let bytes = [[zeroed; 4096], [0xa5; 4096], [0xa5; 4096]];
        assert_eq!(rig.seen(A), first_page_held(hold), "{hold}");
        assert_eq!(rig.stack(), (4..16).collect::<Vec<_>>(), "{hold}");
        assert!(rig.frames[..3] == bytes, "{hold}");

        for call in [Commit(at(0), 1), Decommit(at(1), 1), Mprotect(at(1), 1, 1)] {
            rig.refuses(A, call, Error::Pending);
        }
        for call in [
            Commit(at(17), 1),
            Decommit(at(16), 1),
            Mprotect(at(16), 1, 1),
            Reserve(0, 1),
            Reserve(at(1), 1),
            Reserve(at(32), 1),
            Release(at(0)),
            Release(at(16)),
            Revoke,
        ] {
            rig.refuses(A, call, Error::InvalidState);
        }

        let maps = vec![Map(at(0), 4, RW), Map(at(1), 5, RW)];
        assert_eq!(rig.run(B, Commit(at(0), 2)), (maps, Done), "{hold}");
        assert_eq!(rig.seen(B).usage, [2, 0], "{hold}");
        assert_eq!(rig.stack(), (6..16).collect::<Vec<_>>(), "{hold}");
        assert_eq!(rig.seen(A), first_page_held(hold), "{hold}");
        assert!(rig.frames[..3] == bytes, "{hold}");
    }
}

/// Each acknowledgement of a zero plan returns one frame, zeroed, to the top of the free
/// stack, and one page to the quota; the last one completes the region.
#[test]
fn the_acknowledgement_of_a_zero_plan_returns_the_frame_with_its_page() {
    let mut rig = held(0);
    let mut given = Ok(Unmap(at(0)));
    for frame in 0..3 {
        let page = frame as u64;
        assert_eq!(given, Ok(Unmap(at(page))));
        assert_eq!(rig.acknowledge(A), Ok(Zero(frame)));
        assert_eq!(rig.seen(A).usage, [4 - page, 0]);
        given = rig.acknowledge(A);
        let seen = rig.seen(A);
        assert_eq!(seen.usage, [3 - page, 0]);
        assert_eq!(seen.regions.len(), if frame == 2 { 1 } else { 2 });
        if frame < 2 {
            assert_eq!(seen.regions[0], (at(0), 3, 2 - page, Some(3)));
        }
        assert_eq!(rig.stack()[0], frame);
        assert!(rig.frames[frame as usize] == [0; 4096]);
    }
    assert_eq!(given, Ok(Done));
    let left = Seen {
        regions: vec![(at(16), 2, 1, None)],
        slots: vec![0],
        usage: [1, 0],
        chain: vec![3],
        pages: vec![(at(16), 3, RW)],
        tables: 2,
        ..Seen::default()
    };
    assert_eq!(rig.seen(A), left);
    let returned = [2, 1, 0].into_iter().chain(4..16);
    assert_eq!(rig.stack(), returned.collect::<Vec<_>>());
}

/// The calls examine the pages 0 to 63, 64 to 127, and 128 and 129.
#[test]
fn ex4_a_release_of_130_pages_takes_three_calls() {
    let mut rig = Rig::new(130, 8, 130, 130);
    rig.region(A, 0, 130, 130);
    for (pages, end) in [(0..64, Again), (64..128, Again), (128..130, Done)] {
        let (progress, left) = (pages.end, 130 - pages.end);
        let plans = pages.flat_map(|page| [Unmap(at(page)), Zero(page as u32)]);
        let step = rig.run(A, Release(at(0)));
        assert_eq!(step, (plans.collect(), end));
        let seen = rig.seen(A);
        assert_eq!((seen.usage, seen.busy), ([left, 0], false));
        let region = (at(0), 130, left, Some(progress));
        let regions = if left > 0 { vec![region] } else { vec![] };
        assert_eq!(seen.regions, regions);
    }
    let returned: Vec<u32> = (0..130).rev().collect();
    assert_eq!(rig.stack(), returned);
}

/// Between two calls of a release no plan is in flight, so only the region itself is
/// refused, and the next call goes on at the page 64.
#[test]
fn between_two_steps_only_the_region_is_pending() {
    let mut rig = Rig::new(132, 8, 132, 132);
    rig.region(A, 0, 130, 130);
    assert_eq!(rig.run(A, Release(at(0))).1, Again);
    for call in [
        Commit(at(0), 1),
        Decommit(at(64), 1),
        Mprotect(at(64), 1, 1),
    ] {
        rig.refuses(A, call, Error::Pending);
    }
    rig.refuses(A, Reserve(at(129), 2), Error::Overlap);
    rig.region(A, 130, 2, 1);
    assert_eq!(rig.call(A, Release(at(0))), Ok(Unmap(at(64))));
}

/// A step without a committed page ends in the `release` itself, and a region whose last
/// committed page has returned is complete before its end.
#[test]
fn a_step_without_a_committed_page_gives_no_plan() {
    let mut rig = Rig::new(4, 8, 4, 4);
    rig.region(A, 0, 300, 0);
    assert_eq!(rig.call(A, Release(at(0))), Ok(Done));
    assert_eq!(rig.seen(A), Seen::default());

    rig.region(A, 0, 130, 0);
    rig.complete(A, Commit(at(129), 1));
    for progress in [64, 128] {
        assert_eq!(rig.call(A, Release(at(0))), Ok(Again));
        let seen = rig.seen(A);
        let region = (at(0), 130, 1, Some(progress));
        assert_eq!((seen.regions, seen.busy), (vec![region], false));
    }
    let last = rig.run(A, Release(at(0)));
    assert_eq!(last, (vec![Unmap(at(129)), Zero(0)], Done));
    assert_eq!(rig.seen(A).regions, []);

    rig.region(A, 0, 130, 0);
    rig.complete(A, Commit(at(3), 1));
    let only = rig.run(A, Release(at(0)));
    assert_eq!(only, (vec![Unmap(at(3)), Zero(0)], Done));
    assert_eq!(rig.seen(A).regions, []);
}
