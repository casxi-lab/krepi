//! The revocation of the frames of a process whose tables have been reset.
//!
//! Feature: krepi.kernel.private-memory

use super::rig::*;
use super::*;
use Call::*;
use Outcome::*;

/// A holds 65 frames: 0 to 3 loaded, 68 to 73 of a region of 70 pages after one step of
/// its release, and 74 to 128 of one of 55 pages. The steps return them from the head of
/// the chain, the last one taken first, each to the item of its kind, and the rows stay
/// until the end. B keeps the frame 129.
#[test]
fn a_revocation_of_65_frames_takes_three_steps() {
    let mut rig = Rig::new(130, 8, 130, 130);
    for _ in 0..4 {
        rig.load(A);
    }
    rig.region(A, 0, 70, 70);
    rig.region(A, 100, 55, 55);
    rig.region(B, 0, 1, 1);
    rig.fill(B, at(0), 1, 0x6b);
    assert_eq!(rig.run(A, Release(at(0))).1, Again);
    rig.reset(A);
    let chain: Vec<u32> = (68..=128).rev().chain([3, 2, 1, 0]).collect();
    let start = rig.seen(A);
    assert_eq!((start.usage, start.chain), ([61, 4], chain.clone()));
    assert_eq!(start.loaded, [3, 2, 1, 0]);
    let (other, regions) = (rig.seen(B), start.regions);

    for (frames, end, usage) in [
        (&chain[..64], Again, [0, 1]),
        (&chain[64..], Again, [0, 0]),
        (&[], Done, [0, 0]),
    ] {
        let zeros = frames.iter().map(|frame| Zero(*frame)).collect();
        assert_eq!(rig.run(A, Revoke), (zeros, end));
        let seen = rig.seen(A);
        assert_eq!(seen.usage, usage);
        let rows = if end == Again { &regions[..] } else { &[] };
        assert_eq!(seen.regions, rows);
    }
    assert_eq!(rig.seen(A), Seen::default());
    assert_eq!(rig.spaces[A].head, Regions::new());
    let released = (4..68).rev();
    let stack: Vec<u32> = (0..4).chain(68..129).chain(released).collect();
    assert_eq!(rig.stack(), stack);
    assert!(rig.frames[..129].iter().all(|bytes| *bytes == [0; 4096]));
    assert_eq!(rig.seen(B), other);
    assert!(rig.frames[129] == [0x6b; 4096]);
}

/// A step returns 64 frames at most, and the call that finds no frame completes the
/// revocation without a plan.
#[test]
fn the_steps_of_a_revocation_follow_the_number_of_frames() {
    for (frames, end) in [(0, Done), (1, Again), (64, Again)] {
        let mut rig = Rig::new(64, 8, 64, 64);
        rig.region(A, 0, 64, frames);
        rig.reset(A);
        let (plans, given) = rig.run(A, Revoke);
        assert_eq!((plans.len() as u64, given), (frames, end));
        assert_eq!(rig.call(A, Revoke), Ok(Done), "{frames}");
        assert_eq!(rig.spaces[A].head, Regions::new());
        assert_eq!(rig.stack().len(), 64);
    }
}
