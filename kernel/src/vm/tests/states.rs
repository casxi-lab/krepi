//! The state that each of the five operations leaves, and the places and the rows of
//! new regions.
//!
//! Feature: krepi.kernel.private-memory

use super::rig::*;
use super::*;
use Call::*;
use Kind::{UserReadOnly as RO, UserReadWrite as RW};
use std::vec;

/// The operations on a region of the pages 511 to 513, on the two sides of a 2 MiB
/// boundary. Its commit takes the level 2 table of the window and the level 3 tables
/// of the slots 0 and 1, which stay after the decommit and the release.
#[test]
fn each_operation_leaves_the_state_that_the_contract_gives() {
    let mut rig = Rig::new(6, 8, 6, 6);
    let region = |count| vec![(at(511), 3, count, None)];
    let after = |regions, usage, chain, pages| Seen {
        regions,
        slots: vec![0, 1],
        usage: [usage, 0],
        chain,
        pages,
        tables: 3,
        ..Seen::default()
    };
    let reserved = Seen {
        regions: region(0),
        ..Seen::default()
    };
    let (first, second) = ((at(511), 0, RW), (at(512), 1, RW));
    let read_only = (at(512), 1, RO);
    for (call, seen, stack) in [
        (Reserve(at(511), 3), reserved, vec![0, 1, 2, 3, 4, 5]),
        (
            Commit(at(511), 2),
            after(region(2), 2, vec![1, 0], vec![first, second]),
            vec![2, 3, 4, 5],
        ),
        (
            Mprotect(at(512), 1, 1),
            after(region(2), 2, vec![1, 0], vec![first, read_only]),
            vec![2, 3, 4, 5],
        ),
        (
            Decommit(at(511), 1),
            after(region(1), 1, vec![1], vec![read_only]),
            vec![0, 2, 3, 4, 5],
        ),
        (
            Release(at(511)),
            after(vec![], 0, vec![], vec![]),
            vec![1, 0, 2, 3, 4, 5],
        ),
    ] {
        assert_eq!(rig.complete(A, call), 1);
        assert_eq!(rig.seen(A), seen, "{call:x?}");
        assert_eq!(rig.stack(), stack, "{call:x?}");
        assert_eq!(rig.seen(B), Seen::default(), "{call:x?}");
    }
}

/// The second region takes the gap between two others and the third the end, as no gap
/// holds it. An empty window holds one region of all its pages.
#[test]
fn ex1_a_region_goes_into_the_lowest_gap_that_fits() {
    let mut rig = Rig::new(1, 8, 1, 1);
    rig.region(A, 0, 2, 0);
    rig.region(A, 4, 2, 0);
    let place = rig.call(A, Reserve(0, 2));
    assert_eq!(place, Ok(Outcome::Start(0x40_4000_2000)));
    let place = rig.call(A, Reserve(0, 3));
    assert_eq!(place, Ok(Outcome::Start(0x40_4000_6000)));
    let place = rig.call(B, Reserve(0, 262_144));
    assert_eq!(place, Ok(Outcome::Start(0x40_4000_0000)));
}

/// The rows are linked in address order in both directions, which `rows` checks, and a
/// new region takes the lowest row that is free, wherever it lies.
#[test]
fn a_region_takes_the_lowest_free_row() {
    let mut rig = Rig::new(1, 5, 1, 1);
    for page in [40, 10, 30, 20] {
        rig.region(A, page, 1, 0);
    }
    assert_eq!(rig.rows(A), [1, 3, 2, 0]);
    for page in [30, 10] {
        rig.complete(A, Release(at(page)));
    }
    assert_eq!(rig.rows(A), [3, 0]);
    let mut order = Vec::new();
    for page in [50, 0, 25] {
        rig.region(A, page, 1, 0);
        order.push(rig.rows(A));
    }
    let expected = [vec![3, 0, 1], vec![2, 3, 0, 1], vec![2, 3, 4, 0, 1]];
    assert_eq!(order, expected);
}

/// The rows in use fill the four words of their set. In each word, a release frees a row,
/// and the next region takes it.
#[test]
fn a_region_takes_a_row_of_every_word() {
    let mut rig = Rig::new(1, 256, 1, 1);
    for page in 0..256 {
        rig.region(A, page, 1, 0);
    }
    for row in [0, 63, 64, 128, 255] {
        rig.refuses(A, Reserve(0, 1), Error::RegionTableFull);
        rig.complete(A, Release(at(row)));
        rig.region(A, 256 + row, 1, 0);
        assert_eq!(rig.rows(A).last(), Some(&(row as usize)));
    }
}
