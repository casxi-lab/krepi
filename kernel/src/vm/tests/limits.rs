//! The constants of the window with its neighbours, the forms of the arguments at
//! their limits and one beyond, and the four limits of a commit.
//!
//! Feature: krepi.kernel.private-memory

use super::rig::*;
use super::*;
use crate::address_space::{
    BOOT_INFO, BUNDLE_WINDOW_END, EL0_END, EL0_START, ROOT_IMAGE_END, ROOT_STACK_TOP,
};
use crate::loader::{IMAGE_BASE, IMAGE_END};
use Call::*;

/// The window is the slot 257 of 1 GiB, inside the EL0 window. The boot ranges of
/// the root, from 0x4000000000 to 0x4020000000, and the image window lie in the
/// slot below it.
#[test]
fn the_window_shares_no_slot_with_its_neighbours() {
    assert_eq!((VM_START, VM_END), (0x40_4000_0000, 0x40_8000_0000));
    assert_eq!((VM_END - VM_START) / PAGE, 262_144);
    assert_eq!((VM_START >> 30, (VM_END - 1) >> 30), (257, 257));
    let window = EL0_START..EL0_END;
    assert!(window.contains(&VM_START) && window.contains(&(VM_END - 1)));
    assert_eq!((BOOT_INFO, BUNDLE_WINDOW_END), (0x40_0000_0000, IMAGE_BASE));
    assert_eq!((IMAGE_BASE, IMAGE_END), (0x40_2000_0000, VM_START));
    for end in [ROOT_IMAGE_END, ROOT_STACK_TOP, BUNDLE_WINDOW_END, IMAGE_END] {
        assert_eq!((end - 1) >> 30, 256, "{end:#x}");
    }
}

/// The module `objects` refuses a capacity record with one row more for each process
/// than `MAX_REGIONS`, by a constant of its own.
#[test]
fn the_bounds_are_those_of_the_contract() {
    assert_eq!((MAX_REGIONS, MAX_CALL_PAGES, RELEASE_BATCH), (256, 512, 64));
    assert_eq!(MAX_POOL_PAGES, 4_194_304);
    let accepts = |rows: usize| {
        let fields = [1, 1, 1, 1, 1, 1, rows as u32, 0, 0, 0, 0, 0];
        let bytes: Vec<u8> = fields
            .iter()
            .flat_map(|field| field.to_le_bytes())
            .collect();
        validate_capacities(&bytes, u64::MAX, 1, 1, 0).is_ok()
    };
    assert!(accepts(MAX_REGIONS) && !accepts(MAX_REGIONS + 1));
}

/// A commit, a decommit and an `mprotect` take 1 to 512 pages that end at the end of
/// the window at the latest. The count of pages is checked before the window, and
/// both before the region.
#[test]
fn the_ranges_are_checked_at_their_limits() {
    let mut rig = Rig::new(512, 8, 512, 512);
    let (last, most) = (at(262_143), at(262_144 - 512));
    rig.complete(A, Reserve(most, 512));
    for (address, pages) in [(most, 512), (last, 1)] {
        for call in [
            Commit(address, pages),
            Mprotect(address, pages, 1),
            Mprotect(address, pages, 3),
            Decommit(address, pages),
        ] {
            assert_eq!(rig.complete(A, call), 1, "{call:x?}");
        }
    }
    let ranges: [fn(u64, u64) -> Call; 3] = [Commit, Decommit, |address, pages| {
        Mprotect(address, pages, 1)
    }];
    for range in ranges {
        for (address, pages, error) in [
            (most + 0x800, 1, Error::Alignment),
            (most, 0, Error::Length),
            (most, 513, Error::Length),
            (at(0), 513, Error::Length),
            (at(0), u64::MAX, Error::Length),
            (most + PAGE, 512, Error::Window),
            (last, 2, Error::Window),
            (VM_END, 1, Error::Window),
            (VM_START - PAGE, 1, Error::Window),
            (0, 1, Error::Window),
            (u64::MAX - 0xfff, 1, Error::Window),
        ] {
            rig.refuses(A, range(address, pages), error);
        }
    }
}

/// A reserve takes any number of pages that the window has, also when their bytes do
/// not fit 64 bits, and a release an address of the window.
#[test]
fn a_reserve_and_a_release_stay_in_the_window() {
    let mut rig = Rig::new(1, 8, 1, 1);
    for pages in [262_145, 1 << 52, (1 << 52) + 1, u64::MAX] {
        rig.refuses(A, Reserve(0, pages), Error::Window);
        rig.refuses(A, Reserve(at(0), pages), Error::Window);
    }
    rig.refuses(A, Reserve(at(1), 262_144), Error::Window);
    rig.refuses(A, Reserve(VM_START - PAGE, 1), Error::Window);
    for address in [0, VM_START - PAGE, VM_END, u64::MAX - 0xfff] {
        rig.refuses(A, Release(address), Error::Window);
    }
    assert_eq!(rig.complete(A, Reserve(at(0), 262_144)), 1);
    assert_eq!(rig.complete(A, Release(at(0))), 1);
}

/// Of the values of a protection, 1 and 3 are accepted. The execute bit with the read
/// bit is refused as a right, and every other value for its form.
#[test]
fn a_protection_is_read_with_or_without_write() {
    let mut rig = Rig::new(1, 8, 1, 1);
    rig.region(A, 0, 1, 1);
    for protection in [0, 2, 4, 6, 8, 9, 1 << 63] {
        rig.refuses(A, Mprotect(at(0), 1, protection), Error::Protection);
    }
    for protection in [5, 7] {
        rig.refuses(A, Mprotect(at(0), 1, protection), Error::ExecuteDenied);
    }
    for (protection, kind) in [(1, Kind::UserReadOnly), (3, Kind::UserReadWrite)] {
        rig.complete(A, Mprotect(at(0), 1, protection));
        assert_eq!(rig.seen(A).pages, [(at(0), 0, kind)]);
    }
}

/// The flags of a segment of an image, 4 to read, 6 to read and write and 5 to read
/// and execute, are no protections, and a commit beyond the limit of the process is
/// refused as well.
#[test]
fn ex5_a_refused_request_changes_nothing() {
    let mut rig = Rig::new(8, 8, 8, 2);
    rig.region(A, 0, 3, 2);
    rig.fill(A, at(0), 2, 0xa5);
    rig.refuses(A, Mprotect(at(0), 1, 4), Error::Protection);
    rig.refuses(A, Mprotect(at(0), 1, 6), Error::Protection);
    rig.refuses(A, Mprotect(at(0), 1, 5), Error::ExecuteDenied);
    rig.refuses(A, Commit(at(2), 1), Error::QuotaExceeded);
}

/// A limit of 3 pages, a cap of 3 and a pool of 3 frames, each with room by the
/// others, take 3 pages and refuse 4 at once and one more.
#[test]
fn a_commit_goes_up_to_the_limit_the_cap_and_the_free_frames() {
    for (mut rig, error) in [
        (Rig::new(16, 8, 16, 3), Error::QuotaExceeded),
        (Rig::new(16, 8, 3, 16), Error::CommitLimit),
        (Rig::new(3, 8, 16, 16), Error::OutOfPages),
    ] {
        rig.complete(A, Reserve(at(0), 8));
        rig.refuses(A, Commit(at(0), 4), error);
        rig.complete(A, Commit(at(0), 3));
        rig.refuses(A, Commit(at(3), 1), error);
    }
}

/// The first commit across two 2 MiB slots needs the level 2 table of the window and
/// two level 3 tables. A later one needs none in a slot that has its table.
#[test]
fn a_commit_goes_up_to_the_free_tables() {
    let mut rig = Rig::new(16, 8, 16, 16);
    rig.complete(A, Reserve(at(0), 2_048));
    rig.spaces[A].used = 30;
    rig.refuses(A, Commit(at(511), 2), Error::OutOfTables);
    rig.spaces[A].used = 29;
    rig.complete(A, Commit(at(511), 2));
    assert_eq!(rig.spaces[A].used, 32);
    rig.refuses(A, Commit(at(1_024), 1), Error::OutOfTables);
    rig.refuses(A, Commit(at(1_023), 2), Error::OutOfTables);
    rig.complete(A, Commit(at(0), 1));
}

/// With one table free, a commit beside a slot in use takes it as its level 3 table, in
/// each word of the set: it finds the slot, and so the level 2 table of the window. Then
/// no table is free, and another page of the first slot needs none.
#[test]
fn a_commit_finds_the_slots_of_every_word() {
    for word in 0..8 {
        let mut rig = Rig::new(3, 8, 3, 3);
        rig.region(A, 0, 262_144, 0);
        rig.complete(A, Commit(at(word * 64 * 512), 1));
        rig.spaces[A].used = 31;
        rig.complete(A, Commit(at((word * 64 + 1) * 512), 1));
        rig.complete(A, Commit(at(word * 64 * 512 + 1), 1));
        let slot = word as usize * 64;
        assert_eq!(rig.seen(A).slots, [slot, slot + 1]);
    }
}

/// With 200 pages committed, 100 more are beyond the limit of 288, and 57 beyond the
/// cap of 256. Neither call takes a frame: a take writes the link of the frame towards
/// the head, which has no meaning in a free one. Once 44 pages are given back, the
/// first of the calls succeeds.
#[test]
fn a_commit_over_the_quota_takes_no_frame_and_succeeds_after_a_decommit() {
    let mut rig = Rig::new(400, 8, 256, 288);
    rig.region(A, 0, 200, 200);
    rig.complete(A, Reserve(at(512), 100));
    rig.fill(A, at(0), 200, 0xa5);
    for frame in rig.stack() {
        rig.pool.metadata[frame as usize * 4 + 1] = UNWRITTEN;
    }
    rig.refuses(A, Commit(at(512), 100), Error::QuotaExceeded);
    rig.refuses(A, Commit(at(512), 57), Error::CommitLimit);
    rig.complete(A, Decommit(at(156), 44));
    rig.complete(A, Commit(at(512), 100));
    let seen = rig.seen(A);
    assert_eq!((seen.usage, seen.slots), ([256, 0], std::vec![0, 1]));
    assert!(rig.frames[..156].iter().all(|bytes| *bytes == [0xa5; 4096]));
}
