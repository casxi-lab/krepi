//! The page pool: the words that `Pool::new` and `Pool::take` write, the
//! order of the frames, the refused takes and the walk along a chain.
//!
//! Feature: krepi.kernel.kernel-memory

use super::*;

/// The words of a free frame above the frame `below` on the free stack.
fn free(below: u32) -> [u32; 4] {
    [below, NONE, FREE, 0]
}

/// The words of a loaded frame between the frames `next` and `previous`.
fn loaded(next: u32, previous: u32) -> [u32; 4] {
    [next, previous, LOADED, 0]
}

/// The metadata of three frames and two process slots, with the two words
/// after it, which no function writes.
fn words(frames: [[u32; 4]; 3], heads: [u32; 2]) -> Vec<u32> {
    let mut words = frames.concat();
    words.extend([heads[0], 0, heads[1], 0, UNWRITTEN, UNWRITTEN]);
    words
}

/// `Pool::new` writes the words of each frame and of each process slot and no
/// other: every frame free, the lowest on top, and every chain empty. A take
/// changes the links of the frame, of the frame that headed the chain and the
/// head of its own process alone.
#[test]
fn the_metadata_links_the_stack_and_the_chains_in_both_directions() {
    let (mut objects, [first, second, ..]) = table();
    let mut metadata = [UNWRITTEN; 18];
    let mut pool = Pool::new(BASE, 3, &mut metadata, 2);
    let fresh = words([free(1), free(2), free(NONE)], [NONE, NONE]);
    assert_eq!(snapshot(&pool), (BASE, [3, 2, 0, 3], fresh));
    assert_eq!(pool.range(), (BASE, 3));

    // The take writes the link towards the head, whatever a free frame has.
    pool.metadata[1] = UNWRITTEN;
    assert_eq!(pool.take(&mut objects, second), Ok(BASE));
    let one = words([loaded(NONE, NONE), free(2), free(NONE)], [NONE, 0]);
    assert_eq!(snapshot(&pool), (BASE, [3, 2, 1, 2], one));

    assert_eq!(pool.take(&mut objects, second), Ok(BASE + PAGE));
    let two = [loaded(NONE, 1), loaded(0, NONE), free(NONE)];
    let two = words(two, [NONE, 1]);
    assert_eq!(snapshot(&pool), (BASE, [3, 2, 2, 1], two));

    assert_eq!(pool.take(&mut objects, first), Ok(BASE + 2 * PAGE));
    let three = [loaded(NONE, 1), loaded(0, NONE), loaded(NONE, NONE)];
    let (_, [.., count], held) = snapshot(&pool);
    assert_eq!((count, held), (0, words(three, [2, 1])));
}

/// `Pool::new` fits the words of the metadata, and panics when one is missing.
#[test]
#[should_panic(expected = "the len is 15 but the index is 15")]
fn metadata_without_room_for_every_process_slot_panics() {
    let mut metadata = [UNWRITTEN; 16];
    assert_eq!(Pool::new(BASE, 3, &mut metadata, 2).free(), 3);
    Pool::new(BASE, 3, &mut metadata[..15], 2);
}

/// The takes give the frames in address order from the base, here one of 4
/// GiB, and each leaves one frame fewer free.
#[test]
fn the_takes_give_the_frames_in_address_order() {
    let (mut objects, [process, ..]) = table();
    let mut metadata = [0; 40];
    let mut pool = Pool::new(0x1_0000_0000, 8, &mut metadata, 4);
    assert_eq!(pool.free(), 8);
    for index in 0..8 {
        let taken = pool.take(&mut objects, process);
        assert_eq!(taken, Ok(0x1_0000_0000 + index * PAGE));
        assert_eq!(pool.free(), 7 - index);
    }
}

/// A take of an empty pool is `OutOfPages`, and one for a reference that does
/// not resolve gives the error of the reference, also when the pool is empty;
/// none of them changes the pool.
#[test]
fn a_refused_take_changes_nothing() {
    let (mut objects, [process, other, ..]) = table();
    let mut metadata = [0; 16];
    let mut pool = Pool::new(BASE, 2, &mut metadata, 4);
    for _ in 0..2 {
        let before = snapshot(&pool);
        for (reference, error) in refused(process) {
            assert_eq!(pool.take(&mut objects, reference), Err(error));
            assert_eq!(snapshot(&pool), before, "{reference:?}");
        }
        while pool.free() > 0 {
            pool.take(&mut objects, process).expect("a free frame");
        }
    }
    let before = snapshot(&pool);
    for reference in [process, other] {
        assert_eq!(pool.take(&mut objects, reference), Err(Error::OutOfPages));
        assert_eq!(snapshot(&pool), before);
    }
}

/// From the frame of the last take, `next` gives the frames of a chain in the
/// reverse of the order of their takes and then none; it gives none for a free
/// frame and for an address that is not that of a frame of the pool. The
/// frames that another process takes in between are not on the chain.
#[test]
fn next_walks_a_chain_from_its_head() {
    let (mut objects, [first, second, ..]) = table();
    let mut metadata = [0; 40];
    let mut pool = Pool::new(BASE, 7, &mut metadata, 4);
    for process in [first, second, first, first, second] {
        pool.take(&mut objects, process).expect("a free frame");
    }
    let frame = |index: u64| BASE + index * PAGE;
    assert_eq!(pool.next(frame(3)), Some(frame(2)));
    assert_eq!(pool.next(frame(2)), Some(frame(0)));
    assert_eq!(pool.next(frame(0)), None);
    assert_eq!(pool.next(frame(4)), Some(frame(1)));
    assert_eq!(pool.next(frame(1)), None);
    // The free frames 5 and 6, of which the first has a link on the stack.
    assert_eq!(pool.next(frame(5)), None);
    assert_eq!(pool.next(frame(6)), None);
    // Pages above the pool, one whose number ends as that of frame 3; an address
    // within a frame; and others outside the pool.
    let beyond = [7, 8, (1 << 32) + 3].map(frame);
    let others = [frame(3) + 0x800, 0, BASE - PAGE, u64::MAX - 0xfff];
    for address in beyond.into_iter().chain(others) {
        assert_eq!(pool.next(address), None, "{address:#x}");
    }
}
