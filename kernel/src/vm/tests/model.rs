//! The takes of several processes in a random order from fixed seeds, against
//! a model of the pool that keeps the address of each frame in a list.
//!
//! Feature: krepi.kernel.kernel-memory

use super::*;

/// A generator of fixed seeds: xorshift64*.
struct Draw(u64);

impl Draw {
    /// The next value, below `bound`.
    fn below(&mut self, bound: u64) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d) % bound
    }
}

/// The model, written from the contract: the free frames in the order of
/// their takes to come, and for each process the frames that it holds in the
/// order of its takes.
struct Model {
    free: Vec<u64>,
    held: [Vec<u64>; PROCESSES],
}

impl Model {
    /// The frame that `next` gives: that of the take of the same process
    /// before the one that gave the frame.
    fn next(&self, frame: u64) -> Option<u64> {
        for held in &self.held {
            match held.iter().position(|taken| *taken == frame) {
                Some(0) => return None,
                Some(place) => return Some(held[place - 1]),
                None => {}
            }
        }
        None
    }
}

/// Checks that the pool answers as the model for every frame, for the bytes
/// next to it and for the pages beside the pool, and that the links towards
/// the heads, which no entry reads, are those of the model as well.
fn check(pool: &Pool<'_>, model: &Model, base: u64, frames: u64, place: &str) {
    assert_eq!(pool.free(), model.free.len() as u64, "{place}");
    for index in 0..frames + 1 {
        let frame = base + index * PAGE;
        assert_eq!(pool.next(frame), model.next(frame), "{place}: {frame:#x}");
        assert_eq!(pool.next(frame + 1), None, "{place}: {frame:#x}");
        assert_eq!(pool.next(frame - 1), None, "{place}: {frame:#x}");
    }
    assert_eq!(pool.next(base - PAGE), None, "{place}");
    let number = |frame: Option<&u64>| match frame {
        Some(frame) => ((frame - base) / PAGE) as u32,
        None => NONE,
    };
    for (slot, held) in model.held.iter().enumerate() {
        let head = pool.metadata[frames as usize * 4 + slot * 2];
        assert_eq!(head, number(held.last()), "{place}");
        for (index, frame) in held.iter().enumerate() {
            let previous = pool.metadata[number(Some(frame)) as usize * 4 + 1];
            assert_eq!(previous, number(held.get(index + 1)), "{place}");
        }
    }
}

/// Four processes take frames in turns that 64 fixed seeds draw, with calls
/// between them for references that do not resolve, until each pool has been
/// empty for some calls: every call gives the result of the model and leaves
/// the pool in its state.
#[test]
fn random_takes_give_what_the_model_gives() {
    let (mut objects, processes) = table();
    let mut seen = [0; 4];
    for seed in 1..=64 {
        let mut draw = Draw(0x5eed_0000 + seed);
        let frames = 1 + draw.below(24);
        let base = [BASE, 0x4000_0000, 0x1_2345_6000][draw.below(3) as usize];
        let mut metadata = [UNWRITTEN; 4 * 24 + 2 * SLOTS as usize];
        let mut pool = Pool::new(base, frames as u32, &mut metadata, SLOTS);
        let mut model = Model {
            free: (0..frames).map(|index| base + index * PAGE).collect(),
            held: [const { Vec::new() }; PROCESSES],
        };
        let mut empty = 0;
        while empty < 8 {
            let place = std::format!("seed {seed}, {} free", model.free.len());
            check(&pool, &model, base, frames, &place);
            let holder = draw.below(PROCESSES as u64) as usize;
            let (reference, expected) = if draw.below(4) == 0 {
                let (reference, error) = refused(processes[holder])[draw.below(7) as usize];
                (reference, Err(error))
            } else if model.free.is_empty() {
                (processes[holder], Err(Error::OutOfPages))
            } else {
                let frame = model.free.remove(0);
                model.held[holder].push(frame);
                (processes[holder], Ok(frame))
            };
            assert_eq!(pool.take(&mut objects, reference), expected, "{place}");
            seen[match expected {
                Ok(_) => 0,
                Err(Error::WrongPool) => 1,
                Err(Error::StaleReference) => 2,
                Err(_) => 3,
            }] += 1;
            empty += model.free.is_empty() as u32;
        }
        check(&pool, &model, base, frames, "the last state");
    }
    assert!(seen.iter().all(|count| *count >= 50), "{seen:?}");
}
