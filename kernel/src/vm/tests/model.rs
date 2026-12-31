//! The takes and the returns of several processes in a random order from fixed
//! seeds, against a model of the pool that keeps the address of each frame in a
//! list.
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
    /// The frames that `next` and `previous` give, of the takes of the same process
    /// before and after the one that gave the frame, and the kind of the frame.
    fn links(&self, frame: u64) -> (Option<u64>, Option<u64>, u32) {
        for held in &self.held {
            if let Some(place) = held.iter().position(|taken| *taken == frame) {
                let next = place.checked_sub(1).map(|place| held[place]);
                return (next, held.get(place + 1).copied(), LOADED);
            }
        }
        (None, None, FREE)
    }
}

/// Checks that the pool answers as the model for every frame, for the bytes
/// next to it and for the pages beside the pool, and for the head of every chain.
fn check(pool: &Pool<'_>, model: &Model, base: u64, frames: u64, place: &str) {
    let links = |frame| (pool.next(frame), pool.previous(frame), pool.kind(frame));
    assert_eq!(pool.free(), model.free.len() as u64, "{place}");
    for index in 0..frames + 1 {
        let frame = base + index * PAGE;
        assert_eq!(links(frame), model.links(frame), "{place}: {frame:#x}");
        assert_eq!(links(frame + 1), (None, None, FREE), "{place}: {frame:#x}");
        assert_eq!(links(frame - 1), (None, None, FREE), "{place}: {frame:#x}");
    }
    assert_eq!(links(base - PAGE), (None, None, FREE), "{place}");
    for (slot, held) in (0..).zip(&model.held) {
        assert_eq!(pool.head(slot), held.last().copied(), "{place}");
    }
}

/// Four processes take frames in turns that 64 fixed seeds draw, with returns of
/// any frame of a chain and calls for references that do not resolve between
/// them, until each pool has been empty for some calls: every call gives the
/// result of the model and leaves the pool in its state.
#[test]
fn random_takes_and_returns_give_what_the_model_gives() {
    let (mut objects, processes) = table();
    let mut seen = [0; 5];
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
            empty += model.free.is_empty() as u32;
            let holder = draw.below(PROCESSES as u64) as usize;
            let held = &mut model.held[holder];
            if !held.is_empty() && draw.below(5) == 0 {
                let frame = held.remove(draw.below(held.len() as u64) as usize);
                pool.give_back(holder as u32, frame);
                model.free.insert(0, frame);
                seen[4] += 1;
                continue;
            }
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
        }
        check(&pool, &model, base, frames, "the last state");
    }
    assert!(seen.iter().all(|count| *count >= 50), "{seen:?}");
}
