//! Random operations of several threads against the model of the parent
//! module, which every write-back is compared with.
//!
//! Feature: krepi.kernel.ipc
//!
//! The seeds are fixed. The threads call, receive and reply in the order in
//! which the scheduler chooses them, with and without a deadline and a
//! transfer; between two operations a wait expires, an endpoint is drained, a
//! reply capability is closed, a notification is released, every capability to
//! an endpoint is revoked or a process is destroyed and replaced. The ticks
//! between them use the budgets up, so contexts run out and come back. A run
//! begins in the last 400,000 ticks of a period, so that a thread also runs
//! across its end, on its own context or on one that it borrows. In the runs
//! that begin without a loan some threads are of the class background.
//!
//! The reads of the walk of a call are not counted: they go through the
//! functions that read the records, which hold no counter, and a counter would
//! be code of the module. The rings of `cycles.rs` walk the longest chains.

use super::*;
use std::collections::BTreeSet;
use std::format;

/// The threads. A chain of all of them holds more than the greatest number of
/// loans.
const THREADS: usize = 10;

/// The runs, each with a seed of its own.
const SEEDS: u64 = 240;

/// The operations of a run.
const STEPS: usize = 160;

/// The loans with which a run begins, by its seed.
const LOANS: [usize; 4] = [0, 3, 7, 8];

/// A step of a run by its number, which it prints when a check fails in it.
struct Step(usize);

impl Drop for Step {
    fn drop(&mut self) {
        if std::thread::panicking() {
            std::println!("a check failed in the step {}", self.0);
        }
    }
}

/// A xorshift generator.
struct Random(u64);

impl Random {
    /// The next number below `n`.
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 16) % n
    }

    /// The next index of `n` items.
    fn index(&mut self, n: usize) -> usize {
        self.below(n as u64) as usize
    }
}

/// What an operation gave, by its name.
fn named(operation: &str, given: Operated) -> String {
    match given {
        Ok(Returned::Results(Outcome::Success(_))) => format!("{operation} Success"),
        Ok(Returned::Results(outcome)) => format!("{operation} {outcome:?}"),
        Ok(Returned::Blocked) => format!("{operation} Blocked"),
        Err(error) => format!("{operation} {error:?}"),
    }
}

/// One operation of the thread `at` at `now`, and its name with its result.
fn operate(world: &mut World, random: &mut Random, at: usize, now: u64) -> String {
    let deadline = match random.below(8) {
        0 => now,
        1..=3 => now + 1 + random.below(20_000),
        _ => 0,
    };
    let holds = world.threads[at].reply.is_some();
    match random.below(20) {
        0..=2 if holds => named("reply", world.reply(at, [now, 7], now)),
        3 if holds => format!("delete {:?}", world.delete(at, now)),
        0..=9 => {
            if random.below(3) == 0 {
                let mode = [TransferMode::Copy, TransferMode::Move][random.index(2)];
                world.offer(at, mode);
            }
            // Every other call goes to the next thread, so that chains grow.
            let next = (at + 1) % THREADS;
            let place = [next, random.index(world.places.len())][random.index(2)];
            named("call", world.call(at, place, deadline, now))
        }
        10..=17 => {
            // The first thread has a second endpoint.
            let place = if at == 0 && random.below(2) == 0 {
                THREADS
            } else {
                at
            };
            named("receive", world.receive(at, place, deadline, now))
        }
        _ => "nothing".into(),
    }
}

/// One event at `now` that a composer brings to the waits of other threads.
fn disturb(world: &mut World, random: &mut Random, now: u64) {
    let (at, place) = (random.index(THREADS), random.index(world.places.len()));
    match random.below(40) {
        0..=3 => assert!(world.settle(at, TIMEOUT, now).is_ok()),
        4 | 5 => {
            world.drain(place, now);
        }
        6 => world.forget(place, now),
        7 => world.replace(at, now),
        8..=10 => world.release_signal(at),
        _ => {}
    }
    // A thread that a revocation paused is of no more use.
    let paused = world.threads.iter().position(|thread| thread.stopped);
    if let Some(paused) = paused.filter(|_| random.below(8) == 0) {
        world.replace(paused, now);
    }
}

#[test]
fn random_operations_agree_with_the_model_after_every_write_back() {
    let (mut seen, mut counts, mut crossed) = (BTreeSet::new(), [0; 11], [0; 2]);
    for seed in 1..=SEEDS {
        std::println!("the run of the seed {seed}");
        let loans = LOANS[seed as usize % LOANS.len()];
        let threads: Vec<(Class, u64)> = (0..THREADS)
            .map(|at| {
                if loans == 0 && at % 3 == 2 {
                    (Class::Background, 4_000)
                } else {
                    (Class::Interactive, 50_000)
                }
            })
            .collect();
        let mut world = World::new(&threads);
        world.bind(0);
        let mut random = Random(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15));
        let mut now = PERIOD - 1 - random.below(400_000);
        for at in 0..loans {
            world.lend(at, at + 1, 0, now);
        }
        if loans == 8 {
            // A ninth loan, which the receive of the last thread refuses.
            assert_eq!(world.call(8, 9, 0, now), BLOCKED);
        }
        for step in 0..STEPS {
            let _step = Step(step);
            now += random.below(3_000);
            world.expire(now);
            if let Some(at) = world.next(now) {
                let period = now / PERIOD;
                now += random.below(6_000);
                let borrows = world.context(at).1 > 0;
                crossed[usize::from(borrows)] += now / PERIOD - period;
                // The waits that end meanwhile end before the operation.
                world.expire(now);
                seen.insert(operate(&mut world, &mut random, at, now));
            } else {
                // No thread can run before the next period.
                now = (now / PERIOD + 1) * PERIOD;
                world.expire(now);
            }
            disturb(&mut world, &mut random, now);
        }
        let ends = world.withdrawn.iter().chain(&world.refused);
        for (all, ends) in counts.iter_mut().zip(ends) {
            *all += ends;
        }
    }
    for name in [
        "call Blocked",
        "call Cycle",
        "call LoanDepth",
        "call SelfCall",
        "call Timeout",
        "delete None",
        "delete Settled",
        "receive Blocked",
        "receive ReplyPending",
        "receive Success",
        "receive Timeout",
        "reply ReplyGone",
        "reply StaleReference",
        "reply Success",
    ] {
        assert!(seen.contains(name), "no {name} in {seen:?}");
    }
    // The ends of calls with each number of loans from 0 to 8, and the two that
    // a receive refuses.
    assert!(counts.iter().all(|ends| *ends > 0), "{counts:?}");
    // The operations before which a thread ran across a boundary, on its own
    // context and on a borrowed one.
    assert!(crossed.iter().all(|runs| *runs > 0), "{crossed:?}");
}
