//! The order of the deadline table: the deadline, then the joining, in a list
//! of cases and in random runs against an independent model.
//!
//! Feature: krepi.kernel.ipc

use super::*;

/// The waits of a table are in the order of their deadlines and, for equal
/// ones, of their joining, wherever each joins; a wait without a deadline is
/// not in the table, and each that leaves, the first, the last or one between,
/// leaves the others in their order.
#[test]
fn a_wait_joins_after_every_deadline_that_is_not_later() {
    let mut store = Store::new();
    let (mut bench, threads) = Bench::new::<8>(&mut store);
    let max = u64::MAX;
    for (thread, deadline) in threads.iter().zip([50, 20, 50, max, 0, 20, 10, 50]) {
        bench.begin(*thread, deadline);
    }
    let mut expected = [
        (6, 10),
        (1, 20),
        (5, 20),
        (0, 50),
        (2, 50),
        (7, 50),
        (3, max),
    ]
    .to_vec();
    assert_eq!(bench.deadlines(), expected);
    bench.complete(threads[4], Outcome::Timeout);
    assert_eq!(bench.deadlines(), expected);
    for leaves in [6, 3, 0, 7, 1, 2, 5] {
        bench.complete(threads[leaves], Outcome::Timeout);
        expected.retain(|&(slot, _)| slot != leaves as u32);
        assert_eq!(bench.deadlines(), expected);
    }
}

/// The independent model of a pending wait: the slot of its thread, its
/// deadline and the number of waits that began before it.
#[derive(Clone, Copy, Debug)]
struct Pending {
    /// The slot.
    slot: u32,
    /// The deadline.
    deadline: u64,
    /// The rank of the beginning.
    rank: usize,
}

/// The table of the model: the waits with a deadline, sorted by the deadline
/// and then by the beginning.
fn sorted(waits: &[Pending]) -> Vec<(u32, u64)> {
    let mut found: Vec<Pending> = (waits.iter().copied())
        .filter(|wait| wait.deadline != 0)
        .collect();
    found.sort_by_key(|wait| (wait.deadline, wait.rank));
    found
        .iter()
        .map(|wait| (wait.slot, wait.deadline))
        .collect()
}

/// What a random run must have done, each counted.
#[derive(Clone, Copy, Debug)]
enum Event {
    /// A wait joined an empty table.
    Alone,
    /// A wait joined before every other.
    Front,
    /// A wait joined between two.
    Between,
    /// A wait joined after every other.
    Back,
    /// A wait joined after one with an equal deadline.
    Equal,
    /// A write set of two entries.
    Two,
    /// A discarded write set.
    Discarded,
    /// A full table.
    Full,
}

/// The number of events.
const EVENTS: usize = Event::Full as usize + 1;

/// One random run of `steps` write sets of one or two entries over the 16
/// threads, each written back or discarded; after each, the table is that of
/// the model.
fn run(seed: u64, steps: usize) -> [u32; EVENTS] {
    let mut store = Store::new();
    let (mut bench, threads) = Bench::new::<THREADS>(&mut store);
    let mut draw = Draw(seed);
    let mut waits: Vec<Pending> = Vec::new();
    let mut seen = [0; EVENTS];
    // In every other hundred steps waits mostly begin, and in the others they
    // mostly end, so that the table fills and empties.
    for step in 0..steps {
        let mut next = waits.clone();
        let entries = 1 + draw.below(2);
        let fills = step / 100 % 2 == 0;
        for entry in 0..entries {
            let slot = draw.below(THREADS);
            let thread = threads[slot];
            let generation = bench.wait(thread).generation;
            let rank = 2 * step + entry;
            let rare = draw.below(16) == 0;
            match next.iter().position(|wait| wait.slot == thread.slot) {
                Some(index) if fills == rare || next[index].deadline == 0 => {
                    next.remove(index);
                    let outcome = Outcome::Timeout;
                    let given = bench.stage(Call::Complete(thread, generation, outcome));
                    assert_eq!(given, Ok(Some(thread)));
                }
                None if fills != rare => {
                    let deadline = [0, 5, 6, 7, 8, 9, 1 << 40, u64::MAX][draw.below(8)];
                    let before = sorted(&next);
                    let equal = before.iter().any(|&(_, other)| other == deadline);
                    let slot = thread.slot;
                    next.push(Pending {
                        slot,
                        deadline,
                        rank,
                    });
                    let begun = Call::Begin(thread, IpcWait::Call, None, deadline, 4);
                    assert_eq!(bench.stage(begun), Ok(None));
                    let after = sorted(&next);
                    if let Some(place) = after.iter().position(|&(other, _)| other == slot) {
                        let event = match (place, before.len()) {
                            (0, 0) => Event::Alone,
                            (0, _) => Event::Front,
                            (place, len) if place == len => Event::Back,
                            _ => Event::Between,
                        };
                        seen[event as usize] += 1;
                        seen[Event::Equal as usize] += equal as u32;
                        seen[Event::Full as usize] += (after.len() == THREADS) as u32;
                    }
                }
                _ => {}
            }
            assert_eq!(bench.deadlines(), sorted(&next), "step {step}");
        }
        seen[Event::Two as usize] += (entries == 2) as u32;
        if draw.below(8) == 0 {
            seen[Event::Discarded as usize] += 1;
            bench.discard();
        } else {
            bench.commit();
            waits = next;
        }
        assert_eq!(bench.deadlines(), sorted(&waits), "step {step}");
    }
    seen
}

/// Random beginnings and ends keep the table in the order of an independent
/// model, within a write set and after it.
#[test]
fn the_deadline_table_follows_an_independent_model() {
    let mut seen = [0; EVENTS];
    for seed in [1, 0x9e37_79b9_7f4a_7c15, 0xdead_beef, u64::MAX] {
        for (total, count) in seen.iter_mut().zip(run(seed, 2_000)) {
            *total += count;
        }
    }
    assert!(seen.iter().all(|&count| count > 20), "{seen:?}");
}
