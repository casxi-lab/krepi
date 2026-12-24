//! The order of the deadline table: the deadline, then the joining, in a list
//! of cases and in random runs against an independent model, which also holds
//! every other field of the records.
//!
//! Feature: krepi.kernel.waits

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

/// The record of each thread, but for its links in the deadline table, which
/// `sorted` gives, and its queue links.
fn records(bench: &Bench<'_>, threads: &[ObjectRef]) -> Vec<(Wait, Links)> {
    let record = |thread: &ObjectRef| {
        let deadlines = copies::UNLINKED;
        let wait = bench.wait(*thread);
        let queue = bench.waits.queue(&bench.copies, thread.slot);
        (Wait { deadlines, ..wait }, queue)
    };
    threads.iter().map(record).collect()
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
    /// A write of the queue links of a thread whose record had no copy.
    Queue,
}

/// The number of events.
const EVENTS: usize = Event::Queue as usize + 1;

/// One random run of `steps` write sets of one or two entries over the 16
/// threads, some with a write of queue links before an entry, each written
/// back or discarded; after each entry and each write set, the table and every
/// record are those of the model, so an entry changes the links alone of the
/// neighbours of its thread.
fn run(seed: u64, steps: usize) -> [u32; EVENTS] {
    let mut store = Store::new();
    let (mut bench, threads) = Bench::new::<THREADS>(&mut store);
    let mut draw = Draw(seed);
    let mut waits: Vec<Pending> = Vec::new();
    let mut fields = [(bench.wait(threads[0]), copies::UNLINKED); THREADS];
    let mut seen = [0; EVENTS];
    // In every other hundred steps waits mostly begin, and in the others they
    // mostly end, so that the table fills and empties.
    for step in 0..steps {
        let mut next = waits.clone();
        let mut changed = fields;
        let entries = 1 + draw.below(2);
        let fills = step / 100 % 2 == 0;
        for entry in 0..entries {
            if draw.below(4) == 0 {
                let slot = draw.below(THREADS);
                let mut link = || Some(draw.below(THREADS) as u32);
                let (prev, next) = (link(), link());
                let links = Links { prev, next };
                seen[Event::Queue as usize] += (bench.copies.index[slot] == 0) as u32;
                let staged = (bench.buffer).stage(&bench.table, copies::slot_key(slot as u32));
                staged.expect("room in the buffer");
                bench.copies.set_queue(&bench.waits, slot as u32, links);
                changed[slot].1 = links;
            }
            let slot = draw.below(THREADS);
            let thread = threads[slot];
            let (record, queue) = &mut changed[slot];
            let generation = record.generation;
            let rank = 2 * step + entry;
            let rare = draw.below(16) == 0;
            match next.iter().position(|wait| wait.slot == thread.slot) {
                Some(index) if fills == rare || next[index].deadline == 0 => {
                    next.remove(index);
                    let outcome = Outcome::Timeout;
                    let given = bench.stage(Call::Complete(thread, generation, outcome));
                    assert_eq!(given, Ok(Some(thread)));
                    record.kind = WaitKind::None;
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
                    let (begins, kind, transfer) = [
                        (IpcWait::Call, WaitKind::Call, None),
                        (IpcWait::Call, WaitKind::Call, Some(SOURCE)),
                        (IpcWait::Receive, WaitKind::Receive, None),
                    ][draw.below(3)];
                    let begun = Call::Begin(thread, begins, transfer, deadline, 4);
                    assert_eq!(bench.stage(begun), Ok(None));
                    *queue = copies::UNLINKED;
                    *record = Wait {
                        thread,
                        kind,
                        source: Some(ENDPOINT),
                        entries: [Some(CAPABILITY), transfer],
                        generation: generation + 1,
                        deadline,
                        form: Form::Six,
                        pause: None,
                        direct: copies::UNLINKED,
                        deadlines: copies::UNLINKED,
                    };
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
            assert_eq!(records(&bench, &threads), changed, "step {step}");
        }
        seen[Event::Two as usize] += (entries == 2) as u32;
        if draw.below(8) == 0 {
            seen[Event::Discarded as usize] += 1;
            bench.discard();
        } else {
            bench.commit();
            (waits, fields) = (next, changed);
        }
        assert_eq!(bench.deadlines(), sorted(&waits), "step {step}");
        assert_eq!(records(&bench, &threads), fields, "step {step}");
    }
    seen
}

/// Random beginnings and ends keep the table in the order of an independent
/// model and every other field of the records as it has them, within a write
/// set and after it.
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
