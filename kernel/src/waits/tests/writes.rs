//! The write sets: the errors that change nothing, the items of each entry,
//! the write sets that end without a write-back, and the copies.
//!
//! Feature: krepi.kernel.ipc

use super::*;
use WaitsError::{GenerationExhausted, InvalidState, StaleReference, WrongPool};

/// The calls of every entry for `thread`, each one that passes for a thread
/// that can make it.
fn entries(thread: ObjectRef) -> [Call; 4] {
    [
        Call::Begin(thread, IpcWait::Call, Some(SOURCE), 90, 0),
        Call::Deliver(thread),
        Call::Complete(thread, 1, Outcome::Timeout),
        Call::SourceReady(thread),
    ]
}

/// Each error of each entry changes no field of the state and of the copies,
/// also with a write set in progress, and stages no item. A reference of
/// another pool and a stale one are errors before every other.
#[test]
fn every_error_changes_and_stages_nothing() {
    let mut store = Store::new();
    let (mut bench, [waiting, paused, last, running, old, other]) = Bench::new(&mut store);
    bench.reuse(old);
    let foreign = ObjectRef { pool: 1, ..running };
    for (thread, deadline) in [(waiting, 40), (paused, 50), (last, 60)] {
        bench.begin(thread, deadline);
    }
    bench.complete(paused, Outcome::Revoked(SOURCE));
    bench.complete(last, Outcome::Timeout);
    bench.force(last, |wait| wait.generation = u64::MAX);
    let mut cases = Vec::new();
    for (thread, error) in [(foreign, WrongPool), (old, StaleReference)] {
        cases.extend(entries(thread).map(|entry| (entry, error)));
        // The deadline has passed as well, and the reference comes first.
        let begin = Call::Begin(thread, IpcWait::Call, None, 5, 5);
        cases.push((begin, error));
    }
    for thread in [waiting, paused] {
        cases.push((entries(thread)[0], InvalidState));
    }
    let begin = |thread, now| Call::Begin(thread, IpcWait::Receive, None, 70, now);
    cases.push((begin(running, 70), InvalidState));
    cases.push((begin(last, 70), InvalidState));
    cases.push((begin(last, 69), GenerationExhausted));
    for thread in [paused, last, running] {
        cases.push((Call::Deliver(thread), InvalidState));
    }
    for &(entry, error) in &cases {
        let before = bench.view();
        let staged = bench.items(&[entry], |result| assert_eq!(result, Err(error)));
        assert_eq!((staged, bench.view()), (0, before), "{entry:?}");
    }
    bench.stage(begin(other, 0)).expect("a wait in progress");
    for (entry, error) in cases {
        let before = bench.view();
        assert_eq!(bench.stage(entry), Err(error), "{entry:?}");
        assert_eq!(bench.view(), before, "{entry:?}");
    }
}

/// Each write set has the items of the contract: a beginning and an end the
/// thread slot and, with a deadline, its two neighbours in the table, each a
/// thread slot or the table, at most 3; a delivery 1; a completion without an
/// effect and `source_ready` none.
#[test]
fn each_write_set_stays_within_its_items() {
    let mut store = Store::new();
    let (mut bench, [a, b, c, n]) = Bench::new(&mut store);
    let passes = |result: Result<_, _>| assert!(result.is_ok(), "{result:?}");
    let begin = |deadline| Call::Begin(n, IpcWait::Call, None, deadline, 0);
    let ends = |thread, generation| Call::Complete(thread, generation, Outcome::Timeout);
    assert_eq!(bench.items(&[begin(0)], passes), 1);
    assert_eq!(bench.items(&[begin(5)], passes), 2);
    bench.begin(a, 10);
    assert_eq!(bench.items(&[ends(a, 1)], passes), 2);
    bench.begin(b, 20);
    bench.begin(c, 30);
    for deadline in [5, 10, 25, 30, 31] {
        assert_eq!(bench.items(&[begin(deadline)], passes), 3, "{deadline}");
    }
    let cases = [
        (ends(a, 1), 3),
        (ends(b, 1), 3),
        (ends(c, 1), 3),
        (ends(b, 0), 0),
        (ends(n, 0), 0),
        (Call::Deliver(b), 1),
        (Call::SourceReady(b), 0),
    ];
    for (entry, items) in cases {
        assert_eq!(bench.items(&[entry], passes), items, "{entry:?}");
    }
    // The end of a receiver's wait with the beginning of a caller's, as a
    // delivery makes them: the slots of both, and their neighbours once each.
    assert_eq!(bench.items(&[ends(b, 1), begin(25)], passes), 4);
    assert_eq!(bench.items(&[ends(a, 1), begin(31)], passes), 5);
}

/// A write set that is discarded, or whose commit fails at a fault-injection
/// point, leaves the state from before it, and its results are not given; a
/// write set that is written back leaves the copies empty.
#[test]
fn a_write_set_without_a_write_back_changes_nothing() {
    let mut store = Store::new();
    let (mut bench, [a, b, c]) = Bench::new(&mut store);
    bench.begin(a, 10);
    bench.begin(b, 20);
    let before = bench.view();
    for faults in [false, true] {
        let ended = bench.stage(Call::Complete(a, 1, Outcome::Timeout));
        assert_eq!(ended, Ok(Some(a)));
        bench.stage(entries(b)[1]).expect("the delivery");
        bench.stage(entries(c)[0]).expect("the beginning");
        assert_eq!(bench.deadlines(), [(b.slot, 20), (c.slot, 90)]);
        assert_ne!(bench.view(), before);
        if faults {
            let point = FaultPoint::armed();
            let failed = (bench.buffer).commit(&mut bench.table, &mut bench.audit, point);
            assert!(failed.is_err());
        } else {
            bench.buffer.discard();
        }
        bench.copies.discard();
        assert_eq!(bench.view(), before);
        assert_eq!(bench.commit(), None);
        assert_eq!(bench.view(), before);
    }
    bench.complete(a, Outcome::Timeout);
    let view = bench.view();
    assert_eq!((view.slots, view.copied, view.changed), Default::default());
    assert_eq!((view.index, view.completion), ([0; RECORDS].to_vec(), None));
}

/// The table of records has a record of every slot of the largest thread pool
/// that the boards accept. The copies hold the records of 64 slots, the
/// capacity of a buffer, which the commit writes back; a write beyond them
/// changes nothing, and so does one of a slot beyond the table, which reads as
/// new.
#[test]
fn the_copies_hold_the_write_set_in_progress() {
    assert_eq!(RECORDS, crate::ledger::MAX_THREADS);
    let (mut waits, mut copies) = (Waits::new(), WaitCopies::new());
    let thread = |slot| ObjectRef {
        pool: THREAD_POOL,
        slot,
        generation: 1,
    };
    let written = |waits: &Waits, copies: &WaitCopies, slot| {
        let wait = copies::wait_of(waits, copies, thread(slot));
        (wait.generation, waits.queue(copies, slot).next) == (slot as u64, Some(slot))
    };
    let slots = [0, 255, 256].into_iter().chain(100..163);
    for slot in slots.clone() {
        let new = copies::wait_at(&waits, &copies, slot);
        let wait = Wait {
            thread: thread(slot),
            generation: slot as u64,
            ..new
        };
        let next = Some(slot);
        copies::set_wait(&waits, &mut copies, slot, wait);
        copies.set_queue(&waits, slot, Links { prev: None, next });
    }
    assert_eq!(copies.len, STAGE);
    let kept = |slot: &u32| ![256, 162].contains(slot);
    for slot in slots.clone() {
        assert_eq!(written(&waits, &copies, slot), kept(&slot), "{slot}");
    }
    assert_eq!(copies.commit(&mut waits), None);
    for slot in slots.filter(|&slot| slot != 0) {
        assert_eq!(written(&waits, &copies, slot), kept(&slot), "{slot}");
    }
    assert_eq!(waits.queue(&copies, 256), copies::UNLINKED);
}
