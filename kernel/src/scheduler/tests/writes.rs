//! The write sets of the entries: each error leaves every field of the
//! scheduler record as before; the largest write set of each entry stays
//! within the item counts of the contract's Check and execute; and the
//! copies through which the entries read and write.
//!
//! Feature: krepi.kernel.scheduling
//!
//! A test of an error calls the entry on the bench and compares every field
//! of the scheduler record, the copies included, right after the call,
//! before the composer discards the write set: a refused entry writes
//! nothing, also into the copies. A test counts the items of a write set
//! through the room that it leaves in the buffer, whose length is private
//! to the objects module: a buffer of 56 items of another component takes
//! the items of the entries and then as many more as it has room for. A
//! stop stages the items of `ledger::charge` with its own, the slot of the
//! owner of the context, the class ledger of its class and the slot of the
//! thread, which is also an item of this page.

use super::*;
use Class::{Background, Control, Interactive};
use SchedulerError::{AdmissionRejected, InvalidState, StaleReference, WrongPool};

/// Makes the call `entry` at `now` on the bench, which must refuse it with
/// `error` and write nothing, and discards the write set.
fn refuses(bench: &mut Bench<'_>, entry: Call, now: u64, error: SchedulerError) {
    let before = bench.view();
    let result = call(
        entry,
        &mut bench.queues,
        &mut bench.ledger,
        &bench.table,
        &mut bench.buffer,
        now,
    );
    assert_eq!(result, Err(error), "{entry:?}");
    assert_eq!(bench.view(), before, "{entry:?}");
    bench.buffer.discard();
    bench.ledger.discard();
    bench.queues.discard();
    assert_eq!(bench.view(), before, "{entry:?}");
}

/// Every error of every entry changes no field of the scheduler record and
/// of the scheduling states, the copies included: references of another
/// pool and stale ones, every state that an entry refuses, a class and a
/// ceiling above the creator's, and the stops without a dispatch.
#[test]
fn every_error_changes_nothing() {
    let mut store = Store::new();
    let mut bench = Bench::new(&mut store, ROUND_ROBIN, 10);
    let root = bench.root;
    let c = bench.admit(Interactive, PEER, 0).expect("c");
    bench.runs(0, None, c, 10);
    assert_eq!(bench.block(1), Ok(()));
    let [a, b, d, s] = [0; 4].map(|_| bench.admit(Interactive, PEER, 1).expect("a thread"));
    let x = bench.admit(Background, 1_000, 1).expect("x");
    assert_eq!(bench.remove(d, 1), Ok(()));
    assert_eq!(bench.remove(s, 1), Ok(()));
    bench.reap(s, 1);
    let n = bench.occupy();
    bench.runs(1, None, a, 11);
    let (by_root, by_x) = (Admitter::Creator(root), Admitter::Creator(x));
    let (to_stale, wrong) = (Admitter::Creator(s), Admitter::Creator(WRONG_POOL));
    let mut cases = [
        (Call::Admit(wrong, n, Interactive, Interactive), WrongPool),
        (
            Call::Admit(by_root, WRONG_POOL, Interactive, Interactive),
            WrongPool,
        ),
        (
            Call::Admit(to_stale, n, Interactive, Interactive),
            StaleReference,
        ),
        (
            Call::Admit(by_root, s, Interactive, Interactive),
            StaleReference,
        ),
        (
            Call::Admit(by_root, b, Interactive, Interactive),
            InvalidState,
        ),
        (
            Call::Admit(by_x, n, Interactive, Interactive),
            AdmissionRejected,
        ),
        (Call::Admit(by_x, n, Background, Control), AdmissionRejected),
        (Call::Choose(None), InvalidState),
        (Call::Preempt, InvalidState),
    ]
    .to_vec();
    for (thread, error) in [(WRONG_POOL, WrongPool), (s, StaleReference)] {
        cases.push((Call::Enqueue(thread), error));
        cases.push((Call::Remove(thread), error));
        cases.push((Call::Requeue(thread), error));
    }
    for thread in [a, b, d, n] {
        cases.push((Call::Enqueue(thread), InvalidState));
    }
    for thread in [d, n] {
        cases.push((Call::Remove(thread), InvalidState));
    }
    for thread in [c, d, n] {
        cases.push((Call::Requeue(thread), InvalidState));
    }
    for (entry, error) in cases {
        refuses(&mut bench, entry, 2, error);
    }
    assert_eq!(bench.yield_now(2), Ok(()));
    for entry in [Call::Preempt, Call::Yield, Call::Block] {
        refuses(&mut bench, entry, 3, InvalidState);
    }
}

/// The number of items that the entries of `entry`, which pass, stage in
/// the buffer, which is then discarded with the copies.
fn items<'a, E: Debug>(
    bench: &mut Bench<'a>,
    entry: impl FnOnce(&mut RunQueues, &mut Ledger, &ObjectTable<'a>, &mut WriteSet) -> Result<(), E>,
) -> u64 {
    for key in 0..56 {
        let staged = bench.buffer.stage(&bench.table, WriteKey::Other(key));
        staged.expect("room for a filler");
    }
    let result = entry(
        &mut bench.queues,
        &mut bench.ledger,
        &bench.table,
        &mut bench.buffer,
    );
    assert!(result.is_ok(), "{result:?}");
    let mut room = 0;
    while bench
        .buffer
        .stage(&bench.table, WriteKey::Other(100 + room))
        .is_ok()
    {
        room += 1;
    }
    bench.buffer.discard();
    bench.ledger.discard();
    bench.queues.discard();
    8 - room
}

/// The items of the call `entry` at `now`.
fn items_of(bench: &mut Bench<'_>, entry: Call, now: u64) -> u64 {
    items(bench, |queues, ledger, table, buffer| {
        call(entry, queues, ledger, table, buffer, now)
    })
}

/// The largest write set of each entry is reached and stays within the
/// item counts of the contract: `admit` 3, with the 2 of `ledger::admit`;
/// `enqueue` 3; `choose` 3, and 1 on an idle CPU; `preempt` and `yield_now`
/// 3, `block` 2, `remove` and `requeue` of the current thread 2, each with
/// the 3 of `ledger::charge` of a borrowed context; `remove` 3 of a ready
/// thread and 1 of a blocked one; `requeue` 4 of a ready thread.
#[test]
fn each_write_set_stays_within_its_items() {
    let mut store = Store::new();
    let mut bench = Bench::new(&mut store, BUDGET, 10);
    assert_eq!(items_of(&mut bench, Call::Choose(None), 0), 1);
    let root = bench.root;
    let lender = bench.admit(Control, 10, 0).expect("the lender");
    bench.runs(0, None, lender, 10);
    assert_eq!(bench.block(0), Ok(()));
    let z = bench.admit(Control, 1, 0).expect("z");
    bench.runs(0, None, z, 1);
    assert_eq!(bench.preempt(1), Ok(()));
    let w = bench.admit(Control, 5, 1).expect("w");
    let budget = amounts(Background, 5);
    let t = bench.admit_new(root, Background, budget, Interactive, 1);
    let t = t.expect("t");
    let lent = bench.compose(|queues, ledger, table, buffer| {
        let lent = ledger::lend(ledger, table, buffer, lender, t);
        lent.map_err(Refused::Ledger)?;
        requeue(queues, ledger, table, buffer, t, 1).map_err(Refused::Scheduler)
    });
    assert_eq!(lent, Ok(()));
    let [p, q] = [0; 2].map(|_| bench.admit(Interactive, 20, 1).expect("a peer"));
    assert_eq!(bench.queue(Control), [z.slot, w.slot]);
    assert_eq!(bench.queue(Interactive), [t.slot, p.slot, q.slot]);
    let n = bench.occupy();
    let admitted = items(&mut bench, |queues, ledger, table, buffer| {
        let creator = Admitter::Creator(root);
        let one = amounts(Interactive, 1);
        let carved = ledger::admit(
            ledger,
            table,
            buffer,
            creator,
            n,
            Interactive,
            one,
            Interactive,
            1,
        );
        let admitted = admit(
            queues,
            ledger,
            table,
            buffer,
            creator,
            n,
            Interactive,
            Interactive,
            1,
        );
        admission(carved, admitted)
    });
    assert_eq!(admitted, 4);
    let ready = [
        (Call::Enqueue(lender), 3),
        (Call::Remove(lender), 1),
        (Call::Choose(None), 3),
        (Call::Remove(w), 3),
        (Call::Requeue(p), 4),
    ];
    for (entry, expected) in ready {
        assert_eq!(items_of(&mut bench, entry, 1), expected, "{entry:?}");
    }
    assert_eq!(bench.remove(w, 1), Ok(()));
    assert_eq!(bench.remove(z, 1), Ok(()));
    bench.runs(1, None, t, 11);
    assert_eq!(bench.available(t, 1).owner, lender);
    let current = [
        (Call::Preempt, 11),
        (Call::Yield, 5),
        (Call::Block, 5),
        (Call::Remove(t), 5),
        (Call::Requeue(t), 5),
    ];
    for (entry, now) in current {
        let expected = match entry {
            Call::Preempt | Call::Yield => 5,
            _ => 4,
        };
        assert_eq!(items_of(&mut bench, entry, now), expected, "{entry:?}");
    }
}

/// A refused stop, removal or move makes no charge and stages none of its
/// items: the record alone, the thread slot alone, or both.
#[test]
fn a_refused_entry_stages_no_item_of_a_charge() {
    let mut store = Store::new();
    let mut bench = Bench::new(&mut store, BUDGET, 10);
    let n = bench.occupy();
    for (entry, expected) in [
        (Call::Preempt, 1),
        (Call::Yield, 1),
        (Call::Block, 1),
        (Call::Remove(n), 1),
        (Call::Requeue(n), 2),
    ] {
        let staged = items(&mut bench, |queues, ledger, table, buffer| {
            let refused = call(entry, queues, ledger, table, buffer, 0);
            assert_eq!(refused, Err(InvalidState), "{entry:?}");
            Ok::<(), SchedulerError>(())
        });
        assert_eq!(staged, expected, "{entry:?}");
    }
}

/// The copies hold the scheduling states of 64 thread slots, the capacity
/// of a buffer, which the commit writes back and the discard drops. A write
/// beyond them, which only a write set beyond the capacity of a buffer
/// meets, goes to the table, where the discard does not undo it; a slot
/// beyond the table reads as new, and no write changes it.
#[test]
fn the_copies_hold_the_write_set_in_progress() {
    let mut queues = RunQueues::new(10);
    let written = |slot: u32| ThreadState {
        thread: ObjectRef {
            pool: THREAD_POOL,
            slot,
            generation: 1,
        },
        state: RunState::Blocked,
        class: Background,
        queue: Background,
        next: None,
        left: slot as u64 + 1,
    };
    for slot in 100..165 {
        copies::set_state(&mut queues, slot, written(slot));
    }
    assert_eq!(queues.copies.len, STAGE);
    assert!((100..165).all(|slot| copies::state_at(&queues, slot) == written(slot)));
    assert_eq!(queues.states[164], written(164));
    assert_ne!(queues.states[100], written(100));
    queues.discard();
    assert_ne!(copies::state_at(&queues, 100), written(100));
    assert_eq!(queues.states[164], written(164));
    for slot in 100..164 {
        copies::set_state(&mut queues, slot, written(slot));
    }
    queues.commit();
    assert!((100..165).all(|slot| queues.states[slot as usize] == written(slot)));
    let beyond = RECORDS as u32;
    copies::set_state(&mut queues, beyond, written(beyond));
    let state = copies::state_at(&queues, beyond);
    assert_eq!(
        copies::run_state(state, written(beyond).thread),
        RunState::New
    );
    assert_eq!(queues.copies.len, 0);
}
