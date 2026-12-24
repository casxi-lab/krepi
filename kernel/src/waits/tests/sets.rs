//! The ends of a wait on a wait set: its outcomes with the report of a
//! revocation, the call that joins the queue of an endpoint, the waiter queue
//! that direct and wait-set waiters share, the largest write sets, and the
//! copies of the wait sets. The registrations are put straight into the state,
//! since the entries that make them are planned.
//!
//! Feature: krepi.kernel.waits

use super::*;

/// The notifications of the wait sets of these tests beside that of
/// `Bench::notified`, each with a handle with WAIT.
fn more<const N: usize>(bench: &mut Bench<'_>) -> [(ObjectRef, u64); N] {
    let mut slot = 2;
    [(); N].map(|()| {
        let object = bench.occupy(Pool::Notification);
        slot += 1;
        (object, bench.grant(slot, object, Rights::WAIT))
    })
}

/// The slots of the threads, in their order.
fn slots(threads: &[ObjectRef]) -> Vec<u32> {
    threads.iter().map(|thread| thread.slot).collect()
}

/// The success of a wait on a wait set with its report: each set the sum of
/// $2^i$ for its positions $i$, the ready one first.
const fn report(ready: u64, removed: u64) -> Outcome {
    Outcome::Success([ready, removed, 0, 0, 0])
}

/// The registrations of the objects, in no queue.
fn unlinked(
    objects: [Option<ObjectRef>; WAIT_SET_SOURCES],
) -> [Option<Registered>; WAIT_SET_SOURCES] {
    let mut position = 0;
    objects.map(|object| {
        position += 1;
        object.map(|object| registered(position - 1, object, copies::UNLINKED))
    })
}

/// Each outcome ends a wait on two notifications and an endpoint between the
/// waits of two other threads: the thread leaves both waiter queues and the
/// deadline table, and the others keep their places. Success gives its values;
/// `Timeout` and `PeerClosed` have no report; a revocation gives success with
/// the positions that it removes and the notification whose word is not 0 as
/// ready, clears those registrations alone, and pauses the thread; and a kill
/// gives neither results nor the thread. Every registration that stays is in no
/// queue.
#[test]
fn each_outcome_ends_a_wait_on_a_wait_set() {
    let revoked = |positions| Outcome::Revoked(CAPABILITY, positions);
    let (none, first) = (NO_POSITION, [true, false, false, false]);
    // The free position 2 and the word of a removed notification are in no
    // report.
    let rest = [false, true, true, true];
    let values = Outcome::Success([7, 8, 9, 10, 11]);
    let cases = [
        (values, Some(values), true, none),
        (Outcome::Timeout, Some(Outcome::Timeout), true, none),
        (Outcome::PeerClosed, Some(Outcome::PeerClosed), true, none),
        (revoked(first), Some(report(0b1000, 0b0001)), false, first),
        (revoked(rest), Some(report(0, 0b1010)), false, rest),
        (Outcome::Cancelled, None, false, none),
    ];
    for (outcome, results, wakes, removed) in cases {
        let mut store = Store::new();
        let (mut bench, [before, thread, after], a, _) = Bench::notified(&mut store);
        let [(b, _)] = more(&mut bench);
        let objects = [Some(a), Some(ENDPOINT), None, Some(b)];
        for (waiter, until) in [(before, 10), (thread, 20), (after, 30)] {
            bench.register(waiter, objects);
            bench.wait_on_set(waiter, until);
        }
        assert_eq!(bench.signal(b, 4), NOTHING);
        let all = [before, thread, after];
        assert_eq!(bench.queues(a), (0, [slots(&all), Vec::new()]));
        let waiting = bench.wait(thread);
        assert_eq!((waiting.kind, waiting.generation), (WaitKind::WaitSet, 1));

        let kept = bench.view();
        let end = Call::Complete(thread, 1, outcome);
        assert_eq!(bench.stage(end), Ok(wakes.then_some(thread)));
        assert_eq!(bench.queues(a), (0, [slots(&[before, after]), Vec::new()]));
        bench.discard();
        assert_eq!(bench.view(), kept);

        let (given, completion) = bench.complete(thread, outcome);
        assert_eq!(given, wakes.then_some(thread), "{outcome:?}");
        let form = Form::Six;
        let expected = results.map(|outcome| Completion {
            thread,
            outcome,
            form,
        });
        assert_eq!(completion, expected, "{outcome:?}");
        for (object, word) in [(a, 0), (b, 4)] {
            let left = [slots(&[before, after]), Vec::new()];
            assert_eq!(bench.queues(object), (word, left), "{outcome:?}");
        }
        assert_eq!(bench.deadlines(), [(before.slot, 10), (after.slot, 30)]);
        let paused = matches!(outcome, Outcome::Revoked(_, _));
        let expected = Wait {
            kind: WaitKind::None,
            pause: paused.then_some(CAPABILITY),
            deadlines: copies::UNLINKED,
            ..waiting
        };
        assert_eq!(bench.wait(thread), expected);
        let mut left = unlinked(objects);
        for (position, held) in left.iter_mut().enumerate() {
            *held = held.filter(|_| !removed[position]);
        }
        assert_eq!(bench.registrations(thread), left, "{outcome:?}");

        // The end is written back whole, and a second one has no effect.
        let ended = bench.view();
        assert_eq!((ended.registered.len(), ended.copied.len()), (0, 0));
        assert_eq!(ended.sources, [0; RECORDS]);
        assert_eq!(bench.call(end), NOTHING);
        assert_eq!(bench.view(), ended);
    }
}

/// A call that joins the queue of an endpoint ends the wait of its bound thread
/// on its wait set, once: the report has the position of the endpoint and that
/// of a notification whose word is not 0 as ready, and the registrations stay.
/// A thread that waits without the endpoint, one that waits otherwise and one
/// that does not wait stay as they are.
#[test]
fn a_call_on_a_source_ends_the_wait_of_its_bound_thread() {
    let mut store = Store::new();
    let (mut bench, threads, a, _) = Bench::notified::<4>(&mut store);
    let [bound, other, caller, idle] = threads;
    let [(b, _)] = more(&mut bench);
    let objects = [Some(a), Some(b), Some(ENDPOINT), None];
    for thread in [bound, caller, idle] {
        bench.register(thread, objects);
    }
    bench.register(other, [Some(b), None, None, None]);
    bench.wait_on_set(bound, 20);
    bench.wait_on_set(other, 0);
    bench.begin(caller, 0);
    assert_eq!(bench.signal(b, 1), NOTHING);
    let before = bench.view();
    for thread in [other, caller, idle] {
        assert_eq!(bench.call(Call::SourceReady(thread)), NOTHING);
        assert_eq!(bench.view(), before);
    }
    let ready = bench.call(Call::SourceReady(bound));
    assert_eq!(ready, ended(bound, report(0b0110, 0)));
    assert_eq!(bench.registrations(bound), unlinked(objects));
    assert_eq!(bench.queues(a), (0, [Vec::new(), Vec::new()]));
    assert_eq!(bench.queues(b), (1, [slots(&[other]), Vec::new()]));
    assert_eq!(bench.deadlines(), []);
    let after = bench.view();
    assert_eq!(bench.call(Call::SourceReady(bound)), NOTHING);
    assert_eq!(bench.view(), after);
}

/// The waiter queue of a notification holds direct and wait-set waiters in the
/// order of their waits, and its direct queue the direct ones alone. Each of
/// the four leaves first, by a timeout or by its kill, and the others keep
/// their order in both queues; the second notification, which the wait-set
/// waiters register before the first one, keeps its own.
#[test]
fn direct_and_wait_set_waiters_share_the_waiter_queue() {
    let ends = [Outcome::Timeout, Outcome::Cancelled];
    for (leaves, end) in [0, 1, 2, 3]
        .into_iter()
        .flat_map(|at| ends.map(|end| (at, end)))
    {
        let mut store = Store::new();
        let (mut bench, [d, s, e, t], a, [_, waits]) = Bench::notified(&mut store);
        let [(b, _)] = more(&mut bench);
        for thread in [s, t] {
            bench.register(thread, [Some(b), None, Some(a), None]);
        }
        assert_eq!(bench.wait_on(d, waits, 0, 1), BLOCKED);
        bench.wait_on_set(s, 0);
        assert_eq!(bench.wait_on(e, waits, 0, 1), BLOCKED);
        bench.wait_on_set(t, 0);
        assert_eq!(bench.queues(a), (0, [slots(&[d, s, e, t]), slots(&[d, e])]));
        assert_eq!(bench.queues(b), (0, [slots(&[s, t]), Vec::new()]));
        let gone = [d, s, e, t][leaves];
        if end == Outcome::Cancelled {
            assert_eq!(bench.call(Call::Cancel(gone)), NOTHING);
        } else {
            assert_eq!(Ok(bench.complete(gone, end)), ended(gone, end));
        }
        let left = |threads: &[ObjectRef]| {
            let mut left = slots(threads);
            left.retain(|slot| *slot != gone.slot);
            left
        };
        assert_eq!(bench.queues(a), (0, [left(&[d, s, e, t]), left(&[d, e])]));
        assert_eq!(bench.queues(b), (0, [left(&[s, t]), Vec::new()]));
    }
}

/// The end of a wait on a wait set reaches the 11 items of the contract, by a
/// completion or by a kill: the slot of the thread, two neighbours in the queue
/// of each of four notifications and two in the deadline table, ten other
/// threads in all. That by `source_ready`, with three notifications beside the
/// endpoint, reaches 9; it writes nothing for a thread that does not register
/// the endpoint.
#[test]
fn the_largest_write_sets_of_a_wait_set() {
    let mut store = Store::new();
    let (mut bench, threads, a, [_, waits]) = Bench::notified::<THREADS>(&mut store);
    let [(b, on_b), (c, on_c), (d, on_d)] = more(&mut bench);
    let (set, bound) = (threads[0], threads[1]);
    bench.register(set, [Some(a), Some(b), Some(c), Some(d)]);
    bench.register(bound, [Some(a), Some(ENDPOINT), Some(c), Some(d)]);
    // Between two of these waits, a thread of its own is at the tail of each
    // queue and one at the end of the table.
    let mut others = threads[2..].iter().copied();
    let mut wait_on = |bench: &mut Bench<'_>, handles: &[u64], until| {
        for &handle in handles {
            let thread = others.next().expect("a thread");
            assert_eq!(bench.wait_on(thread, handle, 0, 1), BLOCKED);
        }
        let asleep = others.next().expect("a thread");
        assert_eq!(bench.sleep(asleep, until, 1), BLOCKED);
    };
    wait_on(&mut bench, &[waits, on_b, on_c, on_d], 10);
    bench.wait_on_set(set, 20);
    wait_on(&mut bench, &[waits, on_b, on_c, on_d], 30);
    bench.wait_on_set(bound, 40);
    wait_on(&mut bench, &[waits, on_c, on_d], 50);
    let passes = |given: Result<_, _>| assert!(given.is_ok(), "{given:?}");
    let ends = |outcome| Call::Complete(set, 1, outcome);
    let revoked = Outcome::Revoked(CAPABILITY, [true; WAIT_SET_SOURCES]);
    for (entry, items) in [
        (ends(Outcome::Timeout), 11),
        (ends(revoked), 11),
        (Call::Cancel(set), 11),
        (Call::SourceReady(bound), 9),
        (Call::SourceReady(set), 0),
    ] {
        assert_eq!(bench.items(&[entry], passes), items, "{entry:?}");
    }
}

/// The table has a wait set of each thread slot, 256, and the copies hold those
/// of 64 slots, which the commit writes back; a write beyond either changes
/// nothing. A wait set names its thread: that of another generation of the slot
/// reads as one without a registration, and the first registration of the new
/// thread brings back none of the earlier one.
#[test]
fn the_copies_hold_the_wait_sets_of_the_write_set() {
    let (mut waits, mut copies) = (Waits::new(), WaitCopies::new());
    let thread = |slot, generation| ObjectRef {
        pool: THREAD_POOL,
        slot,
        generation,
    };
    let source = |slot: u32, position| {
        let object = ObjectRef {
            pool: 1 + Pool::Notification as u64,
            slot,
            generation: 1,
        };
        Some(registered(position, object, copies::UNLINKED))
    };
    let sources = |waits: &Waits, copies: &WaitCopies, thread| {
        [0, 1, 2, 3].map(|position| registrations::held_at(waits, copies, thread, position))
    };
    let slots = [0, 255, 256].into_iter().chain(100..163);
    let expected = |slot| match slot {
        256 | 162 => [None; WAIT_SET_SOURCES],
        _ => [source(slot, 0), None, None, source(slot, 3)],
    };
    for slot in slots.clone() {
        for position in [0, 3] {
            let (thread, held) = (thread(slot, 1), source(slot, position));
            registrations::set_held(&waits, &mut copies, thread, position, held);
        }
    }
    for slot in slots.clone() {
        let held = sources(&waits, &copies, thread(slot, 1));
        assert_eq!(held, expected(slot), "{slot}");
    }
    assert_eq!(copies.commit(&mut waits), None);
    for slot in slots {
        let held = sources(&waits, &copies, thread(slot, 1));
        assert_eq!(held, expected(slot), "{slot}");
        let new = sources(&waits, &copies, thread(slot, 2));
        assert_eq!(new, [None; WAIT_SET_SOURCES], "{slot}");
    }
    let (old, new) = (thread(100, 1), thread(100, 2));
    registrations::set_held(&waits, &mut copies, new, 1, source(7, 1));
    for written_back in [false, true] {
        if written_back {
            assert_eq!(copies.commit(&mut waits), None);
        }
        let held = sources(&waits, &copies, new);
        assert_eq!(held, [None, source(7, 1), None, None], "{written_back}");
        let held = sources(&waits, &copies, old);
        assert_eq!(held, [None; WAIT_SET_SOURCES], "{written_back}");
    }
}
