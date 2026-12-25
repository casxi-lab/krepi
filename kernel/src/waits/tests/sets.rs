//! The ends of a wait on a wait set: its outcomes with the report of a
//! revocation, the signal of a source, the call that joins the queue of an
//! endpoint, the waiter queue that direct and wait-set waiters share, the
//! largest write sets, and the copies of the wait sets.
//!
//! Feature: krepi.kernel.waits

use super::*;

/// Each outcome ends a wait on two notifications and an endpoint between the
/// waits of two other threads: the thread leaves both waiter queues and the
/// deadline table, and the others keep their places. Success gives its values;
/// `Timeout` and `PeerClosed` have no report; a revocation gives success with
/// the positions that it removes and the notification whose word is not 0 as
/// ready, clears those registrations alone, and pauses the thread; and a kill
/// gives neither results nor the thread. Every registration that stays is in no
/// queue. A fourth thread, whose wait came first, takes the signal that sets
/// the word.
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
        let (mut bench, threads, a, [_, on_a]) = Bench::notified(&mut store);
        let [before, thread, after, first] = threads;
        let [(b, on_b)] = bench.more();
        let endpoint = bench.endpoint();
        bench.register(first, [Some((b, on_b)), None, None, None]);
        assert_eq!(bench.wait_on_set(first, 0, NOT_CALLED, 1), BLOCKED);
        let sources = [Some((a, on_a)), Some(endpoint), None, Some((b, on_b))];
        for (waiter, until) in [(before, 10), (thread, 20), (after, 30)] {
            bench.register(waiter, sources);
            assert_eq!(bench.wait_on_set(waiter, until, NOT_CALLED, 1), BLOCKED);
        }
        assert_eq!(bench.signal(b, 4), ended(first, report(0b0001, 0)));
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
        let mut left = unlinked(sources);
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
/// that does not wait stay as they are. The first waiter takes the signal that
/// sets the word.
#[test]
fn a_call_on_a_source_ends_the_wait_of_its_bound_thread() {
    let mut store = Store::new();
    let (mut bench, threads, a, [_, on_a]) = Bench::notified::<5>(&mut store);
    let [bound, other, caller, idle, first] = threads;
    let [(b, on_b)] = bench.more();
    let sources = [
        Some((a, on_a)),
        Some((b, on_b)),
        Some(bench.endpoint()),
        None,
    ];
    for thread in [bound, caller, idle] {
        bench.register(thread, sources);
    }
    for thread in [first, other] {
        bench.register(thread, [Some((b, on_b)), None, None, None]);
    }
    for (thread, until) in [(first, 0), (bound, 20), (other, 0)] {
        assert_eq!(bench.wait_on_set(thread, until, NOT_CALLED, 1), BLOCKED);
    }
    bench.begin(caller, 0);
    assert_eq!(bench.signal(b, 1), ended(first, report(0b0001, 0)));
    let before = bench.view();
    for thread in [other, caller, idle] {
        assert_eq!(bench.call(Call::SourceReady(thread)), NOTHING);
        assert_eq!(bench.view(), before);
    }
    let ready = bench.call(Call::SourceReady(bound));
    assert_eq!(ready, ended(bound, report(0b0110, 0)));
    assert_eq!(bench.registrations(bound), unlinked(sources));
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
        let [(b, on_b)] = bench.more();
        for thread in [s, t] {
            bench.register(thread, [Some((b, on_b)), None, Some((a, waits)), None]);
        }
        assert_eq!(bench.wait_on(d, waits, 0, 1), BLOCKED);
        assert_eq!(bench.wait_on_set(s, 0, NOT_CALLED, 1), BLOCKED);
        assert_eq!(bench.wait_on(e, waits, 0, 1), BLOCKED);
        assert_eq!(bench.wait_on_set(t, 0, NOT_CALLED, 1), BLOCKED);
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

/// A signal without a direct waiter ends the wait of the first thread of the
/// waiter queue with its report, each notification whose word is not 0 ready,
/// and leaves the word and every registration; the next signal ends the next
/// wait, and one without a waiter none. A direct waiter comes before a wait-set
/// waiter whose wait began earlier, and takes the word.
#[test]
fn a_signal_reports_to_the_first_wait_set_without_a_direct_waiter() {
    let mut store = Store::new();
    let (mut bench, [s, t, d], a, [_, on_a]) = Bench::notified(&mut store);
    let [(b, on_b)] = bench.more();
    let sources = [None, Some((b, on_b)), None, Some((a, on_a))];
    for (thread, until) in [(s, 9), (t, 8)] {
        bench.register(thread, sources);
        assert_eq!(bench.wait_on_set(thread, until, NOT_CALLED, 1), BLOCKED);
    }
    assert_eq!(bench.wait_on(d, on_a, 7, 1), BLOCKED);
    assert_eq!(bench.queues(a), (0, [slots(&[s, t, d]), slots(&[d])]));
    assert_eq!(bench.signal(a, 5), ended(d, success(5)));
    assert_eq!(bench.queues(a), (0, [slots(&[s, t]), Vec::new()]));
    assert_eq!(bench.signal(a, 6), ended(s, report(0b1000, 0)));
    assert_eq!(bench.queues(a), (6, [slots(&[t]), Vec::new()]));
    assert_eq!(bench.queues(b), (0, [slots(&[t]), Vec::new()]));
    assert_eq!(bench.registrations(s), unlinked(sources));
    assert_eq!(bench.signal(b, 1), ended(t, report(0b1010, 0)));
    assert_eq!(bench.signal(b, 2), NOTHING);
    let empty = [Vec::new(), Vec::new()];
    assert_eq!(
        (bench.queues(a), bench.queues(b)),
        ((6, empty.clone()), (3, empty))
    );
    assert_eq!(bench.deadlines(), []);
}

/// The end of a wait on a wait set reaches the 11 items of the contract, by a
/// completion or by a kill: the slot of the thread, two neighbours in the queue
/// of each of four notifications and two in the deadline table, ten other
/// threads in all. That by `source_ready`, with three notifications beside the
/// endpoint, reaches 9; it writes nothing for a thread that does not register
/// the endpoint. A drain has the items of the end of the wait: 9 for the
/// endpoint, and for the first waiter of a notification, a direct one here, 4.
#[test]
fn the_largest_write_sets_of_a_wait_set() {
    let mut store = Store::new();
    let (mut bench, threads, a, [_, waits]) = Bench::notified::<THREADS>(&mut store);
    let [(b, on_b), (c, on_c), (d, on_d)] = bench.more();
    let endpoint = bench.endpoint();
    let (set, bound) = (threads[0], threads[1]);
    let [on_a, c_and, d_and] = [(a, waits), (c, on_c), (d, on_d)].map(Some);
    bench.register(set, [on_a, Some((b, on_b)), c_and, d_and]);
    bench.register(bound, [on_a, Some(endpoint), c_and, d_and]);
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
    assert_eq!(bench.wait_on_set(set, 20, NOT_CALLED, 1), BLOCKED);
    wait_on(&mut bench, &[waits, on_b, on_c, on_d], 30);
    assert_eq!(bench.wait_on_set(bound, 40, NOT_CALLED, 1), BLOCKED);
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
        (Call::Drain(DrainTarget::Endpoint(ENDPOINT, bound)), 9),
        (Call::Drain(DrainTarget::Endpoint(ENDPOINT, set)), 0),
        (Call::Drain(DrainTarget::Notification(a)), 4),
    ] {
        assert_eq!(bench.items(&[entry], passes), items, "{entry:?}");
    }
}

/// A signal and a drain that end the wait of the first waiter of a notification
/// on its wait set, and a wait on a wait set that blocks, reach the 11 items of
/// the contract: the slot of the thread, two neighbours in the queue of each of
/// four notifications, or their slots and last waiters, and two in the deadline
/// table. A registration, its removal and the end of a pause write the slot of
/// the thread alone, and so does a wait that finds a source removed; a report
/// of ready sources alone and an entry without an effect write nothing.
#[test]
fn the_write_sets_of_the_entries_of_a_wait_set() {
    let mut store = Store::new();
    let (mut bench, threads, a, [_, on_a]) = Bench::notified::<13>(&mut store);
    let [first, next, idle, paused, ..] = threads;
    let [(b, on_b), (c, on_c), (d, on_d)] = bench.more();
    let sources = [(a, on_a), (b, on_b), (c, on_c), (d, on_d)];
    for thread in [first, idle, paused] {
        bench.register(thread, sources.map(Some));
    }
    bench.register(next, [Some(sources[0]), None, None, None]);
    // Every waiter beside the first one of a queue has no deadline, so that a
    // neighbour in the table is another thread.
    let (before, others) = threads[4..].split_at(3);
    let (after, asleep) = others.split_at(3);
    let direct = |bench: &mut Bench<'_>, threads: &[ObjectRef]| {
        for (&thread, handle) in threads.iter().zip([on_b, on_c, on_d]) {
            assert_eq!(bench.wait_on(thread, handle, 0, 1), BLOCKED);
        }
    };
    direct(&mut bench, before);
    assert_eq!(bench.wait_on_set(first, 20, NOT_CALLED, 1), BLOCKED);
    direct(&mut bench, after);
    assert_eq!(bench.wait_on_set(next, 0, NOT_CALLED, 1), BLOCKED);
    for (&thread, until) in asleep.iter().zip([10, 30, 40]) {
        assert_eq!(bench.sleep(thread, until, 1), BLOCKED);
    }
    bench.begin(paused, 0);
    bench.complete(paused, Outcome::Revoked(CAPABILITY, NO_POSITION));
    let source = bench.source(idle, 3, on_d).expect("a source");
    let wait = |thread, until, queued| Call::WaitOnSet(thread, until, queued, 1);
    let passes = |given: Result<_, _>| assert!(given.is_ok(), "{given:?}");
    for (entries, items) in [
        (&[Call::Signal(SignalTarget::Reference(a), 1)][..], 11),
        (&[Call::Drain(DrainTarget::Notification(a))], 11),
        (&[wait(idle, 25, NOT_CALLED)], 11),
        (&[wait(idle, 0, NOT_CALLED)], 9),
        (&[wait(idle, 1, NOT_CALLED)], 0),
        (&[Call::Remove(idle, 3)], 1),
        (&[Call::Remove(idle, 3), Call::Add(idle, 3, source)], 1),
        (&[Call::Unpause(paused, CAPABILITY)], 1),
        (&[Call::Unpause(paused, SOURCE)], 0),
    ] {
        assert_eq!(bench.items(entries, passes), items, "{entries:?}");
    }
    let endpoint = bench.endpoint();
    let source = bench.source(idle, 3, endpoint.1).expect("a source");
    for entry in [Call::Remove(idle, 3), Call::Add(idle, 3, source)] {
        assert_eq!(bench.call(entry), NOTHING);
    }
    let called = [false, false, false, true];
    assert_eq!(bench.items(&[wait(idle, 25, called)], passes), 0);
    bench.release(ENDPOINT);
    assert_eq!(bench.items(&[wait(idle, 25, called)], passes), 1);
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
        Some(registered((object, position as u64), copies::UNLINKED))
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

/// Of two waiters of one kind the one whose wait began first wins, one for each
/// signal: a direct waiter takes the bits of its signal, and a wait set reports
/// the source, whichever of the two registered it first.
#[test]
fn waiters_of_one_kind_win_in_the_order_of_their_waits() {
    let mut store = Store::new();
    let (mut bench, [first, second, early, late], a, [_, on_a]) = Bench::notified(&mut store);
    for thread in [first, second] {
        assert_eq!(bench.wait_on(thread, on_a, 0, 1), BLOCKED);
    }
    assert_eq!(bench.signal(a, 1), ended(first, success(1)));
    assert_eq!(bench.queues(a), held(0, &[second]));
    assert_eq!(bench.signal(a, 2), ended(second, success(2)));
    for thread in [early, late] {
        bench.register(thread, [Some((a, on_a)), None, None, None]);
    }
    for thread in [late, early] {
        assert_eq!(bench.wait_on_set(thread, 0, NOT_CALLED, 1), BLOCKED);
    }
    assert_eq!(bench.signal(a, 4), ended(late, report(0b0001, 0)));
    assert_eq!(bench.queues(a), (4, [slots(&[early]), Vec::new()]));
    assert_eq!(bench.signal(a, 8), ended(early, report(0b0001, 0)));
    assert_eq!(bench.queues(a), held(12, &[]));
}
