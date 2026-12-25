//! The deadlines of waits on a notification and of sleeps: their bounds, their
//! expiry before the operation of the transition, and the last generation.
//!
//! Feature: krepi.kernel.waits

use super::*;

/// The first wait of the table is the one that a composer completes: before its
/// deadline it stays, and at its deadline it ends with `Timeout`, which leaves
/// the word and every queue as if the thread had not waited.
#[test]
fn a_wait_ends_with_a_timeout_at_its_deadline() {
    let mut store = Store::new();
    let (mut bench, [thread], object, [_, waits]) = Bench::notified(&mut store);
    assert_eq!(bench.first(), None);
    assert_eq!(bench.wait_on(thread, waits, 10, 1), BLOCKED);
    let expected = Expiry {
        thread,
        generation: 1,
        deadline: 10,
        kind: WaitKind::Notification,
    };
    assert_eq!(bench.first(), Some(expected));
    assert_eq!(bench.expire(9), []);
    assert_eq!(bench.queues(object), held(0, &[thread]));
    assert_eq!(bench.expire(10), [(thread, Outcome::Timeout)]);
    assert_eq!(bench.queues(object), held(0, &[]));
    assert_eq!((bench.first(), bench.deadlines()), (None, Vec::new()));
}

/// A signal at the time of the deadline comes after the expiry: the wait has
/// ended with `Timeout` alone, and the bits stay for the next one. A signal
/// before that time completes the wait, which then has no expiry.
#[test]
fn an_expiry_and_a_signal_give_a_wait_one_result() {
    for at in [9, 10] {
        let mut store = Store::new();
        let (mut bench, [thread], object, [_, waits]) = Bench::notified(&mut store);
        assert_eq!(bench.wait_on(thread, waits, 10, 1), BLOCKED);
        let settled = bench.expire(at);
        let given = bench.signal(object, 4);
        if at == 10 {
            assert_eq!(settled, [(thread, Outcome::Timeout)]);
            assert_eq!(given, NOTHING);
            assert_eq!(bench.queues(object), held(4, &[]));
            let taken = bench.wait_on(thread, waits, 0, 10);
            assert_eq!(taken, at_once(success(4)));
        } else {
            assert_eq!(settled, []);
            assert_eq!(given, ended(thread, success(4)));
        }
        assert_eq!(bench.queues(object), held(0, &[]));
        assert_eq!((bench.first(), bench.expire(10)), (None, Vec::new()));
    }
}

/// The deadlines before `now`, at it and after it, 0 and 2^64 - 1, each with
/// `now` and whether it has passed.
const DEADLINES: [(u64, u64, bool); 7] = [
    (99, 100, true),
    (100, 100, true),
    (101, 100, false),
    (0, 100, false),
    (u64::MAX, 100, false),
    (u64::MAX, u64::MAX, true),
    (0, u64::MAX, false),
];

/// A deadline that has passed ends the wait at once and leaves the word and the
/// generation; with another one the wait takes the word, or blocks without one.
#[test]
fn a_wait_ends_at_once_when_its_deadline_has_passed() {
    for (until, now, passed) in DEADLINES {
        let mut store = Store::new();
        let (mut bench, [thread], object, [_, waits]) = Bench::notified(&mut store);
        for word in [0, 6] {
            if word != 0 {
                assert_eq!(bench.signal(object, word), NOTHING);
            }
            let before = bench.view();
            let given = bench.wait_on(thread, waits, until, now);
            if passed {
                assert_eq!(given, at_once(Outcome::Timeout), "{until} at {now}");
                assert_eq!(bench.view(), before);
            } else if word != 0 {
                assert_eq!(given, at_once(success(word)), "{until} at {now}");
                assert_eq!(bench.queues(object), held(0, &[]));
            } else {
                assert_eq!(given, BLOCKED, "{until} at {now}");
                let table = [(thread.slot, until)];
                assert_eq!(bench.deadlines(), table[..(until != 0) as usize]);
                assert_eq!(bench.signal(object, 1), ended(thread, success(1)));
            }
        }
        assert_eq!(bench.wait(thread).generation, !passed as u64);
    }
}

/// A sleep until 0, a time that has passed or `now` returns with success and
/// begins no wait; one until a later time blocks and ends at it with success,
/// not with a timeout.
#[test]
fn a_sleep_blocks_only_until_a_later_time() {
    let mut store = Store::new();
    let (mut bench, [thread]) = Bench::new(&mut store);
    let before = bench.view();
    for until in [0, 99, 100] {
        assert_eq!(bench.sleep(thread, until, 100), at_once(success(0)));
        assert_eq!(bench.view(), before, "{until}");
    }
    for (generation, until) in [(1, 101), (2, u64::MAX)] {
        assert_eq!(bench.sleep(thread, until, 100), BLOCKED);
        let expected = Expiry {
            thread,
            generation,
            deadline: until,
            kind: WaitKind::Sleep,
        };
        assert_eq!(bench.first(), Some(expected));
        assert_eq!(bench.expire(until - 1), []);
        assert_eq!(bench.expire(until), [(thread, success(0))]);
    }
}

/// Three waits whose deadlines pass together, two of them equal, end in the
/// order of the table: the earliest deadline first, and of the equal ones the
/// wait that began first. A later one stays.
#[test]
fn waits_that_expire_together_end_in_the_order_of_the_table() {
    for sleeper_first in [true, false] {
        let mut store = Store::new();
        let (mut bench, [asleep, waiter, early, late], object, [_, waits]) =
            Bench::notified(&mut store);
        assert_eq!(bench.wait_on(late, waits, 13, 1), BLOCKED);
        if sleeper_first {
            assert_eq!(bench.sleep(asleep, 10, 1), BLOCKED);
        }
        assert_eq!(bench.wait_on(waiter, waits, 10, 1), BLOCKED);
        if !sleeper_first {
            assert_eq!(bench.sleep(asleep, 10, 1), BLOCKED);
        }
        assert_eq!(bench.wait_on(early, waits, 8, 1), BLOCKED);
        let (slept, waited) = ((asleep, success(0)), (waiter, Outcome::Timeout));
        let [first, second] = if sleeper_first {
            [slept, waited]
        } else {
            [waited, slept]
        };
        let settled = bench.expire(12);
        assert_eq!(settled, [(early, Outcome::Timeout), first, second]);
        assert_eq!(bench.queues(object), held(0, &[late]));
        assert_eq!(bench.deadlines(), [(late.slot, 13)]);
    }
}

/// A wait and a sleep that block with the generation 2^64 - 1 end as any other.
/// After it a wait or a sleep that would block is refused and changes nothing,
/// and one that returns at once succeeds.
#[test]
fn the_last_generation_ends_and_then_no_wait_blocks() {
    for sleeps in [false, true] {
        let mut store = Store::new();
        let (mut bench, [thread], object, [_, waits]) = Bench::notified(&mut store);
        // A generation whose low half alone is all ones is not the last.
        for (from, now, until) in [(u64::from(u32::MAX), 1, 9), (u64::MAX - 1, 9, 10)] {
            bench.waits.set_generation(thread, from);
            let (begun, outcome) = if sleeps {
                (bench.sleep(thread, until, now), success(0))
            } else {
                (bench.wait_on(thread, waits, until, now), Outcome::Timeout)
            };
            assert_eq!(begun, BLOCKED);
            assert_eq!(bench.wait(thread).generation, from + 1);
            assert_eq!(bench.expire(until), [(thread, outcome)]);
        }
        let before = bench.view();
        let refused = Err(WaitsError::GenerationExhausted);
        assert_eq!(bench.wait_on(thread, waits, 0, 10), refused);
        assert_eq!(bench.wait_on(thread, waits, 11, 10), refused);
        assert_eq!(bench.sleep(thread, 11, 10), refused);
        let late = bench.wait_on(thread, waits, 10, 10);
        assert_eq!(late, at_once(Outcome::Timeout));
        assert_eq!(bench.sleep(thread, 10, 10), at_once(success(0)));
        assert_eq!(bench.view(), before);
        assert_eq!(bench.signal(object, 4), NOTHING);
        let taken = bench.wait_on(thread, waits, 0, 10);
        assert_eq!(taken, at_once(success(4)));
        assert_eq!(bench.wait(thread).generation, u64::MAX);
    }
}

/// The same for a wait on a wait set with a ready source and a removed one: a
/// deadline that has passed ends it at once without a report, and leaves the
/// word, the registrations and the generation; with another one it reports both,
/// and blocks once no source is ready.
#[test]
fn a_wait_on_a_wait_set_reads_its_deadline_first() {
    for (until, now, passed) in DEADLINES {
        let mut store = Store::new();
        let (mut bench, [thread], a, [_, on_a]) = Bench::notified(&mut store);
        let [b] = bench.more();
        bench.register(thread, [Some((a, on_a)), Some(b), None, None]);
        assert_eq!(bench.signal(a, 6), NOTHING);
        bench.release(b.0);
        let before = bench.view();
        let given = bench.wait_on_set(thread, until, NOT_CALLED, now);
        if passed {
            assert_eq!(given, at_once(Outcome::Timeout), "{until} at {now}");
            assert_eq!(bench.view(), before);
            continue;
        }
        assert_eq!(given, at_once(report(0b01, 0b10)), "{until} at {now}");
        assert_eq!(bench.wait_on(thread, on_a, 0, now), at_once(success(6)));
        assert_eq!(bench.wait(thread).generation, 0);
        let given = bench.wait_on_set(thread, until, NOT_CALLED, now);
        assert_eq!(given, BLOCKED, "{until} at {now}");
        let table = [(thread.slot, until)];
        assert_eq!(bench.deadlines(), table[..(until != 0) as usize]);
        assert_eq!(bench.wait(thread).generation, 1);
    }
}

/// A wait on a wait set that blocks with the generation 2^64 - 1 ends as any
/// other. After it one that would block is refused and changes nothing, and one
/// that returns at once succeeds.
#[test]
fn the_last_generation_ends_a_wait_on_a_wait_set() {
    let mut store = Store::new();
    let (mut bench, [thread], a, [_, on_a]) = Bench::notified(&mut store);
    bench.register(thread, [Some((a, on_a)), None, None, None]);
    // A generation whose low half alone is all ones is not the last.
    bench.waits.set_generation(thread, u64::from(u32::MAX));
    assert_eq!(bench.wait_on_set(thread, 9, NOT_CALLED, 1), BLOCKED);
    assert_eq!(bench.expire(9), [(thread, Outcome::Timeout)]);
    bench.waits.set_generation(thread, u64::MAX - 1);
    let wait = |bench: &mut Bench<'_>, until, now| {
        let given = bench.wait_on_set(thread, until, NOT_CALLED, now);
        assert_eq!(bench.wait(thread).generation, u64::MAX);
        given
    };
    assert_eq!(wait(&mut bench, 10, 9), BLOCKED);
    assert_eq!(bench.expire(10), [(thread, Outcome::Timeout)]);
    let before = bench.view();
    for until in [0, 11] {
        let refused = Err(WaitsError::GenerationExhausted);
        assert_eq!(wait(&mut bench, until, 10), refused);
    }
    assert_eq!(wait(&mut bench, 10, 10), at_once(Outcome::Timeout));
    assert_eq!(bench.view(), before);
    assert_eq!(bench.signal(a, 4), NOTHING);
    assert_eq!(wait(&mut bench, 0, 10), at_once(report(0b0001, 0)));
}
