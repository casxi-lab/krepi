//! The slots of threads and of notifications that another object takes, and the
//! completions that come after the end of their wait.
//!
//! Feature: krepi.kernel.waits

use super::*;

/// A new notification in the slot of a released one has the word 0 and no
/// waiter, whatever the earlier one left, though the release and the occupation
/// change no field: a table names the object that each of its fields describes.
/// The reference and the handles of the earlier one are stale.
#[test]
fn a_new_notification_of_a_slot_has_no_word_and_no_waiter() {
    let mut store = Store::new();
    let (mut bench, [waiter, thread], worded, [_, takes]) = Bench::notified(&mut store);
    let waited = bench.occupy(Pool::Notification);
    let waits = bench.grant(2, waited, Rights::WAIT);
    assert_eq!(bench.signal(worded, 5), NOTHING);
    assert_eq!(bench.wait_on(waiter, waits, 0, 1), BLOCKED);
    for (old, handle, slot) in [(worded, takes, 3), (waited, waits, 4)] {
        let before = bench.view();
        let new = bench.reuse(old);
        assert_eq!(bench.view(), before);
        assert_eq!(bench.queues(new), held(0, &[]));
        let stale = WaitsError::StaleReference;
        assert_eq!(bench.signal(old, 1), Err(stale));
        assert_eq!(bench.wait_on(thread, handle, 0, 2), Err(stale));
        let handle = bench.grant(slot, new, Rights::WAIT);
        assert_eq!(bench.wait_on(thread, handle, 0, 2), BLOCKED);
        assert_eq!(bench.queues(new), held(0, &[thread]));
        assert_eq!(bench.signal(new, 2), ended(thread, success(2)));
        assert_eq!(bench.queues(new), held(0, &[]));
    }
}

/// A completion of an earlier wait has no effect and no error, and the later
/// wait stays. A new thread in the slot of a killed one has a new record, which
/// a completion with the reference of the killed one does not change: it is
/// stale, at the generation of the wait of the new thread too.
#[test]
fn a_late_completion_ends_no_later_wait_and_no_wait_of_a_new_thread() {
    let mut store = Store::new();
    let (mut bench, [thread, never], object, [_, waits]) = Bench::notified(&mut store);
    assert_eq!(bench.wait_on(thread, waits, 10, 1), BLOCKED);
    assert_eq!(bench.signal(object, 4), ended(thread, success(4)));
    assert_eq!(bench.wait_on(thread, waits, 20, 2), BLOCKED);
    let late = |generation| Call::Complete(thread, generation, Outcome::Timeout);
    let before = bench.view();
    assert_eq!(bench.call(late(1)), NOTHING);
    assert_eq!(bench.view(), before);
    let waiting = bench.wait(thread);
    assert_eq!(
        (waiting.kind, waiting.generation),
        (WaitKind::Notification, 2)
    );

    assert_eq!(bench.call(Call::Cancel(thread)), NOTHING);
    let before = bench.view();
    let new = bench.reuse(thread);
    assert_eq!(bench.view(), before);
    assert_eq!(bench.wait(new), bench.wait(never));
    assert_eq!(bench.wait_on(new, waits, 30, 3), BLOCKED);
    assert_eq!(bench.wait(new).generation, 1);
    let before = bench.view();
    for generation in [1, 2] {
        let stale = Err(WaitsError::StaleReference);
        assert_eq!(bench.call(late(generation)), stale);
        assert_eq!(bench.view(), before);
    }
    assert_eq!(bench.queues(object), held(0, &[new]));
}

/// A new thread in the slot of a killed one has none of its registrations,
/// though the release and the occupation change no field, and its first wait,
/// which writes the record of the slot, brings none of them back.
#[test]
fn a_new_thread_of_a_slot_has_no_registration() {
    let mut store = Store::new();
    let (mut bench, [thread], a, [_, on_a]) = Bench::notified(&mut store);
    let [b] = bench.more();
    let sources = [Some((a, on_a)), None, Some(b), None];
    bench.register(thread, sources);
    assert_eq!(bench.wait_on_set(thread, 9, NOT_CALLED, 1), BLOCKED);
    assert_eq!(bench.call(Call::Cancel(thread)), NOTHING);
    assert_eq!(bench.registrations(thread), unlinked(sources));
    let before = bench.view();
    let new = bench.reuse(thread);
    assert_eq!(bench.view(), before);
    for waits in [false, true] {
        if waits {
            assert_eq!(bench.wait_on(new, on_a, 0, 2), BLOCKED);
            assert_eq!(bench.signal(a, 1), ended(new, success(1)));
        }
        assert_eq!(bench.registrations(new), [None; WAIT_SET_SOURCES]);
        let empty = Err(WaitsError::EmptyWaitSet);
        assert_eq!(bench.wait_on_set(new, 0, NOT_CALLED, 2), empty);
    }
    bench.register(new, [None, Some(b), None, None]);
    assert_eq!(bench.wait_on_set(new, 0, NOT_CALLED, 2), BLOCKED);
    assert_eq!(bench.queues(a), held(0, &[]));
    assert_eq!(bench.signal(b.0, 1), ended(new, report(0b0010, 0)));
}
