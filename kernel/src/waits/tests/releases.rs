//! The waits on an object that is about to be released, and the end of a pause.
//!
//! Feature: krepi.kernel.waits

use super::*;

/// The drains of a notification end its waits one at a time in the order of
/// their beginnings, a wait on it with `PeerClosed` and one on a wait set with
/// the report of its position as removed, which clears that registration alone;
/// then they give none. A word that is not 0 is in the report of another
/// notification only. After its release a drain is refused, and the new
/// notification of the slot has no waiter.
#[test]
fn a_drain_ends_the_waits_on_a_notification_in_their_order() {
    let mut store = Store::new();
    let (mut bench, threads, a, [_, on_a]) = Bench::notified(&mut store);
    let [s, d, t, first] = threads;
    let [(b, on_b)] = bench.more();
    bench.register(first, [Some((b, on_b)), None, None, None]);
    let sources = [Some((b, on_b)), None, Some((a, on_a)), None];
    for thread in [s, t] {
        bench.register(thread, sources);
    }
    assert_eq!(bench.wait_on_set(first, 0, NOT_CALLED, 1), BLOCKED);
    assert_eq!(bench.wait_on_set(s, 9, NOT_CALLED, 1), BLOCKED);
    assert_eq!(bench.wait_on(d, on_a, 8, 1), BLOCKED);
    assert_eq!(bench.wait_on_set(t, 7, NOT_CALLED, 1), BLOCKED);
    assert_eq!(bench.signal(b, 1), ended(first, report(0b0001, 0)));
    let drain = Call::Drain(DrainTarget::Notification(a));
    let removed = report(0b0001, 0b0100);
    for (thread, outcome, left) in [
        (s, removed, &[d, t][..]),
        (d, Outcome::PeerClosed, &[t]),
        (t, removed, &[]),
    ] {
        assert_eq!(bench.call(drain), ended(thread, outcome));
        assert_eq!(bench.queues(a).1[0], slots(left));
    }
    for thread in [s, t] {
        let left = [sources[0], None, None, None];
        assert_eq!(bench.registrations(thread), unlinked(left));
    }
    assert_eq!(bench.queues(b), (1, [Vec::new(), Vec::new()]));
    let before = bench.view();
    assert_eq!(bench.call(drain), NOTHING);
    assert_eq!(bench.view(), before);
    let new = bench.reuse(a);
    assert_eq!(bench.call(drain), Err(WaitsError::StaleReference));
    assert_eq!(bench.queues(new), held(0, &[]));
}

/// A drain of an endpoint ends the wait of its bound thread on its wait set
/// with the report of that position as removed, once. It gives none for a bound
/// thread that does not wait on it and for one that is not live, and refuses a
/// reference of another pool.
#[test]
fn a_drain_of_an_endpoint_ends_the_wait_of_its_bound_thread() {
    let mut store = Store::new();
    let (mut bench, [bound, other], a, [_, on_a]) = Bench::notified(&mut store);
    let sources = [Some((a, on_a)), Some(bench.endpoint()), None, None];
    bench.register(bound, sources);
    let drain = |thread| Call::Drain(DrainTarget::Endpoint(ENDPOINT, thread));
    assert_eq!(bench.call(drain(bound)), NOTHING);
    assert_eq!(bench.wait_on(other, on_a, 0, 1), BLOCKED);
    assert_eq!(bench.wait_on_set(bound, 5, NOT_CALLED, 1), BLOCKED);
    assert_eq!(bench.call(drain(other)), NOTHING);
    let ended = ended(bound, report(0, 0b0010));
    assert_eq!(bench.call(drain(bound)), ended);
    let left = [sources[0], None, None, None];
    assert_eq!(bench.registrations(bound), unlinked(left));
    assert_eq!(bench.queues(a), held(0, &[other]));
    assert_eq!(bench.call(drain(bound)), NOTHING);
    bench.reuse(bound);
    assert_eq!(bench.call(drain(bound)), NOTHING);
    assert_eq!(bench.call(drain(a)), Err(WaitsError::WrongPool));
}

/// The pause of a thread ends with the removal of the entry that it names,
/// every part of the reference, and the thread is made ready once. A thread
/// without a pause and one that waits stay as they are.
#[test]
fn a_pause_ends_with_the_removal_of_its_entry() {
    let mut store = Store::new();
    let (mut bench, [paused, waiting, old]) = Bench::new(&mut store);
    bench.begin(paused, 0);
    bench.begin(waiting, 0);
    bench.complete(paused, Outcome::Revoked(CAPABILITY, NO_POSITION));
    let before = bench.view();
    let others = [
        EntryRef {
            process: 1,
            ..CAPABILITY
        },
        EntryRef {
            epoch: 2,
            ..CAPABILITY
        },
        SOURCE,
        EntryRef {
            generation: 8,
            ..CAPABILITY
        },
    ];
    for entry in others {
        assert_eq!(bench.call(Call::Unpause(paused, entry)), NOTHING);
    }
    for thread in [waiting, old] {
        assert_eq!(bench.call(Call::Unpause(thread, CAPABILITY)), NOTHING);
    }
    assert_eq!(bench.view(), before);
    let ended = bench.call(Call::Unpause(paused, CAPABILITY));
    assert_eq!(ended, Ok((Some(paused), None)));
    assert_eq!(bench.wait(paused).pause, None);
    assert_eq!(bench.call(Call::Unpause(paused, CAPABILITY)), NOTHING);
    bench.reuse(old);
    let stale = Err(WaitsError::StaleReference);
    assert_eq!(bench.call(Call::Unpause(old, CAPABILITY)), stale);
}
