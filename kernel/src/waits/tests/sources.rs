//! The sources of a wait set: the check of a handle, the registrations and
//! their removal, the endpoints that the composer reads, and the wait that
//! reports at once or blocks.
//!
//! Feature: krepi.kernel.waits

use super::*;
use crate::capabilities::RevokeResult::{Again, Complete};

/// The check of a source gives the object of the handle with its entry: a
/// notification with WAIT and an endpoint with RECEIVE. The position is checked
/// first. A capability of another kind is of the wrong one, a notification
/// without WAIT and an endpoint without RECEIVE lack the right, and every other
/// error of a lookup keeps its name.
#[test]
fn a_source_is_the_object_of_its_capability() {
    let mut store = Store::new();
    let (mut bench, [thread], a, [signals, waits]) = Bench::notified(&mut store);
    let (_, receives) = bench.endpoint();
    let sends = bench.grant(3, ENDPOINT, Rights::SEND);
    let typed = bench.grant(4, thread, Rights::OBSERVE);
    for (position, handle, object, endpoint) in
        [(0, waits, a, None), (3, receives, ENDPOINT, Some(ENDPOINT))]
    {
        let source = bench.source(thread, position, handle).expect("a source");
        assert_eq!(
            source,
            registered((object, handle), copies::UNLINKED).source
        );
        assert_eq!(source.endpoint(), endpoint);
    }
    for (position, handle, error) in [
        (4, waits, WaitsError::InvalidPosition),
        (1 << 32, waits, WaitsError::InvalidPosition),
        (u64::MAX, typed, WaitsError::InvalidPosition),
        (3, typed, WaitsError::WrongType),
        (3, signals, WaitsError::PermissionDenied),
        (3, sends, WaitsError::PermissionDenied),
        (3, waits + (1 << 16), WaitsError::StaleHandle),
        (3, receives + (1 << 16), WaitsError::StaleHandle),
        (3, SLOTS as u64 - 1, WaitsError::NoCapability),
        (3, SLOTS as u64, WaitsError::InvalidHandle),
    ] {
        let given = bench.source(thread, position, handle);
        assert_eq!(given, Err(error), "{position} {handle:#x}");
    }
    bench.release(ENDPOINT);
    let stale = Err(WaitsError::StaleReference);
    assert_eq!(bench.source(thread, 3, receives), stale);
}

/// A position takes a registration when no other position has its object and
/// then when it is free, and gives it up when it has one; a position beyond the
/// wait set is refused first. Another handle to the object is the same object,
/// whichever position holds it. The wait set of another thread is its own.
#[test]
fn a_position_holds_one_source_that_no_other_position_holds() {
    let mut store = Store::new();
    let (mut bench, [thread, other, free], a, [_, on_a]) = Bench::notified(&mut store);
    let [(b, on_b)] = bench.more();
    let again = bench.grant(4, a, Rights::WAIT);
    let [first, second, same] = [on_a, on_b, again].map(|handle| {
        let source = bench.source(thread, 0, handle);
        source.expect("a source")
    });
    bench.register(thread, [None, Some((a, on_a)), None, None]);
    bench.register(other, [Some((a, on_a)), None, None, None]);
    let before = bench.view();
    for (entry, error) in [
        (Call::Add(thread, 4, second), WaitsError::InvalidPosition),
        (Call::Add(thread, 0, first), WaitsError::DuplicateSource),
        (Call::Add(thread, 3, same), WaitsError::DuplicateSource),
        (Call::Add(thread, 1, same), WaitsError::PositionOccupied),
        (Call::Add(thread, 1, second), WaitsError::PositionOccupied),
        (Call::Remove(thread, 4), WaitsError::InvalidPosition),
        (Call::Remove(thread, 0), WaitsError::PositionEmpty),
    ] {
        let staged = bench.items(&[entry], |given| assert_eq!(given, Err(error)));
        assert_eq!(staged, 0, "{entry:?}");
        assert_eq!(bench.view(), before);
    }
    assert_eq!(bench.call(Call::Add(thread, 3, second)), NOTHING);
    let both = [None, Some((a, on_a)), None, Some((b, on_b))];
    assert_eq!(bench.registrations(thread), unlinked(both));
    // The object of a taken position is a duplicate before it is occupied.
    let duplicate = Err(WaitsError::DuplicateSource);
    assert_eq!(bench.call(Call::Add(thread, 3, first)), duplicate);
    assert_eq!(bench.call(Call::Remove(thread, 1)), NOTHING);
    let left = [None, None, None, Some((b, on_b))];
    assert_eq!(bench.registrations(thread), unlinked(left));
    let empty = Err(WaitsError::PositionEmpty);
    assert_eq!(bench.call(Call::Remove(thread, 1)), empty);
    assert_eq!(bench.call(Call::Add(thread, 0, same)), NOTHING);
    let kept = [Some((a, on_a)), None, None, None];
    assert_eq!(bench.registrations(other), unlinked(kept));
    for held in 0..4 {
        assert_eq!(bench.call(Call::Add(free, held, first)), NOTHING);
        let elsewhere = Call::Add(free, (held + 1) % 4, same);
        assert_eq!(bench.call(elsewhere), duplicate, "{held}");
        assert_eq!(bench.call(Call::Remove(free, held)), NOTHING);
    }
}

/// The sources that the composer reads are the live endpoints by position: none
/// for a free position, for a notification, for an endpoint that has been
/// released and for a thread without a registration.
#[test]
fn the_sources_of_a_wait_set_are_its_live_endpoints() {
    let mut store = Store::new();
    let (mut bench, [thread, other], a, [_, on_a]) = Bench::notified(&mut store);
    let endpoint = bench.endpoint();
    bench.register(thread, [Some((a, on_a)), None, Some(endpoint), None]);
    let before = bench.view();
    let given = |bench: &mut Bench<'_>, thread| {
        let caller = bench.party(thread);
        sources(&bench.waits, &bench.copies, &mut bench.table, caller)
    };
    let live = [None, None, Some(ENDPOINT), None];
    assert_eq!(given(&mut bench, thread), live);
    assert_eq!(given(&mut bench, other), [None; WAIT_SET_SOURCES]);
    bench.release(ENDPOINT);
    assert_eq!(given(&mut bench, thread), [None; WAIT_SET_SOURCES]);
    assert_eq!(bench.view(), before);
}

/// A wait on a wait set needs a registration; a deadline that has passed ends
/// it before the sources are read; a ready source ends it at once and is not
/// consumed, so the next wait reports it again; a call counts at the position
/// of an endpoint alone. Without a ready source it blocks: the thread is in the
/// waiter queue of each notification and in the deadline table.
#[test]
fn a_wait_on_a_wait_set_reports_at_once_or_blocks() {
    let mut store = Store::new();
    let (mut bench, [thread], a, [_, on_a]) = Bench::notified(&mut store);
    let [(b, on_b)] = bench.more();
    let empty = Err(WaitsError::EmptyWaitSet);
    for until in [0, 1, 9] {
        assert_eq!(bench.wait_on_set(thread, until, NOT_CALLED, 1), empty);
    }
    let sources = [
        Some((a, on_a)),
        Some(bench.endpoint()),
        None,
        Some((b, on_b)),
    ];
    bench.register(thread, sources);
    assert_eq!(bench.signal(b, 2), NOTHING);
    let before = bench.view();
    let called = [true; WAIT_SET_SOURCES];
    for (until, queued, outcome) in [
        (1, called, Outcome::Timeout),
        (2, called, report(0b1010, 0)),
        (0, NOT_CALLED, report(0b1000, 0)),
        (0, NOT_CALLED, report(0b1000, 0)),
    ] {
        let given = bench.wait_on_set(thread, until, queued, 1);
        assert_eq!(given, at_once(outcome));
        assert_eq!(bench.view(), before);
    }
    assert_eq!(bench.wait_on(thread, on_b, 0, 1), at_once(success(2)));
    let calls = [true, false, true, true];
    assert_eq!(bench.wait_on_set(thread, 9, calls, 1), BLOCKED);
    for object in [a, b] {
        assert_eq!(bench.queues(object), (0, [slots(&[thread]), Vec::new()]));
    }
    assert_eq!(bench.deadlines(), [(thread.slot, 9)]);
    let waiting = bench.wait(thread);
    let expected = Wait {
        thread,
        kind: WaitKind::WaitSet,
        source: None,
        entries: [None, None],
        generation: 1,
        deadline: 9,
        form: Form::Six,
        pause: None,
        direct: copies::UNLINKED,
        deadlines: copies::UNLINKED,
    };
    assert_eq!(waiting, expected);
    assert_eq!(bench.registrations(thread), unlinked(sources));
}

/// A source whose object has been released is removed at the next wait: the
/// report has its position in the removed set alone, whatever the composer read
/// there, with the ready ones beside it, and the registration is cleared. When
/// every source is removed the next wait finds an empty wait set. At the last
/// generation a wait that would block is refused, and one that ends at once is
/// not.
#[test]
fn a_wait_on_a_wait_set_clears_the_removed_sources() {
    let mut store = Store::new();
    let (mut bench, [thread], a, [_, on_a]) = Bench::notified(&mut store);
    let [(b, on_b)] = bench.more();
    let sources = [
        Some((a, on_a)),
        Some((b, on_b)),
        None,
        Some(bench.endpoint()),
    ];
    bench.register(thread, sources);
    bench.force(thread, |wait| {
        (wait.thread, wait.generation) = (thread, u64::MAX);
    });
    let exhausted = Err(WaitsError::GenerationExhausted);
    assert_eq!(bench.wait_on_set(thread, 9, NOT_CALLED, 1), exhausted);
    assert_eq!(bench.registrations(thread), unlinked(sources));
    assert_eq!(bench.signal(b, 1), NOTHING);
    bench.release(ENDPOINT);
    let called = [true; WAIT_SET_SOURCES];
    let timeout = at_once(Outcome::Timeout);
    assert_eq!(bench.wait_on_set(thread, 1, called, 1), timeout);
    assert_eq!(bench.registrations(thread), unlinked(sources));
    let reported = at_once(report(0b0010, 0b1000));
    assert_eq!(bench.wait_on_set(thread, 9, called, 1), reported);
    let left = [sources[0], sources[1], None, None];
    assert_eq!(bench.registrations(thread), unlinked(left));
    bench.release(a);
    bench.release(b);
    let reported = at_once(report(0, 0b0011));
    assert_eq!(bench.wait_on_set(thread, 9, called, 1), reported);
    assert_eq!(bench.registrations(thread), [None; WAIT_SET_SOURCES]);
    let empty = Err(WaitsError::EmptyWaitSet);
    assert_eq!(bench.wait_on_set(thread, 9, called, 1), empty);
}

/// The removal of a registration leaves the others, and a second one finds the
/// position empty. The next wait on the wait set is not in the queue of the
/// source that was removed and reports it neither when it blocks nor at its end.
#[test]
fn a_removed_registration_is_in_no_queue_and_no_report() {
    let mut store = Store::new();
    let (mut bench, [thread], a, [_, on_a]) = Bench::notified(&mut store);
    let [b, c] = bench.more();
    let sources = [Some((a, on_a)), Some(b), None, Some(c)];
    bench.register(thread, sources);
    assert_eq!(bench.call(Call::Remove(thread, 1)), NOTHING);
    let left = [sources[0], None, None, sources[3]];
    assert_eq!(bench.registrations(thread), unlinked(left));
    let empty = Err(WaitsError::PositionEmpty);
    assert_eq!(bench.call(Call::Remove(thread, 1)), empty);
    assert_eq!(bench.signal(b.0, 1), NOTHING);
    assert_eq!(bench.wait_on_set(thread, 0, NOT_CALLED, 1), BLOCKED);
    assert_eq!(bench.queues(b.0), held(1, &[]));
    assert_eq!(bench.queues(c.0).1[0], slots(&[thread]));
    assert_eq!(bench.signal(b.0, 2), NOTHING);
    assert_eq!(bench.signal(a, 4), ended(thread, report(0b0001, 0)));
}

/// A wait on a wait set of four sources reports the one that is ready and, as
/// removed, the one whose capability was closed and the one that a revocation
/// withdraws, while it is pending and once it has removed the capability; it
/// writes the slot of the thread alone, blocks nothing and takes no generation.
/// The source that is neither stays registered; once both are ready, one by a
/// high bit alone, the report has both, and consumes neither.
#[test]
fn a_wait_on_a_wait_set_reports_ready_and_removed_sources_together() {
    for completes in [false, true] {
        let mut store = Store::new();
        let (mut bench, [thread], a, [_, on_a]) = Bench::notified(&mut store);
        let [b, c] = bench.more();
        let d = bench.occupy(Pool::Notification);
        let every = Rights(Rights::WAIT.0 | Rights::GRANT.0 | Rights::REVOKE.0);
        let above = bench.grant(5, d, every);
        let on_d = bench.derive(above, 6);
        let sources = [Some((a, on_a)), Some(b), Some(c), Some((d, on_d))];
        bench.register(thread, sources);
        assert_eq!(bench.signal(b.0, 1), NOTHING);
        for step in 0..=completes as usize {
            assert_eq!(bench.revoke(above), [Again, Complete][step]);
        }
        bench.close(on_a);
        let entry = Call::WaitOnSet(thread, 6, NOT_CALLED, 5);
        let items = bench.items(&[entry], |given| assert_eq!(given, Ok(None)));
        assert_eq!(items, 1);
        let reported = bench.wait_on_set(thread, 6, NOT_CALLED, 5);
        assert_eq!(reported, at_once(report(0b0010, 0b1001)));
        let wait = bench.wait(thread);
        assert_eq!((wait.kind, wait.generation), (WaitKind::None, 0));
        assert_eq!(bench.deadlines(), []);
        let left = [None, sources[1], sources[2], None];
        assert_eq!(bench.registrations(thread), unlinked(left));

        assert_eq!(bench.signal(c.0, 1 << 63), NOTHING);
        let again = |bench: &mut Bench<'_>| bench.wait_on_set(thread, 0, NOT_CALLED, 5);
        for _ in 0..2 {
            assert_eq!(again(&mut bench), at_once(report(0b0110, 0)));
        }
        assert_eq!(bench.wait_on(thread, b.1, 0, 5), at_once(success(1)));
        assert_eq!(again(&mut bench), at_once(report(0b0100, 0)));
    }
}
