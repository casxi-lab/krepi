//! The record of a wait: the fields that its beginning takes, the delivery,
//! each outcome with the thread that it gives, the first completion alone, the
//! pause, the limit of the generation, the reuse of a slot and the queue
//! links.
//!
//! Feature: krepi.kernel.waits

use super::*;
use WaitsError::{GenerationExhausted, InvalidState};

/// The five values of a delivery.
const VALUES_OF_A_CALL: [u64; VALUES] = [1, 1 << 63, u64::MAX, 0, 5];

/// Every outcome.
const OUTCOMES: [Outcome; 7] = [
    Outcome::Success(VALUES_OF_A_CALL),
    Outcome::Timeout,
    Outcome::PeerClosed,
    Outcome::Refused(DeliveryError::StaleReference),
    Outcome::Refused(DeliveryError::LoanDepth),
    Outcome::Revoked(SOURCE, NO_POSITION),
    Outcome::Cancelled,
];

/// The record of a new thread has no wait, the generation 0, the deadline 0
/// and no pause.
#[test]
fn a_new_thread_has_no_wait() {
    let mut store = Store::new();
    let (bench, [thread]) = Bench::new(&mut store);
    let wait = bench.wait(thread);
    assert_eq!(wait.kind, WaitKind::None);
    assert_eq!((wait.generation, wait.deadline, wait.pause), (0, 0, None));
    assert_eq!((wait.source, wait.entries), (None, [None, None]));
    assert_eq!(bench.deadlines(), []);
    let expected = Waiting {
        kind: WaitKind::None,
        source: None,
        generation: 0,
    };
    assert_eq!(bench.waits.waiting(&bench.copies, thread), expected);
}

/// A wait that blocks takes its kind, the endpoint, its entries, the next
/// generation, its deadline and the form six, and joins the deadline table
/// only with a deadline.
#[test]
fn a_wait_takes_its_fields_and_the_next_generation() {
    let mut store = Store::new();
    let (mut bench, [thread]) = Bench::new(&mut store);
    let cases = [
        (IpcWait::Call, WaitKind::Call, Some(SOURCE), 0),
        (IpcWait::Call, WaitKind::Call, None, 1 << 32),
        (IpcWait::Receive, WaitKind::Receive, None, u64::MAX),
    ];
    for (index, (kind, recorded, transfer, deadline)) in cases.into_iter().enumerate() {
        let generation = index as u64 + 1;
        let begun = bench.call(Call::Begin(thread, kind, transfer, deadline, 1000));
        assert_eq!(begun, Ok((None, None)));
        let expected = Wait {
            thread,
            kind: recorded,
            source: Some(ENDPOINT),
            entries: [Some(CAPABILITY), transfer],
            generation,
            deadline,
            form: Form::Six,
            pause: None,
            direct: copies::UNLINKED,
            deadlines: copies::UNLINKED,
        };
        assert_eq!(bench.wait(thread), expected);
        let waiting = bench.waits.waiting(&bench.copies, thread);
        assert_eq!((waiting.kind, waiting.source), (recorded, Some(ENDPOINT)));
        assert_eq!(waiting.generation, generation);
        let table = [(thread.slot, deadline)];
        assert_eq!(bench.deadlines(), table[..(deadline != 0) as usize]);
        assert_eq!(bench.complete(thread, Outcome::Timeout).0, Some(thread));
    }
}

/// A deadline has passed when it is not 0 and not later than `now`; a wait
/// with such a deadline does not begin.
#[test]
fn no_wait_begins_with_a_deadline_that_has_passed() {
    let mut store = Store::new();
    let (mut bench, [thread]) = Bench::new(&mut store);
    let max = u64::MAX;
    let cases = [
        (100, 99, true),
        (100, 100, false),
        (100, 101, false),
        (0, 0, true),
        (0, max, true),
        (max, max - 1, true),
        (max, max, false),
    ];
    for (deadline, now, begins) in cases {
        let begun = bench.call(Call::Begin(thread, IpcWait::Receive, None, deadline, now));
        if begins {
            assert_eq!(begun, Ok((None, None)), "{deadline} at {now}");
            bench.complete(thread, Outcome::Cancelled);
        } else {
            assert_eq!(begun, Err(InvalidState), "{deadline} at {now}");
        }
    }
}

/// The delivery of a call removes the source of its transfer from the entries
/// and nothing else, also a second time; only a thread that waits in a call has
/// one.
#[test]
fn a_delivery_drops_the_source_of_the_transfer() {
    let mut store = Store::new();
    let (mut bench, [thread, receiver]) = Bench::new(&mut store);
    assert_eq!(bench.call(Call::Deliver(thread)), Err(InvalidState));
    let call = Call::Begin(thread, IpcWait::Call, Some(SOURCE), 50, 0);
    bench.call(call).expect("the call");
    let receive = Call::Begin(receiver, IpcWait::Receive, None, 0, 0);
    bench.call(receive).expect("the receive");
    let expected = Wait {
        entries: [Some(CAPABILITY), None],
        ..bench.wait(thread)
    };
    for _ in 0..2 {
        assert_eq!(bench.call(Call::Deliver(thread)), Ok((None, None)));
        assert_eq!(bench.wait(thread), expected);
    }
    assert_eq!(bench.deadlines(), [(thread.slot, 50)]);
    assert_eq!(bench.call(Call::Deliver(receiver)), Err(InvalidState));
    bench.complete(thread, Outcome::PeerClosed);
    assert_eq!(bench.call(Call::Deliver(thread)), Err(InvalidState));
}

/// Each outcome ends the wait: the kind is none, the thread has left the
/// deadline table and the other fields stay. Every outcome but `Revoked` and
/// `Cancelled` gives the thread, and every one but `Cancelled` its results.
/// Only the first completion takes effect: a later one, whatever its outcome,
/// and one with another generation give none and change nothing.
#[test]
fn only_the_first_completion_of_a_wait_takes_effect() {
    let mut store = Store::new();
    let (mut bench, threads) = Bench::new::<7>(&mut store);
    for (thread, outcome) in threads.into_iter().zip(OUTCOMES) {
        bench.begin(thread, 0);
        bench.complete(thread, Outcome::Timeout);
        bench.begin(thread, 30);
        let pending = bench.view();
        for generation in [0, 1, 3, u64::MAX] {
            let other = Call::Complete(thread, generation, outcome);
            assert_eq!(bench.call(other), Ok((None, None)), "{generation}");
            assert_eq!(bench.view(), pending);
        }
        let before = bench.wait(thread);
        let (given, completion) = bench.complete(thread, outcome);
        let (wakes, pause) = match outcome {
            Outcome::Revoked(entry, _) => (false, Some(entry)),
            Outcome::Cancelled => (false, None),
            _ => (true, None),
        };
        assert_eq!(given, wakes.then_some(thread), "{outcome:?}");
        let results = completion.map(|results| (results.thread, results.outcome, results.form));
        let expected = (outcome != Outcome::Cancelled).then_some((thread, outcome, Form::Six));
        assert_eq!(results, expected);
        let expected = Wait {
            kind: WaitKind::None,
            pause,
            deadlines: copies::UNLINKED,
            ..before
        };
        assert_eq!(bench.wait(thread), expected);
        assert_eq!(bench.deadlines(), []);
        let ended = bench.view();
        for later in OUTCOMES {
            let again = Call::Complete(thread, 2, later);
            assert_eq!(bench.call(again), Ok((None, None)), "{later:?}");
            assert_eq!(bench.view(), ended);
        }
    }
}

/// A thread with a pending wait and a paused thread begin no wait; the pause
/// is an error before the limit of the generation.
#[test]
fn a_waiting_or_paused_thread_begins_no_wait() {
    let mut store = Store::new();
    let (mut bench, [thread]) = Bench::new(&mut store);
    let call = Call::Begin(thread, IpcWait::Call, None, 0, 0);
    bench.begin(thread, 0);
    assert_eq!(bench.call(call), Err(InvalidState));
    let (given, _) = bench.complete(thread, Outcome::Revoked(CAPABILITY, NO_POSITION));
    assert_eq!((given, bench.wait(thread).pause), (None, Some(CAPABILITY)));
    assert_eq!(bench.call(call), Err(InvalidState));
    bench.force(thread, |wait| wait.generation = u64::MAX);
    assert_eq!(bench.call(call), Err(InvalidState));
    bench.force(thread, |wait| wait.pause = None);
    assert_eq!(bench.call(call), Err(GenerationExhausted));
}

/// The generation $2^{64} - 1$ is that of a last wait, which is completed; a
/// later one is refused, after the check of its deadline.
#[test]
fn the_last_generation_begins_the_last_wait() {
    let mut store = Store::new();
    let (mut bench, [thread]) = Bench::new(&mut store);
    bench.begin(thread, 0);
    bench.complete(thread, Outcome::Timeout);
    bench.force(thread, |wait| wait.generation = u64::MAX - 1);
    bench.begin(thread, 0);
    assert_eq!(bench.wait(thread).generation, u64::MAX);
    assert_eq!(bench.complete(thread, Outcome::Timeout).0, Some(thread));
    let kept = bench.view();
    for (deadline, error) in [(0, GenerationExhausted), (9, InvalidState)] {
        let call = Call::Begin(thread, IpcWait::Call, None, deadline, 9);
        assert_eq!(bench.call(call), Err(error));
        assert_eq!(bench.view(), kept);
    }
}

/// The record of a new thread in a slot that was released is that of a new
/// thread, whatever the earlier one left: its next wait has the generation 1.
/// The reference of the earlier thread is stale for every entry.
#[test]
fn the_new_thread_of_a_slot_has_a_new_record() {
    let mut store = Store::new();
    let (mut bench, [old]) = Bench::new(&mut store);
    for _ in 0..3 {
        bench.begin(old, 7);
        bench.complete(old, Outcome::Timeout);
    }
    bench.begin(old, 7);
    bench.complete(old, Outcome::Revoked(CAPABILITY, NO_POSITION));
    let new = bench.reuse(old);
    assert_eq!((new.slot, new.generation), (old.slot, old.generation + 1));
    let wait = bench.wait(new);
    assert_eq!((wait.generation, wait.pause), (0, None));
    bench.begin(new, 8);
    assert_eq!(bench.wait(new).generation, 1);
    assert_eq!(bench.deadlines(), [(new.slot, 8)]);
    assert_eq!(bench.wait(old).kind, WaitKind::None);
}

/// Without a wait set, `source_ready` gives none for a thread that waits and
/// for one that does not, and changes nothing.
#[test]
fn a_ready_source_completes_no_wait_of_an_operation() {
    let mut store = Store::new();
    let (mut bench, [waiting, running]) = Bench::new(&mut store);
    bench.begin(waiting, 3);
    let before = bench.view();
    for thread in [waiting, running] {
        assert_eq!(bench.call(Call::SourceReady(thread)), Ok((None, None)));
        assert_eq!(bench.view(), before);
    }
}

/// The queue links of a record are written by their own function alone: a
/// beginning clears them, a delivery and a completion leave them, and they are
/// read through the copies.
#[test]
fn the_queue_links_are_left_to_their_writer() {
    let mut store = Store::new();
    let (mut bench, [thread]) = Bench::new(&mut store);
    let links = Links {
        prev: Some(4),
        next: Some(9),
    };
    let queue = |bench: &Bench<'_>| bench.waits.queue(&bench.copies, thread.slot);
    bench.begin(thread, 20);
    assert_eq!(queue(&bench), copies::UNLINKED);
    bench.copies.set_queue(&bench.waits, thread.slot, links);
    assert_eq!(queue(&bench), links);
    bench.discard();
    assert_eq!(queue(&bench), copies::UNLINKED);
    let before = bench.wait(thread);
    bench.copies.set_queue(&bench.waits, thread.slot, links);
    bench.copies.commit(&mut bench.waits);
    assert_eq!((queue(&bench), bench.wait(thread)), (links, before));
    bench.call(Call::Deliver(thread)).expect("the delivery");
    bench.complete(thread, Outcome::Timeout);
    assert_eq!(queue(&bench), links);
    bench.begin(thread, 0);
    assert_eq!(queue(&bench), copies::UNLINKED);
}
