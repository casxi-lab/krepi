//! The signals and the waits of a notification in each order, the queues of its
//! waiters, and the kill of a thread that waits.
//!
//! Feature: krepi.kernel.waits

use super::*;

/// A signal and then a wait: the wait takes the bits at once and begins no
/// wait, and the word is 0 again.
#[test]
fn a_wait_after_a_signal_takes_its_bits_at_once() {
    let mut store = Store::new();
    let (mut bench, [thread, other], object, [signals, waits]) = Bench::notified(&mut store);
    assert_eq!(bench.queues(object), held(0, &[]));
    let new = bench.wait(thread);
    let caller = SignalTarget::Handle(bench.party(other), signals);
    assert_eq!(bench.call(Call::Signal(caller, 4)), NOTHING);
    assert_eq!(bench.queues(object), held(4, &[]));
    let taken = bench.wait_on(thread, waits, 0, 2);
    assert_eq!(taken, at_once(success(4)));
    assert_eq!(bench.queues(object), held(0, &[]));
    assert_eq!((bench.wait(thread), bench.deadlines()), (new, Vec::new()));
}

/// A wait that blocks and then a signal: the signal gives the thread once with
/// the bits, the word stays 0 and the thread is in no queue.
#[test]
fn a_signal_after_a_wait_completes_it_once() {
    let mut store = Store::new();
    let (mut bench, [thread], object, [_, waits]) = Bench::notified(&mut store);
    assert_eq!(bench.wait_on(thread, waits, 0, 1), BLOCKED);
    assert_eq!(bench.wait(thread).generation, 1);
    assert_eq!(bench.queues(object), held(0, &[thread]));
    assert_eq!(bench.deadlines(), []);
    assert_eq!(bench.signal(object, 2), ended(thread, success(2)));
    assert_eq!(bench.queues(object), held(0, &[]));
    assert_eq!(bench.wait(thread).kind, WaitKind::None);
    assert_eq!(bench.signal(object, 2), NOTHING);
}

/// Four signals before the wait, two of them with the same bit: one wait takes
/// the bits of all, and the next one blocks.
#[test]
fn one_wait_takes_the_bits_of_every_signal_before_it() {
    let mut store = Store::new();
    let (mut bench, [thread], object, [_, waits]) = Bench::notified(&mut store);
    for bits in [1, 1, 4, 1 << 63] {
        assert_eq!(bench.signal(object, bits), NOTHING);
    }
    let taken = bench.wait_on(thread, waits, 0, 2);
    assert_eq!(taken, at_once(success((1 << 63) + 5)));
    assert_eq!(bench.queues(object).0, 0);
    assert_eq!(bench.wait_on(thread, waits, 0, 2), BLOCKED);
}

/// The bits 1, 2^63 and 2^64 - 1, each signalled before the wait, after it has
/// blocked and after its end, and then once more with other bits. A signal of
/// the kernel through the reference and one through a handle do the same. The
/// bits 0 are refused, at any word, and change nothing.
#[test]
fn every_word_reaches_a_wait_in_each_order_from_either_target() {
    for bits in [1, 1 << 63, u64::MAX] {
        let states = [false, true].map(|kernel| {
            let mut store = Store::new();
            let (mut bench, [thread, other], object, [signals, waits]) =
                Bench::notified(&mut store);
            let target = if kernel {
                SignalTarget::Reference(object)
            } else {
                SignalTarget::Handle(bench.party(other), signals)
            };
            let signal = |bench: &mut Bench<'_>, bits| bench.call(Call::Signal(target, bits));
            assert_eq!(signal(&mut bench, bits), NOTHING);
            let taken = bench.wait_on(thread, waits, 0, 1);
            assert_eq!(taken, at_once(success(bits)));
            assert_eq!(bench.wait_on(thread, waits, 0, 1), BLOCKED);
            assert_eq!(signal(&mut bench, bits), ended(thread, success(bits)));
            assert_eq!(bench.queues(object), held(0, &[]));
            let woken = bench.wait(thread);
            for (more, word) in [(bits, bits), (bits, bits), (6, bits | 6)] {
                assert_eq!(signal(&mut bench, more), NOTHING);
                assert_eq!(bench.queues(object), held(word, &[]));
                let before = bench.view();
                assert_eq!(signal(&mut bench, 0), Err(WaitsError::InvalidBits));
                assert_eq!(bench.view(), before);
            }
            assert_eq!(bench.wait(thread), woken);
            let taken = bench.wait_on(thread, waits, 0, 1);
            assert_eq!(taken, at_once(success(bits | 6)));
            bench.view()
        });
        assert_eq!(states[0], states[1]);
    }
}

/// The record of a wait on a notification names the object and the entry of its
/// capability, and that of a sleep neither. Its end clears the kind and the
/// links alone.
#[test]
fn a_wait_and_a_sleep_take_their_fields() {
    let mut store = Store::new();
    let (mut bench, [thread, other], object, [_, waits]) = Bench::notified(&mut store);
    let expected = Wait {
        thread,
        kind: WaitKind::Notification,
        source: Some(object),
        entries: [
            Some(EntryRef {
                process: bench.process.slot,
                epoch: bench.process.generation,
                slot: 1,
                generation: 1,
            }),
            None,
        ],
        generation: 1,
        deadline: 9,
        form: Form::Six,
        pause: None,
        direct: copies::UNLINKED,
        deadlines: copies::UNLINKED,
    };
    let sleeping = Wait {
        kind: WaitKind::Sleep,
        source: None,
        entries: [None, None],
        generation: 2,
        deadline: 8,
        ..expected
    };
    assert_eq!(bench.wait_on(thread, waits, 9, 1), BLOCKED);
    assert_eq!(bench.wait(thread), expected);
    // A second waiter gives the first one links in every queue.
    assert_eq!(bench.wait_on(other, waits, 12, 1), BLOCKED);
    assert_eq!(bench.signal(object, 1), ended(thread, success(1)));
    let kind = WaitKind::None;
    assert_eq!(bench.wait(thread), Wait { kind, ..expected });
    let queue = bench.waits.queue(&bench.copies, thread.slot);
    assert_eq!(queue, copies::UNLINKED);
    assert_eq!(bench.call(Call::Cancel(other)), NOTHING);
    assert_eq!(bench.sleep(thread, 8, 1), BLOCKED);
    assert_eq!(bench.wait(thread), sleeping);
    assert_eq!(bench.expire(8), [(thread, success(0))]);
    assert_eq!(bench.wait(thread), Wait { kind, ..sleeping });
}

/// Each of three waiters leaves first, by the end of its wait, by a revocation,
/// which gives its results and no thread and pauses it, or by its kill, which
/// gives neither: the others keep their places in both queues and in the
/// deadline table, and signals then complete them in the order of their waits.
/// The waiter of another notification stays, and so does the registration of the
/// thread that leaves, though the revocation names its position.
#[test]
fn a_waiter_leaves_its_queues_from_every_place() {
    let revoked = Outcome::Revoked(CAPABILITY, [true; WAIT_SET_SOURCES]);
    let ends = [Some(Outcome::PeerClosed), Some(revoked), None];
    for (leaves, end) in [0, 1, 2]
        .into_iter()
        .flat_map(|at| ends.map(|end| (at, end)))
    {
        let mut store = Store::new();
        let (mut bench, [a, b, c, d], object, [_, waits]) = Bench::notified(&mut store);
        let other = bench.occupy(Pool::Notification);
        let elsewhere = bench.grant(2, other, Rights::WAIT);
        assert_eq!(bench.wait_on(d, elsewhere, 0, 1), BLOCKED);
        let sources = [None, Some((other, elsewhere)), None, None];
        for (thread, until) in [(a, 30), (b, 10), (c, 20)] {
            bench.register(thread, sources);
            assert_eq!(bench.wait_on(thread, waits, until, 1), BLOCKED);
        }
        assert_eq!(bench.queues(object), held(0, &[a, b, c]));
        let gone = [a, b, c][leaves];
        if let Some(outcome) = end {
            let (given, results) = bench.complete(gone, outcome);
            assert_eq!(Ok((Some(gone), results)), ended(gone, outcome));
            assert_eq!(given, (outcome != revoked).then_some(gone));
        } else {
            assert_eq!(bench.call(Call::Cancel(gone)), NOTHING);
        }
        let (wait, paused) = (bench.wait(gone), end == Some(revoked));
        assert_eq!(wait.kind, WaitKind::None);
        assert_eq!(wait.pause, paused.then_some(CAPABILITY));
        assert_eq!(bench.registrations(gone), unlinked(sources));
        let left: Vec<ObjectRef> = [a, b, c].into_iter().filter(|t| *t != gone).collect();
        assert_eq!(bench.queues(object), held(0, &left));
        let mut table = [(b.slot, 10), (c.slot, 20), (a.slot, 30)].to_vec();
        table.retain(|(slot, _)| *slot != gone.slot);
        assert_eq!(bench.deadlines(), table);
        for (thread, bits) in left.into_iter().zip([5, 6]) {
            assert_eq!(bench.signal(object, bits), ended(thread, success(bits)));
        }
        assert_eq!(bench.queues(object), held(0, &[]));
        assert_eq!(bench.deadlines(), []);
        assert_eq!(bench.queues(other), held(0, &[d]));
        assert_eq!(bench.signal(other, 8), ended(d, success(8)));
    }
}

/// A signal and the kill of the first of two waiters. After the signal the
/// first has its bits, which its kill leaves, and the second waits on. After
/// the kill the signal completes the second. In neither order is the first left
/// in a queue.
#[test]
fn a_signal_and_a_kill_of_the_first_waiter_in_each_order() {
    for signal_first in [true, false] {
        let mut store = Store::new();
        let (mut bench, [a, b], object, [_, waits]) = Bench::notified(&mut store);
        for thread in [a, b] {
            assert_eq!(bench.wait_on(thread, waits, 0, 1), BLOCKED);
        }
        if signal_first {
            assert_eq!(bench.signal(object, 1), ended(a, success(1)));
            let before = bench.view();
            assert_eq!(bench.call(Call::Cancel(a)), NOTHING);
            assert_eq!(bench.view(), before);
            assert_eq!(bench.queues(object), held(0, &[b]));
        } else {
            assert_eq!(bench.call(Call::Cancel(a)), NOTHING);
            assert_eq!(bench.queues(object), held(0, &[b]));
            assert_eq!(bench.signal(object, 1), ended(b, success(1)));
            assert_eq!(bench.queues(object), held(0, &[]));
        }
    }
}

/// The kill of a sleep takes it out of the deadline table, that of a paused
/// thread clears the pause, and neither gives a thread or a result. The kill of
/// a thread in a call or in a receive, whose end is that of another component,
/// and of one without a wait changes nothing.
#[test]
fn a_kill_ends_a_sleep_and_a_pause_and_leaves_the_waits_of_ipc() {
    let mut store = Store::new();
    let (mut bench, [asleep, paused, caller, receiver, idle]) = Bench::new(&mut store);
    bench.begin(paused, 5);
    bench.complete(paused, Outcome::Revoked(CAPABILITY, NO_POSITION));
    bench.begin(caller, 6);
    let receive = Call::Begin(receiver, IpcWait::Receive, None, 7, 0);
    assert_eq!(bench.call(receive), NOTHING);
    assert_eq!(bench.sleep(asleep, 8, 1), BLOCKED);
    let table = [(caller.slot, 6), (receiver.slot, 7), (asleep.slot, 8)];
    assert_eq!(bench.deadlines(), table);
    let before = bench.view();
    for thread in [caller, receiver, idle] {
        assert_eq!(bench.call(Call::Cancel(thread)), NOTHING);
        assert_eq!(bench.view(), before);
    }
    let slept = bench.wait(asleep);
    assert_eq!(bench.call(Call::Cancel(asleep)), NOTHING);
    let expected = Wait {
        kind: WaitKind::None,
        deadlines: copies::UNLINKED,
        ..slept
    };
    assert_eq!(bench.wait(asleep), expected);
    assert_eq!(bench.deadlines(), table[..2]);
    let stopped = bench.wait(paused);
    assert_eq!(stopped.pause, Some(CAPABILITY));
    assert_eq!(bench.call(Call::Cancel(paused)), NOTHING);
    let pause = None;
    assert_eq!(bench.wait(paused), Wait { pause, ..stopped });
}
