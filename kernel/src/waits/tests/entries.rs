//! The entries of notifications, of sleeps, of the deadline table and of a
//! kill, one call after another.
//!
//! Feature: krepi.kernel.ipc

use super::*;

/// The results of a call that returns with the word.
const fn word(bits: u64) -> Outcome {
    Outcome::Success([bits, 0, 0, 0, 0])
}

/// What an entry gives, with the thread and the outcome of the wait that it
/// completed.
type Made<T> = Result<(T, Option<(ObjectRef, Outcome)>), WaitsError>;

/// The rights of the capabilities of the tests: SIGNAL and WAIT.
const BOTH: Rights = Rights(Rights::SIGNAL.0 | Rights::WAIT.0);

impl Bench<'_> {
    /// `signal(target, bits)`.
    fn signal(&mut self, target: SignalTarget, bits: u64) -> Made<Option<ObjectRef>> {
        made(self.operate(|w, c, tables, t, b| signal(w, c, tables, t, b, target, bits)))
    }

    /// `wait(caller, handle, deadline, now)`.
    fn wait_on(
        &mut self,
        thread: ObjectRef,
        handle: u64,
        until: u64,
        now: u64,
    ) -> Made<WaitReturn> {
        let party = self.party(thread);
        made(self.operate(|w, c, tables, t, b| wait(w, c, tables, t, b, party, handle, until, now)))
    }

    /// `sleep(caller, deadline, now)`.
    fn sleep(&mut self, thread: ObjectRef, until: u64, now: u64) -> Made<WaitReturn> {
        let party = self.party(thread);
        made(self.operate(|w, c, _, t, b| sleep(w, c, t, b, party, until, now)))
    }

    /// `cancel(thread)`.
    fn cancel(&mut self, thread: ObjectRef) -> Made<()> {
        made(self.operate(|w, c, _, t, b| cancel(w, c, t, b, thread)))
    }

    /// The word of the notification and the threads of its waiter queue and of
    /// its direct queue, each from the first and, by the links back, the same.
    fn queues(&self, object: ObjectRef) -> (u64, [Vec<u32>; 2]) {
        let (waits, copies) = (&self.waits, &self.copies);
        let fields = notifications::notification_of(waits, copies, object);
        let queues = [
            (Queue::Waiters(object), fields.waiters),
            (Queue::Direct(object), fields.direct),
        ];
        let walk = |(queue, ends): (Queue, super::super::Ends)| {
            let (mut found, mut slot, mut last) = (Vec::new(), ends.first, None);
            while let Some(current) = slot {
                assert!(found.len() < THREADS, "a queue without an end");
                let links = queues::links_in(waits, copies, queue, current);
                assert_eq!(links.prev, last);
                found.push(current);
                (last, slot) = (slot, links.next);
            }
            assert_eq!(ends.last, last);
            found
        };
        (fields.word, queues.map(walk))
    }
}

/// The result of a call without the form of the wait.
fn made<T>(result: Result<(T, Option<Completion>), WaitsError>) -> Made<T> {
    result.map(|(given, results)| (given, results.map(|r| (r.thread, r.outcome))))
}

/// A signal of a caller and one of the kernel leave their bits in the word,
/// which the next wait takes at once; a wait without a word blocks.
#[test]
fn a_wait_takes_the_word_of_the_signals_before_it() {
    let mut store = Store::new();
    let (mut bench, [thread]) = Bench::new(&mut store);
    let (object, handle) = bench.notification(0, BOTH);
    let caller = SignalTarget::Handle(bench.party(thread), handle);
    assert_eq!(bench.signal(caller, 0), Err(WaitsError::InvalidBits));
    assert_eq!(bench.signal(caller, 4), Ok((None, None)));
    let kernel = SignalTarget::Reference(object);
    assert_eq!(bench.signal(kernel, 1 << 63), Ok((None, None)));
    assert_eq!(bench.queues(object).0, (1 << 63) | 4);
    let taken = WaitReturn::Results(word((1 << 63) | 4));
    assert_eq!(bench.wait_on(thread, handle, 0, 5), Ok((taken, None)));
    assert_eq!(
        (bench.queues(object).0, bench.wait(thread).generation),
        (0, 0)
    );
    let blocked = Ok((WaitReturn::Blocked, None));
    assert_eq!(bench.wait_on(thread, handle, 0, 5), blocked);
    assert_eq!(bench.wait(thread).generation, 1);
}

/// A signal gives the first of two waiters its bits and leaves the word 0; the
/// other one keeps waiting.
#[test]
fn a_signal_completes_the_first_waiter() {
    let mut store = Store::new();
    let (mut bench, [a, b]) = Bench::new(&mut store);
    let (object, handle) = bench.notification(0, BOTH);
    for thread in [a, b] {
        let blocked = Ok((WaitReturn::Blocked, None));
        assert_eq!(bench.wait_on(thread, handle, 20, 1), blocked);
    }
    assert_eq!(
        bench.queues(object),
        (0, [std::vec![a.slot, b.slot], std::vec![a.slot, b.slot]])
    );
    let signalled = bench.signal(SignalTarget::Reference(object), 2);
    assert_eq!(signalled, Ok((Some(a), Some((a, word(2))))));
    assert_eq!(
        bench.queues(object),
        (0, [std::vec![b.slot], std::vec![b.slot]])
    );
    assert_eq!(bench.deadlines(), [(b.slot, 20)]);
    assert_eq!(bench.wait(a).kind, WaitKind::None);
}

/// The first wait of the table is that of the earliest deadline, which the
/// composer completes: a wait with `Timeout`, a sleep with success. A time
/// that is not later than `now` blocks neither.
#[test]
fn the_first_deadline_is_the_next_expiry() {
    let mut store = Store::new();
    let (mut bench, [a, b]) = Bench::new(&mut store);
    let (object, handle) = bench.notification(0, BOTH);
    let results = |outcome| Ok((WaitReturn::Results(outcome), None));
    assert_eq!(bench.sleep(a, 0, 7), results(word(0)));
    assert_eq!(bench.sleep(a, 7, 7), results(word(0)));
    assert_eq!(bench.wait_on(b, handle, 7, 7), results(Outcome::Timeout));
    assert_eq!(first_deadline(&bench.waits, &bench.copies), None);
    let blocked = Ok((WaitReturn::Blocked, None));
    assert_eq!(bench.wait_on(b, handle, 9, 7), blocked);
    assert_eq!(bench.sleep(a, 8, 7), blocked);
    let expiries = [
        (a, 8, WaitKind::Sleep, word(0)),
        (b, 9, WaitKind::Notification, Outcome::Timeout),
    ];
    for (thread, deadline, kind, outcome) in expiries {
        let expected = Expiry {
            thread,
            generation: 1,
            deadline,
            kind,
        };
        let first = first_deadline(&bench.waits, &bench.copies);
        assert_eq!(first, Some(expected));
        let (given, results) = bench.complete(thread, outcome);
        assert_eq!(
            (given, results.map(|r| r.outcome)),
            (Some(thread), Some(outcome))
        );
    }
    assert_eq!(first_deadline(&bench.waits, &bench.copies), None);
    assert_eq!(bench.queues(object), (0, [Vec::new(), Vec::new()]));
}

/// The kill of a waiter between two others takes it out of its queues without
/// a result; that of a paused thread clears the pause; and that of a thread in
/// a call changes nothing.
#[test]
fn a_kill_ends_a_wait_of_this_page_without_a_result() {
    let mut store = Store::new();
    let (mut bench, [a, b, c, caller]) = Bench::new(&mut store);
    let (object, handle) = bench.notification(0, BOTH);
    for thread in [a, b, c] {
        let blocked = Ok((WaitReturn::Blocked, None));
        assert_eq!(bench.wait_on(thread, handle, 30, 1), blocked);
    }
    assert_eq!(bench.cancel(b), Ok(((), None)));
    let left = || std::vec![a.slot, c.slot];
    assert_eq!(bench.queues(object), (0, [left(), left()]));
    assert_eq!(bench.deadlines(), [(a.slot, 30), (c.slot, 30)]);
    assert_eq!(bench.wait(b).kind, WaitKind::None);
    bench.complete(c, Outcome::Revoked(CAPABILITY));
    assert_eq!(bench.wait(c).pause, Some(CAPABILITY));
    assert_eq!(bench.cancel(c), Ok(((), None)));
    assert_eq!(bench.wait(c).pause, None);
    bench.begin(caller, 40);
    let before = bench.view();
    assert_eq!(bench.cancel(caller), Ok(((), None)));
    assert_eq!(bench.view(), before);
}
