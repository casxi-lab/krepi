//! The write sets: the errors that change nothing, the items of each entry,
//! the write sets that end without a write-back, and the copies.
//!
//! Feature: krepi.kernel.waits

use super::*;
use crate::objects::{Counts, Slot};
use WaitsError::{
    GenerationExhausted, InvalidBits, InvalidHandle, InvalidState, NoCapability, PermissionDenied,
    RevocationPending, StaleHandle, StaleReference, TransferPending, WrongPool, WrongType,
};

/// The calls of every entry that resolves the reference of a thread, each one
/// that passes for a thread that can make it.
fn entries(thread: ObjectRef) -> [Call; 5] {
    [
        Call::Begin(thread, IpcWait::Call, Some(SOURCE), 90, 0),
        Call::Deliver(thread),
        Call::Complete(thread, 1, Outcome::Timeout),
        Call::SourceReady(thread),
        Call::Cancel(thread),
    ]
}

/// A slot of the object table as it is stored, its copy in the buffer and the
/// count of its capabilities.
type Kept = (Option<Slot>, Option<Slot>, Option<u64>);

impl Bench<'_> {
    /// Everything that an entry holds: the state and the copies of the
    /// component, the slots of the process, of the threads and of the
    /// notifications with their copies in the buffer, the counts of the pools
    /// and the entries of the capability table.
    fn everything(&self) -> (View, Vec<Kept>, Vec<Counts>, Vec<CapabilityEntry>) {
        let mut stored = WriteSet::empty();
        let (mut slots, mut counts) = (Vec::new(), Vec::new());
        let pools = [
            (Pool::Process, 1),
            (Pool::Thread, THREADS),
            (Pool::Notification, NOTIFIED),
        ];
        for (pool, len) in pools {
            counts.push(self.table.counts(pool));
            for slot in 0..len as u32 {
                let staged = stored.stage(&self.table, WriteKey::Slot(pool, slot));
                staged.expect("room");
                let count = self.table.capability_count(pool, slot);
                slots.push((stored.slot(pool, slot), self.buffer.slot(pool, slot), count));
            }
        }
        (self.view(), slots, counts, self.table.entries().to_vec())
    }

    /// Checks that each call gives its error, changes no field and stages no
    /// item, in a write set of its own and in one that `begins`.
    fn refuses(&mut self, cases: &[(Call, WaitsError)], begins: Call) {
        for &(entry, error) in cases {
            let before = self.everything();
            let staged = self.items(&[entry], |result| assert_eq!(result, Err(error)));
            assert!((staged, self.everything()) == (0, before), "{entry:?}");
        }
        self.stage(begins).expect("a write set in progress");
        for &(entry, error) in cases {
            let before = self.everything();
            assert_eq!(self.stage(entry), Err(error), "{entry:?}");
            assert!(self.everything() == before, "{entry:?}");
        }
        self.discard();
    }

    /// Changes bits of a word of the entry in the slot of the capability table
    /// as no entry does.
    fn forge(&mut self, slot: u32, word: usize, bits: u64) {
        self.stage_keys(&[WriteKey::Entry(0, slot)]);
        let mut entry = self.buffer.entry(0, slot).expect("a copy");
        entry.words[word] ^= bits;
        let forged = self.buffer.set_entry(0, slot, entry);
        forged.expect("a copy");
        self.commit_table();
    }
}

/// Each error of a reference and of the state of a thread changes no field and
/// stages no item, also with a write set in progress. A reference of another
/// pool and a stale one are errors before every other.
#[test]
fn every_error_changes_and_stages_nothing() {
    let mut store = Store::new();
    let (mut bench, [waiting, paused, last, running, old, other]) = Bench::new(&mut store);
    bench.reuse(old);
    let foreign = ObjectRef { pool: 1, ..running };
    for (thread, deadline) in [(waiting, 40), (paused, 50), (last, 60)] {
        bench.begin(thread, deadline);
    }
    bench.complete(paused, Outcome::Revoked(SOURCE, NO_POSITION));
    bench.complete(last, Outcome::Timeout);
    bench.force(last, |wait| wait.generation = u64::MAX);
    let mut cases = Vec::new();
    for (thread, error) in [(foreign, WrongPool), (old, StaleReference)] {
        cases.extend(entries(thread).map(|entry| (entry, error)));
        // The deadline has passed as well, and the reference comes first.
        let begin = Call::Begin(thread, IpcWait::Call, None, 5, 5);
        cases.push((begin, error));
    }
    for thread in [waiting, paused] {
        cases.push((entries(thread)[0], InvalidState));
    }
    let begin = |thread, now| Call::Begin(thread, IpcWait::Receive, None, 70, now);
    cases.push((begin(running, 70), InvalidState));
    cases.push((begin(last, 70), InvalidState));
    cases.push((begin(last, 69), GenerationExhausted));
    cases.push((Call::Sleep(last, 70, 69), GenerationExhausted));
    for thread in [paused, last, running] {
        cases.push((Call::Deliver(thread), InvalidState));
    }
    bench.refuses(&cases, begin(other, 0));
}

/// Each error that a lookup gives is the error of the same name of a signal and
/// of a wait, the bits 0 are refused before it, and the generation of the thread
/// after it; none changes a field or stages an item. The bits 16 to 23 of the
/// word 3 of an entry are the mark of a revocation, and the word 11 is the
/// generation of the entry that a pending move names.
#[test]
fn every_error_of_a_signal_and_of_a_wait_changes_and_stages_nothing() {
    let mut store = Store::new();
    let (mut bench, [thread, last, other], object, [signals, waits]) = Bench::notified(&mut store);
    let typed = bench.grant(2, thread, Rights::OBSERVE);
    let gone = bench.occupy(Pool::Notification);
    let both = Rights(Rights::SIGNAL.0 | Rights::WAIT.0);
    let released = bench.grant(3, gone, both);
    bench.release(gone);
    let [marked, moving] = [(4, 3, 1 << 16), (5, 11, 1)].map(|(slot, word, bits)| {
        let handle = bench.grant(slot, object, both);
        bench.forge(slot as u32, word, bits);
        handle
    });
    bench.waits.set_generation(last, u64::MAX);
    let (beyond, empty) = ((1 << 16) | SLOTS as u64, (1 << 16) | 7);
    let party = bench.party(thread);
    let signal = |handle, bits| Call::Signal(SignalTarget::Handle(party, handle), bits);
    let mut cases = [
        (signal(signals, 0), InvalidBits),
        (signal(empty, 0), InvalidBits),
        (Call::Signal(SignalTarget::Reference(gone), 0), InvalidBits),
        (
            Call::Signal(SignalTarget::Reference(gone), 1),
            StaleReference,
        ),
        (Call::Signal(SignalTarget::Reference(thread), 1), WrongPool),
        (signal(waits, 1), PermissionDenied),
        (Call::Wait(thread, signals, 0, 5), PermissionDenied),
        (Call::Wait(last, waits, 0, 5), GenerationExhausted),
        (Call::Wait(last, waits, 6, 5), GenerationExhausted),
    ]
    .to_vec();
    for (handle, error) in [
        (beyond, InvalidHandle),
        (empty, NoCapability),
        (signals + (1 << 16), StaleHandle),
        (typed, WrongType),
        (released, StaleReference),
        (marked, RevocationPending),
        (moving, TransferPending),
    ] {
        cases.push((signal(handle, 1), error));
        cases.push((Call::Wait(thread, handle, 0, 5), error));
        // Neither a deadline that has passed nor the last generation hides it.
        cases.push((Call::Wait(last, handle, 5, 5), error));
    }
    bench.refuses(&cases, Call::Wait(other, waits, 9, 5));
    assert_eq!(bench.queues(object), held(0, &[]));
}

/// The nine errors of the capabilities component from `InvalidHandle` to
/// `TransferPending` are the errors of the same names here, `WrongPool` among
/// them, which no lookup gives, and another error is carried as it is.
#[test]
fn an_error_of_a_lookup_keeps_its_name() {
    use crate::capabilities::CapabilityError as Capability;
    for (error, expected) in [
        (Capability::InvalidHandle, InvalidHandle),
        (Capability::NoCapability, NoCapability),
        (Capability::StaleHandle, StaleHandle),
        (Capability::WrongType, WrongType),
        (Capability::WrongPool, WrongPool),
        (Capability::StaleReference, StaleReference),
        (Capability::PermissionDenied, PermissionDenied),
        (Capability::RevocationPending, RevocationPending),
        (Capability::TransferPending, TransferPending),
        (
            Capability::DepthExceeded,
            WaitsError::Capability(Capability::DepthExceeded),
        ),
    ] {
        assert_eq!(records::found(Err(error)), Err(expected));
    }
}

/// Each write set has the items of the contract: a beginning and an end the
/// thread slot and, with a deadline, its two neighbours in the table, each a
/// thread slot or the table, at most 3; a delivery 1; a completion without an
/// effect and `source_ready` none.
#[test]
fn each_write_set_stays_within_its_items() {
    let mut store = Store::new();
    let (mut bench, [a, b, c, n]) = Bench::new(&mut store);
    let passes = |result: Result<_, _>| assert!(result.is_ok(), "{result:?}");
    let begin = |deadline| Call::Begin(n, IpcWait::Call, None, deadline, 0);
    let ends = |thread, generation| Call::Complete(thread, generation, Outcome::Timeout);
    assert_eq!(bench.items(&[begin(0)], passes), 1);
    assert_eq!(bench.items(&[begin(5)], passes), 2);
    bench.begin(a, 10);
    assert_eq!(bench.items(&[ends(a, 1)], passes), 2);
    bench.begin(b, 20);
    bench.begin(c, 30);
    for deadline in [5, 10, 25, 30, 31] {
        assert_eq!(bench.items(&[begin(deadline)], passes), 3, "{deadline}");
    }
    let cases = [
        (ends(a, 1), 3),
        (ends(b, 1), 3),
        (ends(c, 1), 3),
        (ends(b, 0), 0),
        (ends(n, 0), 0),
        (Call::Deliver(b), 1),
        (Call::SourceReady(b), 0),
    ];
    for (entry, items) in cases {
        assert_eq!(bench.items(&[entry], passes), items, "{entry:?}");
    }
    // The end of a receiver's wait with the beginning of a caller's, as a
    // delivery makes them: the slots of both, and their neighbours once each.
    assert_eq!(bench.items(&[ends(b, 1), begin(25)], passes), 4);
    assert_eq!(bench.items(&[ends(a, 1), begin(31)], passes), 5);
}

/// Each entry of this page reaches the most items that it can write while no
/// thread waits on a wait set (planned), and stays within the bound of the
/// contract: the slot of the thread, the neighbours in the deadline table, and
/// for a wait on a notification its slot and the neighbours in its queues. A
/// neighbour in the waiter queue is then the same thread in the direct queue,
/// so the end of such a wait writes 5 of its 7 items, its beginning 5 of its 6,
/// and a signal or a kill 5 of the 11 of a wait on a wait set.
#[test]
fn the_largest_write_sets_of_notifications_and_sleeps() {
    let mut store = Store::new();
    let (mut bench, threads, object, [_, waits]) = Bench::notified::<8>(&mut store);
    let [first, middle, end, before, asleep, after, paused, idle] = threads;
    let (bare, worded) = (
        bench.occupy(Pool::Notification),
        bench.occupy(Pool::Notification),
    );
    let bare = bench.grant(2, bare, Rights::WAIT);
    let bits = bench.grant(3, worded, Rights::WAIT);
    assert_eq!(bench.signal(worded, 1), NOTHING);
    for (thread, until) in [(first, 20), (middle, 40), (end, 0)] {
        assert_eq!(bench.wait_on(thread, waits, until, 1), BLOCKED);
    }
    for (thread, until) in [(before, 10), (asleep, 30), (after, 50)] {
        assert_eq!(bench.sleep(thread, until, 1), BLOCKED);
    }
    bench.begin(paused, 0);
    bench.complete(paused, Outcome::Revoked(CAPABILITY, NO_POSITION));
    let signal = |object| Call::Signal(SignalTarget::Reference(object), 1);
    let ends = |thread, generation| Call::Complete(thread, generation, Outcome::Timeout);
    for (entry, reached, bound) in [
        (signal(object), 5, 11),
        (signal(worded), 1, 1),
        (Call::Wait(idle, waits, 45, 1), 5, 6),
        (Call::Wait(idle, waits, 0, 1), 3, 6),
        (Call::Wait(idle, bare, 45, 1), 4, 6),
        (Call::Wait(idle, bare, 0, 1), 2, 6),
        (Call::Wait(idle, bits, 0, 1), 1, 1),
        (Call::Wait(idle, bits, 1, 1), 0, 0),
        (Call::Sleep(idle, 45, 1), 3, 3),
        (Call::Sleep(idle, 1, 1), 0, 0),
        (ends(first, 1), 5, 7),
        (ends(middle, 1), 5, 7),
        (ends(end, 1), 3, 7),
        (ends(asleep, 1), 3, 3),
        (Call::Cancel(first), 5, 11),
        (Call::Cancel(middle), 5, 11),
        (Call::Cancel(asleep), 3, 11),
        (Call::Cancel(paused), 1, 1),
        (Call::Cancel(idle), 0, 0),
    ] {
        let staged = bench.items(&[entry], |given| assert!(given.is_ok(), "{given:?}"));
        assert_eq!(staged, reached, "{entry:?}");
        assert!(staged <= bound, "{entry:?}");
    }
    let call = Call::Begin(idle, IpcWait::Call, None, 45, 1);
    assert_eq!(bench.call(call), NOTHING);
    let staged = bench.items(&[Call::Cancel(idle)], |given| assert_eq!(given, Ok(None)));
    assert_eq!(staged, 0);
}

/// Every entry of the write set in progress is written back or discarded with
/// it: a signal that completes one wait and a wait that blocks in the other
/// notification write the word, the queues, the records and the results only at
/// the commit.
#[test]
fn a_signal_and_a_wait_are_written_back_or_discarded_whole() {
    let mut store = Store::new();
    let (mut bench, [waiter, thread], object, [_, waits]) = Bench::notified(&mut store);
    let other = bench.occupy(Pool::Notification);
    assert_eq!(bench.wait_on(waiter, waits, 9, 1), BLOCKED);
    let before = bench.view();
    let stage = |bench: &mut Bench<'_>| {
        let signal = |object| Call::Signal(SignalTarget::Reference(object), 6);
        assert_eq!(bench.stage(signal(object)), Ok(Some(waiter)));
        assert_eq!(bench.stage(signal(other)), Ok(None));
        assert_eq!(bench.stage_wait(thread, waits, 0, 2), BLOCKED);
        // The reads go through the copies.
        assert_eq!(bench.queues(object), held(0, &[thread]));
        assert_eq!(bench.queues(other), held(6, &[]));
    };
    stage(&mut bench);
    bench.discard();
    assert_eq!(bench.view(), before);
    assert_eq!(bench.commit(), None);
    assert_eq!(bench.view(), before);
    stage(&mut bench);
    let results = bench.commit();
    assert_eq!(Ok((Some(waiter), results)), ended(waiter, success(6)));
    assert_eq!(bench.queues(object), held(0, &[thread]));
    assert_eq!(bench.queues(other), held(6, &[]));
    assert_eq!(bench.deadlines(), []);
    let view = bench.view();
    assert_eq!(
        (view.notified, view.places),
        (Vec::new(), [0; NOTIFICATIONS].to_vec())
    );
}

/// An entry reads what the entries before it in the write set wrote. A wait
/// takes the bits of two signals and then blocks; it is the first of the
/// deadline table, and a kill or a signal ends it, which leaves the table with
/// the wait from before the write set.
#[test]
fn an_entry_reads_the_writes_of_its_write_set() {
    let mut store = Store::new();
    let (mut bench, [asleep, thread], object, [_, waits]) = Bench::notified(&mut store);
    assert_eq!(bench.sleep(asleep, 20, 1), BLOCKED);
    let signal = |bits| Call::Signal(SignalTarget::Reference(object), bits);
    let first = |bench: &Bench<'_>| bench.first().map(|first| (first.thread, first.generation));
    for (generation, end, given) in [
        (1, Call::Cancel(thread), NOTHING),
        (2, signal(8), ended(thread, success(8))),
    ] {
        assert_eq!(bench.stage(signal(2)), Ok(None));
        assert_eq!(bench.stage(signal(4)), Ok(None));
        let taken = bench.stage_wait(thread, waits, 9, 2);
        assert_eq!(taken, at_once(success(6)));
        assert_eq!(bench.stage_wait(thread, waits, 9, 2), BLOCKED);
        assert_eq!(first(&bench), Some((thread, generation)));
        let woken = bench.stage(end).expect("a live thread");
        assert_eq!(first(&bench), Some((asleep, 1)));
        assert_eq!(Ok((woken, bench.commit())), given);
        assert_eq!(bench.queues(object), held(0, &[]));
        assert_eq!(bench.deadlines(), [(asleep.slot, 20)]);
    }
}

/// A write set that is discarded, or whose commit fails at a fault-injection
/// point, leaves the state from before it, and its results are not given; a
/// write set that is written back leaves the copies empty.
#[test]
fn a_write_set_without_a_write_back_changes_nothing() {
    let mut store = Store::new();
    let (mut bench, [a, b, c]) = Bench::new(&mut store);
    bench.begin(a, 10);
    bench.begin(b, 20);
    let before = bench.view();
    for faults in [false, true] {
        let ended = bench.stage(Call::Complete(a, 1, Outcome::Timeout));
        assert_eq!(ended, Ok(Some(a)));
        bench.stage(entries(b)[1]).expect("the delivery");
        bench.stage(entries(c)[0]).expect("the beginning");
        assert_eq!(bench.deadlines(), [(b.slot, 20), (c.slot, 90)]);
        assert_ne!(bench.view(), before);
        if faults {
            let point = FaultPoint::armed();
            let failed = (bench.buffer).commit(&mut bench.table, &mut bench.audit, point);
            assert!(failed.is_err());
        } else {
            bench.buffer.discard();
        }
        bench.copies.discard();
        assert_eq!(bench.view(), before);
        assert_eq!(bench.commit(), None);
        assert_eq!(bench.view(), before);
    }
    bench.complete(a, Outcome::Timeout);
    let view = bench.view();
    assert_eq!((view.slots, view.copied, view.changed), Default::default());
    assert_eq!((view.index, view.completion), ([0; RECORDS].to_vec(), None));
}

/// The table of records has a record of every slot of the largest thread pool
/// that the boards accept. The copies hold the records of 64 slots, the
/// capacity of a buffer, which the commit writes back; a write beyond them
/// changes nothing, and so does one of a slot beyond the table, which reads as
/// new.
#[test]
fn the_copies_hold_the_write_set_in_progress() {
    assert_eq!(RECORDS, crate::ledger::MAX_THREADS);
    let (mut waits, mut copies) = (Waits::new(), WaitCopies::new());
    let thread = |slot| ObjectRef {
        pool: THREAD_POOL,
        slot,
        generation: 1,
    };
    let written = |waits: &Waits, copies: &WaitCopies, slot| {
        let wait = copies::wait_of(waits, copies, thread(slot));
        (wait.generation, waits.queue(copies, slot).next) == (slot as u64, Some(slot))
    };
    let slots = [0, 255, 256].into_iter().chain(100..163);
    for slot in slots.clone() {
        let new = copies::wait_at(&waits, &copies, slot);
        let wait = Wait {
            thread: thread(slot),
            generation: slot as u64,
            ..new
        };
        let next = Some(slot);
        copies::set_wait(&waits, &mut copies, slot, wait);
        copies.set_queue(&waits, slot, Links { prev: None, next });
    }
    assert_eq!(copies.len, STAGE);
    let kept = |slot: &u32| ![256, 162].contains(slot);
    for slot in slots.clone() {
        assert_eq!(written(&waits, &copies, slot), kept(&slot), "{slot}");
    }
    assert_eq!(copies.commit(&mut waits), None);
    for slot in slots.filter(|&slot| slot != 0) {
        assert_eq!(written(&waits, &copies, slot), kept(&slot), "{slot}");
    }
    assert_eq!(waits.queue(&copies, 256), copies::UNLINKED);
}

/// The same for the notifications: the table has 256, the notification pool of
/// each board, and the copies hold those of 64 slots.
#[test]
fn the_copies_hold_the_notifications_of_the_write_set() {
    let (mut waits, mut copies) = (Waits::new(), WaitCopies::new());
    let object = |slot| ObjectRef {
        pool: 1 + Pool::Notification as u64,
        slot,
        generation: 1,
    };
    let word = |waits: &Waits, copies: &WaitCopies, slot| waits.notified(copies, object(slot)).0;
    let slots = [0, 255, 256].into_iter().chain(100..163);
    let expected = |slot: u32| match slot {
        256 | 162 => 0,
        _ => slot as u64 + 1,
    };
    for slot in slots.clone() {
        notifications::set_word(&waits, &mut copies, object(slot), slot as u64 + 1);
    }
    for slot in slots.clone() {
        assert_eq!(word(&waits, &copies, slot), expected(slot), "{slot}");
    }
    assert_eq!(copies.commit(&mut waits), None);
    for slot in slots {
        assert_eq!(word(&waits, &copies, slot), expected(slot), "{slot}");
    }
}
