//! The host tests of the module `waits`: the record of a wait from its
//! beginning to its end, the order of the deadline table against an
//! independent model, the results in a saved context, the errors that change
//! nothing, the write sets, the signals and the waits of a notification in
//! their orders, the registrations of a wait set, the waits on it and their
//! ends, the waits on an object before its release, the expiries, and the slots
//! that another object takes.
//!
//! Feature: krepi.kernel.waits
//!
//! The expected values come from the contract and from independent models,
//! never from an earlier run. Every test passes its times. A test holds the
//! state of the component with an object table, the copies and the write-set
//! buffer as a composer does: an entry is staged in the buffer, which is then
//! written back with the copies, or discarded with them when the entry fails.
//! The table holds one process with a capability table, 16 threads, 4
//! notifications and one object of every other kind, at the first pool number
//! 1, so that the thread pool has the number 2.

extern crate std;

use super::*;
use crate::objects::{
    AllocClass, Audit, AuditCounts, CapabilityEntry, Capacities, FaultPoint, Limits, ObjectOwner,
    ObjectSlot, Pool, ProcessSlot, Storage, WriteKey, validate_capacities,
};
use std::boxed::Box;
use std::vec::Vec;

mod deadlines;
mod examples;
mod expiries;
mod registers;
mod releases;
mod reuse;
mod rules;
mod sets;
mod signals;
mod sources;
mod writes;

/// The thread slots of the table of the tests.
const THREADS: usize = 16;

/// The number of the thread pool of the table of the tests.
const THREAD_POOL: u64 = 2;

/// The notification slots of the table of the tests.
const NOTIFIED: usize = 4;

/// The slots of the capability table of the process of the tests.
const SLOTS: usize = 8;

/// The endpoint of the waits of the tests: that of `Bench::endpoint`, which a
/// test without a source of a wait set does not create.
const ENDPOINT: ObjectRef = ObjectRef {
    pool: 3,
    slot: 0,
    generation: 1,
};

/// The entry of the capability of the waits of the tests.
const CAPABILITY: EntryRef = EntryRef {
    process: 0,
    epoch: 1,
    slot: 5,
    generation: 7,
};

/// The entry of the source of a transfer.
const SOURCE: EntryRef = EntryRef {
    slot: 6,
    ..CAPABILITY
};

/// What an entry gives that makes no thread ready and ends no wait.
const NOTHING: Result<Given, WaitsError> = Ok((None, None));

/// What a wait or a sleep gives that blocks its thread.
const BLOCKED: Result<WaitReturn, WaitsError> = Ok(WaitReturn::Blocked);

/// What a wait or a sleep gives that ends at once.
const fn at_once(outcome: Outcome) -> Result<WaitReturn, WaitsError> {
    Ok(WaitReturn::Results(outcome))
}

/// What an entry gives that ends the wait of `thread` and makes it ready.
const fn ended(thread: ObjectRef, outcome: Outcome) -> Result<Given, WaitsError> {
    let form = Form::Six;
    let completion = Completion {
        thread,
        outcome,
        form,
    };
    Ok((Some(thread), Some(completion)))
}

/// The success of a wait with the bits, and with 0 that of a sleep.
const fn success(bits: u64) -> Outcome {
    Outcome::Success([bits, 0, 0, 0, 0])
}

/// The success of a wait on a wait set with its report: each set the sum of
/// $2^i$ for its positions $i$, the ready one first.
const fn report(ready: u64, removed: u64) -> Outcome {
    Outcome::Success([ready, removed, 0, 0, 0])
}

/// No call queued on a source.
const NOT_CALLED: Positions = NO_POSITION;

/// The capacities of the tests: one process with 8 capability slots, 16
/// threads, 4 notifications and one object of every other kind, with no
/// reserve, a table pool of 1 page and one CPU.
fn capacities() -> Capacities {
    let (threads, notified, slots) = (THREADS as u32, NOTIFIED as u32, SLOTS as u32);
    let fields: [u32; 12] = [1, threads, 1, notified, 1, slots, 1, 0, 0, 0, 0, 0];
    let mut bytes = [0; 48];
    for (index, field) in fields.iter().enumerate() {
        bytes[index * 4..index * 4 + 4].copy_from_slice(&field.to_le_bytes());
    }
    validate_capacities(&bytes, u64::MAX, 1, 1, 0).expect("the record of the tests")
}

/// The storage of the five carved pools and of the capability table of the
/// tests.
struct Store {
    /// The process pool.
    processes: [ProcessSlot; 1],
    /// The thread pool.
    threads: [ObjectSlot; THREADS],
    /// The notification pool.
    notifications: [ObjectSlot; NOTIFIED],
    /// The endpoint and the device-grant pool.
    others: [[ObjectSlot; 1]; 2],
    /// The capability table of the process.
    entries: [CapabilityEntry; SLOTS],
}

impl Store {
    /// Unwritten storage.
    fn new() -> Store {
        Store {
            processes: [ProcessSlot::UNWRITTEN],
            threads: [ObjectSlot::UNWRITTEN; THREADS],
            notifications: [ObjectSlot::UNWRITTEN; NOTIFIED],
            others: [[ObjectSlot::UNWRITTEN]; 2],
            entries: [CapabilityEntry { words: [0; 92] }; SLOTS],
        }
    }
}

/// A call of an entry with its arguments; every call and every receive of the
/// tests is on `ENDPOINT` through `CAPABILITY`.
#[derive(Clone, Copy, Debug)]
enum Call {
    /// `begin(thread, kind, ..)`, with the transfer, the deadline and `now`.
    Begin(ObjectRef, IpcWait, Option<EntryRef>, u64, u64),
    /// `deliver(thread)`.
    Deliver(ObjectRef),
    /// `complete(thread, generation, outcome)`.
    Complete(ObjectRef, u64, Outcome),
    /// `source_ready(endpoint, thread)`.
    SourceReady(ObjectRef),
    /// `signal(target, bits)`.
    Signal(SignalTarget, u64),
    /// `wait(caller, handle, deadline, now)`, by the thread of the caller.
    Wait(ObjectRef, u64, u64, u64),
    /// `sleep(caller, deadline, now)`, by the thread of the caller.
    Sleep(ObjectRef, u64, u64),
    /// `wait_set_add(caller, position, source)`, by the thread of the caller.
    Add(ObjectRef, u64, Source),
    /// `wait_set_remove(caller, position)`, by the thread of the caller.
    Remove(ObjectRef, u64),
    /// `wait_set_wait(caller, deadline, queued, now)`, by the thread of the
    /// caller.
    WaitOnSet(ObjectRef, u64, Positions, u64),
    /// `drain(target)`.
    Drain(DrainTarget),
    /// `unpause(thread, entry)`.
    Unpause(ObjectRef, EntryRef),
    /// `cancel(thread)`.
    Cancel(ObjectRef),
}

/// An object with a handle of the process to it.
type Named = (ObjectRef, u64);

/// The thread that a call gives, none for those that give no value, with the
/// results that the commit of its write set gives.
type Given = (Option<ObjectRef>, Option<Completion>);

/// The state of the component with the object table of the tests, and the
/// copies, the write-set buffer and the audit counters of the CPU. The state
/// and the copies are boxed, since a test thread has a small stack.
struct Bench<'a> {
    /// The state.
    waits: Box<Waits>,
    /// The copies.
    copies: Box<WaitCopies>,
    /// The capability tables.
    tables: Tables,
    /// The object table.
    table: ObjectTable<'a>,
    /// The write-set buffer.
    buffer: WriteSet,
    /// The audit counters.
    audit: Audit,
    /// The process, whose table holds the handles of every thread.
    process: ObjectRef,
}

impl<'a> Bench<'a> {
    /// The state after boot on a table of `store`, with a process and `N`
    /// threads in the lowest thread slots.
    fn new<const N: usize>(store: &'a mut Store) -> (Bench<'a>, [ObjectRef; N]) {
        let [endpoints, device_grants] = &mut store.others;
        let tables = Tables::new(capacities(), &mut store.entries).expect("the tables");
        let storage = Storage {
            processes: &mut store.processes,
            threads: &mut store.threads,
            endpoints,
            notifications: &mut store.notifications,
            device_grants,
            capability_tables: &mut store.entries,
        };
        let none = AuditCounts {
            occupied: 0,
            released: 0,
        };
        let mut bench = Bench {
            waits: Box::new(Waits::new()),
            copies: Box::new(WaitCopies::new()),
            tables,
            table: ObjectTable::new(capacities(), 1, storage).expect("the table of the tests"),
            buffer: WriteSet::empty(),
            audit: Audit { pools: [none; 6] },
            process: ENDPOINT,
        };
        bench.process = bench.create();
        let threads = [(); N].map(|()| bench.occupy(Pool::Thread));
        (bench, threads)
    }

    /// The same with a notification, and the handles of the process with
    /// SIGNAL alone and with WAIT alone to it.
    fn notified<const N: usize>(
        store: &'a mut Store,
    ) -> (Bench<'a>, [ObjectRef; N], ObjectRef, [u64; 2]) {
        let (mut bench, threads) = Bench::new(store);
        let object = bench.occupy(Pool::Notification);
        let signals = bench.grant(0, object, Rights::SIGNAL);
        let waits = bench.grant(1, object, Rights::WAIT);
        (bench, threads, object, [signals, waits])
    }

    /// The process of the tests, with a quota of notifications.
    fn create(&mut self) -> ObjectRef {
        let key = WriteKey::Slot(Pool::Process, 0);
        self.stage_keys(&[key, WriteKey::Counts(Pool::Process)]);
        let kernel = ObjectOwner::Kernel;
        let process = (self.table).occupy(&mut self.buffer, 1, 0, kernel);
        let mut record = self.buffer.record(key).expect("a copy");
        let limits = Limits {
            child_processes: 0,
            endpoints: 0,
            notifications: NOTIFIED as u64,
            committed_pages: 0,
            loaded_pages: 0,
        };
        record.start_root(limits).expect("a new process");
        self.buffer.set_record(key, record).expect("a copy");
        self.commit_table();
        process.expect("an occupation")
    }

    /// `N` more notifications, each with a handle with WAIT in the slots from 3.
    fn more<const N: usize>(&mut self) -> [Named; N] {
        let mut slot = 2;
        [(); N].map(|()| {
            let object = self.occupy(Pool::Notification);
            slot += 1;
            (object, self.grant(slot, object, Rights::WAIT))
        })
    }

    /// The endpoint, new, with a handle with RECEIVE in the slot 2.
    fn endpoint(&mut self) -> Named {
        assert_eq!(self.occupy(Pool::Endpoint), ENDPOINT);
        (ENDPOINT, self.grant(2, ENDPOINT, Rights::RECEIVE))
    }

    /// The handle of a capability to the object with `rights` in the slot of
    /// the table of the process.
    fn grant(&mut self, slot: u64, object: ObjectRef, rights: Rights) -> u64 {
        let (kind, rights) = (place_of(object).1, rights.0 as u64);
        let (table, buffer, process) = (&self.table, &mut self.buffer, self.process);
        let handle = (self.tables).install(table, buffer, process, slot, kind, object, rights, 0);
        self.commit_table();
        self.tables.write_counts(&mut self.table);
        handle.expect("a capability").0
    }

    /// The thread with the process.
    fn party(&self, thread: ObjectRef) -> Party {
        let process = self.process;
        Party { thread, process }
    }

    /// The lowest free slot of the pool, occupied for the kernel domain in a
    /// write set of its own, and its reference.
    fn occupy(&mut self, pool: Pool) -> ObjectRef {
        let number = 1 + pool as u64;
        let slot = self.table.choose(number, AllocClass::Ordinary);
        let slot = slot.expect("a free slot");
        self.stage_keys(&[WriteKey::Slot(pool, slot), WriteKey::Counts(pool)]);
        let kernel = ObjectOwner::Kernel;
        let object = (self.table).occupy(&mut self.buffer, number, slot, kernel);
        self.commit_table();
        object.expect("an occupation")
    }

    /// Releases the object in a write set of its own.
    fn release(&mut self, object: ObjectRef) {
        let (pool, kind) = place_of(object);
        self.stage_keys(&[WriteKey::Slot(pool, object.slot), WriteKey::Counts(pool)]);
        let released = (self.table).release(&mut self.buffer, object, kind);
        released.expect("a release");
        self.commit_table();
    }

    /// The slot of the object released and occupied again; the reference of the
    /// new object.
    fn reuse(&mut self, object: ObjectRef) -> ObjectRef {
        self.release(object);
        let new = self.occupy(place_of(object).0);
        let expected = (object.slot, object.generation + 1);
        assert_eq!((new.slot, new.generation), expected);
        new
    }

    /// Stages items that the bench changes itself.
    fn stage_keys(&mut self, keys: &[WriteKey]) {
        for &key in keys {
            let staged = self.buffer.stage(&self.table, key);
            staged.expect("room in the buffer");
        }
    }

    /// Writes back the items of the table alone.
    fn commit_table(&mut self) {
        let point = FaultPoint::NONE;
        let committed = (self.buffer).commit(&mut self.table, &mut self.audit, point);
        committed.expect("the write-back");
    }

    /// Makes the call `entry` in the write set in progress.
    fn stage(&mut self, entry: Call) -> Result<Option<ObjectRef>, WaitsError> {
        let (waits, copies) = (&self.waits, &mut self.copies);
        let (table, buffer) = (&mut self.table, &mut self.buffer);
        match entry {
            Call::Begin(thread, kind, transfer, deadline, now) => begin(
                waits, copies, table, buffer, thread, kind, ENDPOINT, CAPABILITY, transfer,
                deadline, now,
            )
            .map(|()| None),
            Call::Deliver(thread) => deliver(waits, copies, table, buffer, thread).map(|()| None),
            Call::Complete(thread, generation, outcome) => {
                complete(waits, copies, table, buffer, thread, generation, outcome)
            }
            Call::SourceReady(thread) => {
                source_ready(waits, copies, table, buffer, ENDPOINT, thread)
            }
            Call::Signal(target, bits) => {
                signal(waits, copies, &self.tables, table, buffer, target, bits)
            }
            Call::Wait(thread, handle, until, now) => {
                self.stage_wait(thread, handle, until, now).map(|_| None)
            }
            Call::Sleep(thread, until, now) => self.stage_sleep(thread, until, now).map(|_| None),
            Call::Add(thread, position, source) => {
                let process = self.process;
                let caller = Party { thread, process };
                wait_set_add(waits, copies, table, buffer, caller, position, source).map(|()| None)
            }
            Call::Remove(thread, position) => {
                let process = self.process;
                let caller = Party { thread, process };
                wait_set_remove(waits, copies, table, buffer, caller, position).map(|()| None)
            }
            Call::WaitOnSet(thread, until, queued, now) => {
                let given = self.stage_wait_on_set(thread, until, queued, now);
                given.map(|_| None)
            }
            Call::Drain(target) => drain(waits, copies, table, buffer, target),
            Call::Unpause(thread, entry) => unpause(waits, copies, table, buffer, thread, entry),
            Call::Cancel(thread) => cancel(waits, copies, table, buffer, thread).map(|()| None),
        }
    }

    /// Makes the wait of `thread` through the handle in the write set in
    /// progress.
    fn stage_wait(
        &mut self,
        thread: ObjectRef,
        handle: u64,
        until: u64,
        now: u64,
    ) -> Result<WaitReturn, WaitsError> {
        let caller = self.party(thread);
        let (waits, copies, tables) = (&self.waits, &mut self.copies, &self.tables);
        let (table, buffer) = (&mut self.table, &mut self.buffer);
        wait(
            waits, copies, tables, table, buffer, caller, handle, until, now,
        )
    }

    /// Makes the wait of `thread` on its wait set in the write set in progress.
    fn stage_wait_on_set(
        &mut self,
        thread: ObjectRef,
        until: u64,
        queued: Positions,
        now: u64,
    ) -> Result<WaitReturn, WaitsError> {
        let caller = self.party(thread);
        let (waits, copies, tables) = (&self.waits, &mut self.copies, &self.tables);
        let (table, buffer) = (&mut self.table, &mut self.buffer);
        wait_set_wait(
            waits, copies, tables, table, buffer, caller, until, queued, now,
        )
    }

    /// Makes the sleep of `thread` in the write set in progress.
    fn stage_sleep(
        &mut self,
        thread: ObjectRef,
        until: u64,
        now: u64,
    ) -> Result<WaitReturn, WaitsError> {
        let caller = self.party(thread);
        let (waits, copies) = (&self.waits, &mut self.copies);
        let (table, buffer) = (&mut self.table, &mut self.buffer);
        sleep(waits, copies, table, buffer, caller, until, now)
    }

    /// Makes the call `entry` in a write set of its own, which is written back,
    /// or discarded when the entry fails.
    fn call(&mut self, entry: Call) -> Result<Given, WaitsError> {
        match self.stage(entry) {
            Ok(given) => Ok((given, self.commit())),
            Err(error) => {
                self.discard();
                Err(error)
            }
        }
    }

    /// Ends the write set of a wait or of a sleep, which ends no wait: written
    /// back, or discarded when the entry fails.
    fn returned(
        &mut self,
        given: Result<WaitReturn, WaitsError>,
    ) -> Result<WaitReturn, WaitsError> {
        match given {
            Ok(_) => assert_eq!(self.commit(), None),
            Err(_) => self.discard(),
        }
        given
    }

    /// The wait of `thread` through the handle in a write set of its own.
    fn wait_on(
        &mut self,
        thread: ObjectRef,
        handle: u64,
        until: u64,
        now: u64,
    ) -> Result<WaitReturn, WaitsError> {
        let given = self.stage_wait(thread, handle, until, now);
        self.returned(given)
    }

    /// The wait of `thread` on its wait set in a write set of its own.
    fn wait_on_set(
        &mut self,
        thread: ObjectRef,
        until: u64,
        queued: Positions,
        now: u64,
    ) -> Result<WaitReturn, WaitsError> {
        let given = self.stage_wait_on_set(thread, until, queued, now);
        self.returned(given)
    }

    /// The sleep of `thread` in a write set of its own.
    fn sleep(&mut self, thread: ObjectRef, until: u64, now: u64) -> Result<WaitReturn, WaitsError> {
        let given = self.stage_sleep(thread, until, now);
        self.returned(given)
    }

    /// The signal of the kernel, through the reference, in a write set of its
    /// own.
    fn signal(&mut self, object: ObjectRef, bits: u64) -> Result<Given, WaitsError> {
        self.call(Call::Signal(SignalTarget::Reference(object), bits))
    }

    /// The first wait of the deadline table.
    fn first(&self) -> Option<Expiry> {
        first_deadline(&self.waits, &self.copies)
    }

    /// The settlements that a composer makes before the operation of a
    /// transition at `now`: while the deadline of the first wait of the table
    /// has passed, its completion at its generation, with success for a sleep
    /// and with `Timeout` for a wait. It gives each thread with its outcome.
    fn expire(&mut self, now: u64) -> Vec<(ObjectRef, Outcome)> {
        let mut settled = Vec::new();
        while let Some(first) = self.first().filter(|first| first.deadline <= now) {
            assert!(settled.len() < THREADS, "an expiry without an end");
            let outcome = match first.kind {
                WaitKind::Sleep => success(0),
                _ => Outcome::Timeout,
            };
            let given = self.call(Call::Complete(first.thread, first.generation, outcome));
            assert_eq!(given, ended(first.thread, outcome));
            settled.push((first.thread, outcome));
        }
        settled
    }

    /// The word of the notification and the threads of its two queues.
    fn queues(&self, object: ObjectRef) -> (u64, [Vec<u32>; 2]) {
        self.waits.notified(&self.copies, object)
    }

    /// Writes back the write set in progress; the results that it gives. The
    /// buffer has an item for every slot of which the copies hold fields.
    fn commit(&mut self) -> Option<Completion> {
        let (copies, buffer) = (&self.copies, &self.buffer);
        let records = copies.slots[..copies.len].iter().copied();
        let sets = &copies.sets.fields[..copies.sets.len];
        for slot in records.chain(sets.iter().map(|set| set.thread.slot)) {
            assert!(buffer.slot(Pool::Thread, slot).is_some(), "thread {slot}");
        }
        for fields in &copies.notifications.fields[..copies.notifications.len] {
            let slot = fields.object.slot;
            let staged = buffer.slot(Pool::Notification, slot).is_some();
            assert!(staged, "notification {slot}");
        }
        self.commit_table();
        self.copies.commit(&mut self.waits)
    }

    /// Discards the write set in progress.
    fn discard(&mut self) {
        self.buffer.discard();
        self.copies.discard();
    }

    /// Begins a call of `thread` without a transfer at the time 0.
    fn begin(&mut self, thread: ObjectRef, deadline: u64) {
        let begun = self.call(Call::Begin(thread, IpcWait::Call, None, deadline, 0));
        assert_eq!(begun, Ok((None, None)), "{thread:?} until {deadline}");
    }

    /// Completes the wait of `thread` at its generation with `outcome`.
    fn complete(&mut self, thread: ObjectRef, outcome: Outcome) -> Given {
        let generation = self.wait(thread).generation;
        let completed = self.call(Call::Complete(thread, generation, outcome));
        completed.expect("a live thread")
    }

    /// The fields of the record of `thread` as the copies give them.
    fn wait(&self, thread: ObjectRef) -> Wait {
        copies::wait_of(&self.waits, &self.copies, thread)
    }

    /// Changes the fields of the record of `thread` as no entry does.
    fn force(&mut self, thread: ObjectRef, change: impl FnOnce(&mut Wait)) {
        change(&mut self.waits.records[thread.slot as usize].wait);
    }

    /// The threads of the deadline table with their deadlines, from the first,
    /// as the copies give them; the walk from the last gives them in the
    /// opposite order.
    fn deadlines(&self) -> Vec<(u32, u64)> {
        let (first, last) = copies::ends(&self.waits, &self.copies);
        let walk = |mut slot: Option<u32>, forward: bool| {
            let mut found = Vec::new();
            while let Some(current) = slot {
                assert!(found.len() < THREADS, "a table without an end");
                let wait = copies::wait_at(&self.waits, &self.copies, current);
                found.push((current, wait.deadline));
                let links = wait.deadlines;
                slot = if forward { links.next } else { links.prev };
            }
            found
        };
        let found = walk(first, true);
        let mut back = walk(last, false);
        back.reverse();
        assert_eq!(found, back);
        found
    }

    /// Every field of the state and of the copies.
    fn view(&self) -> View {
        view(&self.waits, &self.copies)
    }

    /// The source that `check_source` gives the caller `thread` for the position
    /// and the handle. The check has no buffer and no copies.
    fn source(
        &mut self,
        thread: ObjectRef,
        position: u64,
        handle: u64,
    ) -> Result<Source, WaitsError> {
        let caller = self.party(thread);
        check_source(&self.tables, &mut self.table, caller, position, handle)
    }

    /// Registers the objects through their handles at the positions of the wait
    /// set of `thread`, none at one that stays free, each in a write set of its
    /// own.
    fn register(&mut self, thread: ObjectRef, sources: [Option<Named>; WAIT_SET_SOURCES]) {
        for (position, source) in (0..).zip(sources) {
            if let Some((_, handle)) = source {
                let source = self.source(thread, position, handle);
                let added = Call::Add(thread, position, source.expect("a source"));
                assert_eq!(self.call(added), NOTHING);
            }
        }
        assert_eq!(self.registrations(thread), unlinked(sources));
    }

    /// What the positions of the wait set of `thread` hold, as the copies give
    /// them.
    fn registrations(&self, thread: ObjectRef) -> [Option<Registered>; WAIT_SET_SOURCES] {
        let (waits, copies) = (&self.waits, &self.copies);
        [0, 1, 2, 3].map(|position| registrations::held_at(waits, copies, thread, position))
    }

    /// The items that the write set in progress would add to 48 others in the
    /// buffer by the calls `entries`, at most 16, whose results `check` reads;
    /// the write set is then discarded.
    fn items(
        &mut self,
        entries: &[Call],
        check: impl Fn(Result<Option<ObjectRef>, WaitsError>),
    ) -> u64 {
        for key in 0..48 {
            let staged = self.buffer.stage(&self.table, WriteKey::Other(key));
            staged.expect("room for a filler");
        }
        for &entry in entries {
            check(self.stage(entry));
        }
        let mut room = 0;
        let filler = |room| WriteKey::Other(100 + room);
        while (self.buffer.stage(&self.table, filler(room))).is_ok() {
            room += 1;
        }
        self.discard();
        16 - room
    }
}

impl WaitCopies {
    /// Whether the copies are empty, as between two write sets, for the tests of
    /// the module `dispatch`. Only this test module defines it.
    pub(crate) fn settled(&self) -> bool {
        let (sets, notifications) = (self.sets.len, self.notifications.len);
        (self.len, sets, notifications) == (0, 0, 0) && !self.changed && self.completion.is_none()
    }
}

impl Waits {
    /// Every field of the state and of `copies`, which the tests of the module
    /// `ipc` compare. Only this test module defines it.
    pub(crate) fn snapshot(&self, copies: &WaitCopies) -> impl PartialEq + use<> {
        view(self, copies)
    }

    /// Gives the wait record of `thread` the generation, as no entry does.
    /// Only this test module defines it.
    pub(crate) fn set_generation(&mut self, thread: ObjectRef, generation: u64) {
        let wait = &mut self.records[thread.slot as usize].wait;
        (wait.thread, wait.generation) = (thread, generation);
    }

    /// The word of the notification and the threads of its waiter queue and of
    /// its direct queue, by slot, from the first, which the tests of the module
    /// `ipc` read too. The links back name the same threads. Only this test
    /// module defines it.
    pub(crate) fn notified(&self, copies: &WaitCopies, object: ObjectRef) -> (u64, [Vec<u32>; 2]) {
        let fields = notifications::notification_of(self, copies, object);
        let queues = [
            (Queue::Waiters(object), fields.waiters),
            (Queue::Direct(object), fields.direct),
        ];
        let threads = queues.map(|(queue, ends)| {
            let (mut found, mut next, mut last) = (Vec::new(), ends.first, None);
            while let Some(slot) = next {
                assert!(found.len() < RECORDS, "a queue without an end");
                let links = queues::links_in(self, copies, queue, slot);
                assert_eq!(links.prev, last);
                found.push(slot);
                (last, next) = (next, links.next);
            }
            assert_eq!(ends.last, last);
            found
        });
        (fields.word, threads)
    }

    /// The objects that the positions of the wait set of `thread` register,
    /// which the tests of the module `ipc` read. Only this test module defines
    /// it.
    pub(crate) fn registered(
        &self,
        copies: &WaitCopies,
        thread: ObjectRef,
    ) -> [Option<ObjectRef>; WAIT_SET_SOURCES] {
        [0, 1, 2, 3].map(|position| {
            let held = registrations::held_at(self, copies, thread, position);
            held.map(|held| held.source.object)
        })
    }

    /// The deadline and the pause of the wait record of `thread`, which the
    /// tests of the module `ipc` read. Only this test module defines it.
    pub(crate) fn limits(&self, copies: &WaitCopies, thread: ObjectRef) -> (u64, Option<EntryRef>) {
        let wait = copies::wait_of(self, copies, thread);
        (wait.deadline, wait.pause)
    }
}

/// The pool and the kind of a thread, of the endpoint or of a notification, by
/// its pool number.
fn place_of(object: ObjectRef) -> (Pool, ObjectKind) {
    if object.pool == THREAD_POOL {
        (Pool::Thread, ObjectKind::Thread)
    } else if object.pool == ENDPOINT.pool {
        (Pool::Endpoint, ObjectKind::Endpoint)
    } else {
        (Pool::Notification, ObjectKind::Notification)
    }
}

/// The entry that a handle of the process names: the slot in its low 16 bits
/// and the generation in the others.
fn entry_of(handle: u64) -> EntryRef {
    EntryRef {
        process: 0,
        epoch: 1,
        slot: handle as u16,
        generation: handle >> 16,
    }
}

/// The registration of the object through the handle, with the links.
fn registered((object, handle): Named, links: Links) -> Registered {
    let kind = if object.pool == ENDPOINT.pool {
        SourceKind::Endpoint
    } else {
        SourceKind::Notification
    };
    let entry = entry_of(handle);
    let source = Source {
        kind,
        object,
        entry,
    };
    Registered { source, links }
}

/// The registrations of the objects through their handles, in no queue.
fn unlinked(sources: [Option<Named>; WAIT_SET_SOURCES]) -> [Option<Registered>; WAIT_SET_SOURCES] {
    sources.map(|source| source.map(|named| registered(named, copies::UNLINKED)))
}

/// The slots of the threads, in their order.
fn slots(threads: &[ObjectRef]) -> Vec<u32> {
    threads.iter().map(|thread| thread.slot).collect()
}

/// The word with the threads, in both queues of a notification on which no
/// thread waits with its wait set, so that every waiter is a direct one.
fn held(word: u64, threads: &[ObjectRef]) -> (u64, [Vec<u32>; 2]) {
    let slots = slots(threads);
    (word, [slots.clone(), slots])
}

/// Every field of the state and of the copies.
fn view(waits: &Waits, copies: &WaitCopies) -> View {
    let staged = copies.len;
    let fields = |records: &[WaitRecord]| records.iter().map(|r| (r.wait, r.queue)).collect();
    let ends = |table: &DeadlineTable| (table.first, table.last);
    let positions = |sets: &[WaitSet]| {
        let held = |set: &WaitSet| [0, 1, 2, 3].map(|position| set.positions[position].held);
        sets.iter().map(|set| (set.thread, held(set))).collect()
    };
    View {
        records: fields(&waits.records),
        sets: positions(&waits.sets),
        notifications: waits.notifications.slots.to_vec(),
        deadlines: ends(&waits.deadlines),
        slots: copies.slots[..staged].to_vec(),
        index: copies.index.to_vec(),
        copied: fields(&copies.records[..staged]),
        registered: positions(&copies.sets.fields[..copies.sets.len]),
        sources: copies.sets.index.to_vec(),
        notified: copies.notifications.fields[..copies.notifications.len].to_vec(),
        places: copies.notifications.index.to_vec(),
        changed: copies.changed.then(|| ends(&copies.deadlines)),
        completion: copies.completion,
    }
}

/// The thread of a wait set with what its positions hold.
type Held = (ObjectRef, [Option<Registered>; WAIT_SET_SOURCES]);

/// The ends of a deadline table.
type Ends = (Option<u32>, Option<u32>);

/// Every field of the state and of the copies, which tests compare.
#[derive(Debug, PartialEq)]
struct View {
    /// The table of records.
    records: Vec<(Wait, Links)>,
    /// The table of wait sets.
    sets: Vec<Held>,
    /// The notifications.
    notifications: Vec<Notification>,
    /// The ends of the deadline table.
    deadlines: Ends,
    /// The slot numbers of the copied records.
    slots: Vec<u32>,
    /// The index of the copies.
    index: Vec<u8>,
    /// The copied records.
    copied: Vec<(Wait, Links)>,
    /// The copied wait sets.
    registered: Vec<Held>,
    /// The index of the copied wait sets.
    sources: Vec<u8>,
    /// The copied notifications.
    notified: Vec<Notification>,
    /// The index of the copied notifications.
    places: Vec<u8>,
    /// The copied ends of the deadline table, when the write set changed them.
    changed: Option<Ends>,
    /// The results.
    completion: Option<Completion>,
}

/// A generator of fixed seeds for the property tests: xorshift64*, which the
/// tests seed with a constant, so every run draws the same values.
struct Draw(u64);

impl Draw {
    /// A value below `bound`.
    fn below(&mut self, bound: usize) -> usize {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        (self.0.wrapping_mul(0x2545_f491_4f6c_dd1d) % bound as u64) as usize
    }
}
