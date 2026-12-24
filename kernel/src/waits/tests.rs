//! The host tests of the module `waits`: the record of a wait from its
//! beginning to its end, the order of the deadline table against an
//! independent model, the results in a saved context, the errors that change
//! nothing, the write sets, and the entries of notifications and sleeps.
//!
//! Feature: krepi.kernel.ipc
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
use std::vec::Vec;

mod deadlines;
mod entries;
mod examples;
mod registers;
mod rules;
mod writes;

/// The thread slots of the table of the tests.
const THREADS: usize = 16;

/// The number of the thread pool of the table of the tests.
const THREAD_POOL: u64 = 2;

/// The notification slots of the table of the tests.
const NOTIFIED: usize = 4;

/// The number of the notification pool of the table of the tests.
const NOTIFICATION_POOL: u64 = 4;

/// The slots of the capability table of the process of the tests.
const SLOTS: usize = 8;

/// The endpoint of the waits of the tests, which no entry resolves.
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

/// A call of an entry with its arguments; every wait of the tests is on
/// `ENDPOINT` through `CAPABILITY`.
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
}

/// The thread that a call gives, none for those that give no value, with the
/// results that the commit of its write set gives.
type Given = (Option<ObjectRef>, Option<Completion>);

/// The state of the component with the object table of the tests, and the
/// copies, the write-set buffer and the audit counters of the CPU.
struct Bench<'a> {
    /// The state.
    waits: Waits,
    /// The copies.
    copies: WaitCopies,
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
            waits: Waits::new(),
            copies: WaitCopies::new(),
            tables,
            table: ObjectTable::new(capacities(), 1, storage).expect("the table of the tests"),
            buffer: WriteSet::empty(),
            audit: Audit { pools: [none; 6] },
            process: ENDPOINT,
        };
        bench.process = bench.create();
        let threads = [(); N].map(|()| bench.occupy());
        (bench, threads)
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

    /// A notification in the lowest free slot, occupied for the kernel domain,
    /// with a capability with `rights` in the slot of the table of the process,
    /// and its handle.
    fn notification(&mut self, slot: u64, rights: Rights) -> (ObjectRef, u64) {
        let free = self.table.choose(NOTIFICATION_POOL, AllocClass::Ordinary);
        let free = free.expect("a free notification slot");
        let pool = Pool::Notification;
        self.stage_keys(&[WriteKey::Slot(pool, free), WriteKey::Counts(pool)]);
        let (kernel, buffer) = (ObjectOwner::Kernel, &mut self.buffer);
        let object = self.table.occupy(buffer, NOTIFICATION_POOL, free, kernel);
        self.commit_table();
        let object = object.expect("an occupation");
        (object, self.grant(slot, object, rights))
    }

    /// The handle of a capability to the notification `object` with `rights` in
    /// the slot of the table of the process.
    fn grant(&mut self, slot: u64, object: ObjectRef, rights: Rights) -> u64 {
        let (kind, rights) = (ObjectKind::Notification, rights.0 as u64);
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

    /// The lowest free thread slot, occupied for the kernel domain in a write
    /// set of its own, and its reference.
    fn occupy(&mut self) -> ObjectRef {
        let slot = self.table.choose(THREAD_POOL, AllocClass::Ordinary);
        let slot = slot.expect("a free thread slot");
        self.stage_slot(slot);
        let kernel = ObjectOwner::Kernel;
        let thread = (self.table).occupy(&mut self.buffer, THREAD_POOL, slot, kernel);
        self.commit_table();
        thread.expect("an occupation")
    }

    /// The slot of `thread` released and occupied again, each in a write set of
    /// its own; the reference of the new thread.
    fn reuse(&mut self, thread: ObjectRef) -> ObjectRef {
        self.stage_slot(thread.slot);
        let released = (self.table).release(&mut self.buffer, thread, ObjectKind::Thread);
        released.expect("a release");
        self.commit_table();
        self.occupy()
    }

    /// Stages a thread slot and the counts of the thread pool.
    fn stage_slot(&mut self, slot: u32) {
        let pool = Pool::Thread;
        self.stage_keys(&[WriteKey::Slot(pool, slot), WriteKey::Counts(pool)]);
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
        }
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

    /// Makes the call `entry` in a write set of its own, which is written back,
    /// or discarded when the entry fails; what it gives, with the results of
    /// the wait that it completed.
    fn operate<T>(
        &mut self,
        entry: impl FnOnce(
            &Waits,
            &mut WaitCopies,
            &Tables,
            &mut ObjectTable<'_>,
            &mut WriteSet,
        ) -> Result<T, WaitsError>,
    ) -> Result<(T, Option<Completion>), WaitsError> {
        let (waits, copies, tables) = (&self.waits, &mut self.copies, &self.tables);
        match entry(waits, copies, tables, &mut self.table, &mut self.buffer) {
            Ok(given) => Ok((given, self.commit())),
            Err(error) => {
                self.discard();
                Err(error)
            }
        }
    }

    /// Writes back the write set in progress; the results that it gives.
    fn commit(&mut self) -> Option<Completion> {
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

    /// The items that the write set in progress would add to 56 others in the
    /// buffer by the calls `entries`, whose results `check` reads; the write
    /// set is then discarded.
    fn items(
        &mut self,
        entries: &[Call],
        check: impl Fn(Result<Option<ObjectRef>, WaitsError>),
    ) -> u64 {
        for key in 0..56 {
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
        8 - room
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

    /// The deadline and the pause of the wait record of `thread`, which the
    /// tests of the module `ipc` read. Only this test module defines it.
    pub(crate) fn limits(&self, copies: &WaitCopies, thread: ObjectRef) -> (u64, Option<EntryRef>) {
        let wait = copies::wait_of(self, copies, thread);
        (wait.deadline, wait.pause)
    }
}

/// Every field of the state and of the copies.
fn view(waits: &Waits, copies: &WaitCopies) -> View {
    let staged = copies.len;
    let fields = |records: &[WaitRecord]| records.iter().map(|r| (r.wait, r.queue)).collect();
    let ends = |table: &DeadlineTable| (table.first, table.last);
    View {
        records: fields(&waits.records),
        notifications: waits.notifications.slots.to_vec(),
        deadlines: ends(&waits.deadlines),
        slots: copies.slots[..staged].to_vec(),
        index: copies.index.to_vec(),
        copied: fields(&copies.records[..staged]),
        notified: copies.notifications.fields[..copies.notifications.len].to_vec(),
        places: copies.notifications.index.to_vec(),
        changed: copies.changed.then(|| ends(&copies.deadlines)),
        completion: copies.completion,
    }
}

/// The ends of a deadline table.
type Ends = (Option<u32>, Option<u32>);

/// Every field of the state and of the copies, which tests compare.
#[derive(Debug, PartialEq)]
struct View {
    /// The table of records.
    records: Vec<(Wait, Links)>,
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
