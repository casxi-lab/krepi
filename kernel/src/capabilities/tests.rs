//! The host tests of the capability tables, and what they share: a store of
//! the pools and the tables of a record; a bench, which makes the objects of
//! a test as the creation component does, calls the entries of this module
//! in write sets as their composers do and puts entries into the tables that
//! a test needs beside them; and the state of the tables, compared field by
//! field. Here are the words of an entry against the layout of its fields.
//! The other tests are in the modules of their rules, and the property test
//! of the derivation links in `links`.
//!
//! Feature: krepi.kernel.capabilities

extern crate std;

use super::*;
use crate::objects::{
    AllocClass, Audit, AuditCounts, Counts, FaultPoint, ItemQuota, Limits, ObjectOwner, ObjectSlot,
    ProcessSlot, QuotaItem, QuotaRecord, Slot, SlotState, Storage, validate_capacities,
};
use core::mem::offset_of;
use std::vec::Vec;

mod close;
mod examples;
mod filling;
mod handles;
mod links;
mod results;
mod revocation;
mod sources;
mod teardown;
mod transfer;
mod writes;

/// The kinds with the rights that each defines, from the table of the
/// contract. No capability names a VM region, which has no rights.
const KINDS: [(ObjectKind, u64); 8] = [
    (ObjectKind::Process, 31),
    (ObjectKind::Thread, 15),
    (ObjectKind::Endpoint, 15),
    (ObjectKind::Reply, 1),
    (ObjectKind::Notification, 15),
    (ObjectKind::VmRegion, 0),
    (ObjectKind::DeviceDirectory, 3),
    (ObjectKind::DeviceGrant, 15),
];

/// Every right of a thread, an endpoint, a notification or a device grant.
const ALL: u64 = 15;

/// The largest generation of a slot of a table, $2^{48} - 1$, at which a
/// deletion retires the slot.
const LAST_GENERATION: u64 = 281_474_976_710_655;

/// The pools with the kinds of their objects, in the order of their numbers,
/// from 1 in the tables of the tests.
const POOLS: [(Pool, ObjectKind); 6] = [
    (Pool::Process, ObjectKind::Process),
    (Pool::Thread, ObjectKind::Thread),
    (Pool::Endpoint, ObjectKind::Endpoint),
    (Pool::Notification, ObjectKind::Notification),
    (Pool::DeviceDirectory, ObjectKind::DeviceDirectory),
    (Pool::DeviceGrant, ObjectKind::DeviceGrant),
];

/// The record of the tests: 4 processes with tables of 20 slots, 6 threads,
/// 3 endpoints, 2 notifications and one device grant, without a reserve.
const RECORD: [u32; 12] = [4, 6, 3, 2, 1, 20, 1, 0, 0, 0, 0, 0];

impl Tables {
    /// Whether no changed count waits for a write-back, as between two write
    /// sets, for the tests of the module `creation`. Only this test module
    /// defines it.
    pub(crate) fn settled(&self) -> bool {
        self.changes.len == 0
    }
}

/// The capacities of a record of twelve fields in the order of the objects
/// component, checked against more pages than any record needs.
fn capacities(record: [u32; 12]) -> Capacities {
    let bytes: Vec<u8> = record
        .iter()
        .flat_map(|field| field.to_le_bytes())
        .collect();
    validate_capacities(&bytes, u64::MAX, 32, 1, 0).expect("a valid record")
}

/// The storage of the pools and the capability tables, unwritten.
struct Store {
    processes: Vec<ProcessSlot>,
    threads: Vec<ObjectSlot>,
    endpoints: Vec<ObjectSlot>,
    notifications: Vec<ObjectSlot>,
    device_grants: Vec<ObjectSlot>,
    entries: Vec<CapabilityEntry>,
}

impl Store {
    /// The storage of a record.
    fn new(record: [u32; 12]) -> Store {
        let objects = |field: usize| std::vec![ObjectSlot::UNWRITTEN; record[field] as usize];
        Store {
            processes: std::vec![ProcessSlot::UNWRITTEN; record[0] as usize],
            threads: objects(1),
            endpoints: objects(2),
            notifications: objects(3),
            device_grants: objects(4),
            entries: std::vec![UNWRITTEN; (record[0] * record[5]) as usize],
        }
    }
}

/// An entry as unwritten storage holds it, other than any that the module
/// writes.
const UNWRITTEN: CapabilityEntry = CapabilityEntry { words: [7; 92] };

/// The audit counters of a pool before its first change.
const NOTHING: AuditCounts = AuditCounts {
    occupied: 0,
    released: 0,
};

/// The tables of a record with their object table, the buffer of the CPU
/// and the audit counters.
struct Bench<'a> {
    table: ObjectTable<'a>,
    tables: Tables,
    buffer: WriteSet,
    audit: Audit,
    /// The limits of every process of the bench: every slot of the endpoint
    /// and notification pools.
    limits: Limits,
}

/// The state of the tables and of the objects that they name.
#[derive(Debug, PartialEq)]
struct State {
    /// The entries of every table in their order.
    entries: Vec<Entry>,
    /// The slots of every pool, a process slot with its quota record.
    slots: Vec<Slot>,
    /// The counts of capabilities of the same slots.
    counts: Vec<u64>,
    /// The free, allocated and retired slots of each pool.
    pools: Vec<Counts>,
    /// The quota record of the kernel domain.
    kernel: Option<QuotaRecord>,
}

impl<'a> Bench<'a> {
    /// The tables of the record on its storage, without a process.
    fn new(store: &'a mut Store, record: [u32; 12]) -> Bench<'a> {
        let capacities = capacities(record);
        let tables = Tables::new(capacities, &mut store.entries).expect("the tables");
        let storage = Storage {
            processes: &mut store.processes,
            threads: &mut store.threads,
            endpoints: &mut store.endpoints,
            notifications: &mut store.notifications,
            device_grants: &mut store.device_grants,
            capability_tables: &mut store.entries,
        };
        Bench {
            table: ObjectTable::new(capacities, 1, storage).expect("a table"),
            tables,
            buffer: WriteSet::empty(),
            audit: Audit {
                pools: [NOTHING; 6],
            },
            limits: Limits {
                child_processes: 0,
                endpoints: record[2] as u64,
                notifications: record[3] as u64,
                committed_pages: 0,
                loaded_pages: 0,
            },
        }
    }

    /// The bench with a new buffer and new audit counters, from the tables
    /// alone.
    fn restarted(self) -> Bench<'a> {
        Bench {
            buffer: WriteSet::empty(),
            audit: Audit {
                pools: [NOTHING; 6],
            },
            ..self
        }
    }

    /// Commits the write set in progress at the point as a composer does:
    /// the counts after a commit, and neither after a fault.
    fn commit(&mut self, point: FaultPoint) -> Result<(), ObjectError> {
        let committed = self.buffer.commit(&mut self.table, &mut self.audit, point);
        match committed {
            Ok(()) => self.tables.write_counts(&mut self.table),
            Err(_) => self.discard(),
        }
        committed
    }

    /// Discards the write set in progress and its counts.
    fn discard(&mut self) {
        self.buffer.discard();
        self.tables.drop_counts();
    }

    /// A write set of one call, or of several in `call`: committed when it
    /// succeeds and discarded when not.
    fn write<T>(
        &mut self,
        call: impl FnOnce(&mut Bench<'a>) -> Result<T, CapabilityError>,
    ) -> Result<T, CapabilityError> {
        let result = call(self);
        match result {
            Ok(_) => assert_eq!(self.commit(FaultPoint::NONE), Ok(())),
            Err(_) => self.discard(),
        }
        result
    }

    /// Stages the items of a change that the bench makes itself.
    fn stage(&mut self, keys: &[WriteKey]) {
        for key in keys {
            self.buffer.stage(&self.table, *key).expect("room");
        }
    }

    /// A new object of the pool for the owner, in the lowest free slot, on
    /// the copies.
    fn occupy(&mut self, pool: usize, class: AllocClass, owner: ObjectOwner) -> Option<ObjectRef> {
        let (number, (pool, _)) = (pool as u64 + 1, POOLS[pool]);
        let slot = self.table.choose(number, class).ok()?;
        self.stage(&[WriteKey::Slot(pool, slot), WriteKey::Counts(pool)]);
        self.table
            .occupy(&mut self.buffer, number, slot, owner)
            .ok()
    }

    /// A process of the kernel domain with the limits of the bench, and its
    /// thread.
    fn pair(&mut self, class: AllocClass) -> Option<(ObjectRef, ObjectRef)> {
        let process = self.occupy(0, class, ObjectOwner::Kernel);
        let thread = self.occupy(1, class, ObjectOwner::Kernel);
        let (Some(process), Some(thread)) = (process, thread) else {
            self.discard();
            return None;
        };
        let limits = self.limits;
        self.change_record(process, |record| record.start_root(limits));
        self.commit(FaultPoint::NONE).expect("a commit");
        Some((process, thread))
    }

    /// An object of the kernel domain in a write set of its own.
    fn kernel_object(&mut self, pool: usize) -> ObjectRef {
        let object = self.occupy(pool, AllocClass::Ordinary, ObjectOwner::Kernel);
        self.commit(FaultPoint::NONE).expect("a commit");
        object.expect("a free slot")
    }

    /// An ordinary process and its thread.
    fn process(&mut self) -> (ObjectRef, ObjectRef) {
        self.pair(AllocClass::Ordinary).expect("a free slot")
    }

    /// Changes the copy of the record of the process.
    fn change_record(
        &mut self,
        process: ObjectRef,
        change: impl FnOnce(&mut QuotaRecord) -> Result<(), ObjectError>,
    ) {
        let key = WriteKey::Slot(Pool::Process, process.slot);
        self.stage(&[key]);
        let mut record = self.buffer.record(key).expect("a copy");
        change(&mut record).expect("a change of a record");
        self.buffer.set_record(key, record).expect("a copy");
    }

    /// An endpoint or a notification of the process, charged to it.
    fn create(&mut self, owner: ObjectRef, kind: ObjectKind) -> Option<ObjectRef> {
        let (pool, item) = match kind {
            ObjectKind::Endpoint => (2, QuotaItem::Endpoints),
            _ => (3, QuotaItem::Notifications),
        };
        let object = self.occupy(pool, AllocClass::Ordinary, ObjectOwner::Process(owner))?;
        let ordinary = AllocClass::Ordinary;
        self.change_record(owner, |record| record.charge(item, 1, ordinary));
        self.commit(FaultPoint::NONE).expect("a commit");
        Some(object)
    }

    /// An endpoint of the process.
    fn endpoint(&mut self, owner: ObjectRef) -> ObjectRef {
        self.create(owner, ObjectKind::Endpoint)
            .expect("a free slot")
    }

    /// The release of objects of the kernel domain by their components.
    fn release(&mut self, objects: &[ObjectRef]) -> Result<(), ObjectError> {
        for object in objects {
            let (pool, kind) = POOLS[object.pool as usize - 1];
            self.stage(&[WriteKey::Slot(pool, object.slot), WriteKey::Counts(pool)]);
            self.table.release(&mut self.buffer, *object, kind)?;
        }
        self.commit(FaultPoint::NONE)
    }

    /// `install` on the copies, with the rights and the record in this order.
    fn installs(
        &mut self,
        process: ObjectRef,
        slot: u64,
        kind: ObjectKind,
        object: ObjectRef,
        with: (u64, u64),
    ) -> Result<Handle, CapabilityError> {
        let (table, buffer, (rights, record)) = (&self.table, &mut self.buffer, with);
        self.tables
            .install(table, buffer, process, slot, kind, object, rights, record)
    }

    /// `install` on the copies, with the record 0.
    fn install(
        &mut self,
        process: ObjectRef,
        slot: u64,
        kind: ObjectKind,
        object: ObjectRef,
        rights: u64,
    ) -> Result<Handle, CapabilityError> {
        self.installs(process, slot, kind, object, (rights, 0))
    }

    /// `derive` on the copies.
    fn derive(
        &mut self,
        caller: ObjectRef,
        source: Handle,
        rights: u64,
        slot: u64,
        badge: u64,
    ) -> Result<Handle, CapabilityError> {
        let buffer = &mut self.buffer;
        self.tables
            .derive(&self.table, buffer, caller, source, rights, slot, badge)
    }

    /// `copy` on the copies.
    fn copy(
        &mut self,
        caller: ObjectRef,
        source: Handle,
        slot: u64,
    ) -> Result<Handle, CapabilityError> {
        let buffer = &mut self.buffer;
        self.tables.copy(&self.table, buffer, caller, source, slot)
    }

    /// `close` on the copies.
    fn close(&mut self, caller: ObjectRef, handle: Handle) -> Result<(), CapabilityError> {
        let buffer = &mut self.buffer;
        self.tables.close(&self.table, buffer, caller, handle)
    }

    /// `revoke` on the copies.
    fn revoke(
        &mut self,
        caller: ObjectRef,
        handle: Handle,
    ) -> Result<RevokeResult, CapabilityError> {
        let buffer = &mut self.buffer;
        self.tables.revoke(&self.table, buffer, caller, handle)
    }

    /// `reserve` on the copies, into a slot of the table of a process.
    fn reserve(
        &mut self,
        sender: ObjectRef,
        source: Handle,
        rights: u64,
        mode: TransferMode,
        (receiver, slot): (ObjectRef, u64),
    ) -> Result<EntryRef, CapabilityError> {
        let (table, buffer) = (&self.table, &mut self.buffer);
        self.tables
            .reserve(table, buffer, sender, source, rights, mode, receiver, slot)
    }

    /// The `commit` of a reservation on the copies.
    fn receive(&mut self, reservation: EntryRef) -> Result<Handle, CapabilityError> {
        let buffer = &mut self.buffer;
        self.tables.commit(&self.table, buffer, reservation)
    }

    /// `abort` on the copies.
    fn abort(&mut self, reservation: EntryRef) -> Result<AbortResult, CapabilityError> {
        let buffer = &mut self.buffer;
        self.tables.abort(&self.table, buffer, reservation)
    }

    /// `teardown_step` on the copies.
    fn teardown_step(
        &mut self,
        process: ObjectRef,
        next: u64,
    ) -> Result<TeardownResult, CapabilityError> {
        let buffer = &mut self.buffer;
        self.tables
            .teardown_step(&self.table, buffer, process, next)
    }

    /// A root entry with the rights, installed in a write set of its own.
    fn root(
        &mut self,
        process: ObjectRef,
        slot: u64,
        kind: ObjectKind,
        object: ObjectRef,
        rights: u64,
    ) -> Handle {
        let root = self.write(|t| t.install(process, slot, kind, object, rights));
        root.expect("a root entry")
    }

    /// A child of the source, derived in a write set of its own.
    fn child(
        &mut self,
        caller: ObjectRef,
        source: Handle,
        rights: u64,
        slot: u64,
        badge: u64,
    ) -> Handle {
        let child = self.write(|t| t.derive(caller, source, rights, slot, badge));
        child.expect("a child")
    }

    /// The close of a capability in a write set of its own.
    fn drop(&mut self, caller: ObjectRef, handle: Handle) {
        assert_eq!(self.write(|t| t.close(caller, handle)), Ok(()));
    }

    /// A reservation with the rights, made in a write set of its own.
    fn reservation(
        &mut self,
        sender: ObjectRef,
        source: Handle,
        rights: u64,
        mode: TransferMode,
        to: (ObjectRef, u64),
    ) -> EntryRef {
        let reserved = self.write(|t| t.reserve(sender, source, rights, mode, to));
        reserved.expect("a reservation")
    }

    /// A child of the source with the rights in the table of another process,
    /// a copy reserved and committed in a write set of its own.
    fn sent(
        &mut self,
        sender: ObjectRef,
        source: Handle,
        rights: u64,
        to: (ObjectRef, u64),
    ) -> Handle {
        let received = self.write(|t| {
            let reservation = t.reserve(sender, source, rights, TransferMode::Copy, to)?;
            t.receive(reservation)
        });
        received.expect("a received capability")
    }

    /// The calls of `revoke` until it is complete, each in a write set of its
    /// own, or the error of the first of them. It gives their number, which
    /// the entries of the tables bound.
    fn revokes(&mut self, caller: ObjectRef, handle: Handle) -> Result<usize, CapabilityError> {
        for calls in 1..=self.table.entries().len() + 1 {
            if self.write(|t| t.revoke(caller, handle))? == RevokeResult::Complete {
                return Ok(calls);
            }
        }
        panic!("a revocation without an end")
    }

    /// The steps of the teardown of the table of a process from slot 0 until
    /// it is complete, each in a write set of its own. It gives their number,
    /// which the entries of the tables bound.
    fn tears(&mut self, process: ObjectRef) -> usize {
        let mut next = 0;
        for steps in 1..=2 * self.table.entries().len() {
            match self.write(|t| t.teardown_step(process, next)) {
                Ok(TeardownResult::Next(later)) => next = later,
                result => {
                    assert_eq!(result, Ok(TeardownResult::Complete));
                    return steps;
                }
            }
        }
        panic!("a teardown without an end")
    }

    /// `lookup` in the tables.
    fn lookup(
        &self,
        caller: ObjectRef,
        handle: Handle,
        kind: ObjectKind,
        rights: Rights,
    ) -> Result<Found, CapabilityError> {
        self.tables
            .lookup(&self.table, caller, handle, kind, rights)
    }

    /// `count` in the tables.
    fn count(&self, object: ObjectRef) -> Result<u64, CapabilityError> {
        self.tables.count(&self.table, object)
    }

    /// Changes the copy of the entry of a slot, for a state that a test sets
    /// without the calls that lead to it.
    fn alter(&mut self, process: u32, slot: u32, change: impl FnOnce(&mut Entry)) {
        self.stage(&[WriteKey::Entry(process, slot)]);
        let copy = self.buffer.entry(process, slot).expect("a copy");
        let mut entry = entry::decode(&copy);
        change(&mut entry);
        let entry = entry::encode(&entry);
        self.buffer.set_entry(process, slot, entry).expect("a copy");
    }

    /// The same in the tables.
    fn put(&mut self, process: u32, slot: u32, change: impl FnOnce(&mut Entry)) {
        self.alter(process, slot, change);
        self.commit(FaultPoint::NONE).expect("a commit");
    }

    /// The entry of a slot through the copies.
    fn entry(&self, process: u32, slot: u32) -> Entry {
        let copy = self.buffer.entry(process, slot);
        let stored = copy.or_else(|| self.table.entry(process, slot));
        entry::decode(&stored.expect("a slot of a table"))
    }

    /// The slot of a pool through the copies, with a free one as it is, or
    /// none beyond the pool.
    fn slot(&self, pool: Pool, slot: u32) -> Option<Slot> {
        self.buffer.slot(pool, slot).or_else(|| {
            let mut other = WriteSet::empty();
            let staged = other.stage(&self.table, WriteKey::Slot(pool, slot));
            staged.expect("room");
            other.slot(pool, slot)
        })
    }

    /// The usage of an item of a process through the copies.
    fn usage(&self, process: ObjectRef, item: QuotaItem) -> ItemQuota {
        let slot = self.slot(Pool::Process, process.slot);
        slot.expect("a process slot").record.usage(item)
    }

    /// The capability slots that the process uses.
    fn used(&self, process: ObjectRef) -> u64 {
        self.usage(process, QuotaItem::CapabilitySlots).ordinary
    }

    /// The state through the copies and the changed counts.
    fn state(&self) -> State {
        let mut slots = Vec::new();
        let mut counts = Vec::new();
        for (pool, _) in POOLS {
            for index in 0.. {
                let Some(slot) = self.slot(pool, index) else {
                    break;
                };
                slots.push(slot);
                let changes = &self.tables.changes;
                let changes = &changes.items[..changes.len];
                let named = |change: &&Change| change.pool == pool && change.slot == index;
                let changed = changes.iter().find(named).map(|change| change.count);
                let stored = self.table.capability_count(pool, index);
                counts.push(changed.or(stored).expect("a slot of the pool"));
            }
        }
        let table = self.tables.slots;
        let entries = self.table.entries().len() as u32;
        let mut other = WriteSet::empty();
        other.stage(&self.table, WriteKey::Kernel).expect("room");
        let kernel = self.buffer.record(WriteKey::Kernel);
        State {
            entries: (0..entries)
                .map(|index| self.entry(index / table, index % table))
                .collect(),
            slots,
            counts,
            pools: POOLS.map(|(pool, _)| self.table.counts(pool)).to_vec(),
            kernel: kernel.or_else(|| other.record(WriteKey::Kernel)),
        }
    }

    /// Checks that the call is refused with the error and that it changes no
    /// entry, count, slot or quota record, on the copies of the write set in
    /// progress as in the tables.
    fn refuses<T: core::fmt::Debug + PartialEq>(
        &mut self,
        error: CapabilityError,
        call: impl FnOnce(&mut Bench<'a>) -> Result<T, CapabilityError>,
    ) {
        let before = self.state();
        assert_eq!(call(self), Err(error));
        assert_eq!(self.state(), before, "{error:?}");
    }

    /// Checks that the write set of the calls releases the endpoint of the
    /// owner, its only one, exactly once: the slot is free at its next
    /// generation with the count 0, and the pool, the audit counter and the
    /// owner each change by one.
    fn releases(
        &mut self,
        owner: ObjectRef,
        endpoint: ObjectRef,
        calls: impl FnOnce(&mut Bench<'a>) -> Result<(), CapabilityError>,
    ) {
        let (pool, item) = (Pool::Endpoint, QuotaItem::Endpoints);
        let audit = self.audit.pools[2].released;
        let (free, used) = (self.table.counts(pool).free, self.usage(owner, item));
        assert_eq!((audit, used.ordinary), (0, 1));
        assert_eq!(self.write(calls), Ok(()));
        let slot = self.slot(pool, endpoint.slot).expect("a slot");
        let generation = endpoint.generation + 1;
        assert_eq!((slot.state, slot.generation), (SlotState::Free, generation));
        assert_eq!(self.table.capability_count(pool, endpoint.slot), Some(0));
        assert_eq!(self.table.counts(pool).free, free + 1);
        assert_eq!(self.audit.pools[2].released, 1);
        assert_eq!(self.usage(owner, item).ordinary, 0);
        let gone = self.count(endpoint);
        assert_eq!(gone, Err(CapabilityError::StaleReference));
    }

    /// Checks that every use of a handle of the holder is refused with the
    /// error and changes nothing: a lookup, a derivation, a copy, a close and
    /// a reservation of either mode in the table of `other`. The last slot of
    /// both tables is empty.
    fn hides(
        &mut self,
        error: CapabilityError,
        holder: ObjectRef,
        handle: Handle,
        other: ObjectRef,
    ) {
        let entry = self.entry(holder.slot, (handle.0 % 65_536) as u32);
        let last = self.tables.slots as u64 - 1;
        self.refuses(error, |t| t.lookup(holder, handle, entry.kind, Rights(1)));
        self.refuses(error, |t| t.derive(holder, handle, 1, last, 0));
        self.refuses(error, |t| t.copy(holder, handle, last));
        self.refuses(error, |t| t.close(holder, handle));
        for mode in [TransferMode::Copy, TransferMode::Move] {
            self.refuses(error, |t| t.reserve(holder, handle, 1, mode, (other, last)));
        }
    }
}

/// The handle of a slot at a generation, by the format of the contract.
fn handle(slot: u64, generation: u64) -> Handle {
    Handle(generation * 65_536 + slot)
}

/// An entry that holds no capability: its state and generations, and every
/// other field none or 0.
fn blank(state: EntryState, generation: u64, epoch: u64) -> Entry {
    let object = ObjectRef {
        pool: 0,
        slot: 0,
        generation: 0,
    };
    Entry {
        state,
        generation,
        epoch,
        kind: ObjectKind::Process,
        rights: Rights(0),
        revocation: RevocationMark::Clear,
        object,
        badge: 0,
        moving: EntryRef::NONE,
        path: [EntryRef::NONE; 16],
        previous: EntryRef::NONE,
        next: EntryRef::NONE,
        first_child: EntryRef::NONE,
        last_child: EntryRef::NONE,
    }
}

/// The reference of the entry that a handle of the process names.
fn reference(process: ObjectRef, handle: Handle) -> EntryRef {
    EntryRef {
        process: process.slot,
        epoch: process.generation,
        slot: (handle.0 % 65_536) as u16,
        generation: handle.0 / 65_536,
    }
}

/// An entry whose fields all differ from those of a cleared entry and, but
/// for the bytes, from each other.
fn filled() -> Entry {
    let reference = |n: u32| EntryRef {
        process: n,
        epoch: 0x100 + n as u64,
        slot: 0x200 + n as u16,
        generation: 0x300 + n as u64,
    };
    let mut path = [EntryRef::NONE; MAX_DEPTH];
    for (index, ancestor) in path.iter_mut().enumerate() {
        *ancestor = reference(16 + index as u32);
    }
    Entry {
        state: EntryState::ReservedMove,
        generation: GENERATION_MAX,
        epoch: u64::MAX,
        kind: ObjectKind::Notification,
        rights: Rights(13),
        revocation: RevocationMark::Removing,
        object: ObjectRef {
            pool: 4,
            slot: u32::MAX,
            generation: 6,
        },
        badge: 7,
        moving: reference(8),
        path,
        previous: reference(9),
        next: reference(10),
        first_child: reference(11),
        last_child: reference(12),
    }
}

#[test]
fn the_words_of_an_entry_hold_its_fields_in_the_layout_of_c() {
    let entry = filled();
    let stored = entry::encode(&entry);
    assert_eq!(entry::decode(&stored), entry);
    let fresh = entry::cleared(EntryState::Empty, 1, 0);
    assert_eq!(entry::decode(&entry::encode(&fresh)), fresh);
    let zeroed = CapabilityEntry { words: [0; 92] };
    let expected = entry::cleared(EntryState::Empty, 0, 0);
    assert_eq!(entry::decode(&zeroed), expected);
    // Each field at its place: the word and the bit of its offset.
    let word = |offset: usize| stored.words[offset / 8] >> (8 * (offset % 8));
    let reference = |offset: usize| EntryRef {
        process: word(offset + offset_of!(EntryRef, process)) as u32,
        epoch: word(offset + offset_of!(EntryRef, epoch)),
        slot: word(offset + offset_of!(EntryRef, slot)) as u16,
        generation: word(offset + offset_of!(EntryRef, generation)),
    };
    assert_eq!(word(offset_of!(Entry, state)) as u8, 3);
    assert_eq!(word(offset_of!(Entry, generation)), entry.generation);
    assert_eq!(word(offset_of!(Entry, epoch)), entry.epoch);
    assert_eq!(word(offset_of!(Entry, kind)) as u8, 4);
    assert_eq!(word(offset_of!(Entry, rights)) as u8, 13);
    assert_eq!(word(offset_of!(Entry, revocation)) as u8, 1);
    let object = offset_of!(Entry, object);
    assert_eq!(word(object), 4);
    assert_eq!(word(object + 8) as u32, u32::MAX);
    assert_eq!(word(object + 16), 6);
    assert_eq!(word(offset_of!(Entry, badge)), 7);
    assert_eq!(reference(offset_of!(Entry, moving)), entry.moving);
    for (index, ancestor) in entry.path.iter().enumerate() {
        let offset = offset_of!(Entry, path) + index * size_of::<EntryRef>();
        assert_eq!(reference(offset), *ancestor);
    }
    assert_eq!(reference(offset_of!(Entry, previous)), entry.previous);
    assert_eq!(reference(offset_of!(Entry, next)), entry.next);
    assert_eq!(reference(offset_of!(Entry, first_child)), entry.first_child);
    assert_eq!(reference(offset_of!(Entry, last_child)), entry.last_child);
}
