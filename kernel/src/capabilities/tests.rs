//! The host tests of the capability tables: the words of an entry against
//! the layout of its fields, and a run of the entries over one table, from
//! the first capability of an endpoint that the same write set allocates to
//! the release of the endpoint at its last capability.
//!
//! Feature: krepi.kernel.capabilities

extern crate std;

use super::*;
use crate::objects::{
    AllocClass, Audit, AuditCounts, FaultPoint, Limits, ObjectOwner, ObjectSlot, ProcessSlot,
    QuotaItem, Storage, validate_capacities,
};
use core::mem::offset_of;
use std::vec::Vec;

/// The capacities of the tests: 3 processes with tables of 24 slots, 3
/// threads, 2 endpoints, one notification and one device grant.
fn capacities() -> Capacities {
    let fields: [u32; 12] = [3, 3, 2, 1, 1, 24, 1, 0, 0, 0, 0, 0];
    let bytes: Vec<u8> = fields.iter().flat_map(|f| f.to_le_bytes()).collect();
    validate_capacities(&bytes, 1 << 30, 1, 1, 0).expect("a valid record")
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

/// Commits the buffer and writes the counts, as a composer does.
fn commit(tables: &mut Tables, table: &mut ObjectTable<'_>, buffer: &mut WriteSet) {
    let mut audit = Audit {
        pools: [AuditCounts {
            occupied: 0,
            released: 0,
        }; 6],
    };
    let committed = buffer.commit(table, &mut audit, FaultPoint::NONE);
    assert_eq!(committed, Ok(()));
    tables.write_counts(table);
}

/// The ordinary usage of an item in the record of a live process.
fn usage(table: &ObjectTable<'_>, process: ObjectRef, item: QuotaItem) -> u64 {
    let slot = table.resolve(process, ObjectKind::Process).expect("live");
    slot.record.usage(item).ordinary
}

#[test]
fn an_endpoint_lives_from_its_first_to_its_last_capability() {
    let capacities = capacities();
    let blank = CapabilityEntry { words: [7; 92] };
    let mut entries = std::vec![blank; 3 * 24];
    let refused = Tables::new(capacities, &mut entries[1..]);
    assert_eq!(refused.err(), Some(CapabilityError::InvalidConfiguration));
    assert!(entries.iter().all(|entry| *entry == blank));
    let mut tables = Tables::new(capacities, &mut entries).expect("the tables");
    let mut processes = [ProcessSlot::UNWRITTEN; 3];
    let mut threads = [ObjectSlot::UNWRITTEN; 3];
    let mut endpoints = [ObjectSlot::UNWRITTEN; 2];
    let mut notifications = [ObjectSlot::UNWRITTEN; 1];
    let mut device_grants = [ObjectSlot::UNWRITTEN; 1];
    let storage = Storage {
        processes: &mut processes,
        threads: &mut threads,
        endpoints: &mut endpoints,
        notifications: &mut notifications,
        device_grants: &mut device_grants,
        capability_tables: &mut entries,
    };
    let mut table = ObjectTable::new(capacities, 1, storage).expect("a table");
    let mut buffer = WriteSet::empty();

    // One write set allocates a process and an endpoint of it and installs
    // the first capability of the endpoint.
    let own = WriteKey::Slot(Pool::Process, 0);
    let slot = WriteKey::Slot(Pool::Endpoint, 1);
    for key in [
        own,
        WriteKey::Counts(Pool::Process),
        slot,
        WriteKey::Counts(Pool::Endpoint),
    ] {
        buffer.stage(&table, key).expect("room");
    }
    let process = table.occupy(&mut buffer, 1, 0, ObjectOwner::Kernel);
    let process = process.expect("a free slot");
    let mut record = buffer.record(own).expect("a copy");
    let limits = Limits {
        child_processes: 1,
        endpoints: 1,
        notifications: 1,
        committed_pages: 1,
        loaded_pages: 1,
    };
    record.start_root(limits).expect("a starting record");
    let charged = record.charge(QuotaItem::Endpoints, 1, AllocClass::Ordinary);
    assert_eq!(charged, Ok(()));
    buffer.set_record(own, record).expect("a copy");
    let owner = ObjectOwner::Process(process);
    let endpoint = table.occupy(&mut buffer, 3, 1, owner);
    let endpoint = endpoint.expect("a free slot");
    let kind = ObjectKind::Endpoint;
    let root = tables.install(&table, &mut buffer, process, 2, kind, endpoint, 15, 0);
    assert_eq!(root, Ok(Handle((1 << 16) | 2)));
    commit(&mut tables, &mut table, &mut buffer);
    let slots = QuotaItem::CapabilitySlots;
    assert_eq!(tables.count(&table, endpoint), Ok(1));
    assert_eq!(usage(&table, process, slots), 1);

    // A child with a badge, which lacks RECEIVE and so refuses it.
    let root = Handle((1 << 16) | 2);
    let child = tables.derive(&table, &mut buffer, process, root, 5, 3, 9);
    let child = child.expect("a child");
    commit(&mut tables, &mut table, &mut buffer);
    let more = tables.derive(&table, &mut buffer, process, child, 7, 4, 0);
    assert_eq!(more, Err(CapabilityError::PermissionDenied));
    buffer.discard();
    tables.drop_counts();

    // A chain below it down to the bound of depth.
    let mut last = child;
    for slot in 4..19 {
        let next = tables.copy(&table, &mut buffer, process, last, slot);
        last = next.expect("a copy");
        commit(&mut tables, &mut table, &mut buffer);
    }
    let deeper = tables.copy(&table, &mut buffer, process, last, 20);
    assert_eq!(deeper, Err(CapabilityError::DepthExceeded));
    buffer.discard();
    tables.drop_counts();
    assert_eq!(tables.count(&table, endpoint), Ok(17));
    assert_eq!(usage(&table, process, slots), 17);
    let found = tables.lookup(&table, process, last, kind, Rights::SEND);
    let found = found.expect("the last copy");
    assert_eq!((found.object, found.badge), (endpoint, 9));

    // The chain is closed from its root on, and the last close releases the
    // endpoint and credits its owner.
    let below = (4..19).map(|slot| Handle((1 << 16) | slot));
    for handle in [root, child].into_iter().chain(below) {
        assert!(table.resolve(endpoint, kind).is_ok());
        assert_eq!(usage(&table, process, QuotaItem::Endpoints), 1);
        let closed = tables.close(&table, &mut buffer, process, handle);
        assert_eq!(closed, Ok(()));
        commit(&mut tables, &mut table, &mut buffer);
        let gone = tables.lookup(&table, process, handle, kind, Rights::SEND);
        assert_eq!(gone, Err(CapabilityError::NoCapability));
    }
    let stale = Err(CapabilityError::StaleReference);
    assert_eq!(tables.count(&table, endpoint), stale);
    assert_eq!(usage(&table, process, QuotaItem::Endpoints), 0);
    assert_eq!(usage(&table, process, slots), 0);
    assert_eq!(table.counts(Pool::Endpoint).free, 2);
}
