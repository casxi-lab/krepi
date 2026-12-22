//! The capability tables and the counts of capabilities: `ObjectTable::new`,
//! an entry replaced in the buffer and written back, the copies of a slot
//! and of a quota record read and replaced in the buffer, the counts in
//! place, and the size of an entry from the fields of the contract.
//!
//! Feature: krepi.kernel.object-table

use super::*;

/// An entry other than [`STALE_ENTRY`].
const FIVE: CapabilityEntry = CapabilityEntry {
    words: [5; ENTRY_WORDS],
};

/// 4 processes with tables of 16 entries, 4 slots of every other pool but
/// one device grant, on storage that `ObjectTable::new` has not written.
fn carved() -> (Store, Capacities) {
    let capacities = caps([4, 4, 4, 4, 1, 16, 1, 1, 1, 0, 0, 0]);
    (Store::of(&capacities), capacities)
}

#[test]
fn new_takes_the_entries_as_they_are() {
    let (mut store, capacities) = carved();
    let table = store.table(capacities, 1);
    assert!(table.capability_tables.iter().all(|e| *e == STALE_ENTRY));
    assert_eq!(table.entry(3, 15), Some(STALE_ENTRY));
    assert_eq!((capacities.processes(), table.entries().len()), (4, 4 * 16));
    assert_eq!((table.entry(4, 0), table.entry(0, 16)), (None, None));
    // The number of the entries is the capabilities component's to check.
    let (mut short, _) = carved();
    short.entries.truncate(1);
    let table = short.table(capacities, 1);
    assert_eq!(table.entry(0, 0), Some(STALE_ENTRY));
    assert_eq!(table.entry(0, 1), None);
}

#[test]
fn an_entry_is_replaced_in_the_buffer_and_written_back() {
    let (mut store, capacities) = carved();
    let mut table = store.table(capacities, 1);
    // A count that the write-back must leave as it is.
    table.set_capability_count(Pool::Process, 1, 7);
    let (mut set, mut counters) = (buffer(), audit());
    let refused = Err(ObjectError::InvalidState);
    assert_eq!(set.set_entry(1, 2, FIVE), refused);
    set.stage(&table, WriteKey::Entry(1, 2)).expect("room");
    set.stage(&table, WriteKey::Entry(4, 0)).expect("room");
    assert_eq!(set.entry(1, 2), Some(STALE_ENTRY));
    assert_eq!(set.entry(4, 0), None);
    assert_eq!(set.set_entry(4, 0, FIVE), refused);
    let before = snapshot(&table);
    assert_eq!(set.set_entry(1, 2, FIVE), Ok(()));
    assert_eq!(set.entry(1, 2), Some(FIVE));
    assert_eq!(snapshot(&table), before);
    let none = FaultPoint::NONE;
    set.commit(&mut table, &mut counters, none).unwrap();
    let mut after = snapshot(&table);
    after.capability_tables[16 + 2] = STALE_ENTRY;
    assert_eq!((after, counters), (before, audit()));
    assert_eq!(table.entry(1, 2), Some(FIVE));
    assert_eq!(table.entries()[16 + 2], FIVE);
}

#[test]
fn the_copies_of_slots_and_records_are_read_and_replaced() {
    let (mut store, capacities) = carved();
    let mut table = store.table(capacities, 1);
    let (mut set, mut counters) = (buffer(), audit());
    let refused = Err(ObjectError::InvalidState);
    let key = WriteKey::Slot(Pool::Process, 1);
    let charged = QuotaRecord {
        items: [ItemQuota {
            limit: 3,
            ordinary: 2,
            control: 1,
        }; ITEMS],
    };
    // The buffer holds no copy yet, whatever the table holds.
    assert_eq!((set.slot(Pool::Process, 1), set.record(key)), (None, None));
    assert_eq!(set.set_record(key, charged), refused);
    let without = [
        WriteKey::Counts(Pool::Process),
        WriteKey::Entry(1, 2),
        WriteKey::Other(9),
        WriteKey::Slot(Pool::Process, 4),
    ];
    for staged in [key, WriteKey::Kernel].into_iter().chain(without) {
        set.stage(&table, staged).expect("room");
    }
    for staged in without {
        let before = contents(&set);
        assert_eq!(set.record(staged), None);
        assert_eq!(set.set_record(staged, charged), refused);
        assert_eq!(contents(&set), before);
    }
    assert_eq!(set.slot(Pool::Process, 4), None);
    assert_eq!(set.slot(Pool::Thread, 1), None);
    let free = Slot {
        state: SlotState::Free,
        generation: 1,
        record: NO_USAGE,
    };
    assert_eq!(set.slot(Pool::Process, 1), Some(free));
    let before = snapshot(&table);
    for staged in [key, WriteKey::Kernel] {
        assert_eq!(set.record(staged), Some(NO_USAGE));
        assert_eq!(set.set_record(staged, charged), Ok(()));
        assert_eq!(set.record(staged), Some(charged));
    }
    let replaced = Slot {
        record: charged,
        ..free
    };
    assert_eq!(set.slot(Pool::Process, 1), Some(replaced));
    assert_eq!(snapshot(&table), before);
    // The slot of another pool keeps no record, so its write-back drops one.
    let thread = WriteKey::Slot(Pool::Thread, 1);
    set.stage(&table, thread).expect("room");
    assert_eq!(set.set_record(thread, charged), Ok(()));
    assert_eq!(set.record(thread), Some(charged));
    let none = FaultPoint::NONE;
    set.commit(&mut table, &mut counters, none).unwrap();
    let mut after = snapshot(&table);
    after.processes[1].record = NO_USAGE;
    after.kernel = NO_USAGE;
    assert_eq!((after, counters), (before, audit()));
    assert_eq!(
        (table.kernel, table.processes[1].record),
        (charged, charged)
    );
}

#[test]
fn counts_of_capabilities_are_read_and_written_in_place() {
    let (mut store, capacities) = carved();
    let mut table = store.table(capacities, 1);
    let pools = [
        (Pool::Process, 4),
        (Pool::Thread, 4),
        (Pool::Endpoint, 4),
        (Pool::Notification, 4),
        (Pool::DeviceDirectory, 1),
        (Pool::DeviceGrant, 1),
    ];
    for (pool, end) in pools {
        assert_eq!(table.capability_count(pool, end - 1), Some(0));
        assert_eq!(table.capability_count(pool, end), None);
        let before = snapshot(&table);
        table.set_capability_count(pool, end, 9);
        assert_eq!(snapshot(&table), before);
        table.set_capability_count(pool, end - 1, 5);
        assert_eq!(table.capability_count(pool, end - 1), Some(5));
    }
}

/// An entry reference of the capabilities contract in the layout of C: a
/// process slot, its generation, a table slot and its generation.
#[allow(dead_code)]
#[repr(C)]
struct EntryRef(u32, u64, u16, u64);

/// The fields of an entry of the capabilities contract before `object`, in
/// the layout of C: state, generation, epoch, kind, rights and revocation.
#[allow(dead_code)]
#[repr(C)]
struct Head(u8, u64, u64, u8, u8, u8);

/// An entry of the capabilities contract in the layout of C: the head,
/// object, badge, then moving, the 16 of path, previous, next, and first
/// and last child, the entry references.
#[allow(dead_code)]
#[repr(C)]
struct Model(Head, ObjectRef, u64, [EntryRef; 21]);

#[test]
fn an_entry_holds_the_fields_of_the_contract() {
    assert_eq!(core::mem::size_of::<EntryRef>(), 32);
    assert_eq!(core::mem::size_of::<Model>() as u64, CAPABILITY_ENTRY_BYTES);
}
