//! The host tests of the object table: the capacity record and its checks,
//! the allocations and the root's starting limits, the free pages of the
//! page ownership table as the boot carves the storage, generations and the
//! retirement of slots, the quota entries with Conservation over a tree of
//! processes, the write-set transactions with their fault-injection points,
//! the errors that change nothing, the process pool filled and emptied, the
//! frozen vectors of the contract and the examples of the feature document.
//!
//! Feature: krepi.kernel.object-table
//!
//! The expected values come from the contract, its frozen vectors and
//! independent models, never from an earlier run. This module is also the
//! only place that can arm a fault-injection point, and the only code that
//! writes the private fields of a slot, as a test sets a generation or a
//! capacity that no entry reaches.

extern crate std;

use super::*;
use std::vec::Vec;

mod boot;
mod capacities;
mod drt;
mod entries;
mod errors;
mod examples;
mod generations;
mod kernel;
mod quotas;
mod results;
mod rounds;
mod transactions;

impl FaultPoint {
    /// An armed fault-injection point, at which `WriteSet::commit` stops the
    /// write phase. Only this test module defines it.
    pub(crate) fn armed() -> FaultPoint {
        FaultPoint { armed: true }
    }
}

impl WriteSet {
    /// An empty buffer, for the tests of the modules whose entries stage
    /// their items in a buffer. Only this test module defines it.
    pub(crate) fn empty() -> WriteSet {
        buffer()
    }
}

impl ObjectSlot {
    /// A slot of a carved pool as unwritten storage holds it, for the tests
    /// of the modules that build a table. Only this test module defines it.
    pub(crate) const UNWRITTEN: ObjectSlot = STALE_OBJECT;
}

impl ProcessSlot {
    /// A slot of the process pool as unwritten storage holds it, for the
    /// tests of the modules that build a table. Only this test module
    /// defines it.
    pub(crate) const UNWRITTEN: ProcessSlot = STALE_PROCESS;
}

/// The names of the twelve fields of the object part of a capacity record,
/// in their order.
const FIELDS: [&str; 12] = [
    "processes",
    "threads",
    "endpoints",
    "notifications",
    "device_grants",
    "capability_slots",
    "vm_regions",
    "reserved_processes",
    "reserved_threads",
    "reserved_endpoints",
    "reserved_notifications",
    "reserved_device_grants",
];

/// The pages of the segment of one process in the table pool in the tests, the
/// value of the tests of the specification. The boards pass `SEGMENT_PAGES`.
const TABLE_POOL: u64 = 32;

/// The fields of the default record of the QEMU virt board: 64 processes,
/// 256 threads, endpoints, notifications and capability slots, 32 device
/// grants, 64 VM regions and a control reserve of one process and one
/// thread. The host tests of the board crates of QEMU virt and of the
/// Raspberry Pi 5, whose default records take these values, hold their
/// `DEFAULT_CAPACITIES` equal to them, which they read from this line.
const QEMU_VIRT_DEFAULTS: [u32; 12] = [64, 256, 256, 256, 32, 256, 64, 1, 1, 0, 0, 0];

/// The fields of a record in the notation of the vectors: every capacity 1,
/// every reserve 0, and the fields that `set` names.
fn fields(set: &[(&str, u32)]) -> [u32; 12] {
    let mut fields = [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0];
    for (name, value) in set {
        let index = FIELDS.iter().position(|field| field == name);
        fields[index.expect("a field of the record")] = *value;
    }
    fields
}

/// The 48 bytes of the object part of a record, its fields little-endian in
/// their order.
fn record(fields: [u32; 12]) -> [u8; RECORD_BYTES] {
    let mut bytes = [0; RECORD_BYTES];
    for (index, field) in fields.iter().enumerate() {
        bytes[index * 4..index * 4 + 4].copy_from_slice(&field.to_le_bytes());
    }
    bytes
}

/// The capacities of a record that passes checks 2 to 4, with every page
/// free, the table pool of the tests and one CPU.
fn caps(fields: [u32; 12]) -> Capacities {
    validate_capacities(&record(fields), u64::MAX, TABLE_POOL, 1, 0).expect("a valid record")
}

/// A slot of the process pool as storage that `ObjectTable::new` has not
/// written holds it in these tests: retired at generation 7 with a record
/// that counts a usage, so that a test sees every slot that `new` writes.
const STALE_PROCESS: ProcessSlot = ProcessSlot {
    state: SlotState::Retired,
    generation: 7,
    record: QuotaRecord {
        items: [ItemQuota {
            limit: 3,
            ordinary: 2,
            control: 1,
        }; ITEMS],
    },
    capabilities: 9,
};

/// A slot of another carved pool as unwritten storage holds it in these
/// tests.
const STALE_OBJECT: ObjectSlot = ObjectSlot {
    state: SlotState::Retired,
    generation: 7,
    capabilities: 9,
};

/// An entry of a capability table as unwritten storage holds it in these
/// tests, so that a test sees that `ObjectTable::new` writes none.
const STALE_ENTRY: CapabilityEntry = CapabilityEntry {
    words: [7; ENTRY_WORDS],
};

/// The storage of the five carved pools and of the capability tables of a
/// test, owned by the test.
struct Store {
    /// The slots of the process pool.
    processes: Vec<ProcessSlot>,
    /// The slots of the thread pool.
    threads: Vec<ObjectSlot>,
    /// The slots of the endpoint pool.
    endpoints: Vec<ObjectSlot>,
    /// The slots of the notification pool.
    notifications: Vec<ObjectSlot>,
    /// The slots of the device-grant pool.
    grants: Vec<ObjectSlot>,
    /// The entries of the capability tables.
    entries: Vec<CapabilityEntry>,
}

impl Store {
    /// The storage of the capacities, each pool exactly its capacity, and
    /// `capability_slots` entries for each process slot.
    fn of(capacities: &Capacities) -> Store {
        let mut store = Store::sized([
            capacities.processes as usize,
            capacities.threads as usize,
            capacities.endpoints as usize,
            capacities.notifications as usize,
            capacities.device_grants as usize,
        ]);
        let entries = capacities.processes as usize * capacities.capability_slots as usize;
        store.entries = std::vec![STALE_ENTRY; entries];
        store
    }

    /// The storage of the given numbers of slots, in the order of the
    /// carved pools.
    fn sized(lengths: [usize; 5]) -> Store {
        Store {
            processes: std::vec![STALE_PROCESS; lengths[0]],
            threads: std::vec![STALE_OBJECT; lengths[1]],
            endpoints: std::vec![STALE_OBJECT; lengths[2]],
            notifications: std::vec![STALE_OBJECT; lengths[3]],
            grants: std::vec![STALE_OBJECT; lengths[4]],
            entries: Vec::new(),
        }
    }

    /// The slices of the storage.
    fn storage(&mut self) -> Storage<'_> {
        Storage {
            processes: &mut self.processes,
            threads: &mut self.threads,
            endpoints: &mut self.endpoints,
            notifications: &mut self.notifications,
            device_grants: &mut self.grants,
            capability_tables: &mut self.entries,
        }
    }

    /// `ObjectTable::new` of the capacities on this storage at the first
    /// pool number.
    fn table(&mut self, capacities: Capacities, first: u64) -> ObjectTable<'_> {
        ObjectTable::new(capacities, first, self.storage()).expect("a table")
    }
}

/// An empty buffer, as zeroed storage holds one.
fn buffer() -> WriteSet {
    WriteSet {
        keys: [WriteKey::Kernel; WRITE_SET_CAPACITY],
        copies: [WriteCopy::None; WRITE_SET_CAPACITY],
        len: 0,
    }
}

/// Audit counters at 0.
fn audit() -> Audit {
    Audit {
        pools: [AuditCounts {
            occupied: 0,
            released: 0,
        }; POOLS],
    }
}

/// Every field of a table, for a comparison field by field.
#[derive(Debug, PartialEq)]
struct Snapshot {
    /// The capacities.
    capacities: Capacities,
    /// The first pool number.
    first: u64,
    /// The process pool.
    processes: Vec<ProcessSlot>,
    /// The other carved pools, in their order.
    objects: [Vec<ObjectSlot>; 4],
    /// The entries of the capability tables.
    capability_tables: Vec<CapabilityEntry>,
    /// The slot of the device directory.
    directory: ObjectSlot,
    /// The counts of the six pools.
    counts: [Counts; POOLS],
    /// The record of the kernel domain.
    kernel: QuotaRecord,
}

/// Every field of the table.
fn snapshot(table: &ObjectTable<'_>) -> Snapshot {
    Snapshot {
        capacities: table.capacities,
        first: table.first,
        processes: table.processes.to_vec(),
        objects: [
            table.threads.to_vec(),
            table.endpoints.to_vec(),
            table.notifications.to_vec(),
            table.device_grants.to_vec(),
        ],
        capability_tables: table.capability_tables.to_vec(),
        directory: table.directory,
        counts: table.counts,
        kernel: table.kernel,
    }
}

/// Every field of a buffer: its keys, its copies and its length.
fn contents(set: &WriteSet) -> (Vec<WriteKey>, Vec<WriteCopy>, usize) {
    (set.keys.to_vec(), set.copies.to_vec(), set.len)
}

/// The keys that the buffer holds, in their order.
fn keys(set: &WriteSet) -> Vec<WriteKey> {
    set.keys[..set.len].to_vec()
}

/// The reference `<pool>:<slot>:<generation>`.
fn reference(pool: u64, slot: u32, generation: u64) -> ObjectRef {
    ObjectRef {
        pool,
        slot,
        generation,
    }
}

/// Whether the counts of each pool add up to its capacity.
fn conserved(table: &ObjectTable<'_>) -> bool {
    let capacities = [
        table.capacities.processes as u64,
        table.capacities.threads as u64,
        table.capacities.endpoints as u64,
        table.capacities.notifications as u64,
        1,
        table.capacities.device_grants as u64,
    ];
    (0..POOLS).all(|pool| {
        let counts = table.counts[pool];
        counts.free + counts.allocated + counts.retired == capacities[pool]
    })
}

#[test]
fn item_sizes_hold_their_types() {
    use core::mem::size_of;
    assert!(size_of::<ProcessSlot>() as u64 <= PROCESS_SLOT_BYTES);
    for bytes in [
        THREAD_SLOT_BYTES,
        ENDPOINT_SLOT_BYTES,
        NOTIFICATION_SLOT_BYTES,
        DEVICE_GRANT_SLOT_BYTES,
    ] {
        assert!(size_of::<ObjectSlot>() as u64 <= bytes);
    }
    assert_eq!(size_of::<CapabilityEntry>() as u64, CAPABILITY_ENTRY_BYTES);
    assert_eq!(size_of::<WriteSet>() as u64, WRITE_SET_BYTES);
}
