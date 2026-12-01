//! The host tests of the object table.
//!
//! Feature: krepi.kernel.object-table
//!
//! The expected values come from the contract, never from an earlier run.
//! This module is also the only place that can arm a fault-injection point.

extern crate std;

use super::*;

impl FaultPoint {
    /// An armed fault-injection point, at which `WriteSet::commit` stops the
    /// write phase. Only this test module defines it.
    pub(crate) fn armed() -> FaultPoint {
        FaultPoint { armed: true }
    }
}

/// The bytes of the object part of a record with the twelve fields in
/// their order.
fn record(fields: [u32; 12]) -> [u8; RECORD_BYTES] {
    let mut bytes = [0; RECORD_BYTES];
    for (index, field) in fields.iter().enumerate() {
        bytes[index * 4..index * 4 + 4].copy_from_slice(&field.to_le_bytes());
    }
    bytes
}

/// An empty buffer.
fn buffer() -> WriteSet {
    WriteSet {
        keys: [WriteKey::Kernel; WRITE_SET_CAPACITY],
        copies: [WriteCopy::None; WRITE_SET_CAPACITY],
        len: 0,
    }
}

#[test]
fn item_sizes_hold_their_types() {
    use core::mem::size_of;
    assert!(size_of::<ProcessSlot>() as u64 <= PROCESS_SLOT_BYTES);
    assert!(size_of::<ObjectSlot>() as u64 <= THREAD_SLOT_BYTES);
    assert!(size_of::<WriteSet>() as u64 <= WRITE_SET_BYTES);
}

#[test]
fn a_pair_commits_only_without_an_injected_fault() {
    let bytes = record([2, 2, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0]);
    let capacities = validate_capacities(&bytes, u64::MAX, 32, 1, 0).unwrap();
    let mut processes = [FRESH_PROCESS; 2];
    let mut threads = [FRESH_OBJECT; 2];
    let mut endpoints = [FRESH_OBJECT; 1];
    let mut notifications = [FRESH_OBJECT; 1];
    let mut grants = [FRESH_OBJECT; 1];
    let storage = Storage {
        processes: &mut processes,
        threads: &mut threads,
        endpoints: &mut endpoints,
        notifications: &mut notifications,
        device_grants: &mut grants,
    };
    let mut table = ObjectTable::new(capacities, 1, storage).unwrap();
    let mut audit = Audit {
        pools: [AuditCounts {
            occupied: 0,
            released: 0,
        }; POOLS],
    };
    let mut set = buffer();
    for point in [FaultPoint::armed(), FaultPoint::NONE] {
        let process = table.choose(1, AllocClass::Ordinary).unwrap();
        let thread = table.choose(2, AllocClass::Ordinary).unwrap();
        for key in [
            WriteKey::Slot(Pool::Process, process),
            WriteKey::Counts(Pool::Process),
            WriteKey::Slot(Pool::Thread, thread),
            WriteKey::Counts(Pool::Thread),
        ] {
            set.stage(&mut table, key).unwrap();
        }
        table.occupy(&mut set, 1, process, Owner::Kernel).unwrap();
        table.occupy(&mut set, 2, thread, Owner::Kernel).unwrap();
        let result = set.commit(&mut table, &mut audit, point);
        assert_eq!(result.is_err(), point == FaultPoint::armed());
    }
    assert_eq!(
        table.counts(Pool::Process),
        Counts {
            free: 1,
            allocated: 1,
            retired: 0
        }
    );
    assert_eq!(audit.pools[pool_index(Pool::Thread)].occupied, 1);
}
