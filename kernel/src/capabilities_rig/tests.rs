//! The host tests of the module `capabilities_rig`: the processes that the
//! ordinary range of the pool holds, each with the capability to itself; the
//! revocation of a chain call by call; and the refused calls, which leave
//! nothing in the write set of the CPU.
//!
//! Feature: krepi.kernel.capabilities
//!
//! The expected values come from the contracts of the objects and
//! capabilities components. The storage of each table is leaked, so that the
//! table lives as long as the test.

extern crate std;

use super::*;
use crate::objects::{
    AuditCounts, CapabilityEntry, ObjectError, ObjectSlot, ProcessSlot, QuotaItem, SlotState,
    Storage, validate_capacities,
};
use std::boxed::Box;

/// The number of the process pool.
const POOL: u64 = 1;

/// The state of a CPU as the test image holds it: the capability tables, the
/// object table and the buffers.
type Cpu = (Tables, ObjectTable<'static>, Buffers);

/// The state of a CPU on tables of three processes, one of them reserved,
/// with 12 capability slots each.
fn cpu() -> Cpu {
    let fields: [u32; 12] = [3, 3, 1, 1, 1, 12, 1, 1, 0, 0, 0, 0];
    let bytes: std::vec::Vec<u8> = fields.iter().flat_map(|f| f.to_le_bytes()).collect();
    let capacities = validate_capacities(&bytes, u64::MAX, 1, 1, 0).expect("the record");
    let object = || Box::leak(Box::new([ObjectSlot::UNWRITTEN]));
    let entries = Box::leak(Box::new([CapabilityEntry { words: [7; 92] }; 36]));
    let tables = Tables::new(capacities, entries).expect("the tables");
    let storage = Storage {
        processes: Box::leak(Box::new([ProcessSlot::UNWRITTEN; 3])),
        threads: Box::leak(Box::new([ObjectSlot::UNWRITTEN; 3])),
        endpoints: object(),
        notifications: object(),
        device_grants: object(),
        capability_tables: entries,
    };
    let zero = AuditCounts {
        occupied: 0,
        released: 0,
    };
    let buffers = Buffers {
        buffer: WriteSet::empty(),
        audit: Audit { pools: [zero; 6] },
    };
    let table = ObjectTable::new(capacities, POOL, storage).expect("the table");
    (tables, table, buffers)
}

/// The handle of a slot at a generation.
fn handle(slot: u64, generation: u64) -> u64 {
    generation * 65_536 + slot
}

/// The capabilities to the process, and the slots of its table in use.
fn uses(tables: &Tables, table: &ObjectTable<'_>, process: Process) -> (u64, u64) {
    let process = reference(process);
    let count = tables.count(table, process).expect("a count");
    let slot = table.resolve(process, ObjectKind::Process);
    let used = slot
        .expect("a slot")
        .record
        .usage(QuotaItem::CapabilitySlots);
    (count, used.ordinary)
}

#[test]
fn a_root_holds_every_right_to_itself_until_the_ordinary_range_is_full() {
    let (mut tables, mut table, mut buffers) = cpu();
    let (t, o, b) = (&mut tables, &mut table, &mut buffers);
    for slot in 0..2 {
        let process = Process {
            pool: POOL,
            slot,
            generation: 1,
        };
        assert_eq!(root(t, o, b, POOL), Ok((process, handle(0, 1))));
        let (caller, own) = (reference(process), Handle(handle(0, 1)));
        let found = t.lookup(o, caller, own, ObjectKind::Process, Rights(31));
        assert_eq!(found.map(|found| found.object), Ok(caller));
        let state = o
            .resolve(caller, ObjectKind::Process)
            .map(|slot| slot.state);
        assert_eq!(state, Ok(SlotState::Allocated(ObjectOwner::Kernel)));
        assert_eq!(uses(t, o, process), (1, 1));
    }
    let full = CapabilityError::Object(ObjectError::PoolExhausted);
    assert_eq!(root(t, o, b, POOL), Err(full));
}

#[test]
fn a_chain_of_ten_goes_from_its_end_call_by_call() {
    let (mut tables, mut table, mut buffers) = cpu();
    let (t, o, b) = (&mut tables, &mut table, &mut buffers);
    let (process, target) = root(t, o, b, POOL).expect("a root");
    for slot in 1..=10 {
        let derived = derive(t, o, b, process, handle(slot - 1, 1), slot);
        assert_eq!(derived, Ok(handle(slot, 1)));
        let (caller, child) = (reference(process), Handle(handle(slot, 1)));
        let every = t.lookup(o, caller, child, ObjectKind::Process, Rights(31));
        assert!(every.is_ok());
    }
    // The pending transition leaves the ten, and each step takes the last
    // four at most.
    for left in [10, 6, 2, 0] {
        assert_eq!(revoke(t, o, b, process, target), Ok(left == 0));
        assert_eq!(uses(t, o, process), (left + 1, left + 1));
        for slot in 1..=10 {
            let error = match slot <= left {
                true => CapabilityError::RevocationPending,
                false => CapabilityError::NoCapability,
            };
            assert_eq!(lookup(t, o, process, handle(slot, 1)), Err(error));
        }
    }
    assert_eq!(lookup(t, o, process, target), Ok(()));
    assert_eq!(derive(t, o, b, process, target, 1), Ok(handle(1, 2)));
    assert_eq!(close(t, o, b, process, handle(1, 2)), Ok(()));
    assert_eq!(uses(t, o, process), (1, 1));
}

/// Each refused call discards what the write set held before it, here a
/// derivation into slot 5 with its changed count, so the next write set
/// starts empty.
#[test]
fn a_refused_call_discards_the_write_set_and_its_counts() {
    for call in 0..4 {
        let (mut tables, mut table, mut buffers) = cpu();
        let (t, o, b) = (&mut tables, &mut table, &mut buffers);
        root(t, o, b, POOL).expect("a root");
        let (process, target) = root(t, o, b, POOL).expect("a root");
        let (caller, source) = (reference(process), Handle(target));
        let staged = t.derive(o, &mut b.buffer, caller, source, 1, 5, 0);
        assert_eq!(staged, Ok(Handle(handle(5, 1))));
        let (refused, error) = match call {
            0 => {
                let full = CapabilityError::Object(ObjectError::PoolExhausted);
                (root(t, o, b, POOL).err(), full)
            }
            1 => {
                let occupied = CapabilityError::SlotOccupied;
                (derive(t, o, b, process, target, 0).err(), occupied)
            }
            2 => {
                let closed = close(t, o, b, process, handle(1, 1));
                (closed.err(), CapabilityError::NoCapability)
            }
            _ => (
                revoke(t, o, b, process, 0).err(),
                CapabilityError::StaleHandle,
            ),
        };
        assert_eq!(refused, Some(error));
        let record = WriteKey::Slot(Pool::Process, process.slot);
        assert_eq!(b.buffer.record(record), None);
        assert_eq!(derive(t, o, b, process, target, 6), Ok(handle(6, 1)));
        let empty = Err(CapabilityError::NoCapability);
        assert_eq!(lookup(t, o, process, handle(5, 1)), empty);
        assert_eq!(uses(t, o, process), (2, 2));
    }
}

#[test]
fn each_fixed_handle_of_the_root_needs_every_right_of_its_capability() {
    // Round 0 gives every right, and each other one takes one right away.
    for round in 0..10 {
        let mut slots = Box::new(crate::SlotTables::empty());
        let (mut root, [caller, thread]) = crate::tests::created(&mut slots);
        let (t, o, mut b) = (&mut root.capabilities, &mut root.objects, cpu().2);
        let own = (0, ObjectKind::Process, caller, 31 & !(1 << round >> 1));
        let other = (1, ObjectKind::Thread, thread, 15 & !(1 << round >> 6));
        let made = [own, other].map(|(slot, kind, object, rights)| {
            t.install(o, &mut b.buffer, caller, slot, kind, object, rights, 0)
        });
        finish(t, o, &mut b, made[0].and(made[1])).expect("the two capabilities");
        let process = Process {
            pool: caller.pool,
            slot: caller.slot,
            generation: caller.generation,
        };
        let found = lookup_root(&mut root, process);
        assert_eq!(found, [own.3 == 31, other.3 == 15], "{round}");
    }
}
