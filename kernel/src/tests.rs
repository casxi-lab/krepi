//! The host tests of the kernel root: the bytes of its types and of their
//! fields, the empty tables of the slots, and the premises that
//! `KernelRoot::new` checks, at their limits.
//!
//! Feature: krepi.kernel.root
//!
//! The expected values come from the contract of the creation component. The
//! storage of each table is leaked, so that a root lives as long as the test.

extern crate std;

use super::*;
use crate::address_space::{Access, RootPlan};
use crate::capabilities::Tables;
use crate::creation::Staging;
use crate::objects::{CapabilityEntry, ObjectSlot, ProcessSlot, Storage, validate_capacities};
use std::boxed::Box;
use std::format;
use std::vec::Vec;

/// The number of the process pool.
const POOL: u64 = 1;

/// The processes, the threads, the endpoints and the notifications of the
/// largest object table that a root takes.
const LARGEST: [u32; 4] = [255, 256, 256, 256];

/// The capacities of a record with these four pools, one device grant and
/// capability tables of two slots.
fn capacities(pools: [u32; 4]) -> Capacities {
    let [processes, threads, endpoints, notifications] = pools;
    let mut record = [0; 12];
    record[..7].copy_from_slice(&[processes, threads, endpoints, notifications, 1, 2, 1]);
    let bytes: Vec<u8> = record
        .iter()
        .flat_map(|field| field.to_le_bytes())
        .collect();
    validate_capacities(&bytes, u64::MAX, 33, 1, 0).expect("a valid record")
}

/// The error of `KernelRoot::new`, if any, for an object table of the pools
/// `pools`, whose first pool is [`POOL`], with the capacities of the pools
/// `stated` and the first pool number `first_pool`. It checks that the tables
/// of the slots stay empty.
fn error(pools: [u32; 4], stated: [u32; 4], first_pool: u64) -> Option<ObjectError> {
    let mut tables = Box::new(SlotTables::empty());
    let capacity = capacities(pools);
    let slots = |count: u32| -> &'static mut [ObjectSlot] {
        std::vec![ObjectSlot::UNWRITTEN; count as usize].leak()
    };
    let entries = std::vec![CapabilityEntry { words: [7; 92] }; 2 * pools[0] as usize].leak();
    let capabilities = Tables::new(capacity, entries).expect("the capability tables");
    let storage = Storage {
        processes: std::vec![ProcessSlot::UNWRITTEN; pools[0] as usize].leak(),
        threads: slots(pools[1]),
        endpoints: slots(pools[2]),
        notifications: slots(pools[3]),
        device_grants: slots(1),
        capability_tables: entries,
    };
    let root = KernelRoot::new(
        ObjectTable::new(capacity, POOL, storage).expect("the object table"),
        capacities(stated),
        first_pool,
        capabilities,
        Asids::new(255, 255).expect("the ASIDs"),
        TablePool::new(0x8000_0000, 255),
        &mut tables,
        Box::leak(Box::new(CallTables::empty())),
    );
    let error = root.err();
    assert_empty(&tables);
    error
}

/// Checks that no slot has a context, an address space or a process: every
/// register is 0 and the others are none.
fn assert_empty(tables: &SlotTables) {
    for context in &tables.contexts {
        let c = context;
        assert_eq!((c.x, c.q), ([0; 31], [0; 32]));
        let others = [c.sp, c.elr, c.spsr, c.tpidr, c.tpidrro, c.fpcr, c.fpsr];
        assert_eq!(others, [0; 7]);
    }
    assert!(tables.spaces.iter().all(|space| space.is_none()));
    assert!(tables.processes.iter().all(|process| process.is_none()));
}

/// The tables of the slots start empty; the tests of the module `creation`
/// check that no staging record has a cursor. The plan of an empty record has
/// every number 0, the first access and the first source, so that the tables
/// lie in zeroed storage, which the linked image shows.
#[test]
fn the_tables_of_the_slots_start_empty() {
    assert_empty(&Box::new(SlotTables::empty()));
    let mapping = "RootMapping { address: 0, pages: 0, source: Bundle(0), access: ReadExecute }";
    let mappings = [mapping; 11].join(", ");
    let plan = format!("private_pages: 0, mappings: [{mappings}], count: 0, entry: 0");
    let empty = format!("{:?}", RootPlan::EMPTY);
    assert_eq!(empty, format!("RootPlan {{ {plan} }}"));
    assert_eq!(Access::ReadExecute as u8, 0);
}

/// The bytes of the three types, of their 14 fields and of a staging record.
#[test]
fn the_root_and_its_tables_have_their_sizes() {
    assert_eq!(size_of::<KernelRoot<'_>>(), 5_768);
    assert_eq!(size_of::<ObjectTable<'_>>(), 536);
    assert_eq!(size_of::<Capacities>(), 64);
    assert_eq!(size_of::<Tables>(), 1_040);
    assert_eq!(size_of::<Asids>(), 4_088);
    assert_eq!(size_of::<TablePool>(), 16);
    // The two borrowed groups and the first pool number.
    assert_eq!(size_of::<(&mut SlotTables, &mut CallTables, u64)>(), 24);
    assert_eq!(size_of::<[Context; THREADS]>(), 208_896);
    assert_eq!(size_of::<[Option<Space>; PROCESSES]>(), 8_160);
    assert_eq!(size_of::<[Option<ObjectRef>; THREADS]>(), 8_192);
    assert_eq!(size_of::<Staging>(), 528);
    assert_eq!(size_of::<[Staging; PROCESSES]>(), 134_640);
    assert_eq!(size_of::<SlotTables>(), 359_888);
    assert_eq!(size_of::<Ipc>(), 67_584);
    assert_eq!(size_of::<Waits>(), 167_952);
    assert_eq!(size_of::<CallTables>(), 235_536);
}

/// The largest object table is accepted, and one slot more in each pool for
/// which the root has rows is refused.
#[test]
fn ex7_a_root_takes_as_many_slots_as_its_tables_have_rows() {
    assert_eq!(error(LARGEST, LARGEST, POOL), None);
    // A record has at least as many threads as processes, so 256 processes
    // are refused with 256 threads, the most that the root takes.
    for pool in 0..4 {
        let mut pools = LARGEST;
        pools[pool] += 1;
        let refused = error(pools, pools, POOL);
        assert_eq!(refused, Some(ObjectError::InvalidConfiguration), "{pool}");
    }
}

/// Capacities with another number of processes than the object table and
/// another number than that of its first pool are refused.
#[test]
fn a_root_refuses_capacities_and_a_pool_number_of_another_table() {
    let pools = [4, 6, 3, 2];
    assert_eq!(error(pools, pools, POOL), None);
    let refused = Some(ObjectError::InvalidConfiguration);
    assert_eq!(error(pools, [5, 6, 3, 2], POOL), refused);
    assert_eq!(error(pools, [3, 6, 3, 2], POOL), refused);
    assert_eq!(error(pools, pools, POOL + 1), refused);
    assert_eq!(error(pools, pools, POOL - 1), refused);
}
