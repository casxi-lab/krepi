//! The host tests of the module `vm`: the checks of the VM part of the
//! capacity record with the pages of the frame metadata, the constants, the
//! metadata that the page pool writes, and the takes, the returns and the chains
//! against a model; and, on the fixture of `rig`, the five operations, the plans
//! that a test holds, the revocation and the write sets.
//!
//! Feature: krepi.kernel.kernel-memory
//! Feature: krepi.kernel.private-memory
//!
//! The expected values come from the contract, from the witnesses of the
//! specification and from the model, never from an earlier run.

extern crate std;

use super::pool::{FREE, LOADED, NONE};
use super::*;
use crate::objects::{
    AllocClass, Audit, AuditCounts, Capacities, FaultPoint, Limits, ObjectOwner, ObjectRef,
    ObjectSlot, ObjectTable, Pool as ObjectPool, ProcessSlot, Storage, WriteKey, WriteSet,
    validate_capacities,
};
use std::vec::Vec;

mod config;
mod limits;
mod model;
mod plans;
mod pool;
mod random;
mod refusals;
mod release;
mod revocation;
mod rig;
mod states;
mod vectors;
mod write_sets;

/// A page in bytes, as the tests count them.
const PAGE: u64 = 0x1000;

/// The base of a pool of the tests.
const BASE: u64 = 0x10_0000;

/// A word of the storage of the metadata that no function has written.
const UNWRITTEN: u32 = 0xdead_beef;

/// The process slots of the object table of the tests.
const SLOTS: u32 = 6;

/// The number of the process pool of that table, the first of the six.
const PROCESS_POOL: u64 = 5;

/// The processes of that table.
const PROCESSES: usize = 4;

/// The capacities of the tests: `SLOTS` processes, as many threads and one
/// object of every other kind, with no reserve, a table pool of 1 page and one
/// CPU.
fn capacities() -> Capacities {
    let fields: [u32; 12] = [SLOTS, SLOTS, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0];
    let bytes: Vec<u8> = fields
        .iter()
        .flat_map(|field| field.to_le_bytes())
        .collect();
    validate_capacities(&bytes, u64::MAX, 1, 1, 0).expect("the record of the tests")
}

/// The object table of the tests with its processes, those of the slots 0 to 3;
/// the other two slots are free.
fn table() -> (ObjectTable<'static>, [ObjectRef; PROCESSES]) {
    let objects = |count: u32| std::vec![ObjectSlot::UNWRITTEN; count as usize].leak();
    let storage = Storage {
        processes: std::vec![ProcessSlot::UNWRITTEN; SLOTS as usize].leak(),
        threads: objects(SLOTS),
        endpoints: objects(1),
        notifications: objects(1),
        device_grants: objects(1),
        capability_tables: &mut [],
    };
    let mut table = ObjectTable::new(capacities(), PROCESS_POOL, storage).expect("a table");
    let processes = [0, 1, 2, 3].map(|slot| occupy(&mut table, slot));
    (table, processes)
}

/// A process of the kernel domain in the free slot, in a write set of its own.
fn occupy(table: &mut ObjectTable<'_>, slot: u32) -> ObjectRef {
    let mut buffer = WriteSet::empty();
    for key in [
        WriteKey::Slot(ObjectPool::Process, slot),
        WriteKey::Counts(ObjectPool::Process),
    ] {
        buffer.stage(table, key).expect("room");
    }
    let process = table.occupy(&mut buffer, PROCESS_POOL, slot, ObjectOwner::Kernel);
    let nothing = AuditCounts {
        occupied: 0,
        released: 0,
    };
    let mut audit = Audit {
        pools: [nothing; 6],
    };
    let written = buffer.commit(table, &mut audit, FaultPoint::NONE);
    written.expect("a commit");
    process.expect("an occupation")
}

/// References that do not resolve to a process, each with its error: one of
/// the thread pool, a pool number below and one above the six; another
/// generation of the live process, a free slot and two slots beyond the pool.
fn refused(live: ObjectRef) -> [(ObjectRef, Error); 7] {
    let pool = |pool| (ObjectRef { pool, ..live }, Error::WrongPool);
    let slot = |slot| (ObjectRef { slot, ..live }, Error::StaleReference);
    let generation = live.generation + 1;
    [
        pool(PROCESS_POOL + 1),
        pool(PROCESS_POOL - 1),
        pool(PROCESS_POOL + 6),
        (ObjectRef { generation, ..live }, Error::StaleReference),
        slot(SLOTS - 1),
        slot(SLOTS),
        slot(u32::MAX),
    ]
}

/// Every field of a pool: the base, the frames, the process slots, the top and
/// the count of the stack, and the metadata.
fn snapshot(pool: &Pool<'_>) -> (u64, [u32; 4], Vec<u32>) {
    let counts = [pool.frames, pool.processes, pool.top, pool.count];
    (pool.base, counts, pool.metadata.to_vec())
}

impl Pool<'_> {
    /// Every field of the pool, for the tests of the modules that compose this one.
    pub(crate) fn snapshot(&self) -> (u64, [u32; 4], Vec<u32>) {
        snapshot(self)
    }
}
