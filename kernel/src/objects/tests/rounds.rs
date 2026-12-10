//! The process pool filled with ordinary processes, each with its thread,
//! and emptied again, three rounds, on the default record of the QEMU virt
//! board and on that record with as many threads as processes.
//!
//! Feature: krepi.kernel.object-table
//!
//! A creation checks the caller's quota before the shared capacity, so the
//! pool is full when the root's limit of child processes is used: with one
//! process and one thread of control reserve, the root's pair takes the
//! reserved tails and its limit is the smaller ordinary capacity, 63, the
//! ordinary range of the process pool. The 64th ordinary creation fails its
//! quota check, and an ordinary choice of a process slot finds none. After
//! each round the counts, the records and the audit counts of the round
//! follow from the record and the contract; the root's pair stays.

use super::kernel::{boot_root, count, finish, number, reap, spawn};
use super::*;

/// No shares.
const NONE: Limits = Limits {
    child_processes: 0,
    endpoints: 0,
    notifications: 0,
    committed_pages: 0,
    loaded_pages: 0,
};

/// The ordinary processes of each round: the ordinary capacity of the
/// process pool, 64 less its reserve of 1.
const CHILDREN: u32 = 63;

/// Three rounds on the record of `fields`, whose thread pool has a reserve
/// of 1 and whose root's pair takes the last slot of each pool.
fn rounds(fields: [u32; 12]) {
    let capacities = caps(fields);
    let mut store = Store::of(&capacities);
    let mut table = store.table(capacities, 1);
    let (mut set, mut audit) = (buffer(), audit());
    let prepared = boot_root(&mut table, &mut set, (0, 0), 0, 0);
    let root = finish(&mut table, &mut set, &mut audit, prepared, FaultPoint::NONE).unwrap();
    assert_eq!(root.process.slot, fields[0] - 1);
    assert_eq!(root.thread.slot, fields[1] - 1);
    let start = snapshot(&table);
    let limit = record_limit(&table, root.process);
    assert_eq!(limit, CHILDREN as u64);
    let processes = number(&table, Pool::Process);
    for round in 0..3u64 {
        let before = (snapshot(&table), audit);
        let mut pairs = Vec::new();
        for n in 0..CHILDREN {
            let prepared = spawn(&mut table, &mut set, root.process, NONE, 0, 0);
            let pair = finish(&mut table, &mut set, &mut audit, prepared, FaultPoint::NONE);
            let pair = pair.unwrap();
            assert_eq!((pair.process.slot, pair.process.generation), (n, round + 1));
            assert_eq!((pair.thread.slot, pair.thread.generation), (n, round + 1));
            pairs.push(pair);
        }
        let full = (snapshot(&table), contents(&set), audit);
        let refused = spawn(&mut table, &mut set, root.process, NONE, 0, 0);
        assert_eq!(refused, Err(ObjectError::QuotaExceeded));
        assert_eq!((snapshot(&table), contents(&set), audit), full);
        let choice = table.choose(processes, AllocClass::Ordinary);
        assert_eq!(choice, Err(ObjectError::PoolExhausted));
        assert_eq!(table.counts(Pool::Process).allocated, CHILDREN as u64 + 1);
        for pair in pairs.iter().rev() {
            let prepared = reap(&mut table, &mut set, *pair, AllocClass::Ordinary);
            finish(&mut table, &mut set, &mut audit, prepared, FaultPoint::NONE).unwrap();
        }
        let capabilities = 2 * CHILDREN as u64;
        let item = QuotaItem::CapabilitySlots;
        let prepared = count(
            &mut table,
            &mut set,
            root.process,
            item,
            capabilities,
            false,
        );
        finish(&mut table, &mut set, &mut audit, prepared, FaultPoint::NONE).unwrap();
        let after = snapshot(&table);
        assert_eq!(after.counts, start.counts);
        assert_eq!(after.kernel, start.kernel);
        for (index, slot) in after.processes.iter().enumerate() {
            let first = start.processes[index];
            let reused = (index as u32) < CHILDREN;
            let generation = first.generation + if reused { round + 1 } else { 0 };
            assert_eq!(slot.state, first.state);
            assert_eq!(slot.record, first.record);
            assert_eq!(slot.generation, generation);
        }
        for (index, slot) in after.objects[0].iter().enumerate() {
            let first = start.objects[0][index];
            let reused = (index as u32) < CHILDREN;
            assert_eq!(slot.state, first.state);
            assert_eq!(
                slot.generation,
                first.generation + if reused { round + 1 } else { 0 }
            );
        }
        for pool in [Pool::Process, Pool::Thread] {
            let index = pool_index(pool);
            let (was, now) = (before.1.pools[index], audit.pools[index]);
            assert_eq!(now.occupied, was.occupied + CHILDREN as u64);
            assert_eq!(now.released, was.released + CHILDREN as u64);
        }
        assert!(conserved(&table));
    }
    let root_slot = table.resolve(root.process, ObjectKind::Process).unwrap();
    assert_eq!(root_slot.state, SlotState::Allocated(ObjectOwner::Kernel));
}

/// The root's limit of child processes.
fn record_limit(table: &ObjectTable<'_>, root: ObjectRef) -> u64 {
    table.processes[root.slot as usize]
        .record
        .usage(QuotaItem::ChildProcesses)
        .limit
}

#[test]
fn the_process_pool_is_filled_and_emptied_three_times() {
    rounds(QEMU_VIRT_DEFAULTS);
}

#[test]
fn both_pools_are_filled_and_emptied_three_times() {
    let mut fields = QEMU_VIRT_DEFAULTS;
    fields[1] = 64;
    rounds(fields);
}
