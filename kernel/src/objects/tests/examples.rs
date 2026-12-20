//! The examples of the feature document `docs/features/kernel/object-table.md`,
//! one test for each, named by its number.
//!
//! Feature: krepi.kernel.object-table

use super::kernel::{Simple, boot_root, create, finish, number, release_object};
use super::*;

/// Example 1: the default record of the QEMU virt board passes its checks
/// and gives the pages of its eight allocations.
#[test]
fn ex1_the_default_record_gives_eight_allocations() {
    let pages: Vec<u64> = caps(QEMU_VIRT_DEFAULTS)
        .allocations()
        .iter()
        .map(|allocation| allocation.pages)
        .collect();
    assert_eq!(pages, [4, 4, 4, 4, 1, 2944, 64, 12]);
}

/// Example 2: a record with fewer threads than processes is refused.
#[test]
fn ex2_fewer_threads_than_processes_are_refused() {
    let bytes = record(fields(&[("processes", 4), ("threads", 3)]));
    let result = validate_capacities(&bytes, u64::MAX, TABLE_POOL, 1, 0);
    assert_eq!(result, Err(ObjectError::InvalidConfiguration));
}

/// Example 3: the reference of a released endpoint goes stale, and the next
/// endpoint in its slot has the next generation.
#[test]
fn ex3_a_released_endpoint_goes_stale() {
    let capacities = caps([2, 2, 1, 1, 1, 8, 1, 0, 0, 0, 0, 0]);
    let mut store = Store::of(&capacities);
    let mut table = store.table(capacities, 1);
    let (mut set, mut audit) = (buffer(), audit());
    let prepared = boot_root(&mut table, &mut set, (0, 0), 0, 0);
    let root = finish(&mut table, &mut set, &mut audit, prepared, FaultPoint::NONE).unwrap();
    let mut endpoint = || {
        let ordinary = AllocClass::Ordinary;
        let prepared = create(
            &mut table,
            &mut set,
            root.process,
            Simple::Endpoint,
            ordinary,
        );
        finish(&mut table, &mut set, &mut audit, prepared, FaultPoint::NONE).unwrap()
    };
    let first = endpoint();
    assert_eq!(first, reference(3, 0, 1));
    let (kind, ordinary, holder) = (Simple::Endpoint, AllocClass::Ordinary, Some(root.process));
    let prepared = release_object(&mut table, &mut set, first, kind, ordinary, holder);
    finish(&mut table, &mut set, &mut audit, prepared, FaultPoint::NONE).unwrap();
    let stale = table.resolve(first, ObjectKind::Endpoint);
    assert_eq!(stale, Err(ObjectError::StaleReference));
    let prepared = create(&mut table, &mut set, root.process, kind, ordinary);
    let second = finish(&mut table, &mut set, &mut audit, prepared, FaultPoint::NONE).unwrap();
    assert_eq!(second, reference(3, 0, 2));
}

/// Example 4: a write phase that stops at a fault-injection point leaves the
/// table as it was.
#[test]
fn ex4_a_failed_write_phase_changes_nothing() {
    let capacities = caps(fields(&[("processes", 2), ("threads", 2)]));
    let mut store = Store::of(&capacities);
    let mut table = store.table(capacities, 1);
    let (mut set, mut audit) = (buffer(), audit());
    let before = snapshot(&table);
    let prepared = boot_root(&mut table, &mut set, (0, 0), 0, 0);
    let result = finish(
        &mut table,
        &mut set,
        &mut audit,
        prepared,
        FaultPoint::armed(),
    );
    assert_eq!(result, Err(ObjectError::InjectedFault));
    assert_eq!(snapshot(&table), before);
    let process = number(&table, Pool::Process);
    assert_eq!(table.choose(process, AllocClass::Control), Ok(0));
}

/// Example 5: in pools whose every slot is reserved, an ordinary choice is
/// refused and the root's pair, a control allocation, takes the slots.
#[test]
fn ex5_a_pool_whose_every_slot_is_reserved() {
    let capacities = caps(fields(&[
        ("reserved_processes", 1),
        ("reserved_threads", 1),
    ]));
    let mut store = Store::of(&capacities);
    let mut table = store.table(capacities, 13);
    let (mut set, mut audit) = (buffer(), audit());
    let ordinary = table.choose(13, AllocClass::Ordinary);
    assert_eq!(ordinary, Err(ObjectError::PoolExhausted));
    let prepared = boot_root(&mut table, &mut set, (0, 0), 0, 0);
    let root = finish(&mut table, &mut set, &mut audit, prepared, FaultPoint::NONE).unwrap();
    assert_eq!(root.process, reference(13, 0, 1));
    assert_eq!(root.thread, reference(14, 0, 1));
}

/// Example 6: the root's second endpoint beyond its limit of one is refused
/// before any write; the first is charged to the root, its owner.
#[test]
fn ex6_an_endpoint_beyond_the_limit() {
    let capacities = caps([2, 2, 2, 1, 1, 8, 1, 0, 0, 1, 0, 0]);
    let mut store = Store::of(&capacities);
    let mut table = store.table(capacities, 1);
    let (mut set, mut audit) = (buffer(), audit());
    let prepared = boot_root(&mut table, &mut set, (0, 0), 0, 0);
    let root = finish(&mut table, &mut set, &mut audit, prepared, FaultPoint::NONE).unwrap();
    let ordinary = AllocClass::Ordinary;
    let prepared = create(
        &mut table,
        &mut set,
        root.process,
        Simple::Endpoint,
        ordinary,
    );
    let first = finish(&mut table, &mut set, &mut audit, prepared, FaultPoint::NONE).unwrap();
    let slot = table.resolve(first, ObjectKind::Endpoint).unwrap();
    assert_eq!(
        slot.state,
        SlotState::Allocated(ObjectOwner::Process(root.process))
    );
    let own = table.processes[root.process.slot as usize].record;
    let usage = own.usage(QuotaItem::Endpoints);
    assert_eq!((usage.limit, usage.ordinary), (1, 1));
    let before = snapshot(&table);
    let second = create(
        &mut table,
        &mut set,
        root.process,
        Simple::Endpoint,
        ordinary,
    );
    assert_eq!(second, Err(ObjectError::QuotaExceeded));
    assert_eq!(snapshot(&table), before);
}
