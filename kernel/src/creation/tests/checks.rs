//! The checks of the boot of the root: each refuses with its own error before
//! the first write, and of two that fail the first decides. And the check of an
//! endpoint that reads the lifecycle record of a process.
//!
//! Feature: krepi.kernel.process-lifecycle
//! Feature: krepi.kernel.root

use super::handles::*;
use super::*;

/// Occupies the free slots of the pool for the kernel domain.
fn fill(fixture: &mut Fixture, pool: Pool, number: u64) {
    let (table, buffers) = (&mut fixture.root.objects, &mut fixture.buffers);
    while let Ok(slot) = table.choose(number, AllocClass::Control) {
        let buffer = &mut buffers.buffer;
        for key in [WriteKey::Slot(pool, slot), WriteKey::Counts(pool)] {
            buffer.stage(table, key).expect("room in the buffer");
        }
        let made = table.occupy(buffer, number, slot, ObjectOwner::Kernel);
        made.expect("a free slot");
        let done = buffer.commit(table, &mut buffers.audit, FaultPoint::NONE);
        done.expect("no fault");
    }
}

/// A change of a state in which the boot succeeds.
type Break = fn(&mut Fixture);

/// The checks of the boot in the order of the contract, each with a state that
/// fails it alone and the error of its row. The thread pool follows the
/// process pool with the same error, and the storage has no segment for the
/// root when the caller lends too few or the pool ends before it.
const CHECKS: [(CreationError, Break); 8] = [
    (CreationError::RootSlots, |f| {
        f.root.capacities = capacities([4, 8, 8, 8, 1, 1, 1, 1, 1, 0, 0, 0]);
    }),
    (CreationError::Ledger(LedgerError::AdmissionRejected), |f| {
        f.ledger = Fixture::booted().ledger
    }),
    (
        CreationError::AddressSpace(AddressSpaceError::Exhausted),
        |f| {
            while let Ok(choice) = f.root.asids.choose() {
                f.root.asids.take(choice);
            }
        },
    ),
    (CreationError::Object(ObjectError::QuotaExceeded), |f| {
        f.root.limits.root_private_pages = LOADED as u32 - 1;
    }),
    (CreationError::Object(ObjectError::PoolExhausted), |f| {
        fill(f, Pool::Process, POOL)
    }),
    (CreationError::Object(ObjectError::PoolExhausted), |f| {
        fill(f, Pool::Thread, POOL + 1)
    }),
    (CreationError::InvalidState, |f| f.lent = 3),
    (CreationError::InvalidState, |f| {
        f.root.tables = TablePool::new(SEGMENTS, 3);
    }),
];

#[test]
fn each_failed_check_refuses_the_boot_and_changes_nothing() {
    for (error, broken) in CHECKS {
        let mut fixture = Fixture::new();
        broken(&mut fixture);
        fixture.refuses(error, |f| f.boot().err());
    }
}

#[test]
fn of_two_failed_checks_the_first_gives_the_error() {
    for (second, (_, later)) in CHECKS.into_iter().enumerate() {
        for (error, earlier) in &CHECKS[..second] {
            let mut fixture = Fixture::new();
            later(&mut fixture);
            earlier(&mut fixture);
            assert_eq!(fixture.boot().err(), Some(*error), "{second}");
        }
    }
}

/// A record with one capability slot, which the objects component allows,
/// stops the boot on tables of that size.
#[test]
fn ex5_a_table_of_one_slot_does_not_hold_the_root() {
    let mut fixture = Fixture::of([4, 8, 8, 8, 1, 1, 1, 1, 1, 0, 0, 0]);
    fixture.refuses(CreationError::RootSlots, |f| f.boot().err());
}

/// The table of the root may have no slot beyond its two fixed ones, and its
/// private pages may reach their limit.
#[test]
fn the_smallest_table_and_limit_that_hold_the_root_are_enough() {
    let mut fixture = Fixture::of([4, 8, 8, 8, 1, 2, 1, 1, 1, 0, 0, 0]);
    fixture.root.limits.root_private_pages = LOADED as u32;
    assert_eq!(fixture.boots(), Ok(ROOT));
}

/// The root flag refuses a second boot, also once the first has ended.
#[test]
fn ex6_a_second_boot_is_refused() {
    let mut fixture = Fixture::booted();
    let refused = CreationError::Ledger(LedgerError::AdmissionRejected);
    fixture.refuses(refused, |f| f.boot().err());
    fixture.complete();
    fixture.refuses(refused, |f| f.boot().err());
}

/// No endpoint is bound to the thread of a process that is dying or dead, nor to a
/// thread without one. The process of `create` is checked before it, and the slot after
/// it. Once the process is alive again the same call passes.
#[test]
fn ex3_a_thread_of_a_process_that_is_not_alive_gets_no_endpoint() {
    let (mut fixture, _) = Fixture::furnished();
    for set in [states::set_dying, states::set_dead] {
        set(&mut fixture.root.slots.records, 0);
        for (error, create, slot) in [
            (CreationError::ProcessNotAlive, OWN, FREE),
            (CreationError::NotOwnProcess, OTHER, FREE),
            (CreationError::ProcessNotAlive, OWN, 0),
        ] {
            let call = [create, OTHER_THREAD, slot];
            fixture.refuses(error, |f| f.creates(Pool::Endpoint, call).err());
        }
    }
    states::set_alive(&mut fixture.root.slots.records, 0);
    let made = fixture.creates(Pool::Endpoint, [OWN, OTHER_THREAD, FREE]);
    assert_eq!(made, Ok(Handle(at(FREE))));
    fixture.root.slots.processes[0] = None;
    let error = CreationError::ProcessNotAlive;
    let call = [OWN, OTHER_THREAD, FREE_TOO];
    fixture.refuses(error, |f| f.creates(Pool::Endpoint, call).err());
}
