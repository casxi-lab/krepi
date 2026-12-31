//! The write sets: a fault at the write-back of each operation, the items of each write
//! set, the keys, and the errors that no check leaves for the time after the write-back.
//!
//! Feature: krepi.kernel.private-memory

use super::refusals::crowded;
use super::rig::*;
use super::*;
use Call::*;
use Kind::{UserReadOnly as RO, UserReadWrite as RW};
use Outcome::*;

/// Every operation, and of a release its first step, a later one, one without a plan and
/// one that completes the region at once. The commit needs a level 3 table, whose count
/// the fault leaves as well. The same call then succeeds. A call that a check refuses
/// gets its own error at an armed point, as `Rig::refuses` shows of each.
#[test]
fn a_fault_at_the_write_back_leaves_the_state_before_the_operation() {
    let mut rig = Rig::new(80, 8, 80, 80);
    rig.region(A, 510, 4, 2);
    rig.region(A, 100, 70, 70);
    assert_eq!(rig.run(A, Release(at(100))).1, Again);
    rig.region(A, 200, 130, 0);
    rig.complete(A, Commit(at(329), 1));
    rig.region(A, 400, 3, 0);
    // The step of the release has returned the frames 2 to 65, and the page 329 has 65.
    for (call, outcome) in [
        (Reserve(0, 1), Start(at(0))),
        (Commit(at(512), 2), Map(at(512), 64, RW)),
        (Mprotect(at(510), 1, 1), Unmap(at(510))),
        (Decommit(at(510), 1), Unmap(at(510))),
        (Release(at(510)), Unmap(at(511))),
        (Release(at(100)), Unmap(at(164))),
        (Release(at(200)), Again),
        (Release(at(400)), Done),
    ] {
        let before = rig.snapshot();
        let place = std::format!("{call:x?}");
        let faulted = rig.enter(rig.processes[A], call, true);
        assert_eq!(faulted, Err(Error::InjectedFault), "{place}");
        rig.unchanged(&before, &place);
        assert_eq!(rig.call(A, call), Ok(outcome), "{place}");
        rig.follow(A, outcome);
    }
}

/// Makes the call for A, whose plan in flight it executes before an `Acknowledge`, with
/// room in the buffer for `items` items, once a call with room for one fewer has been
/// refused and has changed nothing.
fn with_room(rig: &mut Rig, call: Call, items: u64) -> Outcome {
    if call == Acknowledge {
        rig.execute(A);
    }
    if items > 0 {
        let before = rig.snapshot();
        rig.room = items - 1;
        let place = std::format!("{call:x?} with room for {}", rig.room);
        assert_eq!(rig.call(A, call), Err(Error::InvalidState), "{place}");
        rig.unchanged(&before, &place);
    }
    rig.room = items;
    let given = rig.call(A, call);
    rig.room = 64;
    given.expect("room for the write set")
}

/// The region of the page 4 has a neighbour on both sides, so its row changes both.
#[test]
fn each_write_set_has_the_items_of_the_contract() {
    let mut rig = Rig::new(8, 8, 8, 8);
    rig.region(A, 0, 1, 0);
    rig.region(A, 100, 70, 0);
    rig.complete(A, Commit(at(169), 1));
    for (call, items, outcome) in [
        (Reserve(at(4), 1), 4, Start(at(4))),
        (Release(at(4)), 4, Done),
        (Reserve(at(4), 1), 4, Start(at(4))),
        (Commit(at(4), 1), 3, Map(at(4), 1, RW)),
        (Acknowledge, 1, Done),
        (Mprotect(at(4), 1, 3), 0, Done),
        (Mprotect(at(4), 1, 1), 1, Unmap(at(4))),
        (Acknowledge, 1, Map(at(4), 1, RO)),
        (Acknowledge, 1, Done),
        (Decommit(at(4), 1), 1, Unmap(at(4))),
        (Acknowledge, 1, Zero(1)),
        (Acknowledge, 3, Done),
        (Commit(at(4), 1), 3, Map(at(4), 1, RW)),
        (Acknowledge, 1, Done),
        (Release(at(4)), 2, Unmap(at(4))),
        (Acknowledge, 1, Zero(1)),
        (Acknowledge, 5, Done),
        // The step without a plan that does not complete the region.
        (Release(at(100)), 1, Again),
    ] {
        assert_eq!(with_room(&mut rig, call, items), outcome, "{call:x?}");
    }
    rig.reset(A);
    for (call, items, outcome) in [
        (Revoke, 1, Zero(0)),
        (Acknowledge, 2, Again),
        (Revoke, 1, Done),
    ] {
        assert_eq!(with_room(&mut rig, call, items), outcome, "{call:x?}");
    }
}

/// The VM heads and the 256 rows of 255 process slots have keys of their own in the low
/// 16 bits, below other bytes than those of the ledger, `LEDGER`, of the scheduler,
/// `SCHEDU`, and of the waits, `WAITS`.
#[test]
fn the_keys_of_the_region_tables_are_distinct() {
    let key = |slot, item| match regions::key(slot, item) {
        WriteKey::Other(number) => number,
        other => panic!("{other:?}"),
    };
    let keys = (0..255).flat_map(|slot| (0..=256).map(move |item| key(slot, item)));
    let mut keys: Vec<u64> = keys.collect();
    keys.sort_unstable();
    keys.dedup();
    assert_eq!(keys.len(), 255 * 257);
    let first = u64::from_be_bytes(*b"\0\0VMREGS") << 16;
    assert_eq!((keys[0], keys[65_534]), (first, first + 65_534));
    for other in [b"\0\0LEDGER", b"\0\0SCHEDU", b"\0\0WAITS\0"] {
        assert_ne!(u64::from_be_bytes(*other) << 16, first);
    }
}

/// Each write that follows the write-back has a check that refuses the call in its
/// place: the charge, the takes, the tables and the free page of a map, and the leaf of
/// an unmap.
#[test]
fn the_checks_refuse_what_the_writes_would_meet() {
    let mut rig = crowded(false);
    for (call, error) in [
        (Commit(at(1_024), 4), Error::QuotaExceeded),
        (Commit(at(2), 2), Error::OutOfPages),
        (Commit(at(1_024), 2), Error::OutOfTables),
        (Commit(at(1), 1), Error::AlreadyCommitted),
        (Decommit(at(2), 1), Error::NotCommitted),
        (Mprotect(at(2), 1, 1), Error::NotCommitted),
    ] {
        rig.refuses(A, call, error);
    }
}

/// States that no entry leaves. A VM head that counts a table which the process does not
/// have, with all tables in use, makes the map fail once the commit is written back: that
/// is a step, since the call has changed the state. A usage below the frames of the
/// process makes the credit fail, before the write-back of the acknowledgement.
#[test]
fn an_error_after_the_write_back_is_no_refusal() {
    let mut rig = Rig::new(8, 8, 8, 8);
    rig.region(A, 0, 1, 0);
    rig.spaces[A].head.slots[0] = 1;
    rig.spaces[A].used = 32;
    let failed = rig.call(A, Commit(at(0), 1));
    assert_eq!(failed, Ok(Failed(Error::InvalidState)));
    assert_eq!(rig.seen(A).usage, [1, 0]);

    rig.region(B, 0, 1, 1);
    let mut record = rig.record(B);
    let item = crate::objects::QuotaItem::CommittedPages;
    let credited = record.credit(item, 1, AllocClass::Ordinary);
    credited.expect("a page in the usage");
    rig.quota(B, record);
    assert_eq!(rig.call(B, Decommit(at(0), 1)), Ok(Unmap(at(0))));
    assert_eq!(rig.acknowledge(B), Ok(Zero(1)));
    rig.execute(B);
    let before = rig.snapshot();
    assert_eq!(rig.acknowledge(B), Err(Error::InvalidState));
    rig.unchanged(&before, "a credit beyond the usage");
}
