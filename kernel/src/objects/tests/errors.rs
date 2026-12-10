//! Each error of the contract's error table, from each entry that gives it,
//! leaves every field of the table, of the quota records, of the buffer and
//! of the audit counters as it was, compared field by field.
//!
//! Feature: krepi.kernel.object-table
//!
//! The checks of the capacity record write nothing by their signature; the
//! storage that a refused `ObjectTable::new` leaves is checked with the
//! storage tests.

use super::kernel::{number, with_record};
use super::*;

/// A call of the tests: the error that it gives, or none.
type Call = fn(&mut ObjectTable<'_>, &mut WriteSet, &mut Audit) -> Option<ObjectError>;

/// The state of the tests: a table of two processes and threads and one
/// slot in each other pool, with a pair at generation 1 in slot 0 of the
/// process and thread pools, and a buffer that holds the copies of the
/// process slot 1 and the counts of its pool, of the thread slot 0 and its
/// counts, of the record of the kernel domain and of process slot 0, whose
/// record counts a capability entry and a control usage of private pages.
fn check(expected: ObjectError, call: Call) {
    check_full(expected, false, call);
}

/// As [`check`], with a full buffer when `full`: 58 keys of another
/// component after the six of the state.
fn check_full(expected: ObjectError, full: bool, call: Call) {
    let capacities = caps(fields(&[("processes", 2), ("threads", 2)]));
    let mut store = Store::of(&capacities);
    let mut table = store.table(capacities, 1);
    let (mut set, mut audit) = (buffer(), audit());
    for key in [
        WriteKey::Slot(Pool::Process, 0),
        WriteKey::Counts(Pool::Process),
        WriteKey::Slot(Pool::Thread, 0),
        WriteKey::Counts(Pool::Thread),
    ] {
        set.stage(&table, key).unwrap();
    }
    table.occupy(&mut set, 1, 0, ObjectOwner::Kernel).unwrap();
    table.occupy(&mut set, 2, 0, ObjectOwner::Kernel).unwrap();
    with_record(&mut set, WriteKey::Slot(Pool::Process, 0), |record| {
        record.charge(QuotaItem::CapabilitySlots, 1, AllocClass::Ordinary)?;
        record.charge(QuotaItem::LoadedPages, 1, AllocClass::Control)
    })
    .unwrap();
    set.commit(&mut table, &mut audit, FaultPoint::NONE)
        .unwrap();
    for key in [
        WriteKey::Slot(Pool::Process, 1),
        WriteKey::Counts(Pool::Process),
        WriteKey::Slot(Pool::Thread, 0),
        WriteKey::Counts(Pool::Thread),
        WriteKey::Kernel,
        WriteKey::Slot(Pool::Process, 0),
    ] {
        set.stage(&table, key).unwrap();
    }
    for number in 0..if full { 58 } else { 0 } {
        set.stage(&table, WriteKey::Other(number)).unwrap();
    }
    let before = (snapshot(&table), contents(&set), audit);
    assert_eq!(call(&mut table, &mut set, &mut audit), Some(expected));
    let after = (snapshot(&table), contents(&set), audit);
    if expected == ObjectError::InjectedFault {
        assert_eq!((after.0, after.2), (before.0, before.2));
        assert_eq!(after.1.2, 0);
    } else {
        assert_eq!(after, before);
    }
}

/// The record of the copy of process slot 0 changed by `change`.
fn on_record(
    set: &mut WriteSet,
    change: impl FnOnce(&mut QuotaRecord) -> Result<(), ObjectError>,
) -> Option<ObjectError> {
    with_record(set, WriteKey::Slot(Pool::Process, 0), change).err()
}

#[test]
fn wrong_pool_changes_nothing() {
    check(ObjectError::WrongPool, |t, _, _| {
        t.resolve(reference(2, 0, 1), ObjectKind::Process).err()
    });
    check(ObjectError::WrongPool, |t, _, _| {
        t.resolve(reference(1, 0, 1), ObjectKind::Reply).err()
    });
    check(ObjectError::WrongPool, |t, _, _| {
        t.choose(0, AllocClass::Ordinary).err()
    });
    check(ObjectError::WrongPool, |t, _, _| {
        t.choose(7, AllocClass::Control).err()
    });
    check(ObjectError::WrongPool, |t, s, _| {
        t.occupy(s, 0, 1, ObjectOwner::Kernel).err()
    });
    check(ObjectError::WrongPool, |t, s, _| {
        t.release(s, reference(2, 0, 1), ObjectKind::Process).err()
    });
}

#[test]
fn stale_reference_changes_nothing() {
    for call in [
        (|t, _, _| t.resolve(reference(1, 0, 2), ObjectKind::Process).err()) as Call,
        |t, _, _| t.resolve(reference(1, 1, 1), ObjectKind::Process).err(),
        |t, _, _| {
            t.resolve(reference(1, u32::MAX, 1), ObjectKind::Process)
                .err()
        },
        |t, _, _| t.resolve(reference(2, 0, 0), ObjectKind::Thread).err(),
        |t, s, _| t.release(s, reference(1, 2, 1), ObjectKind::Process).err(),
        |t, s, _| t.release(s, reference(2, 0, 2), ObjectKind::Thread).err(),
    ] {
        check(ObjectError::StaleReference, call);
    }
}

#[test]
fn pool_exhausted_changes_nothing() {
    check(ObjectError::PoolExhausted, |t, _, _| {
        let directory = number(t, Pool::DeviceDirectory);
        t.choose(directory, AllocClass::Control).err()
    });
}

#[test]
fn invalid_state_changes_nothing() {
    for call in [
        (|t, s, _| t.occupy(s, 1, 0, ObjectOwner::Kernel).err()) as Call,
        |t, s, _| t.occupy(s, 1, 2, ObjectOwner::Kernel).err(),
        |t, s, _| t.occupy(s, 3, 0, ObjectOwner::Kernel).err(),
        |t, s, _| t.occupy(s, 5, 0, ObjectOwner::Kernel).err(),
        |t, s, _| t.release(s, reference(1, 0, 1), ObjectKind::Process).err(),
        |t, s, _| {
            t.release(s, reference(5, 0, 1), ObjectKind::DeviceDirectory)
                .err()
        },
        |t, s, _| t.release(s, reference(2, 1, 1), ObjectKind::Thread).err(),
        |_, s, _| {
            on_record(s, |r| {
                r.credit(QuotaItem::CapabilitySlots, 2, AllocClass::Ordinary)
            })
        },
        |_, s, _| {
            on_record(s, |r| {
                r.credit(QuotaItem::PageTables, 1, AllocClass::Control)
            })
        },
        |_, s, _| {
            let mut parent = NO_USAGE;
            on_record(s, |r| parent.merge(r))
        },
        |_, s, _| {
            let mut child = NO_USAGE;
            child.items[ITEM_ENDPOINTS].ordinary = 1;
            on_record(s, |r| r.merge(&mut child))
        },
        |_, s, _| {
            let limits = Limits {
                child_processes: 1,
                endpoints: 1,
                notifications: 1,
                committed_pages: 1,
                loaded_pages: 1,
            };
            on_record(s, |r| r.start_root(limits))
        },
    ] {
        check(ObjectError::InvalidState, call);
    }
}

#[test]
fn quota_exceeded_changes_nothing() {
    for call in [
        (|_, s, _| on_record(s, |r| r.check(QuotaItem::Endpoints, 1))) as Call,
        |_, s, _| {
            on_record(s, |r| {
                r.charge(QuotaItem::Notifications, 1, AllocClass::Ordinary)
            })
        },
        |_, s, _| {
            let mut child = NO_USAGE;
            on_record(s, |r| r.split(&mut child, SplitItem::ChildProcesses, 1))
        },
    ] {
        check(ObjectError::QuotaExceeded, call);
    }
}

#[test]
fn write_set_full_and_injected_fault_change_nothing() {
    check_full(ObjectError::WriteSetFull, true, |t, s, _| {
        s.stage(t, WriteKey::Other(99)).err()
    });
    check(ObjectError::InjectedFault, |t, s, a| {
        t.occupy(s, 1, 1, ObjectOwner::Kernel).unwrap();
        s.commit(t, a, FaultPoint::armed()).err()
    });
}
