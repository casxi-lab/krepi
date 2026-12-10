//! Write-set transactions: the ten fault-injection points of the
//! implementation, one at the commit of each composed entry and one at the
//! commit of a full buffer, each leaving every slot, count, quota record and
//! audit counter as before and the buffer empty; and the capacity of the
//! buffer.
//!
//! Feature: krepi.kernel.object-table
//!
//! The points are the argument of `WriteSet::commit`; a test arms one with
//! `FaultPoint::armed`. Before each commit the test checks that the buffer
//! holds exactly the keys of the write set of the entry, so the entry copies
//! only its write set.

use super::kernel::{
    Pair, Simple, boot_root, count, create, finish, number, reap, release_object, spawn,
};
use super::*;

/// The objects of the state of the tests of the points: the root, a child
/// of the root with an endpoint and a notification, and a leaf child of the
/// root without objects.
struct Objects {
    /// The root's process and thread.
    root: Pair,
    /// The child with objects.
    child: Pair,
    /// The leaf child.
    leaf: Pair,
    /// The endpoint of the child.
    endpoint: ObjectRef,
    /// The notification of the child.
    notification: ObjectRef,
}

/// The capacities of the tests of the points.
fn capacities() -> Capacities {
    caps([4, 4, 4, 4, 1, 16, 1, 1, 1, 0, 0, 0])
}

/// Runs a prepared entry to its commit.
fn run<T>(
    table: &mut ObjectTable<'_>,
    set: &mut WriteSet,
    audit: &mut Audit,
    prepared: impl FnOnce(&mut ObjectTable<'_>, &mut WriteSet) -> Result<T, ObjectError>,
) -> T {
    let prepared = prepared(table, set);
    finish(table, set, audit, prepared, FaultPoint::NONE).expect("a committed entry")
}

/// Builds the objects of the tests on a booted table.
fn objects(table: &mut ObjectTable<'_>, set: &mut WriteSet, audit: &mut Audit) -> Objects {
    let root = run(table, set, audit, |t, s| boot_root(t, s, (10, 10), 1, 1));
    let shares = Limits {
        child_processes: 0,
        endpoints: 1,
        notifications: 1,
        committed_pages: 2,
        loaded_pages: 2,
    };
    let child = run(table, set, audit, |t, s| {
        spawn(t, s, root.process, shares, 0, 0)
    });
    let none = Limits {
        child_processes: 0,
        endpoints: 0,
        notifications: 0,
        committed_pages: 0,
        loaded_pages: 0,
    };
    let leaf = run(table, set, audit, |t, s| {
        spawn(t, s, root.process, none, 0, 0)
    });
    let ordinary = AllocClass::Ordinary;
    let endpoint = run(table, set, audit, |t, s| {
        create(t, s, child.process, Simple::Endpoint, ordinary)
    });
    let notification = run(table, set, audit, |t, s| {
        create(t, s, child.process, Simple::Notification, ordinary)
    });
    Objects {
        root,
        child,
        leaf,
        endpoint,
        notification,
    }
}

/// An entry of the tests of the points.
type Entry = fn(&mut ObjectTable<'_>, &mut WriteSet, &Objects) -> Result<(), ObjectError>;

/// Prepares the entry on the state of the tests, checks that the buffer
/// holds exactly the keys `expected` of the objects, commits at an armed
/// point and checks that the commit changed nothing; then prepares and
/// commits it again without a point, which succeeds.
fn injected(boot: bool, entry: Entry, expected: fn(&Objects) -> Vec<WriteKey>) {
    let capacities = capacities();
    let mut store = Store::of(&capacities);
    let mut table = store.table(capacities, 1);
    let (mut set, mut audit) = (buffer(), audit());
    let objects = if boot {
        let empty = Pair {
            process: reference(0, 0, 0),
            thread: reference(0, 0, 0),
        };
        Objects {
            root: empty,
            child: empty,
            leaf: empty,
            endpoint: reference(0, 0, 0),
            notification: reference(0, 0, 0),
        }
    } else {
        objects(&mut table, &mut set, &mut audit)
    };
    let before = (snapshot(&table), audit);
    entry(&mut table, &mut set, &objects).expect("a prepared write set");
    assert_eq!(keys(&set), expected(&objects));
    let result = set.commit(&mut table, &mut audit, FaultPoint::armed());
    assert_eq!(result, Err(ObjectError::InjectedFault));
    assert_eq!((snapshot(&table), audit), before);
    assert_eq!(set.len, 0);
    let prepared = entry(&mut table, &mut set, &objects);
    finish(&mut table, &mut set, &mut audit, prepared, FaultPoint::NONE).unwrap();
    assert_ne!(snapshot(&table), before.0);
    assert!(conserved(&table));
}

/// The key of a process slot.
fn process(pair: Pair) -> WriteKey {
    WriteKey::Slot(Pool::Process, pair.process.slot)
}

#[test]
fn p1_the_boot_of_the_root_leaves_no_trace() {
    injected(
        true,
        |t, s, _| boot_root(t, s, (10, 10), 1, 1).map(|_| ()),
        |_| {
            std::vec![
                WriteKey::Slot(Pool::Process, 3),
                WriteKey::Counts(Pool::Process),
                WriteKey::Slot(Pool::Thread, 3),
                WriteKey::Counts(Pool::Thread),
                WriteKey::Kernel,
            ]
        },
    );
}

#[test]
fn p2_a_spawn_leaves_no_trace() {
    injected(
        false,
        |t, s, o| {
            let shares = Limits {
                child_processes: 0,
                endpoints: 1,
                notifications: 0,
                committed_pages: 1,
                loaded_pages: 1,
            };
            spawn(t, s, o.root.process, shares, 1, 1).map(|_| ())
        },
        |o| {
            std::vec![
                process(o.root),
                WriteKey::Slot(Pool::Process, 2),
                WriteKey::Counts(Pool::Process),
                WriteKey::Slot(Pool::Thread, 2),
                WriteKey::Counts(Pool::Thread),
            ]
        },
    );
}

#[test]
fn p3_the_creation_of_an_endpoint_leaves_no_trace() {
    injected(
        false,
        |t, s, o| create(t, s, o.root.process, Simple::Endpoint, AllocClass::Ordinary).map(|_| ()),
        |o| {
            std::vec![
                process(o.root),
                WriteKey::Slot(Pool::Endpoint, 1),
                WriteKey::Counts(Pool::Endpoint),
            ]
        },
    );
}

#[test]
fn p4_the_creation_of_a_notification_leaves_no_trace() {
    injected(
        false,
        |t, s, o| {
            create(
                t,
                s,
                o.root.process,
                Simple::Notification,
                AllocClass::Ordinary,
            )
            .map(|_| ())
        },
        |o| {
            std::vec![
                process(o.root),
                WriteKey::Slot(Pool::Notification, 1),
                WriteKey::Counts(Pool::Notification),
            ]
        },
    );
}

#[test]
fn p5_the_release_of_an_endpoint_leaves_no_trace() {
    injected(
        false,
        |t, s, o| {
            let holder = Some(o.child.process);
            release_object(
                t,
                s,
                o.endpoint,
                Simple::Endpoint,
                AllocClass::Ordinary,
                holder,
            )
        },
        |o| {
            std::vec![
                WriteKey::Slot(Pool::Endpoint, o.endpoint.slot),
                WriteKey::Counts(Pool::Endpoint),
                process(o.child),
            ]
        },
    );
}

#[test]
fn p6_the_release_of_a_notification_leaves_no_trace() {
    injected(
        false,
        |t, s, o| {
            let (object, kind) = (o.notification, Simple::Notification);
            release_object(
                t,
                s,
                object,
                kind,
                AllocClass::Ordinary,
                Some(o.child.process),
            )
        },
        |o| {
            std::vec![
                WriteKey::Slot(Pool::Notification, o.notification.slot),
                WriteKey::Counts(Pool::Notification),
                process(o.child),
            ]
        },
    );
}

#[test]
fn p7_the_reap_of_a_pair_leaves_no_trace() {
    injected(
        false,
        |t, s, o| reap(t, s, o.leaf, AllocClass::Ordinary),
        |o| {
            std::vec![
                process(o.leaf),
                WriteKey::Counts(Pool::Process),
                WriteKey::Slot(Pool::Thread, o.leaf.thread.slot),
                WriteKey::Counts(Pool::Thread),
                process(o.root),
            ]
        },
    );
}

#[test]
fn p8_a_charge_of_capability_slots_leaves_no_trace() {
    injected(
        false,
        |t, s, o| count(t, s, o.child.process, QuotaItem::CapabilitySlots, 1, true),
        |o| std::vec![process(o.child)],
    );
}

#[test]
fn p9_a_credit_of_capability_slots_leaves_no_trace() {
    injected(
        false,
        |t, s, o| count(t, s, o.child.process, QuotaItem::CapabilitySlots, 1, false),
        |o| std::vec![process(o.child)],
    );
}

/// The capacities of a table whose thread pool and its counts with the
/// record of the kernel domain make 64 keys.
fn full() -> Capacities {
    caps(fields(&[("threads", 62)]))
}

/// Stages the 64 keys of the full buffer and occupies each thread slot on
/// its copy for the kernel domain, with the control charge of the kernel
/// domain.
fn fill(table: &mut ObjectTable<'_>, set: &mut WriteSet) {
    for slot in 0..62 {
        set.stage(table, WriteKey::Slot(Pool::Thread, slot))
            .unwrap();
    }
    set.stage(table, WriteKey::Counts(Pool::Thread)).unwrap();
    set.stage(table, WriteKey::Kernel).unwrap();
    assert_eq!(set.len, WRITE_SET_CAPACITY);
    let threads = number(table, Pool::Thread);
    for slot in 0..62 {
        table
            .occupy(set, threads, slot, ObjectOwner::Kernel)
            .unwrap();
    }
    super::kernel::with_record(set, WriteKey::Kernel, |record| {
        record.charge(QuotaItem::ChildProcesses, 62, AllocClass::Control)
    })
    .unwrap();
}

#[test]
fn p10_a_full_buffer_leaves_no_trace() {
    let capacities = full();
    let mut store = Store::of(&capacities);
    let mut table = store.table(capacities, 1);
    let (mut set, mut audit) = (buffer(), audit());
    let before = (snapshot(&table), audit);
    fill(&mut table, &mut set);
    let result = set.commit(&mut table, &mut audit, FaultPoint::armed());
    assert_eq!(result, Err(ObjectError::InjectedFault));
    assert_eq!((snapshot(&table), audit), before);
    assert_eq!(set.len, 0);
}

#[test]
fn a_buffer_of_w_items_commits_and_a_new_key_is_refused() {
    let capacities = full();
    let mut store = Store::of(&capacities);
    let mut table = store.table(capacities, 1);
    let (mut set, mut audit) = (buffer(), audit());
    fill(&mut table, &mut set);
    let staged = contents(&set);
    let more = set.stage(&table, WriteKey::Other(7));
    assert_eq!(more, Err(ObjectError::WriteSetFull));
    let again = set.stage(&table, WriteKey::Slot(Pool::Thread, 5));
    assert_eq!(again, Ok(()));
    assert_eq!(contents(&set), staged);
    set.commit(&mut table, &mut audit, FaultPoint::NONE)
        .unwrap();
    assert_eq!(set.len, 0);
    let counts = Counts {
        free: 0,
        allocated: 62,
        retired: 0,
    };
    assert_eq!(table.counts(Pool::Thread), counts);
    assert!(
        table
            .threads
            .iter()
            .all(|s| s.state == SlotState::Allocated(ObjectOwner::Kernel))
    );
    assert_eq!(table.kernel.usage(QuotaItem::ChildProcesses).control, 62);
    let threads = audit.pools[pool_index(Pool::Thread)];
    assert_eq!(
        threads,
        AuditCounts {
            occupied: 62,
            released: 0
        }
    );
}

#[test]
fn stage_keeps_the_first_copy_and_discard_writes_nothing() {
    let capacities = caps(fields(&[("processes", 2), ("threads", 2)]));
    let mut store = Store::of(&capacities);
    let mut table = store.table(capacities, 1);
    let (mut set, mut audit) = (buffer(), audit());
    let before = snapshot(&table);
    for key in [
        WriteKey::Slot(Pool::Process, 1),
        WriteKey::Counts(Pool::Process),
        WriteKey::Other(3),
        WriteKey::Slot(Pool::Process, 9),
    ] {
        set.stage(&table, key).unwrap();
    }
    assert_eq!(set.copies[2], WriteCopy::None);
    assert_eq!(set.copies[3], WriteCopy::None);
    table.occupy(&mut set, 1, 1, ObjectOwner::Kernel).unwrap();
    let occupied = contents(&set);
    set.stage(&table, WriteKey::Slot(Pool::Process, 1)).unwrap();
    set.stage(&table, WriteKey::Other(3)).unwrap();
    assert_eq!(contents(&set), occupied);
    set.discard();
    assert_eq!(set.len, 0);
    assert_eq!(snapshot(&table), before);
    set.stage(&table, WriteKey::Slot(Pool::Process, 1)).unwrap();
    set.stage(&table, WriteKey::Counts(Pool::Process)).unwrap();
    table.occupy(&mut set, 1, 1, ObjectOwner::Kernel).unwrap();
    set.commit(&mut table, &mut audit, FaultPoint::NONE)
        .unwrap();
    assert_eq!(
        table.processes[1].state,
        SlotState::Allocated(ObjectOwner::Kernel)
    );
    assert_eq!(
        audit.pools[0],
        AuditCounts {
            occupied: 1,
            released: 0
        }
    );
}
