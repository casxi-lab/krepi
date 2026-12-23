//! The filling of a slot: the rights that an installation, a derivation and
//! a copy give, the badges, the bound of depth, the order of the checks, that
//! of a reservation among them, which are also made apart from it, and the
//! first capability of an object that the same write set allocates.
//!
//! Feature: krepi.kernel.capabilities

use super::*;

/// The rights of the two low bits, GRANT, REVOKE and CREATE.
const RIGHTS: [Rights; 5] = [
    Rights::SEND,
    Rights::RECEIVE,
    Rights::GRANT,
    Rights::REVOKE,
    Rights::CREATE,
];

/// A bench with the processes A and B in slots 0 and 1, and an object of
/// each kind that a capability names, a reply naming the thread of A.
fn furnished(bench: &mut Bench<'_>) -> (ObjectRef, ObjectRef, [(ObjectKind, ObjectRef); 7]) {
    let ((a, thread), (b, _)) = (bench.process(), bench.process());
    let notification = bench.create(a, ObjectKind::Notification);
    let directory = ObjectRef {
        pool: 5,
        slot: 0,
        generation: 1,
    };
    let objects = [
        (ObjectKind::Process, b),
        (ObjectKind::Thread, thread),
        (ObjectKind::Endpoint, bench.endpoint(a)),
        (ObjectKind::Reply, thread),
        (ObjectKind::Notification, notification.expect("a free slot")),
        (ObjectKind::DeviceDirectory, directory),
        (ObjectKind::DeviceGrant, bench.kernel_object(5)),
    ];
    (a, b, objects)
}

/// The rights that the contract defines for the kind.
fn defined(kind: ObjectKind) -> u64 {
    let named = KINDS.into_iter().find(|(named, _)| *named == kind);
    named.expect("a kind").1
}

/// Whether the mask holds every right of `need`.
fn has(mask: u64, need: u64) -> bool {
    need & !mask == 0
}

/// Every mask of an installation, and every mask of a derivation from a
/// capability with every right of its kind, gives exactly the rights of the
/// mask or the error of the contract, and a lookup finds exactly them.
#[test]
fn each_mask_gives_exactly_its_rights_or_an_error() {
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let (a, b, objects) = furnished(&mut bench);
    let beyond = [32, 33, 1 << 8 | 1, 1 << 32, u64::MAX];
    let error = CapabilityError::InvalidRights;
    for (kind, object) in objects {
        let full = defined(kind);
        let root = bench.root(a, 0, kind, object, full);
        for mask in (0..32).chain(beyond) {
            let fill = |t: &mut Bench<'_>| t.install(b, 0, kind, object, mask);
            if mask == 0 || !has(full, mask) {
                bench.refuses(error, fill);
            } else {
                let filled = bench.write(fill).expect("a capability");
                assert_eq!(bench.entry(b.slot, 0).rights, Rights(mask as u8));
                bench.drop(b, filled);
            }
            let derive = |t: &mut Bench<'_>| t.derive(a, root, mask, 1, 0);
            if mask == 0 || mask > 31 {
                bench.refuses(error, derive);
            } else if !has(full, mask) || !has(full, 4) {
                bench.refuses(CapabilityError::PermissionDenied, derive);
            } else {
                let child = bench.write(derive).expect("a child");
                assert_eq!(bench.entry(a.slot, 1).rights, Rights(mask as u8));
                for right in RIGHTS {
                    let found = bench.lookup(a, child, kind, right);
                    let held = has(mask, right.0 as u64);
                    let denied = Some(CapabilityError::PermissionDenied);
                    assert_eq!(found.err(), denied.filter(|_| !held), "{mask}");
                }
                bench.drop(a, child);
            }
        }
        bench.drop(a, root);
        // The close of the last capability released the endpoint and the
        // notification, so each kind is tried once.
        let released = [ObjectKind::Endpoint, ObjectKind::Notification].contains(&kind);
        assert_eq!(bench.count(object).is_err(), released);
    }
    let region = |t: &mut Bench<'_>| t.install(b, 0, ObjectKind::VmRegion, a, 1);
    bench.refuses(error, region);
}

#[test]
fn a_right_that_the_source_lacks_is_refused() {
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let (a, _) = bench.process();
    let endpoint = bench.endpoint(a);
    let kind = ObjectKind::Endpoint;
    let denied = CapabilityError::PermissionDenied;
    // SEND and GRANT: neither RECEIVE, REVOKE nor CREATE can be asked for.
    let source = bench.root(a, 0, kind, endpoint, 5);
    for mask in [2, 3, 6, 8, 9, 13, 15, 16, 17, 31] {
        bench.refuses(denied, |t| t.derive(a, source, mask, 1, 0));
    }
    // GRANT alone and REVOKE alone imply no other right, and without GRANT
    // nothing is derived, not even a right that the source holds.
    for alone in [4, 8] {
        let held = bench.root(a, 1, kind, endpoint, alone);
        for right in RIGHTS {
            if right.0 as u64 != alone {
                bench.refuses(denied, |t| t.lookup(a, held, kind, right));
            }
        }
        if alone == 8 {
            bench.refuses(denied, |t| t.derive(a, held, 8, 2, 0));
            bench.refuses(denied, |t| t.copy(a, held, 2));
        }
        bench.drop(a, held);
    }
}

/// A badge is set once, on an endpoint capability without one and with SEND
/// among the rights, and a derivation and a copy keep it.
#[test]
fn a_badge_is_set_once_and_kept() {
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let (a, _, objects) = furnished(&mut bench);
    let invalid = CapabilityError::InvalidBadge;
    let (kind, endpoint) = objects[2];
    let root = bench.root(a, 0, kind, endpoint, ALL);
    let badge = u64::MAX;
    let minted = bench.child(a, root, 5, 1, badge);
    let kept = bench.child(a, minted, 5, 2, 0);
    let copied = bench.write(|t| t.copy(a, kept, 3));
    let plain = bench.child(a, root, 6, 4, 0);
    for (handle, badge) in [(root, 0), (minted, badge), (plain, 0)] {
        let slot = (handle.0 % 65_536) as u32;
        assert_eq!(bench.entry(a.slot, slot).badge, badge);
    }
    let found = bench.lookup(a, copied.expect("a copy"), kind, Rights::SEND);
    assert_eq!(found.map(|found| found.badge), Ok(badge));
    // On a badge, and without SEND.
    for again in [1, badge] {
        bench.refuses(invalid, |t| t.derive(a, minted, 1, 5, again));
    }
    for mask in [2, 4, 8, 14] {
        bench.refuses(invalid, |t| t.derive(a, root, mask, 5, 1));
    }
    // On every other kind that is derived.
    for index in [0, 1, 4, 6] {
        let (kind, object) = objects[index];
        let other = bench.root(a, 5, kind, object, 5);
        bench.refuses(invalid, |t| t.derive(a, other, 1, 6, 1));
        bench.drop(a, other);
    }
}

/// A record is that of a reply alone, which no count includes and which is
/// neither derived nor copied.
#[test]
fn a_reply_keeps_its_record_and_counts_for_no_object() {
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let (a, b, objects) = furnished(&mut bench);
    for (kind, object) in objects {
        if kind != ObjectKind::Reply {
            let install = |t: &mut Bench<'_>| t.installs(b, 0, kind, object, (1, 1));
            bench.refuses(CapabilityError::InvalidBadge, install);
        }
    }
    let (kind, caller) = objects[3];
    let reply = bench.write(|t| t.installs(b, 0, kind, caller, (1, 77)));
    let reply = reply.expect("a reply");
    let found = bench
        .lookup(b, reply, kind, Rights::REPLY)
        .expect("a reply");
    assert_eq!((found.object, found.badge), (caller, 77));
    assert_eq!((bench.count(caller), bench.used(b)), (Ok(0), 1));
    let denied = CapabilityError::PermissionDenied;
    bench.refuses(denied, |t| t.derive(b, reply, 1, 1, 0));
    bench.refuses(denied, |t| t.copy(b, reply, 1));
    // It is no capability to the thread, and a reply whose thread has gone
    // is stale.
    let thread = |t: &mut Bench<'_>| t.lookup(b, reply, ObjectKind::Thread, Rights::REPLY);
    bench.refuses(CapabilityError::WrongType, thread);
    assert_eq!(bench.release(&[caller]), Ok(()));
    let stale = CapabilityError::StaleReference;
    bench.refuses(stale, |t| t.lookup(b, reply, kind, Rights::REPLY));
    bench.drop(b, reply);
    assert_eq!((bench.used(a), bench.used(b)), (0, 0));
}

/// A chain of 16 derivations below a root holds, one more is refused, and
/// the close of an ancestor in the middle makes room for one.
#[test]
fn a_chain_ends_at_sixteen_live_ancestors() {
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let (a, thread) = bench.process();
    let kind = ObjectKind::Thread;
    let mut last = bench.write(|t| t.install(a, 0, kind, thread, ALL));
    for slot in 1..=16 {
        let source = last.expect("a capability");
        last = match slot % 2 {
            0 => bench.write(|t| t.copy(a, source, slot)),
            _ => bench.write(|t| t.derive(a, source, ALL, slot, 0)),
        };
        assert_eq!(last, Ok(handle(slot, 1)));
        let path = bench.entry(a.slot, slot as u32).path;
        for (above, named) in (0..slot).rev().zip(path) {
            assert_eq!(named, reference(a, handle(above, 1)));
        }
        assert!(
            path[slot as usize..]
                .iter()
                .all(|named| *named == EntryRef::NONE)
        );
    }
    let last = last.expect("the end");
    let deeper = CapabilityError::DepthExceeded;
    bench.refuses(deeper, |t| t.derive(a, last, 1, 17, 0));
    bench.refuses(deeper, |t| t.copy(a, last, 17));
    // Its source, one above, has room.
    assert_eq!(
        bench.write(|t| t.copy(a, handle(15, 1), 18)),
        Ok(handle(18, 1))
    );
    assert_eq!(bench.write(|t| t.close(a, handle(7, 1))), Ok(()));
    let longer = bench.write(|t| t.copy(a, last, 17)).expect("a copy");
    bench.refuses(deeper, |t| t.copy(a, longer, 19));
    // The path of the copy leaves the closed one out.
    let expected = (0..=16).rev().filter(|slot| *slot != 7);
    let path = bench.entry(a.slot, 17).path;
    for (above, named) in expected.zip(path) {
        assert_eq!(named, reference(a, handle(above, 1)));
    }
}

/// The errors of a derivation in the order of its checks.
const ORDER: [CapabilityError; 12] = [
    CapabilityError::InvalidRights,
    CapabilityError::InvalidSlot,
    CapabilityError::InvalidHandle,
    CapabilityError::NoCapability,
    CapabilityError::StaleHandle,
    CapabilityError::StaleReference,
    CapabilityError::PermissionDenied,
    CapabilityError::RevocationPending,
    CapabilityError::TransferPending,
    CapabilityError::InvalidBadge,
    CapabilityError::SlotOccupied,
    CapabilityError::DepthExceeded,
];

/// An entry that gives a child of a capability.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Way {
    Derives,
    Copies,
    /// `reserve`, in the table of another process.
    Reserves(TransferMode),
}

/// Every set of broken checks of a derivation, of a copy and of a
/// reservation gives the error of the first of them, on entries that the
/// same write set has changed. The copy makes neither the check of a mask nor
/// that of a badge, and the reservation, which keeps the badge of its source,
/// not the latter. A second round breaks the checks of the rights, the mark
/// and the target in another way: the source has GRANT but not the right of
/// the mask, the mark is its own and not that of an ancestor, and the target
/// has retired.
#[test]
fn a_child_gives_the_error_of_its_first_broken_check() {
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let ((a, _), (b, _)) = (bench.process(), bench.process());
    let endpoint = bench.endpoint(a);
    let kind = ObjectKind::Endpoint;
    let mut last = bench.write(|t| t.install(a, 0, kind, endpoint, ALL));
    for slot in 1..=16 {
        last = bench.write(|t| t.copy(a, last.expect("a capability"), slot));
    }
    let ways = [
        (Way::Derives, a),
        (Way::Copies, a),
        (Way::Reserves(TransferMode::Copy), b),
        (Way::Reserves(TransferMode::Move), b),
    ];
    let rounds = ways.into_iter().flat_map(|way| [(way, false), (way, true)]);
    for ((way, receiver), other) in rounds {
        let mut order = ORDER;
        if other {
            order[10] = CapabilityError::GenerationExhausted;
        }
        for broken in 0..1_u32 << 12 {
            let breaks = |check: u32| broken & 1 << check != 0;
            // The source is slot 16 with its 16 ancestors, or slot 15.
            let source = 15 + breaks(11) as u32;
            bench.alter(0, source, |entry| {
                if breaks(3) {
                    entry.state = EntryState::ReservedCopy;
                }
                if breaks(5) {
                    entry.object.generation += 1;
                }
                if breaks(6) {
                    entry.rights = Rights(if other { 4 } else { 11 });
                }
                if breaks(8) {
                    entry.moving = reference(a, handle(9, 1));
                }
                entry.badge = breaks(9) as u64;
            });
            if breaks(7) {
                let marked = if other { source } else { 3 };
                bench.alter(0, marked, |entry| {
                    entry.revocation = RevocationMark::Removing
                });
            }
            if breaks(10) {
                let state = [EntryState::ReservedMove, EntryState::Retired][other as usize];
                bench.alter(receiver.slot, 17, |entry| *entry = blank(state, 1, 1));
            }
            let named = if breaks(2) { 20 } else { source as u64 };
            let named = handle(named, 1 + breaks(4) as u64);
            let slot = if breaks(1) { 20 } else { 17 };
            let mask = !breaks(0) as u64;
            let filled = match way {
                Way::Derives => bench.derive(a, named, mask, slot, breaks(9) as u64 * 5),
                Way::Copies => bench.copy(a, named, slot),
                Way::Reserves(mode) => {
                    let reserved = bench.reserve(a, named, mask, mode, (receiver, slot));
                    reserved.map(|made| handle(made.slot as u64, made.generation))
                }
            };
            let checked = |check: &u32| match check {
                0 => way != Way::Copies,
                6 => !(way == Way::Copies && other),
                9 => way == Way::Derives,
                _ => true,
            };
            let first = (0..12).filter(checked).find(|check| breaks(*check));
            let expected = first.map(|first| order[first as usize]);
            assert_eq!(filled.err(), expected, "{broken:#014b} {way:?} {other}");
            bench.discard();
        }
    }
}

/// The checks of a reservation made apart, on entries that the write set in
/// progress has changed: for every set of broken checks `check_source`,
/// `check_slot` and `check_depth` give the error of the first of their own,
/// and `reserve` that of the first of all; an ancestor that is gone counts
/// no more for the depth.
#[test]
fn the_checks_made_apart_give_the_errors_of_a_reservation() {
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let ((a, _), (b, _)) = (bench.process(), bench.process());
    let endpoint = bench.endpoint(a);
    let mut last = bench.root(a, 0, ObjectKind::Endpoint, endpoint, ALL);
    for slot in 1..=16 {
        last = bench.child(a, last, ALL, slot, 0);
    }
    // The checks 1 to 8, 10 and 11 of `ORDER`: no mask and no badge.
    let sets = (0..1_u32 << 12).filter(|broken| broken & (1 | 1 << 9) == 0);
    for (broken, other) in sets.flat_map(|broken| [(broken, false), (broken, true)]) {
        let breaks = |check: u32| broken & 1 << check != 0;
        let source = 15 + breaks(11) as u32;
        bench.alter(0, source, |entry| {
            if breaks(3) {
                entry.state = EntryState::ReservedMove;
            }
            if breaks(5) {
                entry.object.generation += 1;
            }
            if breaks(6) {
                entry.rights = Rights(if other { 4 } else { 11 });
            }
            if breaks(8) {
                entry.moving = reference(b, handle(9, 1));
            }
        });
        if breaks(7) {
            let marked = if other { source } else { 3 };
            bench.alter(0, marked, |entry| {
                entry.revocation = RevocationMark::Removing
            });
        }
        if breaks(10) {
            let state = [EntryState::Usable, EntryState::Retired][other as usize];
            bench.alter(b.slot, 17, |entry| *entry = blank(state, 1, 1));
        }
        let first = |checks: u32| {
            let first = (1..12).find(|check| broken & checks & 1 << check != 0)?;
            Some(match (first, other) {
                (10, true) => CapabilityError::GenerationExhausted,
                _ => ORDER[first as usize],
            })
        };
        let slot = if breaks(1) { 20 } else { 17 };
        let named = if breaks(2) { 20 } else { source as u64 };
        let named = handle(named, 1 + breaks(4) as u64);
        let entry = reference(a, handle(source as u64, 1));
        let (tables, table, buffer) = (&bench.tables, &bench.table, &bench.buffer);
        let found = tables.check_source(table, buffer, a, named, Rights(1));
        assert_eq!(found, first(0x1fc).map_or(Ok(entry), Err), "{broken:#014b}");
        let target = tables.check_slot(table, buffer, b, slot);
        assert_eq!(target.err(), first(1 << 1 | 1 << 10), "{broken:#014b}");
        let depth = tables.check_depth(table, buffer, entry);
        assert_eq!(depth.err(), first(1 << 11), "{broken:#014b}");
        let reserved = bench.reserve(a, named, 1, TransferMode::Copy, (b, slot));
        assert_eq!(reserved.err(), first(!0), "{broken:#014b} {other}");
        bench.discard();
    }
    bench.alter(0, 7, |entry| *entry = blank(EntryState::Empty, 2, 1));
    let (tables, table, leaf) = (&bench.tables, &bench.table, reference(a, last));
    assert_eq!(tables.check_depth(table, &bench.buffer, leaf), Ok(()));
}

/// The source of a transfer may be of any kind that has GRANT: a reply and
/// the device directory have not.
#[test]
fn a_source_is_of_any_kind_with_grant() {
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let (a, _, objects) = furnished(&mut bench);
    for (slot, (kind, object)) in (0..).zip(objects) {
        let source = bench.root(a, slot, kind, object, defined(kind));
        let (tables, table, buffer) = (&bench.tables, &bench.table, &bench.buffer);
        let found = tables.check_source(table, buffer, a, source, Rights(1));
        let granted = has(defined(kind), 4).then(|| reference(a, source));
        let expected = granted.ok_or(CapabilityError::PermissionDenied);
        assert_eq!(found, expected, "{kind:?}");
    }
}

/// The same for an installation: the rights of the kind, the slot, the pool
/// and the liveness of the reference, the record and the target.
#[test]
fn an_installation_gives_the_error_of_its_first_broken_check() {
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let (a, thread) = bench.process();
    let order = [
        CapabilityError::InvalidRights,
        CapabilityError::InvalidSlot,
        CapabilityError::WrongPool,
        CapabilityError::StaleReference,
        CapabilityError::InvalidBadge,
        CapabilityError::SlotOccupied,
    ];
    for state in [EntryState::Usable, EntryState::Retired] {
        for broken in 0..64_u32 {
            let breaks = |check: u32| broken & 1 << check != 0;
            bench.alter(0, 0, |entry| {
                if breaks(5) {
                    *entry = blank(state, 1, 1);
                }
            });
            let object = ObjectRef {
                pool: thread.pool + breaks(2) as u64,
                generation: thread.generation + breaks(3) as u64,
                ..thread
            };
            let rights = [15, 16][breaks(0) as usize];
            let slot = [0, 20][breaks(1) as usize];
            let record = breaks(4) as u64;
            let kind = ObjectKind::Thread;
            let filled = bench.installs(a, slot, kind, object, (rights, record));
            let expected = match (0..6).find(|check| breaks(*check)) {
                Some(5) if state == EntryState::Retired => {
                    Some(CapabilityError::GenerationExhausted)
                }
                first => first.map(|first| order[first as usize]),
            };
            assert_eq!(filled.err(), expected, "{broken:#08b} {state:?}");
            bench.discard();
        }
    }
}

/// One write set allocates a process and an endpoint of it and gives the
/// process the first capability of each, a child and a grandchild; the reads
/// of the object table see them only after the commit.
#[test]
fn the_write_set_that_allocates_an_object_installs_its_first_capability() {
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let kernel = ObjectOwner::Kernel;
    let process = bench.occupy(0, AllocClass::Ordinary, kernel);
    let process = process.expect("a free slot");
    let owner = ObjectOwner::Process(process);
    let endpoint = bench.occupy(2, AllocClass::Ordinary, owner);
    let endpoint = endpoint.expect("a free slot");
    let kind = ObjectKind::Endpoint;
    let own = bench.install(process, 0, ObjectKind::Process, process, 31);
    let root = bench.install(process, 1, kind, endpoint, ALL);
    let child = bench.derive(process, root.expect("a root"), 5, 2, 9);
    let leaf = bench.copy(process, child.expect("a child"), 3);
    let look = |t: &mut Bench<'_>, handle, kind| t.lookup(process, handle, kind, Rights::GRANT);
    let empty = CapabilityError::NoCapability;
    assert_eq!(look(&mut bench, handle(3, 1), kind), Err(empty));
    let stale = Err(CapabilityError::StaleReference);
    assert_eq!(
        (bench.count(process), bench.count(endpoint)),
        (stale, stale)
    );
    bench.commit(FaultPoint::NONE).expect("a commit");
    assert_eq!(
        (bench.count(process), bench.count(endpoint)),
        (Ok(1), Ok(3))
    );
    assert_eq!(bench.used(process), 4);
    assert!(look(&mut bench, own.expect("a root"), ObjectKind::Process).is_ok());
    let found = look(&mut bench, leaf.expect("a copy"), kind);
    let found = found.expect("the grandchild");
    assert_eq!((found.object, found.badge), (endpoint, 9));
}
