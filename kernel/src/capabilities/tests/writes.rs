//! The write sets of the entries: every error leaves the tables, the counts
//! and the quota records as they were, on the copies as in the tables; a
//! write phase that stops leaves them so too; and each entry stages exactly
//! the items of the contract, which its largest write set reaches.
//!
//! Feature: krepi.kernel.capabilities

use super::*;

use TransferMode::{Copy, Move};

/// The processes, the objects and the handles of a bench in which every
/// error of the entries has a call that gives it.
struct Scene {
    a: ObjectRef,
    /// The receiver of the reservations.
    b: ObjectRef,
    thread: ObjectRef,
    endpoint: ObjectRef,
    /// The root, with every right, and its child with SEND and a badge.
    root: Handle,
    child: Handle,
    /// A capability of a released thread, one whose revocation is pending,
    /// with a child, and the source of a pending move.
    gone: Handle,
    marked: Handle,
    below: Handle,
    moving: Handle,
    /// A pending copy of the marked one and the pending move, in slots 0 and
    /// 1 of the receiver.
    copied: EntryRef,
    moved: EntryRef,
    /// The end of a chain with 16 ancestors.
    end: Handle,
}

/// The slots of the scene that hold no capability: an empty and a retired
/// one.
const EMPTY: u64 = 5;
const RETIRED: u64 = 6;

/// The record of the scene, with room for its chain.
const WIDE: [u32; 12] = [4, 6, 3, 2, 1, 40, 1, 0, 0, 0, 0, 0];

fn scene(bench: &mut Bench<'_>) -> Scene {
    let ((a, thread), (b, other)) = (bench.process(), bench.process());
    let endpoint = bench.endpoint(a);
    let kind = ObjectKind::Endpoint;
    let root = bench.root(a, 0, kind, endpoint, ALL);
    let child = bench.child(a, root, 1, 1, 9);
    let gone = bench.root(a, 2, ObjectKind::Thread, other, ALL);
    let marked = bench.root(a, 3, kind, endpoint, ALL);
    let moving = bench.root(a, 4, kind, endpoint, ALL);
    let below = bench.child(a, marked, ALL, 13, 0);
    let copied = bench.reservation(a, marked, 1, Copy, (b, 0));
    let moved = bench.reservation(a, moving, 1, Move, (b, 1));
    let pending = bench.write(|t| t.revoke(a, marked));
    assert_eq!(pending, Ok(RevokeResult::Again));
    assert_eq!(bench.release(&[other]), Ok(()));
    let retired = blank(EntryState::Retired, LAST_GENERATION, 1);
    bench.put(0, RETIRED as u32, |entry| *entry = retired);
    let mut end = root;
    for slot in 20..36 {
        end = bench.child(a, end, ALL, slot, 0);
    }
    Scene {
        a,
        b,
        thread,
        endpoint,
        root,
        child,
        gone,
        marked,
        below,
        moving,
        copied,
        moved,
        end,
    }
}

/// Runs the scene once for each error: the call is refused before and after
/// another entry has changed the copies, and the commit of the write set
/// writes nothing of the refused call.
fn unchanged<T: core::fmt::Debug + PartialEq>(
    error: CapabilityError,
    call: impl Fn(&mut Bench<'_>, &Scene) -> Result<T, CapabilityError>,
) {
    let mut store = Store::new(WIDE);
    let mut bench = Bench::new(&mut store, WIDE);
    let scene = scene(&mut bench);
    bench.refuses(error, |t| call(t, &scene));
    let before = bench.state();
    bench.commit(FaultPoint::NONE).expect("a commit");
    assert_eq!(bench.state(), before, "{error:?}");
    let filled = bench.copy(scene.a, scene.root, 10);
    assert_eq!(filled, Ok(handle(10, 1)));
    bench.refuses(error, |t| call(t, &scene));
    let after = bench.state();
    bench.commit(FaultPoint::NONE).expect("a commit");
    assert_eq!(bench.state(), after, "{error:?}");
    assert_ne!(after, before);
}

#[test]
fn a_refused_call_changes_nothing() {
    let endpoint = ObjectKind::Endpoint;
    let look =
        |t: &mut Bench<'_>, s: &Scene, handle, kind, rights| t.lookup(s.a, handle, kind, rights);
    let send = Rights::SEND;
    use CapabilityError as E;
    unchanged(E::InvalidRights, |t, s| t.derive(s.a, s.root, 0, EMPTY, 0));
    unchanged(E::InvalidRights, |t, s| t.derive(s.a, s.root, 32, EMPTY, 0));
    unchanged(E::InvalidRights, |t, s| {
        t.install(s.a, EMPTY, endpoint, s.endpoint, 16)
    });
    unchanged(E::InvalidSlot, |t, s| t.derive(s.a, s.root, 1, 40, 0));
    unchanged(E::InvalidSlot, |t, s| t.copy(s.a, s.root, 65_536));
    unchanged(E::InvalidSlot, |t, s| {
        t.install(s.a, 40, endpoint, s.endpoint, 1)
    });
    for slot in [40, 65_535] {
        let beyond = handle(slot, 1);
        unchanged(E::InvalidHandle, |t, s| look(t, s, beyond, endpoint, send));
        unchanged(E::InvalidHandle, |t, s| t.derive(s.a, beyond, 1, EMPTY, 0));
        unchanged(E::InvalidHandle, |t, s| t.copy(s.a, beyond, EMPTY));
        unchanged(E::InvalidHandle, |t, s| t.close(s.a, beyond));
    }
    for slot in [EMPTY, RETIRED] {
        let forged = handle(slot, 1);
        unchanged(E::NoCapability, |t, s| look(t, s, forged, endpoint, send));
        unchanged(E::NoCapability, |t, s| t.derive(s.a, forged, 1, EMPTY, 0));
        unchanged(E::NoCapability, |t, s| t.copy(s.a, forged, EMPTY));
        unchanged(E::NoCapability, |t, s| t.close(s.a, forged));
    }
    let stale = handle(0, 2);
    unchanged(E::StaleHandle, |t, s| look(t, s, stale, endpoint, send));
    unchanged(E::StaleHandle, |t, s| t.derive(s.a, stale, 1, EMPTY, 0));
    unchanged(E::StaleHandle, |t, s| t.copy(s.a, stale, EMPTY));
    unchanged(E::StaleHandle, |t, s| t.close(s.a, stale));
    let thread = ObjectKind::Thread;
    unchanged(E::WrongType, |t, s| look(t, s, s.root, thread, send));
    unchanged(E::WrongPool, |t, s| {
        t.install(s.a, EMPTY, thread, s.endpoint, 1)
    });
    unchanged(E::WrongPool, |t, s| t.count(ObjectRef { pool: 9, ..s.a }));
    unchanged(E::StaleReference, |t, s| look(t, s, s.gone, thread, send));
    unchanged(E::StaleReference, |t, s| t.derive(s.a, s.gone, 1, EMPTY, 0));
    unchanged(E::StaleReference, |t, s| t.copy(s.a, s.gone, EMPTY));
    unchanged(E::StaleReference, |t, s| {
        let slot = s.endpoint.slot + 1;
        let other = ObjectRef { slot, ..s.endpoint };
        t.install(s.a, EMPTY, endpoint, other, 1)
    });
    unchanged(E::StaleReference, |t, s| {
        t.count(ObjectRef {
            generation: 2,
            ..s.thread
        })
    });
    unchanged(E::PermissionDenied, |t, s| {
        look(t, s, s.child, endpoint, Rights::RECEIVE)
    });
    unchanged(E::PermissionDenied, |t, s| {
        t.derive(s.a, s.root, 17, EMPTY, 0)
    });
    unchanged(E::PermissionDenied, |t, s| {
        t.derive(s.a, s.child, 1, EMPTY, 0)
    });
    unchanged(E::PermissionDenied, |t, s| t.copy(s.a, s.child, EMPTY));
    unchanged(E::RevocationPending, |t, s| {
        look(t, s, s.marked, endpoint, send)
    });
    unchanged(E::RevocationPending, |t, s| {
        t.derive(s.a, s.marked, 1, EMPTY, 0)
    });
    unchanged(E::RevocationPending, |t, s| t.copy(s.a, s.marked, EMPTY));
    unchanged(E::RevocationPending, |t, s| t.close(s.a, s.marked));
    unchanged(E::TransferPending, |t, s| {
        look(t, s, s.moving, endpoint, send)
    });
    unchanged(E::TransferPending, |t, s| {
        t.derive(s.a, s.moving, 1, EMPTY, 0)
    });
    unchanged(E::TransferPending, |t, s| t.copy(s.a, s.moving, EMPTY));
    unchanged(E::TransferPending, |t, s| t.close(s.a, s.moving));
    unchanged(E::InvalidBadge, |t, s| t.derive(s.a, s.root, 2, EMPTY, 1));
    unchanged(E::InvalidBadge, |t, s| {
        t.installs(s.a, EMPTY, endpoint, s.endpoint, (1, 1))
    });
    for (slot, error) in [(1, E::SlotOccupied), (RETIRED, E::GenerationExhausted)] {
        unchanged(error, |t, s| t.derive(s.a, s.root, 1, slot, 0));
        unchanged(error, |t, s| t.copy(s.a, s.root, slot));
        unchanged(error, |t, s| t.install(s.a, slot, endpoint, s.endpoint, 1));
    }
    unchanged(E::DepthExceeded, |t, s| t.derive(s.a, s.end, 1, EMPTY, 0));
    unchanged(E::DepthExceeded, |t, s| t.copy(s.a, s.end, EMPTY));
}

/// The source, the rights and the target of a reservation in a scene.
type Reserved<'c> = &'c dyn Fn(&Scene) -> (Handle, u64, (ObjectRef, u64));

/// The same for the entries of a revocation, of a transfer and of a
/// teardown. An abort has no error of its own.
#[test]
fn a_refused_revocation_transfer_or_step_changes_nothing() {
    use CapabilityError as E;
    let reserves = |error: E, call: Reserved<'_>| {
        for mode in [Copy, Move] {
            unchanged(error, |t, s| {
                let (source, rights, to) = call(s);
                t.reserve(s.a, source, rights, mode, to)
            });
        }
    };
    for rights in [0, 32] {
        reserves(E::InvalidRights, &|s| (s.root, rights, (s.b, EMPTY)));
    }
    for slot in [40, 65_536] {
        reserves(E::InvalidSlot, &|s| (s.root, 1, (s.b, slot)));
        unchanged(E::InvalidSlot, |t, s| t.teardown_step(s.a, slot));
    }
    for (slot, generation, error) in [
        (40, 1, E::InvalidHandle),
        (65_535, 1, E::InvalidHandle),
        (EMPTY, 1, E::NoCapability),
        (RETIRED, 1, E::NoCapability),
        (0, 2, E::StaleHandle),
    ] {
        let named = handle(slot, generation);
        reserves(error, &|s| (named, 1, (s.b, EMPTY)));
        unchanged(error, |t, s| t.revoke(s.a, named));
    }
    unchanged(E::NoCapability, |t, s| t.revoke(s.b, handle(0, 1)));
    reserves(E::StaleReference, &|s| (s.gone, 1, (s.b, EMPTY)));
    reserves(E::PermissionDenied, &|s| (s.root, 17, (s.b, EMPTY)));
    reserves(E::PermissionDenied, &|s| (s.child, 1, (s.b, EMPTY)));
    unchanged(E::PermissionDenied, |t, s| t.revoke(s.a, s.child));
    reserves(E::RevocationPending, &|s| (s.marked, 1, (s.b, EMPTY)));
    reserves(E::RevocationPending, &|s| (s.below, 1, (s.b, EMPTY)));
    unchanged(E::RevocationPending, |t, s| t.revoke(s.a, s.below));
    unchanged(E::RevocationPending, |t, s| t.receive(s.copied));
    reserves(E::TransferPending, &|s| (s.moving, 1, (s.b, EMPTY)));
    unchanged(E::TransferPending, |t, s| t.revoke(s.a, s.moving));
    for slot in [0, 1] {
        reserves(E::SlotOccupied, &|s| (s.root, 1, (s.b, slot)));
    }
    reserves(E::GenerationExhausted, &|s| (s.root, 1, (s.a, RETIRED)));
    reserves(E::DepthExceeded, &|s| (s.end, 1, (s.b, EMPTY)));
    for slot in [0, EMPTY, RETIRED] {
        let never = |s: &Scene| reference(s.a, handle(slot, 1));
        unchanged(E::TransferGone, |t, s| t.receive(never(s)));
    }
    unchanged(E::TransferGone, |t, s| {
        let generation = 2;
        t.receive(EntryRef {
            generation,
            ..s.moved
        })
    });
}

/// The deletion that would release an endpoint whose owner is not live is
/// refused before its first write. No call leaves such an endpoint: the test
/// takes it from the usage of the owner, which is then released.
#[test]
fn a_release_without_a_live_owner_changes_nothing() {
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let ((a, _), (owner, thread)) = (bench.process(), bench.process());
    let endpoint = bench.endpoint(owner);
    let root = bench.root(a, 0, ObjectKind::Endpoint, endpoint, ALL);
    let (item, ordinary) = (QuotaItem::Endpoints, AllocClass::Ordinary);
    bench.change_record(owner, |record| record.credit(item, 1, ordinary));
    bench.commit(FaultPoint::NONE).expect("a commit");
    assert_eq!(bench.release(&[owner, thread]), Ok(()));
    let stale = CapabilityError::StaleReference;
    bench.refuses(stale, |t| t.close(a, root));
    bench.refuses(stale, |t| t.teardown_step(a, 0));
    // The capability that is not the last one goes, and the reservation is
    // then the last one.
    let reservation = bench.reservation(a, root, 1, Copy, (a, 1));
    bench.drop(a, root);
    bench.refuses(stale, |t| t.abort(reservation));
    bench.refuses(stale, |t| t.teardown_step(a, 0));
}

/// An endpoint that the write set in progress allocates, for a process that
/// it allocates too, is released with the last of its capabilities in the same
/// write set, by a close and an abort or by a step of a teardown: a deletion
/// reads the object and its owner through the copies.
#[test]
fn an_object_of_the_same_write_set_is_released_in_it() {
    let (item, ordinary) = (QuotaItem::Endpoints, AllocClass::Ordinary);
    let owned = |bench: &mut Bench<'_>| {
        let owner = bench.occupy(0, ordinary, ObjectOwner::Kernel);
        let (owner, limits) = (owner.expect("a free slot"), bench.limits);
        bench.change_record(owner, |record| record.start_root(limits));
        owner
    };
    // The state with the owner alone, in which the two slots of the table and
    // that of the endpoint are free at their next generations.
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    bench.process();
    owned(&mut bench);
    bench.commit(FaultPoint::NONE).expect("a commit");
    let mut expected = bench.state();
    expected.entries[..2].fill(blank(EntryState::Empty, 2, 1));
    expected.slots[(RECORD[0] + RECORD[1]) as usize].generation = 2;
    for steps in [false, true] {
        let mut store = Store::new(RECORD);
        let mut bench = Bench::new(&mut store, RECORD);
        let (a, _) = bench.process();
        let owner = owned(&mut bench);
        let endpoint = bench.occupy(2, ordinary, ObjectOwner::Process(owner));
        let endpoint = endpoint.expect("a free slot");
        bench.change_record(owner, |record| record.charge(item, 1, ordinary));
        let deleted = bench.write(|t| {
            let root = t.install(a, 0, ObjectKind::Endpoint, endpoint, ALL)?;
            let reservation = t.reserve(a, root, 1, Copy, (a, 1))?;
            if steps {
                return t.teardown_step(a, 0).map(|_| ());
            }
            t.close(a, root)?;
            t.abort(reservation).map(|_| ())
        });
        assert_eq!(deleted, Ok(()));
        assert_eq!(bench.state(), expected);
    }
}

/// The charge of a filling comes before its other writes, so a record at its
/// limit, which no empty slot leaves, refuses it without a change.
#[test]
fn a_charge_beyond_the_table_changes_nothing() {
    // The call with the table of the process at its limit.
    fn full<T>(
        t: &mut Bench<'_>,
        process: ObjectRef,
        call: impl FnOnce(&mut Bench<'_>) -> Result<T, CapabilityError>,
    ) -> Result<T, CapabilityError> {
        let (item, ordinary) = (QuotaItem::CapabilitySlots, AllocClass::Ordinary);
        let left = 40 - t.used(process);
        t.change_record(process, |record| record.charge(item, left, ordinary));
        let filled = call(t);
        t.change_record(process, |record| record.credit(item, left, ordinary));
        filled
    }
    let error = CapabilityError::Object(ObjectError::QuotaExceeded);
    unchanged(error, |t, s| full(t, s.a, |t| t.copy(s.a, s.root, EMPTY)));
    for mode in [Copy, Move] {
        unchanged(error, |t, s| {
            let to = (s.b, EMPTY);
            full(t, s.b, |t| t.reserve(s.a, s.root, 1, mode, to))
        });
    }
}

/// A call, or several, of a write set.
type Calls<'c> = &'c dyn Fn(&mut Bench<'_>) -> Result<(), CapabilityError>;

/// A commit that stops at a fault-injection point after an installation, a
/// derivation, a copy, the closes that splice children and that release an
/// endpoint, the parts of a transfer, those of a revocation and a step of a
/// teardown leaves the tables, the counts and the records as before, and the
/// same calls succeed after it.
#[test]
fn a_write_phase_that_stops_changes_nothing() {
    let mut store = Store::new(WIDE);
    let mut bench = Bench::new(&mut store, WIDE);
    let s = scene(&mut bench);
    let second = bench.endpoint(s.a);
    let kind = ObjectKind::Endpoint;
    let last = bench.root(s.a, 7, kind, second, ALL);
    let top = handle(20, 1);
    let calls: [Calls<'_>; 14] = [
        &|t| t.install(s.a, 8, kind, s.endpoint, 1).map(|_| ()),
        &|t| t.derive(s.a, s.root, 5, 9, 3).map(|_| ()),
        &|t| t.copy(s.a, s.root, 10).map(|_| ()),
        &|t| t.close(s.a, s.root),
        &|t| t.close(s.a, last),
        &|t| {
            t.install(s.a, 11, ObjectKind::Thread, s.thread, ALL)?;
            t.derive(s.a, handle(11, 1), 5, 12, 0)?;
            t.close(s.a, handle(11, 1))
        },
        &|t| t.reserve(s.a, top, 1, Copy, (s.b, 2)).map(|_| ()),
        &|t| t.receive(reference(s.b, handle(2, 1))).map(|_| ()),
        &|t| t.receive(s.moved).map(|_| ()),
        &|t| t.abort(s.copied).map(|_| ()),
        // The last step of a pending revocation, the pending transition of
        // another and its first step.
        &|t| t.revoke(s.a, s.marked).map(|_| ()),
        &|t| t.revoke(s.a, top).map(|_| ()),
        &|t| t.revoke(s.a, top).map(|_| ()),
        &|t| t.teardown_step(s.a, 0).map(|_| ()),
    ];
    for call in calls {
        let before = bench.state();
        assert_eq!(call(&mut bench), Ok(()));
        let stopped = bench.commit(FaultPoint::armed());
        assert_eq!(stopped, Err(ObjectError::InjectedFault));
        assert_eq!(bench.state(), before);
        assert_eq!(bench.write(call), Ok(()));
        assert_ne!(bench.state(), before);
    }
    assert!(bench.table.resolve(second, kind).is_err());
}

/// Checks the items that the call stages: with room for any fewer it is
/// refused and changes no copy; with room for them it succeeds, a commit
/// that stops at a fault-injection point changes nothing, and one that does
/// not writes the change.
fn stages(bench: &mut Bench<'_>, items: usize, call: impl Fn(&mut Bench<'_>) -> bool) {
    stage(bench, items, true, call);
}

/// The same for a call of several parts, the commit of a move and the steps
/// of several deletions: a refusal can leave the first of them on the copies,
/// which the discard takes back.
fn parts_stage(bench: &mut Bench<'_>, items: usize, call: impl Fn(&mut Bench<'_>) -> bool) {
    stage(bench, items, false, call);
}

/// The two checks above; `whole` says that a refusal changes no copy.
fn stage(bench: &mut Bench<'_>, items: usize, whole: bool, call: impl Fn(&mut Bench<'_>) -> bool) {
    let fill = |bench: &mut Bench<'_>, room: usize| {
        for number in 0..WRITE_SET_CAPACITY - room {
            bench.stage(&[WriteKey::Other(number as u64)]);
        }
    };
    let before = bench.state();
    for room in 0..items {
        fill(bench, room);
        assert!(!call(bench), "more than {room} items");
        assert!(!whole || bench.state() == before, "{room} items");
        bench.discard();
        assert_eq!(bench.state(), before, "{room} items");
    }
    fill(bench, items);
    assert!(call(bench), "within {items} items");
    let stopped = bench.commit(FaultPoint::armed());
    assert_eq!(stopped, Err(ObjectError::InjectedFault));
    assert_eq!(bench.state(), before);
    fill(bench, items);
    assert!(call(bench), "within {items} items");
    bench.commit(FaultPoint::NONE).expect("a commit");
    assert_ne!(bench.state(), before);
}

/// Whether the call succeeds or finds no room, the only two results of a
/// call whose checks pass.
fn fits<T: core::fmt::Debug>(result: Result<T, CapabilityError>) -> bool {
    let full = CapabilityError::Object(ObjectError::WriteSetFull);
    result.map_err(|error| assert_eq!(error, full)).is_ok()
}

#[test]
fn each_entry_stages_the_items_of_the_contract() {
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let ((a, _), (b, thread)) = (bench.process(), bench.process());
    let kind = ObjectKind::Thread;
    stages(&mut bench, 3, |t| fits(t.install(a, 0, kind, thread, ALL)));
    let root = handle(0, 1);
    // The first child has no former sibling, and a later one has.
    stages(&mut bench, 4, |t| fits(t.derive(a, root, ALL, 1, 0)));
    stages(&mut bench, 5, |t| fits(t.derive(a, root, ALL, 2, 0)));
    stages(&mut bench, 5, |t| fits(t.copy(a, root, 3)));
    for slot in [4, 5] {
        bench.child(a, handle(2, 1), ALL, slot, 0);
    }
    // With both siblings, two children, the parent and the two slots.
    stages(&mut bench, 8, |t| fits(t.close(a, handle(2, 1))));
    // The last capability of an endpoint of another process.
    let endpoint = bench.endpoint(b);
    let last = bench.root(a, 9, ObjectKind::Endpoint, endpoint, 1);
    stages(&mut bench, 5, |t| fits(t.close(a, last)));

    // Every relative in the table of another process, and the release: the
    // count that the test sets below the filled entries makes the largest
    // write set, which a state that the entries leave never needs.
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let (closer, endpoint, handle) = close::largest(&mut bench);
    bench
        .table
        .set_capability_count(Pool::Endpoint, endpoint.slot, 1);
    stages(&mut bench, 10, |t| fits(t.close(closer, handle)));
    let gone = bench.count(endpoint);
    assert_eq!(gone, Err(CapabilityError::StaleReference));
}

/// The parts of a transfer. A commit of a move writes the reservation, the
/// source, both siblings of the source, its first child, its nearest
/// ancestor, its object and its table: its last child is the reservation,
/// which keeps the object, so no state reaches the bound of 9. An abort
/// writes the reservation, its siblings, its source, the object and the
/// table of the receiver, and two items more when it releases the object,
/// for which the test sets the count below the filled entries.
#[test]
fn a_transfer_stages_the_items_of_the_contract() {
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let ((a, _), (b, _), (c, _)) = (bench.process(), bench.process(), bench.process());
    let endpoint = bench.endpoint(c);
    let root = bench.root(a, 0, ObjectKind::Endpoint, endpoint, ALL);
    let [moving, source, _] = [1, 2, 3].map(|slot| bench.child(a, root, ALL, slot, 0));
    // Without a former last child, and with one.
    let reserve =
        |t: &mut Bench<'_>, source, mode, slot| fits(t.reserve(a, source, 1, mode, (b, slot)));
    stages(&mut bench, 4, |t| reserve(t, source, Copy, 0));
    stages(&mut bench, 5, |t| reserve(t, source, Copy, 1));
    stages(&mut bench, 5, |t| reserve(t, source, Move, 2));
    let reserved = |slot| reference(b, handle(slot, 1));
    stages(&mut bench, 1, |t| fits(t.receive(reserved(0))));
    parts_stage(&mut bench, 8, |t| fits(t.receive(reserved(2))));

    for slot in 3..7 {
        bench.reservation(a, moving, 1, Copy, (b, slot));
    }
    stages(&mut bench, 6, |t| fits(t.abort(reserved(4))));
    let slot = endpoint.slot;
    bench.table.set_capability_count(Pool::Endpoint, slot, 1);
    stages(&mut bench, 8, |t| fits(t.abort(reserved(5))));
    assert!(bench.count(endpoint).is_err());
}

/// The record of the largest steps: six processes, for the tables and the
/// owners that they reach.
const SIX: [u32; 12] = [6, 6, 3, 2, 1, 20, 1, 0, 0, 0, 0, 0];

/// The pending transition writes the target. A step of a revocation writes
/// for each of four descendants the entry, the next sibling, the parent and
/// the table, all others than those of the other three here, and the object
/// once, which every descendant of a target names; two items more release
/// it, for which the test sets the count below the filled entries. A
/// removed entry is a first child, without a previous sibling, so no state
/// reaches the bound of 32.
#[test]
fn a_revocation_stages_the_items_of_the_contract() {
    for releases in [false, true] {
        let mut store = Store::new(SIX);
        let mut bench = Bench::new(&mut store, SIX);
        let processes = [(); 6].map(|()| bench.process().0);
        let [holder, owner] = [processes[4], processes[5]];
        let endpoint = bench.endpoint(owner);
        let target = bench.root(holder, 0, ObjectKind::Endpoint, endpoint, ALL);
        // Below the target a chain of parents, each with a leaf in a table of
        // its own and then with a sibling of the leaf, the next of the chain.
        let mut above = target;
        for (number, process) in (0..).zip(&processes[..4]) {
            let parent = bench.child(holder, above, ALL, 2 * number + 1, 0);
            bench.sent(holder, parent, ALL, (*process, 0));
            above = bench.child(holder, parent, ALL, 2 * number + 2, 0);
        }
        stages(&mut bench, 1, |t| fits(t.revoke(holder, target)));
        let mut items = 17;
        if releases {
            let slot = endpoint.slot;
            bench.table.set_capability_count(Pool::Endpoint, slot, 4);
            items += 2;
        }
        parts_stage(&mut bench, items, |t| fits(t.revoke(holder, target)));
        let used = processes.map(|process| bench.used(process));
        assert_eq!(used, [0, 0, 0, 0, 9, 0]);
        assert_eq!(bench.count(endpoint).is_err(), releases);
    }
}

/// A step of a teardown writes for each of four capabilities the items of
/// its close, all others than those of the other three here, with the
/// process slot of the table once: seven each and that slot. For the
/// release of the four objects, two of each pool, whose counts the test sets
/// below the filled entries, it writes the counts of the two pools and the
/// four owners too. Only two pools release an object, so no state reaches the
/// bound of 37.
#[test]
fn a_teardown_stages_the_items_of_the_contract() {
    for releases in [false, true] {
        let mut store = Store::new(SIX);
        let mut bench = Bench::new(&mut store, SIX);
        let processes = [(); 6].map(|()| bench.process().0);
        let [torn, other] = [processes[0], processes[1]];
        let kinds = [ObjectKind::Endpoint, ObjectKind::Notification];
        let objects = [0, 1, 2, 3].map(|number| {
            let kind = kinds[number % 2];
            let object = bench.create(processes[2 + number], kind);
            let object = object.expect("a free slot");
            // The parent, both siblings and both children in one table.
            let slot = |place: u64| 5 * number as u64 + place;
            let root = bench.root(other, slot(0), kind, object, ALL);
            bench.child(other, root, ALL, slot(1), 0);
            let closed = bench.sent(other, root, ALL, (torn, number as u64));
            bench.child(other, root, ALL, slot(2), 0);
            for place in [3, 4] {
                bench.sent(torn, closed, ALL, (other, slot(place)));
            }
            object
        });
        let mut items = 4 * 7 + 1;
        if releases {
            for object in objects {
                let (pool, _) = POOLS[object.pool as usize - 1];
                bench.table.set_capability_count(pool, object.slot, 1);
            }
            items += 2 + 4;
        }
        parts_stage(&mut bench, items, |t| fits(t.teardown_step(torn, 0)));
        assert_eq!((bench.used(torn), bench.used(other)), (0, 20));
        for object in objects {
            assert_eq!(bench.count(object).is_err(), releases);
        }
    }
}
