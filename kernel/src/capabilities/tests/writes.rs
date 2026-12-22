//! The write sets of the entries: every error leaves the tables, the counts
//! and the quota records as they were, on the copies as in the tables; a
//! write phase that stops leaves them so too; and each entry stages exactly
//! the items of the contract, which its largest write set reaches.
//!
//! Feature: krepi.kernel.capabilities

use super::*;

/// The processes, the objects and the handles of a bench in which every
/// error of the entries has a call that gives it.
struct Scene {
    a: ObjectRef,
    thread: ObjectRef,
    endpoint: ObjectRef,
    /// The root, with every right, and its child with SEND and a badge.
    root: Handle,
    child: Handle,
    /// A capability of a released thread, one marked for revocation and the
    /// source of a pending move.
    gone: Handle,
    marked: Handle,
    moving: Handle,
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
    let ((a, thread), (_, other)) = (bench.process(), bench.process());
    let endpoint = bench.endpoint(a);
    let kind = ObjectKind::Endpoint;
    let root = bench.root(a, 0, kind, endpoint, ALL);
    let child = bench.child(a, root, 1, 1, 9);
    let gone = bench.root(a, 2, ObjectKind::Thread, other, ALL);
    let marked = bench.root(a, 3, kind, endpoint, ALL);
    let moving = bench.root(a, 4, kind, endpoint, ALL);
    assert_eq!(bench.release(&[other]), Ok(()));
    bench.put(0, 3, |entry| entry.revocation = RevocationMark::Removing);
    bench.put(0, 4, |entry| entry.moving = reference(a, handle(9, 1)));
    let retired = blank(EntryState::Retired, LAST_GENERATION, 1);
    bench.put(0, RETIRED as u32, |entry| *entry = retired);
    let mut end = root;
    for slot in 20..36 {
        end = bench.child(a, end, ALL, slot, 0);
    }
    Scene {
        a,
        thread,
        endpoint,
        root,
        child,
        gone,
        marked,
        moving,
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

/// The charge of a filling comes before its other writes, so a record at its
/// limit, which no empty slot leaves, refuses it without a change.
#[test]
fn a_charge_beyond_the_table_changes_nothing() {
    unchanged(
        CapabilityError::Object(ObjectError::QuotaExceeded),
        |t, s| {
            let (item, ordinary) = (QuotaItem::CapabilitySlots, AllocClass::Ordinary);
            let left = 40 - t.used(s.a);
            t.change_record(s.a, |record| record.charge(item, left, ordinary));
            let filled = t.copy(s.a, s.root, EMPTY);
            t.change_record(s.a, |record| record.credit(item, left, ordinary));
            filled
        },
    );
}

/// A call, or several, of a write set.
type Calls<'c> = &'c dyn Fn(&mut Bench<'_>) -> Result<(), CapabilityError>;

/// A commit that stops at a fault-injection point after an installation, a
/// derivation, a copy, and the closes that splice children and that release
/// an endpoint leaves the tables, the counts and the records as before, and
/// the same calls succeed after it.
#[test]
fn a_write_phase_that_stops_changes_nothing() {
    let mut store = Store::new(WIDE);
    let mut bench = Bench::new(&mut store, WIDE);
    let s = scene(&mut bench);
    let second = bench.endpoint(s.a);
    let kind = ObjectKind::Endpoint;
    let last = bench.root(s.a, 7, kind, second, ALL);
    let calls: [Calls<'_>; 6] = [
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

/// Checks the items that the call stages: it succeeds with room for them
/// and is refused, without a change, with room for one less.
fn stages(bench: &mut Bench<'_>, items: usize, call: impl Fn(&mut Bench<'_>) -> bool) {
    let fill = |bench: &mut Bench<'_>, room: usize| {
        for number in 0..WRITE_SET_CAPACITY - room {
            bench.stage(&[WriteKey::Other(number as u64)]);
        }
    };
    let before = bench.state();
    fill(bench, items - 1);
    assert!(!call(bench), "more than {items} items");
    assert_eq!(bench.state(), before);
    bench.discard();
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
