//! The deletion of a capability by `close`: its place in the sibling chain
//! that its children take, over the tables of several processes; the last
//! capability of an endpoint or a notification, which releases the object
//! and credits its owner; and the capabilities of an object that is gone.
//!
//! Feature: krepi.kernel.capabilities

use super::*;

/// The entries of a tree over the tables of three processes, at the depths
/// 0, 1 and 2, as transfers would leave it: the root; its children, the
/// previous sibling of the closed one, the closed one and its next sibling;
/// and the first, a middle and the last child of the closed one.
const TREE: [(u32, u32); 7] = [(0, 0), (1, 0), (2, 1), (0, 1), (1, 1), (0, 2), (2, 0)];

/// The indexes of [`TREE`] by their names.
const ROOT: usize = 0;
const PREVIOUS: usize = 1;
const CLOSED: usize = 2;
const NEXT: usize = 3;
const FIRST: usize = 4;
const MIDDLE: usize = 5;
const LAST: usize = 6;

/// The reference of an entry of the tree, or none.
fn named(index: Option<usize>) -> EntryRef {
    match index {
        Some(index) => EntryRef {
            process: TREE[index].0,
            epoch: 1,
            slot: TREE[index].1 as u16,
            generation: 1,
        },
        None => EntryRef::NONE,
    }
}

/// The links `previous`, `next`, `first_child` and `last_child` of an entry
/// of the tree in the tables.
fn links(bench: &Bench<'_>, index: usize) -> [EntryRef; 4] {
    let entry = bench.entry(TREE[index].0, TREE[index].1);
    [
        entry.previous,
        entry.next,
        entry.first_child,
        entry.last_child,
    ]
}

/// Puts the entries of the tree that `present` names into the tables of the
/// three first processes, as capabilities of the object with every right,
/// and charges and counts them.
fn plant(bench: &mut Bench<'_>, present: &[usize], kind: ObjectKind, object: ObjectRef) {
    let has = |index: usize| present.contains(&index).then_some(index);
    let first = |indexes: [usize; 3]| indexes.into_iter().find_map(has);
    let links = |index: usize| match index {
        ROOT => [
            None,
            None,
            first([PREVIOUS, CLOSED, NEXT]),
            first([NEXT, CLOSED, PREVIOUS]),
        ],
        PREVIOUS => [None, has(CLOSED), None, None],
        CLOSED => [
            has(PREVIOUS),
            has(NEXT),
            first([FIRST, MIDDLE, LAST]),
            first([LAST, MIDDLE, FIRST]),
        ],
        NEXT => [has(CLOSED), None, None, None],
        FIRST => [None, first([MIDDLE, LAST, LAST]), None, None],
        MIDDLE => [has(FIRST), has(LAST), None, None],
        _ => [first([MIDDLE, FIRST, FIRST]), None, None, None],
    };
    for &index in present {
        let (process, slot) = TREE[index];
        let path = match index {
            ROOT => [None, None],
            PREVIOUS | CLOSED | NEXT => [has(ROOT), None],
            _ => [Some(CLOSED), has(ROOT)],
        };
        let [previous, next, first_child, last_child] = links(index).map(named);
        bench.alter(process, slot, |entry| {
            *entry = blank(EntryState::Usable, 1, 1);
            entry.kind = kind;
            entry.rights = Rights(ALL as u8);
            entry.object = object;
            entry.path[..2].copy_from_slice(&path.map(named));
            entry.previous = previous;
            entry.next = next;
            entry.first_child = first_child;
            entry.last_child = last_child;
        });
        let holder = ObjectRef {
            pool: 1,
            slot: process,
            generation: 1,
        };
        let (item, ordinary) = (QuotaItem::CapabilitySlots, AllocClass::Ordinary);
        bench.change_record(holder, |record| record.charge(item, 1, ordinary));
    }
    bench.commit(FaultPoint::NONE).expect("a commit");
    let (pool, _) = POOLS[object.pool as usize - 1];
    let count = present.len() as u64;
    bench.table.set_capability_count(pool, object.slot, count);
}

/// The children of a closed capability take its place in their order, for
/// every subset of its relatives, in the tables of three processes; every
/// other field of every entry stays as it was.
#[test]
fn the_children_of_a_closed_capability_take_its_place() {
    let relatives = [ROOT, PREVIOUS, NEXT, FIRST, MIDDLE, LAST];
    for subset in 0..64_usize {
        let has = |index: usize| {
            let at = relatives.iter().position(|relative| *relative == index);
            at.is_some_and(|at| subset & 1 << at != 0)
        };
        let mut store = Store::new(RECORD);
        let mut bench = Bench::new(&mut store, RECORD);
        let (_, thread) = bench.process();
        let (_, (closer, _)) = (bench.process(), bench.process());
        let present: Vec<usize> = (0..7).filter(|i| *i == CLOSED || has(*i)).collect();
        plant(&mut bench, &present, ObjectKind::Thread, thread);
        let before = present.iter().map(|index| {
            let (process, slot) = TREE[*index];
            bench.entry(process, slot)
        });
        let before: Vec<Entry> = before.collect();
        bench.drop(closer, handle(1, 1));
        // The chain of the root, or of no entry, with the children in place.
        let chain = [PREVIOUS, FIRST, MIDDLE, LAST, NEXT];
        let chain: Vec<usize> = chain.into_iter().filter(|index| has(*index)).collect();
        for (at, index) in chain.iter().enumerate() {
            let previous = at.checked_sub(1).map(|at| chain[at]);
            let next = chain.get(at + 1).copied();
            let expected = [previous, next, None, None].map(named);
            assert_eq!(links(&bench, *index), expected, "{subset:#08b} {index}");
        }
        if has(ROOT) {
            let ends = [None, None, chain.first().copied(), chain.last().copied()];
            assert_eq!(links(&bench, ROOT), ends.map(named), "{subset:#08b}");
        }
        for (index, before) in present.iter().zip(before) {
            let after = bench.entry(TREE[*index].0, TREE[*index].1);
            let [previous, next, first_child, last_child] = links(&bench, *index);
            let expected = match *index {
                CLOSED => blank(EntryState::Empty, 2, 1),
                _ => Entry {
                    previous,
                    next,
                    first_child,
                    last_child,
                    ..before
                },
            };
            assert_eq!(after, expected);
        }
        assert_eq!(bench.count(thread), Ok(present.len() as u64 - 1));
    }
}

/// The tree of the largest write set of a close: every relative of the entry
/// to close, for an endpoint of a fourth process, whose count a test makes 1
/// so that the close also releases it. It gives the holder of the entry, the
/// endpoint and the handle.
pub(super) fn largest(bench: &mut Bench<'_>) -> (ObjectRef, ObjectRef, Handle) {
    let processes = [(); 4].map(|()| bench.process().0);
    let owner = processes[3];
    let endpoint = bench.endpoint(owner);
    plant(
        bench,
        &[0, 1, 2, 3, 4, 5, 6],
        ObjectKind::Endpoint,
        endpoint,
    );
    let (process, slot) = TREE[CLOSED];
    (
        processes[process as usize],
        endpoint,
        handle(slot as u64, 1),
    )
}

/// An endpoint and a notification live until the deletion of their last
/// capability in any table, whose write set frees the slot at its next
/// generation and credits the owner; the kernel domain is credited for an
/// object of its own, for which the test gives it a limit.
#[test]
fn the_last_capability_releases_its_object_and_credits_the_owner() {
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let ((a, _), (b, _), (c, _)) = (bench.process(), bench.process(), bench.process());
    for (kind, pool, item) in [
        (ObjectKind::Endpoint, Pool::Endpoint, QuotaItem::Endpoints),
        (
            ObjectKind::Notification,
            Pool::Notification,
            QuotaItem::Notifications,
        ),
    ] {
        let object = bench.create(c, kind).expect("a free slot");
        let empty = bench.table.counts(pool).free;
        let roots = [a, b].map(|holder| bench.root(holder, 0, kind, object, ALL));
        let child = bench.child(b, roots[1], 1, 1, 0);
        let closes = [(b, roots[1]), (a, roots[0]), (b, child)];
        for (left, (holder, handle)) in [2, 1, 0].into_iter().zip(closes) {
            assert_eq!(bench.usage(c, item).ordinary, 1);
            assert!(bench.table.resolve(object, kind).is_ok());
            if left == 0 {
                // The object is gone for the later calls of the write set.
                assert_eq!(bench.close(holder, handle), Ok(()));
                let again = bench.install(a, 1, kind, object, 1);
                assert_eq!(again, Err(CapabilityError::StaleReference));
                bench.discard();
            }
            bench.drop(holder, handle);
            let count = if left == 0 {
                Err(CapabilityError::StaleReference)
            } else {
                Ok(left)
            };
            assert_eq!(bench.count(object), count);
        }
        assert_eq!(bench.usage(c, item).ordinary, 0);
        let slot = bench.slot(pool, object.slot).expect("a slot");
        assert_eq!((slot.state, slot.generation), (SlotState::Free, 2));
        assert_eq!(bench.table.capability_count(pool, object.slot), Some(0));
        assert_eq!(bench.table.counts(pool).free, empty + 1);
        assert_eq!([a, b, c].map(|process| bench.used(process)), [0; 3]);
    }

    let endpoint = bench.occupy(2, AllocClass::Ordinary, ObjectOwner::Kernel);
    let endpoint = endpoint.expect("a free slot");
    bench.stage(&[WriteKey::Kernel]);
    let mut record = bench.buffer.record(WriteKey::Kernel).expect("a copy");
    let (item, ordinary) = (QuotaItem::Endpoints, AllocClass::Ordinary);
    record.start_root(bench.limits).expect("no limit yet");
    record.charge(item, 1, ordinary).expect("a charge");
    let set = bench.buffer.set_record(WriteKey::Kernel, record);
    set.expect("a copy");
    let kind = ObjectKind::Endpoint;
    let root = bench.root(a, 0, kind, endpoint, ALL);
    let credited = |bench: &Bench<'_>| bench.state().kernel.expect("a record").usage(item).ordinary;
    assert_eq!(credited(&bench), 1);
    bench.drop(a, root);
    assert_eq!(credited(&bench), 0);
    assert!(bench.table.resolve(endpoint, kind).is_err());
}

/// The other kinds outlive their capabilities.
#[test]
fn other_objects_outlive_their_last_capability() {
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let ((a, thread), (b, _)) = (bench.process(), bench.process());
    for (kind, object) in [
        (ObjectKind::Process, b),
        (ObjectKind::Thread, thread),
        (ObjectKind::DeviceGrant, bench.kernel_object(5)),
    ] {
        let root = bench.root(a, 0, kind, object, ALL);
        assert_eq!(bench.count(object), Ok(1));
        bench.drop(a, root);
        assert_eq!(bench.count(object), Ok(0));
        assert!(bench.table.resolve(object, kind).is_ok());
    }
}

/// The capabilities of a released thread stay stale in their slots until a
/// close, which needs no right and changes no count: neither that of the free
/// slot nor that of the next thread in it.
#[test]
fn a_close_of_a_stale_capability_changes_no_count() {
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let ((a, _), (_, thread)) = (bench.process(), bench.process());
    let kind = ObjectKind::Thread;
    let root = bench.root(a, 0, kind, thread, ALL);
    // REVOKE alone, under the root: a close needs no right.
    let child = bench.child(a, root, 8, 1, 0);
    assert_eq!(bench.release(&[thread]), Ok(()));
    let stale = CapabilityError::StaleReference;
    bench.refuses(stale, |t| t.lookup(a, root, kind, Rights::CONTROL));
    bench.refuses(stale, |t| t.derive(a, root, 1, 2, 0));
    bench.refuses(stale, |t| t.copy(a, root, 2));
    bench.refuses(stale, |t| t.install(a, 2, kind, thread, 1));
    bench.drop(a, root);
    let next = bench.kernel_object(1);
    assert_eq!((next.slot, next.generation), (thread.slot, 2));
    let fresh = bench.root(a, 0, kind, next, ALL);
    assert_eq!(fresh, handle(0, 2));
    bench.drop(a, child);
    assert_eq!((bench.count(next), bench.used(a)), (Ok(1), 1));
}

/// The errors of a close in the order of its checks, on entries that the
/// same write set has changed; it checks neither the object nor a right.
#[test]
fn a_close_gives_the_error_of_its_first_broken_check() {
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let (a, thread) = bench.process();
    let root = bench.root(a, 0, ObjectKind::Thread, thread, ALL);
    assert_eq!(bench.child(a, root, ALL, 1, 0), handle(1, 1));
    let order = [
        CapabilityError::InvalidHandle,
        CapabilityError::NoCapability,
        CapabilityError::StaleHandle,
        CapabilityError::RevocationPending,
        CapabilityError::TransferPending,
    ];
    for broken in 0..64_u32 {
        let breaks = |check: u32| broken & 1 << check != 0;
        bench.alter(0, 1, |entry| {
            if breaks(1) {
                entry.state = EntryState::ReservedMove;
            }
            if breaks(4) {
                entry.moving = reference(a, handle(9, 1));
            }
            (entry.rights, entry.object.generation) = (Rights(0), 9);
        });
        // The mark of the entry or that of its parent.
        bench.alter(0, breaks(5) as u32, |entry| {
            if breaks(3) {
                entry.revocation = RevocationMark::Removing;
            }
        });
        let slot = if breaks(0) { 20 } else { 1 };
        let closed = bench.close(a, handle(slot, 1 + breaks(2) as u64));
        let first = (0..5).find(|check| breaks(*check));
        let expected = first.map(|first| order[first as usize]);
        assert_eq!(closed.err(), expected, "{broken:#08b}");
        bench.discard();
    }
}

/// `count` gives the error of the resolution of its reference: that of a
/// pool number of no pool, and that of an object that is not live.
#[test]
fn a_count_is_that_of_a_live_object_of_a_pool() {
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let (a, thread) = bench.process();
    bench.root(a, 0, ObjectKind::Thread, thread, ALL);
    for (pool, error) in [
        (0, CapabilityError::WrongPool),
        (7, CapabilityError::WrongPool),
        (u64::MAX, CapabilityError::WrongPool),
        (3, CapabilityError::StaleReference),
        (6, CapabilityError::StaleReference),
    ] {
        bench.refuses(error, |t| t.count(ObjectRef { pool, ..thread }));
    }
    for changed in [
        ObjectRef { slot: 1, ..thread },
        ObjectRef { slot: 6, ..thread },
        ObjectRef {
            generation: 0,
            ..thread
        },
        ObjectRef {
            generation: 2,
            ..thread
        },
    ] {
        bench.refuses(CapabilityError::StaleReference, |t| t.count(changed));
    }
    let directory = ObjectRef { pool: 5, ..thread };
    let counts = [thread, a, directory].map(|object| bench.count(object));
    assert_eq!(counts, [Ok(1), Ok(0), Ok(0)]);
}
