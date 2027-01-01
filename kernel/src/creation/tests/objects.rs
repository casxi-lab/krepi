//! The creation of endpoints and notifications: what a creation changes, each
//! error and the order of the checks, the items and the end of its write set, and
//! the counts after an object is gone.
//!
//! Feature: krepi.kernel.creation

use super::handles::*;
use super::*;
use crate::ipc::{self, DrainResult};
use CapabilityError as C;
use CreationError as E;
use ObjectError as O;

/// The pools of the two operations.
const KINDS: [Pool; 2] = [Pool::Endpoint, Pool::Notification];

/// The arguments of a call that passes.
const VALID: [u64; 3] = [OWN, OWN_THREAD, FREE];

/// The quota item of the pool.
fn item_of(pool: Pool) -> QuotaItem {
    match pool {
        Pool::Endpoint => QuotaItem::Endpoints,
        _ => QuotaItem::Notifications,
    }
}

impl Fixture {
    /// The thread that the live endpoint is bound to, by the drain of an endpoint
    /// without a wait, which writes nothing.
    pub(super) fn bound(&mut self, endpoint: ObjectRef) -> Option<ObjectRef> {
        let (root, buffer) = (&mut self.root, &mut self.buffers.buffer);
        let (calls, objects) = (&mut *root.calls, &mut root.objects);
        let (queues, ledger) = (&mut self.queues, &mut self.ledger);
        let (copies, waits) = (&mut *self.copies, &mut *self.waits);
        let drained = ipc::drain_step(
            &calls.ipc,
            copies,
            &calls.waits,
            waits,
            queues,
            ledger,
            objects,
            buffer,
            endpoint,
            self.now,
        );
        assert_eq!(self.finish(false, FaultPoint::NONE), Ok(()));
        match drained {
            Ok(DrainResult::Drained(bound)) => Some(bound),
            _ => None,
        }
    }
}

/// The state after the creation of the first object of the pool by the root in
/// the slot, from the state before it: the object in the lowest free slot, owned
/// by the root, which is charged for it and for a capability slot; and its
/// capability, the only one to it, with the rights of the bits 0 to 3.
fn with_object(before: &State, pool: Pool, slot: u64) -> State {
    let (mut state, index) = (before.clone(), pool as usize);
    let (row, item) = (&mut state.slots[index][0], item_of(pool) as usize);
    row.0 = SlotState::Allocated(ObjectOwner::Process(ROOT));
    row.3 = 1;
    state.counts[index].free -= 1;
    state.counts[index].allocated += 1;
    state.audit.pools[index].occupied += 1;
    let record = &mut state.slots[0][ROOT.slot as usize].2;
    record[item].ordinary += 1;
    record[3].ordinary += 1;
    let entry = ROOT.slot as usize * SLOTS as usize + slot as usize;
    // The kinds have the numbers 2 and 4 in an entry, the pools 3 and 4.
    let kind = if pool == Pool::Endpoint { 2 } else { 4 };
    let words = [1, 1, 1, kind | 15 << 8, POOL + pool as u64, 0, 1];
    state.entries[entry].words[..7].copy_from_slice(&words);
    state
}

/// A creation makes the object with its first capability and changes nothing else:
/// of the records of `ipc` and `waits` only an endpoint writes one, its own, which
/// has no wait and the thread of the capability, here one of another process.
#[test]
fn ex1_a_creation_makes_an_object_with_its_first_capability() {
    // Both pools have a control reserve, the slot 7, which a creation leaves.
    let mut record = RECORD;
    (record[5], record[9], record[10]) = (SLOTS as u32, 1, 1);
    for pool in KINDS {
        let mut fixture = Fixture::of(record);
        assert_eq!(fixture.boots(), Ok(ROOT));
        fixture.complete();
        let (_, thread) = fixture.child();
        let (before, records) = (fixture.state(), fixture.records());
        let made = fixture.creates(pool, [OWN, OTHER_THREAD, 9]);
        assert_eq!(made, Ok(Handle(at(9))));
        assert_eq!(fixture.state(), with_object(&before, pool, 9));
        assert_eq!(fixture.records() == records, pool == Pool::Notification);
        fixture.settled();
        let object = ObjectRef {
            pool: POOL + pool as u64,
            slot: 0,
            generation: 1,
        };
        if pool == Pool::Endpoint {
            assert!(fixture.root.calls.ipc.is_quiet(object));
            assert_eq!(fixture.bound(object), Some(thread));
        } else {
            let waits = &fixture.root.calls.waits;
            let cleared = (0, [Vec::new(), Vec::new()]);
            assert_eq!(waits.notified(fixture.waits, object), cleared);
        }
    }
}

/// Each error of the two operations, by a call that fails one check: nothing of
/// the state changes.
#[test]
fn ex3_each_failed_check_refuses_a_creation_and_changes_nothing() {
    let (mut fixture, _) = Fixture::furnished();
    for pool in KINDS {
        let mut calls = std::vec![
            (INVALID_SLOT, [OWN, OWN_THREAD, SLOTS]),
            (INVALID_SLOT, [OWN, OWN_THREAD, 1 << 32 | FREE]),
            (E::NotOwnProcess, [OTHER, OWN_THREAD, FREE]),
            (OCCUPIED, [OWN, OWN_THREAD, 0]),
            (EXHAUSTED, [OWN, OWN_THREAD, RETIRED]),
        ];
        for (error, own, thread) in REFUSED {
            calls.push((E::Capability(error), [own, OWN_THREAD, FREE]));
            if pool == Pool::Endpoint {
                calls.push((E::Capability(error), [OWN, thread, FREE]));
            }
        }
        for (error, call) in calls {
            fixture.refuses(error, |f| f.creates(pool, call).err());
        }
        if pool == Pool::Endpoint {
            states::set_dying(&mut fixture.root.slots.records, 0);
            let call = [OWN, OTHER_THREAD, FREE];
            fixture.refuses(E::ProcessNotAlive, |f| f.creates(pool, call).err());
        }
        // The last object within the quota, and the last slot of the pool.
        fixture.charge(ROOT, item_of(pool), 7);
        let made = fixture.creates(pool, VALID).expect("the last object");
        let next = [OWN, OWN_THREAD, FREE_TOO];
        fixture.refuses(QUOTA, |f| f.creates(pool, next).err());
        fixture.close(made.0).expect("the capability");
        fixture.quota(ROOT, |record| {
            let credited = record.credit(item_of(pool), 7, AllocClass::Ordinary);
            credited.expect("the usage");
        });
        fixture.exhaust(pool);
        fixture.refuses(POOL_FULL, |f| f.creates(pool, next).err());
    }
}

/// Two adjacent checks that a call fails both: the error of the first, the
/// arguments, and how much is used up, the quota of the caller with 1 and the
/// slots of the pool as well with 2.
type Pair = (CreationError, [u64; 3], u8);

/// The pairs that both operations have.
const BOTH: [Pair; 6] = [
    (INVALID_SLOT, [EMPTY, OWN_THREAD, SLOTS], 0),
    (E::NotOwnProcess, [OTHER, OWN_THREAD, 0], 0),
    (E::NotOwnProcess, [OTHER, OWN_THREAD, RETIRED], 0),
    (OCCUPIED, [OWN, OWN_THREAD, 0], 1),
    (EXHAUSTED, [OWN, OWN_THREAD, RETIRED], 1),
    (QUOTA, VALID, 2),
];

/// The pairs of an endpoint alone: the resolution of `create` before that of
/// `thread`, the resolution of `thread` before the rights of `create`, the rights
/// of `thread` before the object state of `create`, in both of its errors, and the
/// object state of `thread` before the process of `create`.
const OF_ENDPOINTS: [Pair; 6] = [
    (NO_CAPABILITY, [EMPTY, STALE, FREE], 0),
    (E::Capability(C::WrongType), [WEAK, OWN, FREE], 0),
    (NO_CAPABILITY, [WEAK, EMPTY, FREE], 0),
    (DENIED, [MARKED, WEAK_THREAD, FREE], 0),
    (DENIED, [MOVING, WEAK_THREAD, FREE], 0),
    (PENDING, [OTHER, MARKED_THREAD, FREE], 0),
];

/// The pair of a notification alone: the object state of `create` before its
/// process.
const OF_NOTIFICATIONS: [Pair; 1] = [(PENDING, [MARKED_OTHER, OWN_THREAD, FREE], 0)];

#[test]
fn of_two_failed_checks_of_a_creation_the_first_gives_the_error() {
    for (pool, own) in KINDS
        .into_iter()
        .zip([&OF_ENDPOINTS[..], &OF_NOTIFICATIONS])
    {
        for (error, call, used) in BOTH.iter().chain(own) {
            let (mut fixture, _) = Fixture::furnished();
            if *used > 0 {
                fixture.charge(ROOT, item_of(pool), 8);
            }
            if *used > 1 {
                fixture.exhaust(pool);
            }
            fixture.refuses(*error, |f| f.creates(pool, *call).err());
        }
    }
}

/// The write set has 4 items, the slot of the object, the counts of its pool, the
/// process slot of the caller and the entry of the capability, and an endpoint
/// shares the first with `ipc`: staged again, they add none. A buffer with room
/// for fewer gives its error, and the discard leaves the state from before.
#[test]
fn the_write_set_of_a_creation_has_4_items() {
    for pool in KINDS {
        let mut fixture = Fixture::completed(16);
        let keys = [
            WriteKey::Slot(pool, 0),
            WriteKey::Counts(pool),
            WriteKey::Slot(Pool::Process, ROOT.slot),
            WriteKey::Entry(ROOT.slot, FREE as u32),
        ];
        for again in [&[][..], &keys] {
            assert!(fixture.makes(pool, VALID).is_ok());
            assert_eq!(fixture.items_with(again), 4);
            assert_eq!(fixture.finish(false, FaultPoint::NONE), Ok(()));
        }
        for room in 0..4 {
            let before = (fixture.state(), fixture.records());
            fixture.fill(None, room);
            let refused = match fixture.creates(pool, VALID) {
                Err(E::Object(error)) | Err(E::Capability(C::Object(error))) => error,
                other => panic!("{other:?}"),
            };
            assert_eq!(refused, O::WriteSetFull, "{room}");
            assert!((fixture.state(), fixture.records()) == before, "{room}");
            fixture.settled();
        }
        fixture.fill(None, 4);
        assert_eq!(fixture.creates(pool, VALID), Ok(Handle(at(FREE))));
    }
}

/// The fault-injection point of the write set of the dispatch leaves the state
/// from before the creation, which then succeeds.
#[test]
fn a_fault_at_the_end_of_a_creation_leaves_the_state_from_before() {
    for pool in KINDS {
        let mut fixture = Fixture::completed(16);
        let before = (fixture.state(), fixture.records());
        assert!(fixture.makes(pool, VALID).is_ok());
        let fault = ipc::IpcError::Object(O::InjectedFault);
        assert_eq!(fixture.finish(true, FaultPoint::armed()), Err(fault));
        assert!((fixture.state(), fixture.records()) == before);
        fixture.settled();
        assert_eq!(fixture.creates(pool, VALID), Ok(Handle(at(FREE))));
    }
}

/// Three rounds that create as many objects as the quota allows and close their
/// capabilities: after each round the free and the allocated slots of the pool and
/// the usage of the root of objects and of capability slots are those from before
/// the first.
#[test]
fn ex2_three_rounds_of_creations_give_back_what_they_took() {
    for pool in KINDS {
        let mut fixture = Fixture::completed(16);
        let measure = |fixture: &Fixture| {
            let counts = fixture.root.objects.counts(pool);
            let root = fixture.root.objects.resolve(ROOT, ObjectKind::Process);
            let record = root.expect("the root").record;
            let items = [QuotaItem::Endpoints, QuotaItem::Notifications];
            let usage = items.map(|item| record.usage(item).ordinary);
            let slots = record.usage(QuotaItem::CapabilitySlots).ordinary;
            (counts.free, counts.allocated, usage, slots)
        };
        let before = measure(&fixture);
        assert_eq!(before, (8, 0, [0, 0], 2));
        for round in 0..3 {
            let made: Vec<Handle> = (2..10)
                .map(|slot| fixture.creates(pool, [OWN, OWN_THREAD, slot]))
                .map(|made| made.expect("an object"))
                .collect();
            assert_eq!(fixture.root.objects.counts(pool).free, 0);
            for handle in made {
                fixture.close(handle.0).expect("the capability");
            }
            assert_eq!(measure(&fixture), before, "{round}");
        }
    }
}
