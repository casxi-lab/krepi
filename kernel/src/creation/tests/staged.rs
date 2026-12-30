//! The staging of a child but for its segments: what `spawn_begin`, `spawn_grant`
//! and `spawn_abort` leave in the record of their caller, each error of them and
//! the order of the checks, and their write sets.
//!
//! Feature: krepi.kernel.creation

use super::handles::*;
use super::*;
use crate::capabilities::RevokeResult;
use crate::creation::spawn;
use CreationError as E;
use ObjectError as O;

/// `slots_and_masks` of these slots and masks.
pub(super) const fn packed(process: u64, thread: u64, own: u64, of_thread: u64) -> u64 {
    process | thread << 16 | own << 32 | of_thread << 37
}

/// `object_shares` of these shares of child processes, endpoints and
/// notifications.
pub(super) const fn objects(children: u64, endpoints: u64, notifications: u64) -> u64 {
    children | endpoints << 21 | notifications << 42
}

/// `slots_and_masks` of a call that passes.
pub(super) const PACKED: u64 = packed(FREE, FREE_TOO, 31, 15);

/// The registers of a `spawn_begin` that passes, with no share.
const VALID: [u64; 5] = [OWN, PACKED, 0, 0, CHILD_IMAGE];

/// A grant that passes.
const GRANT: [u64; 3] = [WEAK_THREAD, 1, 2];

/// The registers of [`VALID`] with another handle and other slots and masks.
const fn begin(create: u64, slots_and_masks: u64) -> [u64; 5] {
    [create, slots_and_masks, 0, 0, CHILD_IMAGE]
}

impl Fixture {
    /// The state of [`Fixture::furnished`] in which the root has staged a child,
    /// with `grants` grants, for the slots of its table from 2 on.
    fn begun(grants: u64) -> (Fixture, u64) {
        let (mut fixture, deepest) = Fixture::furnished();
        assert_eq!(fixture.begins(VALID), Ok(()));
        for slot in 2..2 + grants {
            assert_eq!(fixture.grants([WEAK_THREAD, 1, slot]), Ok(()));
        }
        (fixture, deepest)
    }

    /// The staging record of the root.
    fn record(&self) -> &Staging {
        &self.root.slots.staging[ROOT.slot as usize]
    }
}

/// Each of the nine fields of the registers, no two of them equal, reaches the
/// field of its name, the plan is that of the image, without a segment, and nothing
/// else of the state changes.
#[test]
fn ex4_a_begin_stages_what_its_registers_ask_for() {
    let mut fixture = Fixture::completed(SLOTS as u32);
    let mut expected = fixture.state();
    let records = fixture.records();
    let (slots_and_masks, shares) = (packed(13, 12, 21, 11), objects(1, 8, 7));
    let call = [OWN, slots_and_masks, 6 << 32 | 5, shares, CHILD_IMAGE];
    assert_eq!(fixture.begins(call), Ok(()));
    expected.staged[ROOT.slot as usize] = Held {
        staged: true,
        plan: IMAGE_PLAN,
        request: [13, 12, 21, 11],
        shares: Limits {
            child_processes: 1,
            endpoints: 8,
            notifications: 7,
            committed_pages: 5,
            loaded_pages: 6,
        },
        ..Staging::EMPTY.held()
    };
    assert_eq!(fixture.state(), expected);
    assert!(fixture.records() == records);
    fixture.settled();
}

/// Each error of a `spawn_begin` but that of the quota, by a call that fails one
/// check. The index of an image is compared in its 64 bits, and the other kinds of
/// entry are no image.
#[test]
fn each_failed_check_refuses_a_begin_and_changes_nothing() {
    let (mut fixture, _) = Fixture::furnished();
    let mut calls = std::vec![
        (E::ReservedBits, begin(OWN, PACKED | 1 << 42)),
        (E::ReservedBits, begin(OWN, PACKED | 1 << 63)),
        (E::ReservedBits, [OWN, PACKED, 0, 1 << 63, CHILD_IMAGE]),
        (INVALID_RIGHTS, begin(OWN, packed(FREE, FREE_TOO, 31, 16))),
        (E::NotOwnProcess, begin(OTHER, PACKED)),
    ];
    for (error, process, thread) in [
        (INVALID_SLOT, SLOTS, FREE),
        (INVALID_SLOT, FREE, SLOTS),
        (E::SameSlot, FREE, FREE),
        (OCCUPIED, 0, FREE),
        (OCCUPIED, FREE, 0),
        (EXHAUSTED, RETIRED, FREE),
        (EXHAUSTED, FREE, RETIRED),
    ] {
        calls.push((error, begin(OWN, packed(process, thread, 31, 15))));
    }
    for (error, handle, _) in REFUSED {
        calls.push((E::Capability(error), begin(handle, PACKED)));
    }
    for image in [0, 2, 3, 4, 1 << 32 | CHILD_IMAGE, u64::MAX] {
        calls.push((E::NoImage, [OWN, PACKED, 0, 0, image]));
    }
    for (error, call) in calls {
        fixture.refuses(error, |f| f.begins(call).err());
    }
    assert_eq!(fixture.begins(VALID), Ok(()));
    fixture.refuses(E::Staged, |f| f.begins(VALID).err());
}

/// Each share fits up to what the caller has left, and one more is refused: of the
/// 3 child processes of the root the child itself takes 1.
#[test]
fn each_share_fits_what_the_caller_has_left() {
    let (mut fixture, _) = Fixture::furnished();
    let most = [2, 8, 8, 256, 491];
    let call = |shares: [u64; 5]| {
        let [children, endpoints, notifications, committed, loaded] = shares;
        let object_shares = objects(children, endpoints, notifications);
        let page_shares = loaded << 32 | committed;
        [OWN, PACKED, page_shares, object_shares, CHILD_IMAGE]
    };
    for (item, most) in most.into_iter().enumerate() {
        let mut shares = [0; 5];
        shares[item] = most + 1;
        fixture.refuses(QUOTA, |f| f.begins(call(shares)).err());
    }
    assert_eq!(fixture.begins(call(most)), Ok(()));
}

/// The 14 pairs of adjacent checks of a `spawn_begin`, each by a call that fails
/// both: the error is that of the first.
#[test]
fn of_two_failed_checks_of_a_begin_the_first_gives_the_error() {
    let slots = |process, thread| begin(OWN, packed(process, thread, 31, 15));
    let masks = packed(FREE, FREE_TOO, 31, 16);
    // The third value is 1 when a child is staged and 2 when the quota is used up.
    let pairs = [
        (E::ReservedBits, slots(SLOTS, FREE | 1 << 26), 0),
        (INVALID_SLOT, slots(SLOTS, SLOTS), 0),
        (E::SameSlot, begin(OWN, packed(FREE, FREE, 31, 16)), 0),
        (INVALID_RIGHTS, begin(EMPTY, masks), 0),
        (NO_CAPABILITY, [EMPTY, PACKED, 0, 0, 0], 0),
        (E::NoImage, [WEAK, PACKED, 0, 0, 0], 0),
        (PENDING, begin(MARKED_OTHER, PACKED), 0),
        (E::NotOwnProcess, begin(OTHER, PACKED), 1),
        (E::Staged, slots(0, FREE), 1),
        (E::Staged, slots(RETIRED, FREE), 1),
        (OCCUPIED, slots(0, RETIRED), 0),
        (EXHAUSTED, slots(RETIRED, 0), 0),
        (OCCUPIED, slots(FREE, 0), 2),
        (EXHAUSTED, slots(FREE, RETIRED), 2),
    ];
    for (error, call, state) in pairs {
        let (mut fixture, _) = match state {
            1 => Fixture::begun(0),
            _ => Fixture::furnished(),
        };
        if state == 2 {
            fixture.charge(ROOT, QuotaItem::ChildProcesses, 3);
        }
        fixture.refuses(error, |f| f.begins(call).err());
    }
}

/// In a table of one slot, which has no room for a child and its thread, the two
/// slots are refused, with and without a mask for each of them.
#[test]
fn a_table_of_one_slot_takes_no_child() {
    let mut fixture = Fixture::of([4, 8, 8, 8, 1, 1, 1, 1, 1, 0, 0, 0]);
    fixture.caller = fixture.object(Pool::Process, ObjectOwner::Kernel);
    for (own, of_thread) in [(31, 15), (31, 0), (0, 15), (0, 0)] {
        for (error, process, thread) in [
            (INVALID_SLOT, 1, 0),
            (INVALID_SLOT, 0, 1),
            (E::SameSlot, 0, 0),
        ] {
            let call = begin(OWN, packed(process, thread, own, of_thread));
            fixture.refuses(error, |f| f.begins(call).err());
        }
    }
}

/// The grants join the record in the order of their calls, with their three
/// values, and nothing else of the state changes.
#[test]
fn the_grants_join_the_record_in_their_order() {
    let (mut fixture, _) = Fixture::begun(0);
    let mut expected = fixture.state();
    let records = fixture.records();
    // A thread, a process and, twice, the same source.
    let calls = [
        [OWN_THREAD, 15, 9],
        [OTHER, 31, 2],
        [WEAK, 4, 39],
        [WEAK, 1, 3],
    ];
    for (index, call) in calls.into_iter().enumerate() {
        assert_eq!(fixture.grants(call), Ok(()));
        let record = &mut expected.staged[ROOT.slot as usize];
        record.grants[index] = call;
        record.count = index + 1;
        assert_eq!(fixture.state(), expected);
        fixture.settled();
    }
    assert!(fixture.records() == records);
}

/// Each error of a grant, with a staged child, but `NotStaged`: the rights are
/// compared in their 64 bits, and a source needs GRANT beside them.
#[test]
fn each_failed_check_refuses_a_grant_and_changes_nothing() {
    let (mut fixture, deepest) = Fixture::begun(3);
    let mut calls = std::vec![
        (TOO_DEEP, [deepest, 1, 9]),
        (INVALID_SLOT, [WEAK_THREAD, 1, SLOTS]),
    ];
    for rights in [0, 32, 1 << 8 | 1] {
        calls.push((INVALID_RIGHTS, [WEAK_THREAD, rights, 9]));
    }
    for (error, own, thread) in REFUSED {
        // A source has any kind.
        if error != CapabilityError::WrongType {
            calls.push((E::Capability(error), [own, 1 | 16, 9]));
            calls.push((E::Capability(error), [thread, 1 | 2, 9]));
        }
    }
    for slot in 0..5 {
        calls.push((E::SlotTaken, [WEAK_THREAD, 1, slot]));
    }
    for (error, call) in calls {
        fixture.refuses(error, |f| f.grants(call).err());
    }
    // A capability with the right of the grant and without GRANT.
    fixture.derive(OWN_THREAD, 1 | 2, FREE);
    fixture.refuses(DENIED, |f| f.grants([at(FREE), 1, 9]).err());
    assert_eq!(fixture.grants([WEAK_THREAD, 1, 9]), Ok(()));
    fixture.refuses(E::GrantsFull, |f| f.grants([WEAK_THREAD, 1, 10]).err());
}

/// The 6 pairs of adjacent checks of a `spawn_grant`, each by a call that fails
/// both: the error is that of the first.
#[test]
fn of_two_failed_checks_of_a_grant_the_first_gives_the_error() {
    // The source at the end of the longest path stands for the handle 0, and the
    // third value is the number of the staged grants, none without a child.
    for (error, [source, rights, slot], staged) in [
        (INVALID_RIGHTS, [WEAK, 0, SLOTS], Some(0)),
        (INVALID_SLOT, [EMPTY, 1, SLOTS], Some(0)),
        (PENDING, [MARKED, 1, 9], None),
        (E::NotStaged, [WEAK, 1, 0], None),
        (E::SlotTaken, [WEAK, 1, 0], Some(4)),
        (E::GrantsFull, [0, 1, 9], Some(4)),
    ] {
        let (mut fixture, deepest) = match staged {
            Some(grants) => Fixture::begun(grants),
            None => Fixture::furnished(),
        };
        let source = if source == 0 { deepest } else { source };
        fixture.refuses(error, |f| f.grants([source, rights, slot]).err());
    }
}

/// An abort empties the whole record and changes nothing else, and the caller
/// begins again. Without a staged child there is nothing to abort.
#[test]
fn an_abort_leaves_a_record_of_zeros() {
    let (mut fixture, _) = Fixture::furnished();
    let before = fixture.state();
    fixture.refuses(E::NotStaged, |f| f.grants(GRANT).err());
    fixture.refuses(E::NotStaged, |f| f.aborts().err());
    for _ in 0..2 {
        assert_eq!(fixture.begins(VALID), Ok(()));
        assert_eq!(fixture.grants(GRANT), Ok(()));
        assert!(!fixture.record().is_zero());
        let records = fixture.records();
        assert_eq!(fixture.aborts(), Ok(()));
        assert!(fixture.record().is_zero());
        assert_eq!(fixture.state(), before);
        assert!(fixture.records() == records);
        fixture.settled();
    }
}

/// While a record holds a cursor, a creation is in progress: `spawn_begin` finds
/// one, and the others none, whatever lies beside the cursor.
#[test]
fn a_record_with_a_cursor_takes_no_staging() {
    let mut fixture = Fixture::booted();
    for beside in [false, true] {
        if beside {
            staging::set_plan(fixture.root.slots, ROOT.slot, IMAGE_PLAN);
        }
        fixture.refuses(E::Staged, |f| f.begins(VALID).err());
        fixture.refuses(E::NotStaged, |f| f.grants([OWN, 1, 9]).err());
        fixture.refuses(E::NotStaged, |f| f.aborts().err());
    }
}

/// P stages with the creation right that the root gave it. Once the root has
/// withdrawn the right, P begins no other child and still aborts the one that it
/// has staged, in its own record.
#[test]
fn a_caller_without_its_creation_right_still_aborts() {
    let mut fixture = Fixture::completed(16);
    let (child, _) = fixture.child();
    fixture.caller = child;
    assert_eq!(fixture.begins(VALID), Ok(()));
    let staged = |fixture: &Fixture| fixture.state().staged.iter().filter(|s| s.staged).count();
    assert_eq!((staged(&fixture), fixture.record().is_zero()), (1, true));
    for step in [RevokeResult::Again, RevokeResult::Complete] {
        let withdrawn = fixture
            .table(|tables, objects, buffer| tables.revoke(objects, buffer, ROOT, Handle(OTHER)));
        assert_eq!(withdrawn, Ok(step));
    }
    fixture.refuses(NO_CAPABILITY, |f| f.begins(VALID).err());
    assert_eq!(fixture.aborts(), Ok(()));
    assert_eq!(staged(&fixture), 0);
}

/// The error of the body of an operation with these arguments after the parts of
/// the state that every one takes, with its fault-injection point armed.
macro_rules! at_fault {
    ($f:ident, $body:ident, $($argument:expr),*) => {{
        let (root, buffers) = (&mut $f.root, &mut $f.buffers);
        let (capacities, tables) = (root.capacities, &root.capabilities);
        let (objects, slots, point) = (&mut root.objects, &mut *root.slots, FaultPoint::armed());
        spawn::$body(objects, capacities, tables, slots, buffers, $($argument,)* point).err()
    }};
}

/// A call, and the error that it gives at its fault-injection point.
type Call = (
    fn(&mut Fixture) -> Result<(), CreationError>,
    fn(&mut Fixture) -> Option<CreationError>,
);

/// The three calls, which follow one another.
const CALLS: [Call; 3] = [
    (
        |f| f.begins(VALID),
        |f| {
            let ([_, masks, pages, shares, image], create) = (VALID, Handle(OWN));
            let images = f.images();
            at_fault!(f, begin, images, ROOT, create, masks, pages, shares, image)
        },
    ),
    (
        |f| f.grants(GRANT),
        |f| {
            let [source, rights, slot] = GRANT;
            at_fault!(f, grant, ROOT, Handle(source), rights, slot)
        },
    ),
    (
        |f| f.aborts(),
        |f| {
            let (root, buffers) = (&mut f.root, &mut f.buffers);
            let (objects, slots) = (&mut root.objects, &mut *root.slots);
            spawn::abort(objects, slots, buffers, ROOT, FaultPoint::armed()).err()
        },
    ),
];

/// The write set of each call has 1 item, the process slot of the caller: it has
/// room beside 63 others, and in a full buffer that holds that slot already. A
/// full buffer and an armed fault-injection point give their errors, discard the
/// write set and leave the record; the same call then passes.
#[test]
fn the_write_set_of_a_staging_call_is_the_process_slot_of_its_caller() {
    let slot = WriteKey::Slot(Pool::Process, ROOT.slot);
    for (held, room) in [(None, 1), (Some(slot), 0)] {
        let (mut fixture, _) = Fixture::furnished();
        for (call, at_fault) in CALLS {
            fixture.refuses(E::Object(O::InjectedFault), at_fault);
            let before = fixture.state();
            fixture.fill(None, 0);
            assert_eq!(call(&mut fixture), Err(E::Object(O::WriteSetFull)));
            fixture.settled();
            assert_eq!(fixture.state(), before);
            fixture.fill(held, room);
            assert_eq!(call(&mut fixture), Ok(()));
            fixture.settled();
            assert_ne!(fixture.state(), before);
        }
    }
}
