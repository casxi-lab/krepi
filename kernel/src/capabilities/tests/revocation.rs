//! The revocation of the descendants of a capability: the entries of its
//! subtree; the pending transition, from which on the subtree is not used; its
//! steps, in post-order and at
//! most four removals each; the calls that go on after an interruption with
//! nothing but the tables; a reservation in the subtree, without whose
//! removal no call reports completion; a revocation that another takes over;
//! and the errors of `revoke` in their order.
//!
//! Feature: krepi.kernel.capabilities

use super::*;

use RevokeResult::{Again, Complete};

/// The slots of the table of a process slot that hold a capability.
fn filled(bench: &Bench<'_>, process: ObjectRef) -> Vec<u32> {
    let holds = |slot: &u32| {
        let state = bench.entry(process.slot, *slot).state;
        ![EntryState::Empty, EntryState::Retired].contains(&state)
    };
    (0..bench.tables.slots).filter(holds).collect()
}

/// A call of `revoke` in a write set of its own.
fn call(bench: &mut Bench<'_>, caller: ObjectRef, target: Handle) -> RevokeResult {
    bench
        .write(|t| t.revoke(caller, target))
        .expect("a call of the revocation")
}

/// The pending transition writes the mark of the target and nothing else.
/// From then on every capability and every reservation of the subtree and the
/// target itself are refused, a revocation inside the subtree too, while the
/// capabilities outside it and the calls of the same revocation go on.
#[test]
fn a_pending_revocation_ends_every_use_of_the_subtree() {
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let ((a, _), (b, _)) = (bench.process(), bench.process());
    let endpoint = bench.endpoint(a);
    let kind = ObjectKind::Endpoint;
    // Outside the subtree: an ancestor and a sibling of the target.
    let above = bench.root(a, 0, kind, endpoint, ALL);
    let target = bench.child(a, above, ALL, 1, 0);
    let beside = bench.child(a, above, ALL, 2, 0);
    // In it: two children, in both tables, one below each, a pending copy
    // and a pending move.
    let first = bench.child(a, target, ALL, 3, 0);
    let second = bench.sent(a, target, ALL, (b, 0));
    let below = [
        (a, first),
        (b, bench.sent(a, first, ALL, (b, 1))),
        (b, second),
        (a, bench.sent(b, second, ALL, (a, 4))),
    ];
    let copied = bench.reservation(a, first, 1, TransferMode::Copy, (b, 2));
    let moving = bench.child(a, first, ALL, 5, 0);
    let moved = bench.reservation(a, moving, 1, TransferMode::Move, (b, 3));

    let before = bench.state();
    assert_eq!(call(&mut bench, a, target), Again);
    let mut expected = before;
    expected.entries[1].revocation = RevocationMark::Removing;
    assert_eq!(bench.state(), expected);

    let pending = CapabilityError::RevocationPending;
    bench.hides(pending, a, target, b);
    for (holder, handle) in below.into_iter().chain([(a, moving)]) {
        let other = if holder == a { b } else { a };
        bench.hides(pending, holder, handle, other);
        bench.refuses(pending, |t| t.revoke(holder, handle));
    }
    for reservation in [copied, moved] {
        bench.refuses(pending, |t| t.receive(reservation));
    }
    for handle in [above, beside] {
        assert!(bench.lookup(a, handle, kind, Rights::SEND).is_ok());
    }
    let later = bench.child(a, above, 1, 6, 0);

    // Of the calls on the target, only that of the revocation goes on. Eight
    // entries go in two steps, and the slot of the copy is free again.
    assert_eq!(call(&mut bench, a, target), Again);
    assert_eq!(call(&mut bench, a, target), Complete);
    assert_eq!(filled(&bench, a), [0, 1, 2, 6]);
    assert_eq!((filled(&bench, b), bench.used(b)), (Vec::new(), 0));
    for handle in [above, target, beside, later] {
        assert!(bench.lookup(a, handle, kind, Rights::SEND).is_ok());
    }
    assert_eq!(bench.count(endpoint), Ok(4));
}

/// The subtree of a target holds its descendants of every depth in every
/// table, a pending copy among them, and not the target itself, an ancestor, a
/// sibling or another tree; a target that is none has no subtree, though the
/// unused references of a path are none. A pending revocation leaves it as it
/// is. The removal of the target or of an ancestor between leaves the entries
/// below in it, and an entry that has been removed is in no subtree, nor is the
/// next one of its slot, from another source.
#[test]
fn the_subtree_of_a_target_holds_its_live_descendants() {
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let ((a, _), (b, _)) = (bench.process(), bench.process());
    let endpoint = bench.endpoint(a);
    let kind = ObjectKind::Endpoint;
    let above = bench.root(a, 0, kind, endpoint, ALL);
    let target = bench.child(a, above, ALL, 1, 0);
    let beside = bench.child(a, above, ALL, 2, 0);
    let first = bench.child(a, target, ALL, 3, 0);
    let second = bench.sent(a, first, ALL, (b, 0));
    let third = bench.child(b, second, ALL, 1, 0);
    let copied = bench.reservation(a, first, 1, TransferMode::Copy, (b, 2));
    let other = bench.root(b, 3, kind, endpoint, ALL);
    let [above_ref, target_ref, beside_ref, first_ref] =
        [above, target, beside, first].map(|handle| reference(a, handle));
    let [second_ref, third_ref, other_ref] =
        [second, third, other].map(|handle| reference(b, handle));
    let entries = [
        above_ref, target_ref, beside_ref, first_ref, second_ref, third_ref, copied, other_ref,
    ];
    let holds = |bench: &Bench<'_>, target: EntryRef, expected: &[EntryRef]| {
        for entry in entries {
            let within = bench.tables.in_subtree(&bench.table, target, entry);
            assert_eq!(within, expected.contains(&entry), "{target:?} {entry:?}");
        }
        let beyond = EntryRef {
            process: u32::MAX,
            ..entries[5]
        };
        for entry in [EntryRef::NONE, beyond] {
            assert!(!bench.tables.in_subtree(&bench.table, target, entry));
        }
    };
    holds(&bench, above_ref, &entries[1..7]);
    holds(&bench, target_ref, &entries[3..7]);
    holds(&bench, first_ref, &entries[4..7]);
    holds(&bench, second_ref, &[third_ref]);
    for none in [beside_ref, third_ref, copied, other_ref, EntryRef::NONE] {
        holds(&bench, none, &[]);
    }

    bench.drop(b, second);
    holds(&bench, second_ref, &[third_ref]);
    holds(&bench, target_ref, &[first_ref, third_ref, copied]);
    let again = reference(b, bench.sent(a, beside, ALL, (b, 0)));
    assert_eq!((again.process, again.slot), (second_ref.process, 0));
    assert!(!bench.tables.in_subtree(&bench.table, target_ref, again));
    assert!(bench.tables.in_subtree(&bench.table, beside_ref, again));

    bench.drop(a, target);
    holds(&bench, target_ref, &[first_ref, third_ref, copied]);
    assert_eq!(call(&mut bench, a, first), Again);
    holds(&bench, first_ref, &[third_ref, copied]);
}

/// A transfer in progress defers completion: with a chain of eight below the
/// target and a reservation after it, the second step, which removes the last
/// of the chain, still gives `Again`, and only the step that removes the
/// reservation and frees the slot of the receiver reports completion.
#[test]
fn a_reservation_in_the_subtree_defers_completion() {
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let ((a, thread), (b, _)) = (bench.process(), bench.process());
    let target = bench.root(a, 0, ObjectKind::Thread, thread, ALL);
    let mut last = target;
    for slot in 1..=8 {
        last = bench.child(a, last, ALL, slot, 0);
    }
    let reservation = bench.reservation(a, target, 1, TransferMode::Copy, (b, 3));
    // The slots of the chain that each call leaves, the end of it first.
    for left in [8, 4, 0] {
        assert_eq!(call(&mut bench, a, target), Again);
        assert_eq!(filled(&bench, a), (0..=left).collect::<Vec<u32>>());
        let pending = CapabilityError::RevocationPending;
        bench.refuses(pending, |t| t.receive(reservation));
        assert_eq!(bench.entry(b.slot, 3).state, EntryState::ReservedCopy);
        assert_eq!(bench.used(b), 1);
        assert_eq!(bench.count(thread), Ok(left as u64 + 2));
    }
    assert_eq!(call(&mut bench, a, target), Complete);
    assert_eq!(bench.entry(b.slot, 3), blank(EntryState::Empty, 2, 1));
    assert_eq!((bench.used(b), bench.count(thread)), (0, Ok(1)));

    bench.refuses(CapabilityError::TransferGone, |t| t.receive(reservation));
    let before = bench.state();
    let aborted = bench.write(|t| t.abort(reservation));
    assert_eq!((aborted, bench.state()), (Ok(AbortResult::Gone), before));
}

/// What happens between two calls of a revocation.
#[derive(Clone, Copy, PartialEq)]
enum Interruption {
    /// The refused calls of the subtree and of the target.
    Uses,
    /// The loss of everything but the tables, the object table among them.
    Restart,
    /// A fault in the write phase of the next call.
    Fault,
}

/// The depth of the chain of the interrupted revocations, below
/// [`MAX_DEPTH`].
const DEPTH: u64 = 10;

/// The place of each capability of the chain, from the target: the tables of
/// the processes A and B in turn.
fn link(processes: [ObjectRef; 2], number: u64) -> (ObjectRef, Handle) {
    (processes[number as usize % 2], handle(number, 1))
}

/// Revokes a chain of [`DEPTH`] transfers between two tables, with one
/// interruption before each call that goes on, and gives the state after
/// each of its four calls.
fn interrupted(between: Option<[Interruption; 3]>) -> Vec<State> {
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let ((a, thread), (b, _)) = (bench.process(), bench.process());
    let link = |number| link([a, b], number);
    let target = bench.root(a, 0, ObjectKind::Thread, thread, ALL);
    let without = bench.state();
    for number in 1..=DEPTH {
        let ((sender, source), (receiver, _)) = (link(number - 1), link(number));
        let received = bench.sent(sender, source, ALL, (receiver, number));
        assert_eq!(received, link(number).1);
    }
    let (mut states, mut standing) = (Vec::new(), DEPTH);
    // The capabilities of the chain that each call leaves: the pending
    // transition removes none, and the steps the last ones first.
    for (calls, left) in [DEPTH, 6, 2, 0].into_iter().enumerate() {
        let interruption = calls
            .checked_sub(1)
            .and_then(|before| Some(between?[before]));
        match interruption {
            Some(Interruption::Uses) => {
                let pending = CapabilityError::RevocationPending;
                bench.hides(pending, a, target, b);
                for number in 1..=standing {
                    let (holder, handle) = link(number);
                    let other = if holder == a { b } else { a };
                    bench.hides(pending, holder, handle, other);
                }
            }
            Some(Interruption::Restart) => bench = bench.restarted(),
            Some(Interruption::Fault) => {
                let before = bench.state();
                assert!(bench.revoke(a, target).is_ok());
                assert_ne!(bench.state(), before);
                let stopped = bench.commit(FaultPoint::armed());
                assert_eq!(stopped, Err(ObjectError::InjectedFault));
                assert_eq!(bench.state(), before);
            }
            None => (),
        }
        let result = if left == 0 { Complete } else { Again };
        // The handle alone names the revocation that goes on.
        assert_eq!(call(&mut bench, a, handle(0, 1)), result);
        for number in 1..=DEPTH {
            let (holder, _) = link(number);
            let entry = bench.entry(holder.slot, number as u32);
            if number <= left {
                assert_eq!(entry.state, EntryState::Usable);
            } else {
                assert_eq!(entry, blank(EntryState::Empty, 2, 1));
            }
        }
        // The progress is the mark and the subtree, whose root stays.
        let entry = bench.entry(0, 0);
        let marks = [RevocationMark::Clear, RevocationMark::Removing];
        assert_eq!(entry.revocation, marks[(left > 0) as usize]);
        let first = [EntryRef::NONE, reference(b, link(1).1)][(left > 0) as usize];
        assert_eq!((entry.first_child, entry.last_child), (first, first));
        states.push(bench.state());
        standing = left;
    }
    // But for the generations of the slots, the state is that from before
    // the chain, and the target derives again.
    let mut expected = without;
    for number in 1..=DEPTH {
        let index = (number % 2) * RECORD[5] as u64 + number;
        expected.entries[index as usize] = blank(EntryState::Empty, 2, 1);
    }
    assert_eq!(states.last(), Some(&expected));
    assert_eq!(bench.child(a, target, ALL, 1, 0), handle(1, 1));
    states
}

/// A revocation goes on from the tables alone: refused calls, the loss of
/// everything else and a fault, each at each of the three points between two
/// calls, leave the same state after every call as none.
#[test]
fn an_interrupted_revocation_goes_on_from_the_tables() {
    use Interruption::{Fault, Restart, Uses};
    let expected = interrupted(None);
    for between in [
        [Uses, Restart, Fault],
        [Restart, Fault, Uses],
        [Fault, Uses, Restart],
    ] {
        assert!(interrupted(Some(between)) == expected);
    }
}

/// A capability without children is revoked at once and again, without a
/// change, and so is one whose revocation has completed.
#[test]
fn a_revocation_without_a_descendant_completes_at_once() {
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let (a, thread) = bench.process();
    let target = bench.root(a, 0, ObjectKind::Thread, thread, ALL);
    let before = bench.state();
    for _ in 0..2 {
        assert_eq!(call(&mut bench, a, target), Complete);
        assert_eq!(bench.state(), before);
    }
    bench.child(a, target, 1, 1, 0);
    assert_eq!(bench.revokes(a, target), Ok(2));
    let after = bench.state();
    assert_eq!(call(&mut bench, a, target), Complete);
    assert_eq!(bench.state(), after);
    // The call that sets the mark has the target and removes nothing, as it is told
    // before. An abort that takes the last descendant away leaves the mark, which
    // the step that finds none clears: a call of the revocation or a step of a
    // teardown, of which the same is told.
    let reservation = bench.reservation(a, target, 1, TransferMode::Copy, (a, 2));
    let told = (bench.tables).revoke_removals(&bench.table, &bench.buffer, a, target);
    let own = reference(a, target);
    assert_eq!((told.target, told.places), (own, [None; REVOKE_BATCH]));
    assert_eq!(call(&mut bench, a, target), Again);
    let aborted = bench.write(|t| t.abort(reservation));
    assert_eq!(aborted, Ok(AbortResult::Aborted));
    let marked = bench.entry(0, 0);
    assert_eq!(marked.revocation, RevocationMark::Removing);
    assert_eq!(marked.first_child, EntryRef::NONE);
    let told = (bench.tables).teardown_removals(&bench.table, &bench.buffer, a, 0);
    assert_eq!((told.target, told.places), (own, [None; REVOKE_BATCH]));
    assert_eq!(bench.teardown_step(a, 0), Ok(TeardownResult::Next(0)));
    assert_eq!(bench.entry(0, 0).revocation, RevocationMark::Clear);
    bench.discard();
    assert_eq!(call(&mut bench, a, target), Complete);
    assert_eq!(bench.entry(0, 0).revocation, RevocationMark::Clear);
}

/// The revocation of an ancestor takes over a pending one inside its subtree:
/// the call of the inner one is refused from then on, and the outer one
/// removes the inner target with its descendants.
#[test]
fn an_outer_revocation_takes_over_an_inner_one() {
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let ((a, thread), (b, _)) = (bench.process(), bench.process());
    let outer = bench.root(a, 0, ObjectKind::Thread, thread, ALL);
    let inner = bench.sent(a, outer, ALL, (b, 0));
    for slot in 1..=5 {
        bench.child(b, inner, ALL, slot, 0);
    }
    let beside = bench.child(a, outer, ALL, 1, 0);
    assert_eq!(call(&mut bench, b, inner), Again);
    assert_eq!(call(&mut bench, b, inner), Again);
    assert_eq!(filled(&bench, b), [0, 5]);
    assert_eq!(call(&mut bench, a, outer), Again);
    let pending = CapabilityError::RevocationPending;
    bench.refuses(pending, |t| t.revoke(b, inner));
    bench.refuses(pending, |t| t.revoke(a, beside));
    assert_eq!(call(&mut bench, a, outer), Complete);
    assert_eq!((filled(&bench, a), bench.used(b)), (std::vec![0], 0));
    bench.refuses(CapabilityError::NoCapability, |t| t.revoke(b, inner));
    assert_eq!(bench.count(thread), Ok(1));
}

/// A tree of several branches goes in post-order: below each capability its
/// children in their order, and then the capability.
#[test]
fn the_steps_remove_a_tree_in_post_order() {
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let ((a, thread), (b, _)) = (bench.process(), bench.process());
    let target = bench.root(a, 0, ObjectKind::Thread, thread, ALL);
    // The children of the target are in the slots 9, 3 and 10, those of 9 in
    // 7 and 8, those of 7 in 1, 2 and 4, and that of 10 in 11; the slot 5 of
    // B holds the last child of 8, whose close leaves its own, 6, there.
    for (source, slot) in [(0, 9), (0, 3), (0, 10), (9, 7), (9, 8), (7, 1), (7, 2)] {
        bench.child(a, handle(source, 1), ALL, slot, 0);
    }
    bench.child(a, handle(7, 1), ALL, 4, 0);
    bench.child(a, handle(10, 1), ALL, 11, 0);
    let sent = bench.sent(a, handle(8, 1), ALL, (b, 5));
    bench.sent(b, sent, ALL, (a, 6));
    bench.drop(b, sent);
    let order = [1, 2, 4, 7, 6, 8, 9, 3, 11, 10];
    assert_eq!(call(&mut bench, a, target), Again);
    for step in 1..=3 {
        let result = if step == 3 { Complete } else { Again };
        assert_eq!(call(&mut bench, a, target), result);
        let mut left: Vec<u32> = order.iter().skip(4 * step).copied().collect();
        left.push(0);
        left.sort();
        assert_eq!(filled(&bench, a), left);
    }
}

/// The walk of a step reaches the end of a chain of [`MAX_DEPTH`]
/// capabilities, the deepest that a target has below it, and each of them is in
/// the subtree of the target. After each call the object has the capabilities
/// that are left, and a handle gives that it is pending or that its slot is
/// empty; after the last the target derives into a slot of the chain, at the next
/// generation.
#[test]
fn a_chain_of_the_largest_depth_goes_from_its_end() {
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let ((a, thread), (b, _)) = (bench.process(), bench.process());
    let link = |number| link([a, b], number);
    let target = bench.root(a, 0, ObjectKind::Thread, thread, ALL);
    for number in 1..=16 {
        let ((sender, source), (receiver, _)) = (link(number - 1), link(number));
        let last = bench.sent(sender, source, ALL, (receiver, number));
        let [above, last] = [reference(a, target), reference(receiver, last)];
        assert!(bench.tables.in_subtree(&bench.table, above, last));
    }
    for left in [16, 12, 8, 4, 0] {
        let result = if left == 0 { Complete } else { Again };
        assert_eq!(call(&mut bench, a, target), result);
        assert_eq!(bench.count(thread), Ok(left + 1));
        for number in 1..=16 {
            let (holder, link) = link(number);
            let entry = bench.entry(holder.slot, number as u32);
            assert_eq!(entry.state == EntryState::Usable, number <= left);
            let error = match number <= left {
                true => CapabilityError::RevocationPending,
                false => CapabilityError::NoCapability,
            };
            let found = bench.lookup(holder, link, ObjectKind::Thread, Rights::OBSERVE);
            assert_eq!(found.err(), Some(error), "{number} of {left}");
        }
    }
    let found = bench.lookup(a, target, ObjectKind::Thread, Rights(ALL as u8));
    assert_eq!(found.map(|found| found.object), Ok(thread));
    assert_eq!(bench.child(a, target, ALL, 2, 0), handle(2, 2));
}

/// The endpoint of two capabilities that one step deletes is released once,
/// by the deletion that leaves no capability: with the target closed in the
/// write set of the step, and with a count that the test makes 2, which
/// leaves the target out, since the target of a revocation otherwise keeps
/// its object.
#[test]
fn a_step_that_deletes_the_last_two_capabilities_releases_once() {
    for closes in [true, false] {
        let mut store = Store::new(RECORD);
        let mut bench = Bench::new(&mut store, RECORD);
        let ((a, _), (b, _), (c, _)) = (bench.process(), bench.process(), bench.process());
        let endpoint = bench.endpoint(c);
        let target = bench.root(a, 0, ObjectKind::Endpoint, endpoint, ALL);
        for slot in 0..2 {
            bench.sent(a, target, 1, (b, slot));
        }
        assert_eq!(call(&mut bench, a, target), Again);
        if !closes {
            let slot = endpoint.slot;
            bench.table.set_capability_count(Pool::Endpoint, slot, 2);
        }
        bench.releases(c, endpoint, |t| {
            assert_eq!(t.revoke(a, target)?, Complete);
            if closes { t.close(a, target) } else { Ok(()) }
        });
        assert_eq!((bench.used(a), bench.used(b)), (!closes as u64, 0));
        if !closes {
            // The target is stale, and its close changes no count.
            bench.drop(a, target);
            assert_eq!(bench.table.capability_count(Pool::Endpoint, 0), Some(0));
        }
    }
}

/// The errors of a revocation in the order of its checks, on entries that the
/// same write set has changed. It checks neither the liveness of the object
/// nor its own mark, which is that of the same revocation.
#[test]
fn a_revocation_gives_the_error_of_its_first_broken_check() {
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let (a, thread) = bench.process();
    let root = bench.root(a, 0, ObjectKind::Thread, thread, ALL);
    let middle = bench.child(a, root, ALL, 1, 0);
    bench.child(a, middle, ALL, 2, 0);
    let order = [
        CapabilityError::InvalidHandle,
        CapabilityError::NoCapability,
        CapabilityError::StaleHandle,
        CapabilityError::PermissionDenied,
        CapabilityError::RevocationPending,
        CapabilityError::TransferPending,
    ];
    for (state, marked) in [(EntryState::ReservedCopy, false), (EntryState::Empty, true)] {
        for broken in 0..64_u32 {
            let breaks = |check: u32| broken & 1 << check != 0;
            bench.alter(0, 2, |entry| {
                if breaks(1) {
                    entry.state = state;
                }
                if breaks(5) {
                    entry.moving = reference(a, handle(9, 1));
                }
                if marked {
                    entry.revocation = RevocationMark::Removing;
                }
                entry.rights = Rights(if breaks(3) { 7 } else { 8 });
                entry.object.generation = 9;
            });
            // The mark of the parent or that of the root.
            bench.alter(0, marked as u32, |entry| {
                if breaks(4) {
                    entry.revocation = RevocationMark::Removing;
                }
            });
            let slot = if breaks(0) { 20 } else { 2 };
            let revoked = bench.revoke(a, handle(slot, 1 + breaks(2) as u64));
            let first = (0..6).find(|check| breaks(*check));
            let expected = first.map_or(Ok(Complete), |first| Err(order[first as usize]));
            assert_eq!(revoked, expected, "{broken:#08b} {state:?}");
            bench.discard();
        }
    }
}
