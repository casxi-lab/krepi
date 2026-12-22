//! The closing of the table of a process, a step at a time: the slots of a
//! step and its progress; the capabilities of other tables below those that
//! it deletes, which stay; the pending revocations that it meets; and the
//! last capabilities of an object in one step.
//!
//! Feature: krepi.kernel.capabilities

use super::*;

use TeardownResult::{Complete, Next};

/// A step of a teardown in a write set of its own.
fn step(bench: &mut Bench<'_>, process: ObjectRef, next: u64) -> TeardownResult {
    bench
        .write(|t| t.teardown_step(process, next))
        .expect("a step")
}

/// The capabilities that other tables hold below those of a closed table
/// keep their rights, their badges and their live ancestors, and take the
/// places of the deleted ones. Afterwards every slot of the table is empty
/// or retired and its process uses none, a reply, a capability of a gone
/// thread and one at the last generation among them.
#[test]
fn a_teardown_leaves_the_descendants_in_other_tables() {
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let ((a, thread), (b, _), (_, gone)) = (bench.process(), bench.process(), bench.process());
    let endpoint = bench.endpoint(b);
    let kind = ObjectKind::Endpoint;
    // B holds the root, A two capabilities below it, one above the other in
    // the slots of one step, and B again a child of each and the next child
    // of the root.
    let root = bench.root(b, 0, kind, endpoint, ALL);
    let upper = bench.sent(b, root, 7, (a, 1));
    let lower = bench.child(a, upper, 5, 2, 7);
    let of_lower = bench.sent(a, lower, 1, (b, 1));
    let of_upper = bench.sent(a, upper, 3, (b, 2));
    let beside = bench.child(b, root, ALL, 3, 0);
    // The other capabilities of A.
    let fresh = blank(EntryState::Empty, LAST_GENERATION, a.generation);
    bench.put(a.slot, 19, |entry| *entry = fresh);
    bench.root(a, 19, ObjectKind::Process, b, 1);
    bench.root(a, 4, ObjectKind::Reply, thread, 1);
    bench.root(a, 5, ObjectKind::Thread, gone, ALL);
    assert_eq!(bench.release(&[gone]), Ok(()));
    assert_eq!((bench.used(a), bench.count(b)), (5, Ok(1)));
    let before = [of_lower, of_upper].map(|kept| bench.entry(b.slot, (kept.0 % 65_536) as u32));

    let steps = [0, 4, 8, 12, 16].map(|next| step(&mut bench, a, next));
    assert_eq!(steps, [Next(4), Next(8), Next(12), Next(16), Complete]);
    for slot in 0..20 {
        let expected = match slot {
            1 | 2 | 4 | 5 => blank(EntryState::Empty, 2, 1),
            19 => blank(EntryState::Retired, LAST_GENERATION, 1),
            _ => blank(EntryState::Empty, 1, 0),
        };
        assert_eq!(bench.entry(a.slot, slot), expected);
    }
    assert_eq!((bench.used(a), bench.count(b)), (0, Ok(0)));
    assert_eq!(bench.count(endpoint), Ok(4));

    // The children of the root in B: that of the lower one, that of the upper
    // one, whose places were in this order, and the later one.
    let chain = [of_lower, of_upper, beside].map(|kept| reference(b, kept));
    let links = |index: usize| {
        let previous = index.checked_sub(1).map_or(EntryRef::NONE, |at| chain[at]);
        let next = chain.get(index + 1).copied();
        (previous, next.unwrap_or(EntryRef::NONE))
    };
    for (index, before) in before.into_iter().enumerate() {
        let (previous, next) = links(index);
        let expected = Entry {
            previous,
            next,
            ..before
        };
        assert_eq!(bench.entry(b.slot, 1 + index as u32), expected);
    }
    let above = bench.entry(b.slot, 0);
    assert_eq!((above.first_child, above.last_child), (chain[0], chain[2]));
    let found = bench.lookup(b, of_lower, kind, Rights::SEND);
    assert_eq!(found.map(|found| found.badge), Ok(7));
    let receives = bench.lookup(b, of_upper, kind, Rights::RECEIVE);
    assert!(receives.is_ok());
    // They are in the subtree of the root still.
    assert_eq!(bench.revokes(b, root), Ok(2));
    assert_eq!((bench.used(b), bench.count(endpoint)), (1, Ok(1)));
}

/// A step that meets the targets of pending revocations makes a step of the
/// revocation of the lowest one and gives its progress again, until none is
/// left in its slots, and then deletes them.
#[test]
fn a_teardown_goes_on_with_the_revocations_that_it_meets() {
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let ((a, thread), (b, _)) = (bench.process(), bench.process());
    let kind = ObjectKind::Thread;
    // The target in slot 6 has five descendants and that in slot 5 one, in
    // the table of B; the capability in slot 4 has one and is no target.
    let other = bench.root(a, 4, kind, thread, ALL);
    let kept = bench.sent(a, other, 1, (b, 0));
    let targets = [(5, 1), (6, 5)].map(|(slot, below)| {
        let target = bench.root(a, slot, kind, thread, ALL);
        for number in 0..below {
            bench.sent(a, target, 1, (b, 2 * slot + number));
        }
        let pending = bench.write(|t| t.revoke(a, target));
        assert_eq!(pending, Ok(RevokeResult::Again));
        target
    });
    // The step before does not meet them.
    let before = bench.state();
    assert_eq!(step(&mut bench, a, 0), Next(4));
    assert_eq!(bench.state(), before);
    // Three steps of revocations, with the slots that B uses after each: that
    // of slot 5 completes, and that of slot 6 takes two. Then the slots go.
    for left in [6, 2] {
        assert_eq!(step(&mut bench, a, 4), Next(4));
        assert_eq!((bench.used(a), bench.used(b)), (3, left));
        let marks = [5, 6].map(|slot| bench.entry(a.slot, slot).revocation);
        assert_eq!(marks, [RevocationMark::Clear, RevocationMark::Removing]);
    }
    let usable = bench.lookup(a, targets[0], kind, Rights::CONTROL);
    assert!(usable.is_ok());
    assert_eq!(step(&mut bench, a, 4), Next(4));
    assert_eq!((bench.used(a), bench.used(b)), (3, 1));
    assert_eq!(step(&mut bench, a, 4), Next(8));
    assert_eq!((bench.used(a), bench.used(b)), (0, 1));
    assert!(bench.lookup(b, kept, kind, Rights::OBSERVE).is_ok());
    assert_eq!(bench.count(thread), Ok(1));

    // From slot 0, the same revocations add their steps to the five of the
    // table: with a pending one of eight descendants, two.
    let target = bench.root(a, 0, kind, thread, ALL);
    for slot in 1..=8 {
        bench.sent(a, target, 1, (b, slot));
    }
    let pending = bench.write(|t| t.revoke(a, target));
    assert_eq!(pending, Ok(RevokeResult::Again));
    assert_eq!(bench.tears(a), 5 + 2);
    assert_eq!((bench.used(a), bench.used(b)), (0, 1));
}

/// The progress is below the slots of the table and need not be a multiple
/// of the four slots of a step, and the last step of a table whose size is
/// no such multiple stays within it.
#[test]
fn a_step_takes_the_slots_from_its_progress_on() {
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let (a, thread) = bench.process();
    let before = bench.state();
    for next in [20, 21, 65_536, 1 << 32, u64::MAX] {
        bench.refuses(CapabilityError::InvalidSlot, |t| t.teardown_step(a, next));
    }
    // An empty table: every step finds nothing and changes nothing.
    assert_eq!(bench.tears(a), 5);
    assert_eq!(bench.state(), before);
    for slot in 0..20 {
        bench.root(a, slot, ObjectKind::Thread, thread, 1);
    }
    for (next, result, used) in [
        (3, Next(7), 16),
        (15, Next(19), 12),
        (17, Complete, 11),
        (19, Complete, 11),
        (0, Next(4), 8),
        (7, Next(11), 4),
    ] {
        assert_eq!(step(&mut bench, a, next), result);
        assert_eq!((bench.used(a), bench.count(thread)), (used, Ok(used)));
    }

    let mut record = RECORD;
    record[5] = 6;
    let mut store = Store::new(record);
    let mut bench = Bench::new(&mut store, record);
    let ((a, _), (b, thread)) = (bench.process(), bench.process());
    for slot in 0..6 {
        bench.root(a, slot, ObjectKind::Thread, thread, 1);
        bench.root(b, slot, ObjectKind::Thread, thread, 1);
    }
    let steps = [0, 4].map(|next| step(&mut bench, a, next));
    assert_eq!(steps, [Next(4), Complete]);
    // The table of B, whose entries follow in the storage, is whole.
    assert_eq!((bench.used(a), bench.used(b)), (0, 6));
    assert_eq!(bench.count(thread), Ok(6));
}

/// The table of a process is empty for the teardown while its slots hold
/// what an earlier process of the same process slot left there.
#[test]
fn a_teardown_leaves_the_entries_of_an_earlier_process() {
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let ((_, thread), (earlier, other)) = (bench.process(), bench.process());
    bench.root(earlier, 0, ObjectKind::Thread, thread, ALL);
    let left = bench.entry(earlier.slot, 0);
    bench.tears(earlier);
    assert_eq!(bench.release(&[earlier, other]), Ok(()));
    let (later, _) = bench.process();
    assert_eq!((later.slot, later.generation), (earlier.slot, 2));
    // The object table releases no process that uses a slot, so the test puts
    // the entry back.
    bench.put(later.slot, 0, |entry| *entry = left);
    let before = bench.state();
    assert_eq!(step(&mut bench, later, 0), Next(4));
    assert_eq!(bench.state(), before);
    assert_eq!(bench.tears(later), 5);
    assert_eq!(bench.state(), before);
}

/// The endpoint whose last two capabilities one step deletes is released
/// once, by the second deletion: two installations, a capability with its
/// child, and a reservation with the source of its move.
#[test]
fn a_step_that_deletes_the_last_two_capabilities_releases_once() {
    for case in 0..3 {
        let mut store = Store::new(RECORD);
        let mut bench = Bench::new(&mut store, RECORD);
        let ((a, _), (b, _)) = (bench.process(), bench.process());
        let endpoint = bench.endpoint(b);
        let kind = ObjectKind::Endpoint;
        let root = bench.root(a, 1, kind, endpoint, ALL);
        match case {
            0 => _ = bench.root(a, 3, kind, endpoint, 1),
            1 => _ = bench.child(a, root, 1, 3, 0),
            _ => _ = bench.reservation(a, root, 1, TransferMode::Move, (a, 0)),
        }
        assert_eq!((bench.count(endpoint), bench.used(a)), (Ok(2), 2));
        bench.releases(b, endpoint, |t| {
            assert_eq!(t.teardown_step(a, 0)?, Next(4));
            Ok(())
        });
        assert_eq!(bench.used(a), 0);
    }
}
