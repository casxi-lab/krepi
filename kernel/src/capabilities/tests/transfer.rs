//! A transfer: a reservation of a copy and of a move, its commit and its
//! abort; the capabilities that no call uses while it is pending; the same
//! after the source, an ancestor of it or the reservation has been deleted;
//! and the errors of a commit in their order.
//!
//! Feature: krepi.kernel.capabilities

use super::*;

use TransferMode::{Copy, Move};

/// The slot of the receiver in the tests.
const TO: u64 = 3;

/// The capabilities of a sender A: a root, and below it the previous sibling
/// of the source, the source, with a badge and a child, and its next sibling.
struct Sender {
    a: ObjectRef,
    b: ObjectRef,
    endpoint: ObjectRef,
    root: Handle,
    previous: Handle,
    source: Handle,
    child: Handle,
    next: Handle,
}

fn sender(bench: &mut Bench<'_>) -> Sender {
    let ((a, _), (b, _)) = (bench.process(), bench.process());
    let endpoint = bench.endpoint(a);
    let root = bench.root(a, 0, ObjectKind::Endpoint, endpoint, ALL);
    let previous = bench.child(a, root, 1, 1, 0);
    let source = bench.child(a, root, 13, 2, 71);
    let child = bench.child(a, source, 5, 4, 0);
    let next = bench.child(a, root, 1, 5, 0);
    Sender {
        a,
        b,
        endpoint,
        root,
        previous,
        source,
        child,
        next,
    }
}

/// The entries of the children of an entry, by their links from the first to
/// the last, each checked against its former one.
fn children(bench: &Bench<'_>, parent: EntryRef) -> Vec<EntryRef> {
    let entry = |named: EntryRef| bench.entry(named.process, named.slot as u32);
    let (mut chain, mut named) = (Vec::new(), entry(parent).first_child);
    while named != EntryRef::NONE {
        let last = chain.last().copied();
        assert_eq!(entry(named).previous, last.unwrap_or(EntryRef::NONE));
        chain.push(named);
        named = entry(named).next;
    }
    let last = chain.last().copied();
    assert_eq!(entry(parent).last_child, last.unwrap_or(EntryRef::NONE));
    chain
}

/// Checks the links of the entries of a whole sibling chain to each other,
/// which they keep without a parent too.
fn assert_chain(bench: &Bench<'_>, chain: &[EntryRef]) {
    let near = |index: Option<usize>| {
        let named = index.and_then(|index| chain.get(index));
        named.copied().unwrap_or(EntryRef::NONE)
    };
    for (index, named) in chain.iter().enumerate() {
        let entry = bench.entry(named.process, named.slot as u32);
        assert_eq!(entry.previous, near(index.checked_sub(1)));
        assert_eq!(entry.next, near(Some(index + 1)));
    }
}

/// Commits the reservation, which gives the handle of its slot.
fn received(bench: &mut Bench<'_>, reservation: EntryRef) -> Handle {
    let received = bench.write(|t| t.receive(reservation));
    let expected = handle(reservation.slot as u64, reservation.generation);
    assert_eq!(received, Ok(expected));
    expected
}

/// Aborts the reservation, which was still there.
fn aborted(bench: &mut Bench<'_>, reservation: EntryRef) {
    let aborted = bench.write(|t| t.abort(reservation));
    assert_eq!(aborted, Ok(AbortResult::Aborted));
}

/// Checks that the reservation is gone for a commit and an abort, which
/// change nothing.
fn is_gone(bench: &mut Bench<'_>, reservation: EntryRef) {
    bench.refuses(CapabilityError::TransferGone, |t| t.receive(reservation));
    let before = bench.state();
    let gone = bench.write(|t| t.abort(reservation));
    assert_eq!((gone, bench.state()), (Ok(AbortResult::Gone), before));
}

/// A reservation is a child of its source with the rights of the mask and
/// the badge of the source, charged and counted, which no handle reaches; a
/// pending move hides its source too. The commit gives the capability to the
/// receiver, and for a move deletes the source, whose place it takes with
/// the children of the source; the abort leaves the state from before the
/// reservation, at the next generation of the slot.
#[test]
fn a_copy_and_a_move_are_committed_and_aborted() {
    for (mode, commits) in [(Copy, true), (Copy, false), (Move, true), (Move, false)] {
        let mut store = Store::new(RECORD);
        let mut bench = Bench::new(&mut store, RECORD);
        let s = sender(&mut bench);
        let kind = ObjectKind::Endpoint;
        let before = bench.state();
        let reservation = bench.reservation(s.a, s.source, 5, mode, (s.b, TO));
        let slot = handle(TO, 1);
        assert_eq!(reservation, reference(s.b, slot));

        let [root, source, child] = [s.root, s.source, s.child].map(|h| reference(s.a, h));
        let mut expected = blank(EntryState::ReservedCopy, 1, 1);
        if mode == Move {
            expected.state = EntryState::ReservedMove;
        }
        (expected.kind, expected.rights) = (kind, Rights(5));
        (expected.object, expected.badge) = (s.endpoint, 71);
        (expected.path[0], expected.path[1]) = (source, root);
        expected.previous = child;
        assert_eq!(bench.entry(s.b.slot, TO as u32), expected);
        assert_eq!((bench.used(s.b), bench.count(s.endpoint)), (1, Ok(6)));
        assert_eq!(children(&bench, source), [child, reservation]);
        bench.hides(CapabilityError::NoCapability, s.b, slot, s.a);
        bench.refuses(CapabilityError::NoCapability, |t| t.revoke(s.b, slot));
        let occupied = CapabilityError::SlotOccupied;
        bench.refuses(occupied, |t| t.install(s.b, TO, kind, s.endpoint, 1));
        let moving = bench.entry(s.a.slot, 2).moving;
        if mode == Move {
            assert_eq!(moving, reservation);
            bench.hides(CapabilityError::TransferPending, s.a, s.source, s.b);
            let pending = CapabilityError::TransferPending;
            bench.refuses(pending, |t| t.revoke(s.a, s.source));
        } else {
            assert_eq!(moving, EntryRef::NONE);
            assert!(bench.lookup(s.a, s.source, kind, Rights::SEND).is_ok());
        }

        if !commits {
            aborted(&mut bench, reservation);
            let mut expected = before;
            let index = (s.b.slot * RECORD[5]) as usize + TO as usize;
            expected.entries[index] = blank(EntryState::Empty, 2, 1);
            assert_eq!(bench.state(), expected);
            is_gone(&mut bench, reservation);
            continue;
        }
        let [previous, next] = [s.previous, s.next].map(|h| reference(s.a, h));
        assert_eq!(received(&mut bench, reservation), slot);
        let found = bench.lookup(s.b, slot, kind, Rights::SEND);
        assert_eq!(
            found.map(|found| (found.object, found.badge)),
            Ok((s.endpoint, 71))
        );
        let denied = CapabilityError::PermissionDenied;
        for right in [Rights::RECEIVE, Rights::REVOKE] {
            bench.refuses(denied, |t| t.lookup(s.b, slot, kind, right));
        }
        if mode == Move {
            assert_eq!(bench.entry(s.a.slot, 2), blank(EntryState::Empty, 2, 1));
            assert_eq!((bench.used(s.a), bench.count(s.endpoint)), (4, Ok(5)));
            let chain = [previous, child, reservation, next];
            assert_eq!(children(&bench, root), chain);
        } else {
            assert!(bench.lookup(s.a, s.source, kind, Rights::REVOKE).is_ok());
            assert_eq!((bench.used(s.a), bench.count(s.endpoint)), (5, Ok(6)));
            assert_eq!(children(&bench, root), [previous, source, next]);
            assert_eq!(children(&bench, source), [child, reservation]);
        }
        is_gone(&mut bench, reservation);
        assert!(bench.lookup(s.b, slot, kind, Rights::SEND).is_ok());
    }
}

/// The transfers of the revoked subtree: after the pending transition no
/// commit succeeds and an abort still takes its reservation away and gives
/// the source of a move back to the subtree; after the removal both are
/// gone.
#[test]
fn a_transfer_ends_with_the_revocation_of_its_source() {
    for (mode, aborts) in [(Copy, true), (Copy, false), (Move, true), (Move, false)] {
        let mut store = Store::new(RECORD);
        let mut bench = Bench::new(&mut store, RECORD);
        let s = sender(&mut bench);
        let reservation = bench.reservation(s.a, s.source, 5, mode, (s.b, TO));
        let revokes = |bench: &mut Bench<'_>| bench.write(|t| t.revoke(s.a, s.root));
        assert_eq!(revokes(&mut bench), Ok(RevokeResult::Again));
        let pending = CapabilityError::RevocationPending;
        bench.refuses(pending, |t| t.receive(reservation));
        if aborts {
            aborted(&mut bench, reservation);
            assert_eq!(bench.entry(s.a.slot, 2).moving, EntryRef::NONE);
            assert_eq!((bench.used(s.b), bench.count(s.endpoint)), (0, Ok(5)));
            bench.hides(pending, s.a, s.source, s.b);
        }
        // The previous sibling, the child, the reservation, the source and
        // the next sibling, in this order.
        if !aborts {
            assert_eq!(revokes(&mut bench), Ok(RevokeResult::Again));
            assert_eq!((bench.used(s.a), bench.used(s.b)), (2, 0));
            is_gone(&mut bench, reservation);
        }
        assert_eq!(revokes(&mut bench), Ok(RevokeResult::Complete));
        is_gone(&mut bench, reservation);
        assert_eq!((bench.used(s.a), bench.used(s.b)), (1, 0));
        assert_eq!(bench.count(s.endpoint), Ok(1));
    }
}

/// The teardown of the sender's table while a move is pending deletes the
/// source, after which the move cannot be committed; its reservation stays
/// charged to the receiver until its abort, with the last capability of the
/// endpoint. That of the receiver's table deletes the reservation and gives
/// the source back to the sender.
#[test]
fn a_teardown_of_either_side_ends_a_pending_move() {
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let ((a, _), (b, _)) = (bench.process(), bench.process());
    let endpoint = bench.endpoint(b);
    let kind = ObjectKind::Endpoint;
    let source = bench.root(a, 0, kind, endpoint, ALL);
    let reservation = bench.reservation(a, source, ALL, Move, (b, TO));
    bench.tears(b);
    assert_eq!((bench.used(a), bench.used(b)), (1, 0));
    is_gone(&mut bench, reservation);
    assert!(bench.lookup(a, source, kind, Rights::REVOKE).is_ok());
    assert!(children(&bench, reference(a, source)).is_empty());

    let reservation = bench.reservation(a, source, ALL, Move, (b, TO));
    assert_eq!(reservation.generation, 2);
    bench.tears(a);
    assert_eq!((bench.used(a), bench.used(b)), (0, 1));
    assert_eq!(bench.count(endpoint), Ok(1));
    let gone = CapabilityError::TransferGone;
    bench.refuses(gone, |t| t.receive(reservation));
    bench.releases(b, endpoint, |t| {
        assert_eq!(t.abort(reservation)?, AbortResult::Aborted);
        Ok(())
    });
    is_gone(&mut bench, reservation);
    assert_eq!(bench.used(b), 0);
}

/// A pending copy does not need its source: after the close of the source
/// and of every ancestor it is committed, or aborted, in their place.
#[test]
fn a_copy_outlives_its_source() {
    for commits in [true, false] {
        for closes_root in [true, false] {
            let mut store = Store::new(RECORD);
            let mut bench = Bench::new(&mut store, RECORD);
            let s = sender(&mut bench);
            let root = reference(s.a, s.root);
            let reservation = bench.reservation(s.a, s.source, 5, Copy, (s.b, TO));
            bench.drop(s.a, s.source);
            let mut chain = [s.previous, s.child, s.child, s.next].map(|h| reference(s.a, h));
            chain[2] = reservation;
            assert_eq!(children(&bench, root), chain);
            if closes_root {
                bench.drop(s.a, s.root);
            }
            if commits {
                let handle = received(&mut bench, reservation);
                let found = bench.lookup(s.b, handle, ObjectKind::Endpoint, Rights::GRANT);
                assert_eq!(found.map(|found| found.badge), Ok(71));
            } else {
                aborted(&mut bench, reservation);
                assert_eq!(bench.used(s.b), 0);
            }
            is_gone(&mut bench, reservation);
            let left = chain.into_iter().filter(|r| commits || *r != reservation);
            let left: Vec<EntryRef> = left.collect();
            assert_chain(&bench, &left);
            if !closes_root {
                assert_eq!(children(&bench, root), left);
            }
        }
    }
}

/// A move whose source is deleted before the commit is `TransferGone`, and
/// its reservation stays in the subtree of the capability above the source,
/// here one of a third process, until its abort: a revocation there removes
/// it.
#[test]
fn a_move_whose_source_is_deleted_is_gone() {
    for revokes in [false, true] {
        let mut store = Store::new(RECORD);
        let mut bench = Bench::new(&mut store, RECORD);
        let ((a, _), (b, _), (c, thread)) = (bench.process(), bench.process(), bench.process());
        let above = bench.root(c, 0, ObjectKind::Thread, thread, ALL);
        let source = bench.sent(c, above, ALL, (a, 0));
        let reservation = bench.reservation(a, source, ALL, Move, (b, TO));
        assert_eq!(bench.tears(a), 5);
        let above_it = reference(c, above);
        assert_eq!(children(&bench, above_it), [reservation]);
        let gone = CapabilityError::TransferGone;
        bench.refuses(gone, |t| t.receive(reservation));
        assert_eq!(bench.used(b), 1);
        if revokes {
            assert_eq!(bench.revokes(c, above), Ok(2));
        } else {
            // Under a pending revocation too, the source comes first.
            assert_eq!(bench.write(|t| t.revoke(c, above)), Ok(RevokeResult::Again));
            bench.refuses(gone, |t| t.receive(reservation));
            aborted(&mut bench, reservation);
        }
        is_gone(&mut bench, reservation);
        assert!(children(&bench, above_it).is_empty());
        assert_eq!((bench.used(b), bench.count(thread)), (0, Ok(1)));
    }
}

/// The ancestors of the source of a pending move can be closed: the commit
/// and the abort then change the chain of its nearest live ancestor, or of
/// none, in which the source stands alone or between two siblings.
#[test]
fn a_move_goes_on_after_the_close_of_its_ancestors() {
    for case in 0..12 {
        let (closed, commits, alone) = (case % 3, case % 2 == 0, case < 6);
        let mut store = Store::new(RECORD);
        let mut bench = Bench::new(&mut store, RECORD);
        let ((a, thread), (b, _)) = (bench.process(), bench.process());
        let kind = ObjectKind::Thread;
        let top = bench.root(a, 0, kind, thread, ALL);
        let above = bench.child(a, top, ALL, 1, 0);
        let slots: &[u64] = if alone { &[3] } else { &[2, 3, 4] };
        for slot in slots {
            bench.child(a, above, ALL, *slot, 0);
        }
        let source = handle(3, 1);
        let reservation = bench.reservation(a, source, ALL, Move, (b, TO));
        for ancestor in [above, top].into_iter().take(closed) {
            bench.drop(a, ancestor);
        }
        let mut chain: Vec<EntryRef> = Vec::new();
        chain.extend(slots.iter().map(|slot| reference(a, handle(*slot, 1))));
        if commits {
            received(&mut bench, reservation);
            chain[slots.len() / 2] = reservation;
        } else {
            aborted(&mut bench, reservation);
            assert!(bench.lookup(a, source, kind, Rights::GRANT).is_ok());
        }
        assert!(children(&bench, chain[slots.len() / 2]).is_empty());
        if let Some(parent) = [above, top].get(closed) {
            assert_eq!(children(&bench, reference(a, *parent)), chain);
        }
        assert_chain(&bench, &chain);
        assert_eq!(bench.used(b), commits as u64);
        let left = 2 - closed as u64 + slots.len() as u64;
        assert_eq!(bench.count(thread), Ok(left));
        is_gone(&mut bench, reservation);
    }
}

/// An ended reservation names nothing: not the capability that takes its
/// slot after it, nor one of the next process of its table, nor one that was
/// never reserved.
#[test]
fn an_ended_reservation_names_no_later_capability() {
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let ((a, thread), (b, other)) = (bench.process(), bench.process());
    let kind = ObjectKind::Thread;
    let source = bench.root(a, 0, kind, thread, ALL);
    let first = bench.reservation(a, source, 1, Copy, (b, TO));
    aborted(&mut bench, first);
    let second = bench.reservation(a, source, 1, Copy, (b, TO));
    assert_eq!(second.generation, 2);
    is_gone(&mut bench, first);
    received(&mut bench, second);
    is_gone(&mut bench, second);
    is_gone(&mut bench, reference(a, source));
    is_gone(&mut bench, EntryRef::NONE);
    // The next process in the place of B reserves the same slot anew.
    bench.tears(b);
    assert_eq!(bench.release(&[b, other]), Ok(()));
    let (later, _) = bench.process();
    assert_eq!((later.slot, later.generation), (b.slot, 2));
    let third = bench.reservation(a, source, 1, Move, (later, TO));
    is_gone(&mut bench, first);
    is_gone(&mut bench, EntryRef { epoch: 1, ..third });
    received(&mut bench, third);
}

/// The errors of a commit in the order of its checks: the reservation, at
/// both of its generations and in a reserved state, the source of a move and
/// what it moves to, and then the marks of the ancestors.
#[test]
fn a_commit_gives_the_error_of_its_first_broken_check() {
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let s = sender(&mut bench);
    let copied = bench.reservation(s.a, s.source, 5, Copy, (s.b, TO));
    let moved = bench.reservation(s.a, s.source, 5, Move, (s.b, TO + 1));
    for reservation in [copied, moved] {
        for broken in 0..128_u32 {
            let breaks = |check: u32| broken & 1 << check != 0;
            let mut named = reservation;
            named.generation += breaks(0) as u64;
            named.epoch += breaks(1) as u64;
            bench.alter(s.b.slot, reservation.slot as u32, |entry| {
                if breaks(2) {
                    entry.state = EntryState::Usable;
                }
            });
            // The source is deleted, and another entry in its place names the
            // reservation, or it moves to another reservation.
            bench.alter(s.a.slot, 2, |entry| {
                if breaks(3) {
                    entry.generation = 2;
                }
                if breaks(4) {
                    entry.moving = copied;
                }
                if breaks(5) {
                    entry.revocation = RevocationMark::Removing;
                }
            });
            bench.alter(s.a.slot, 0, |entry| {
                if breaks(6) {
                    entry.revocation = RevocationMark::Removing;
                }
            });
            let gone = (0..3).any(breaks) || reservation == moved && (breaks(3) || breaks(4));
            // The mark of the entry in the place of the source is no
            // ancestor's.
            let marked = breaks(5) && !breaks(3) || breaks(6);
            let expected = match (gone, marked) {
                (true, _) => Some(CapabilityError::TransferGone),
                (_, true) => Some(CapabilityError::RevocationPending),
                _ => None,
            };
            let received = bench.receive(named);
            assert_eq!(received.err(), expected, "{broken:#09b} {reservation:?}");
            bench.discard();
        }
    }
}
