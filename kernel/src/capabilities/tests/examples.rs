//! The examples of the feature document `docs/features/kernel/capabilities.md`,
//! one test for each, named after its number.
//!
//! Feature: krepi.kernel.capabilities

use super::*;

/// ex1: the handle of slot 2 at its first and its second generation.
#[test]
fn ex1_a_handle_is_the_slot_and_its_generation() {
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let (process, thread) = bench.process();
    let kind = ObjectKind::Thread;
    let first = bench.root(process, 2, kind, thread, 15);
    assert_eq!(first, Handle(0x1_0002));
    bench.drop(process, first);
    let second = bench.root(process, 2, kind, thread, 15);
    assert_eq!(second, Handle(0x2_0002));
}

/// ex2: a send capability with the badge 71 below a capability with every
/// right of an endpoint; the copy keeps the rights and the badge.
#[test]
fn ex2_a_derivation_gives_fewer_rights_and_a_badge() {
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let (process, _) = bench.process();
    let endpoint = bench.endpoint(process);
    let kind = ObjectKind::Endpoint;
    let root = bench.root(process, 0, kind, endpoint, 15);
    // SEND and GRANT.
    let sender = bench.child(process, root, 5, 1, 71);
    let copy = bench.write(|t| t.copy(process, sender, 2));
    let found = bench.lookup(process, copy.expect("a copy"), kind, Rights::SEND);
    let found = found.expect("a send capability");
    assert_eq!((found.object, found.badge), (endpoint, 71));
    assert_eq!(bench.count(endpoint), Ok(3));
}

/// ex3: a derivation cannot add a right, here RECEIVE to a send capability.
#[test]
fn ex3_a_right_that_the_source_lacks_is_refused() {
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let (process, _) = bench.process();
    let endpoint = bench.endpoint(process);
    let kind = ObjectKind::Endpoint;
    let sender = bench.root(process, 0, kind, endpoint, 5);
    let wider = bench.write(|t| t.derive(process, sender, 7, 1, 0));
    assert_eq!(wider, Err(CapabilityError::PermissionDenied));
    let received = bench.lookup(process, sender, kind, Rights::RECEIVE);
    assert_eq!(received, Err(CapabilityError::PermissionDenied));
}

/// ex4: a forged, an out-of-range and a stale handle, in a table of 20
/// slots.
#[test]
fn ex4_bad_handles_are_refused() {
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let (process, thread) = bench.process();
    let kind = ObjectKind::Thread;
    let old = bench.root(process, 0, kind, thread, 15);
    bench.drop(process, old);
    let new = bench.root(process, 0, kind, thread, 15);
    let look = |handle| bench.lookup(process, handle, kind, Rights::CONTROL).err();
    assert_eq!(look(new), None);
    assert_eq!(look(Handle(0x1_0005)), Some(CapabilityError::NoCapability));
    assert_eq!(look(Handle(0x1_0014)), Some(CapabilityError::InvalidHandle));
    assert_eq!(look(old), Some(CapabilityError::StaleHandle));
    assert_eq!(look(Handle(0)), Some(CapabilityError::StaleHandle));
}

/// ex5: the close of a capability in the middle leaves the one below it,
/// with its rights, as a child of the root.
#[test]
fn ex5_the_descendants_of_a_closed_capability_stay() {
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let (process, thread) = bench.process();
    let kind = ObjectKind::Thread;
    let root = bench.root(process, 0, kind, thread, 15);
    let middle = bench.child(process, root, 5, 1, 0);
    let last = bench.child(process, middle, 1, 2, 0);
    bench.drop(process, middle);
    let found = bench.lookup(process, last, kind, Rights::OBSERVE);
    let found = found.expect("the last capability");
    assert_eq!(found.object, thread);
    assert_eq!(bench.entry(0, 0).first_child, found.entry);
    assert_eq!(bench.count(thread), Ok(2));
}

/// ex6: the endpoint lives until the last of its capabilities is closed.
#[test]
fn ex6_the_last_capability_releases_its_endpoint() {
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let (process, _) = bench.process();
    let endpoint = bench.endpoint(process);
    let kind = ObjectKind::Endpoint;
    let root = bench.root(process, 0, kind, endpoint, 15);
    let child = bench.child(process, root, 1, 1, 0);
    bench.drop(process, root);
    assert_eq!(bench.count(endpoint), Ok(1));
    bench.drop(process, child);
    let stale = Err(CapabilityError::StaleReference);
    assert_eq!(bench.count(endpoint), stale);
    let later = bench.write(|t| t.install(process, 2, kind, endpoint, 1));
    assert_eq!(later, Err(CapabilityError::StaleReference));
}

/// ex7: a chain of six capabilities below the revoked one, withdrawn in the
/// pending transition and two steps.
#[test]
fn ex7_a_revocation_withdraws_the_descendants_in_steps() {
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let (process, thread) = bench.process();
    let kind = ObjectKind::Thread;
    let root = bench.root(process, 0, kind, thread, 15);
    let mut chain = std::vec![root];
    for slot in 1..=6 {
        let source = chain[slot as usize - 1];
        chain.push(bench.child(process, source, 15, slot, 0));
    }
    let revoke = |bench: &mut Bench<'_>| bench.write(|t| t.revoke(process, root));
    let look = |bench: &Bench<'_>, slot: usize| {
        let found = bench.lookup(process, chain[slot], kind, Rights::OBSERVE);
        found.err()
    };
    let pending = CapabilityError::RevocationPending;
    let empty = CapabilityError::NoCapability;

    // The pending transition: nothing is deleted, and nothing can be used.
    assert_eq!(revoke(&mut bench), Ok(RevokeResult::Again));
    assert_eq!(look(&bench, 6), Some(pending));
    let derived = bench.write(|t| t.derive(process, root, 1, 7, 0));
    assert_eq!(derived, Err(pending));
    assert_eq!(bench.count(thread), Ok(7));
    // Slots 6, 5, 4 and 3, and then 2 and 1.
    assert_eq!(revoke(&mut bench), Ok(RevokeResult::Again));
    assert_eq!(
        [2, 3].map(|slot| look(&bench, slot)),
        [pending, empty].map(Some)
    );
    assert_eq!(revoke(&mut bench), Ok(RevokeResult::Complete));
    assert_eq!([0, 1].map(|slot| look(&bench, slot)), [None, Some(empty)]);
    assert_eq!(bench.count(thread), Ok(1));
    bench.child(process, root, 1, 7, 0);
}

/// ex8: the move of a send capability to slot 3 of another process.
#[test]
fn ex8_a_moved_capability_is_reserved_then_received() {
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let [(sender, _), (receiver, _)] = [bench.process(), bench.process()];
    let endpoint = bench.endpoint(sender);
    let kind = ObjectKind::Endpoint;
    // SEND and GRANT, and SEND alone for the receiver.
    let source = bench.root(sender, 0, kind, endpoint, 5);
    let reservation = bench.reservation(sender, source, 1, TransferMode::Move, (receiver, 3));
    let slot = Handle(0x1_0003);
    let sent = bench.lookup(sender, source, kind, Rights::SEND);
    assert_eq!(sent, Err(CapabilityError::TransferPending));
    let early = bench.lookup(receiver, slot, kind, Rights::SEND);
    assert_eq!(early, Err(CapabilityError::NoCapability));

    assert_eq!(bench.write(|t| t.receive(reservation)), Ok(slot));
    let found = bench.lookup(receiver, slot, kind, Rights::SEND);
    assert_eq!(found.expect("the capability").object, endpoint);
    let sent = bench.lookup(sender, source, kind, Rights::SEND);
    assert_eq!(sent, Err(CapabilityError::NoCapability));
    assert_eq!(bench.count(endpoint), Ok(1));
}

/// ex9: the abort of a move, and what names its reservation afterwards.
#[test]
fn ex9_an_aborted_move_gives_the_capability_back() {
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let [(sender, thread), (receiver, _)] = [bench.process(), bench.process()];
    let kind = ObjectKind::Thread;
    let source = bench.root(sender, 0, kind, thread, 15);
    let reservation = bench.reservation(sender, source, 1, TransferMode::Move, (receiver, 3));
    assert_eq!(
        bench.write(|t| t.abort(reservation)),
        Ok(AbortResult::Aborted)
    );
    let found = bench.lookup(sender, source, kind, Rights::CONTROL);
    assert_eq!(found.expect("the source").object, thread);
    assert_eq!(bench.count(thread), Ok(1));
    assert_eq!(bench.write(|t| t.abort(reservation)), Ok(AbortResult::Gone));
    let late = bench.write(|t| t.receive(reservation));
    assert_eq!(late, Err(CapabilityError::TransferGone));
}

/// ex10: a copy on its way to another process when its source is revoked.
#[test]
fn ex10_a_revocation_ends_a_pending_transfer() {
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let [(sender, thread), (receiver, _)] = [bench.process(), bench.process()];
    let source = bench.root(sender, 0, ObjectKind::Thread, thread, 15);
    let reservation = bench.reservation(sender, source, 1, TransferMode::Copy, (receiver, 3));
    let revoke = |bench: &mut Bench<'_>| bench.write(|t| t.revoke(sender, source));
    assert_eq!(revoke(&mut bench), Ok(RevokeResult::Again));
    let refused = bench.write(|t| t.receive(reservation));
    assert_eq!(refused, Err(CapabilityError::RevocationPending));
    assert_eq!(revoke(&mut bench), Ok(RevokeResult::Complete));
    assert_eq!(bench.write(|t| t.abort(reservation)), Ok(AbortResult::Gone));
    assert_eq!(bench.count(thread), Ok(1));
}

/// ex11: the table of 20 slots of a process that is destroyed, in five
/// steps.
#[test]
fn ex11_a_teardown_closes_a_table_in_steps() {
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let [(process, thread), (other, _)] = [bench.process(), bench.process()];
    let kind = ObjectKind::Thread;
    let source = bench.root(process, 0, kind, thread, 15);
    let given = bench.sent(process, source, 1, (other, 3));
    for (next, later) in [(0, 4), (4, 8), (8, 12), (12, 16)] {
        let step = bench.write(|t| t.teardown_step(process, next));
        assert_eq!(step, Ok(TeardownResult::Next(later)));
    }
    let last = bench.write(|t| t.teardown_step(process, 16));
    assert_eq!(last, Ok(TeardownResult::Complete));
    let closed = bench.lookup(process, source, kind, Rights::OBSERVE);
    assert_eq!(closed, Err(CapabilityError::NoCapability));
    let found = bench.lookup(other, given, kind, Rights::OBSERVE);
    assert_eq!(found.expect("the capability").object, thread);
    assert_eq!(bench.count(thread), Ok(1));
}
