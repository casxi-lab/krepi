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
