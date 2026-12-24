//! The waits on an object that is about to be released, the waits through the
//! subtree of a revocation, and the end of a pause.
//!
//! Feature: krepi.kernel.waits

use super::*;
use crate::capabilities::RevokeResult;

/// The drains of a notification end its waits one at a time in the order of
/// their beginnings, a wait on it with `PeerClosed` and one on a wait set with
/// the report of its position as removed, which clears that registration alone;
/// then they give none. A word that is not 0 is in the report of another
/// notification only. After its release a drain is refused, and the new
/// notification of the slot has no waiter.
#[test]
fn a_drain_ends_the_waits_on_a_notification_in_their_order() {
    let mut store = Store::new();
    let (mut bench, threads, a, [_, on_a]) = Bench::notified(&mut store);
    let [s, d, t, first] = threads;
    let [(b, on_b)] = bench.more();
    bench.register(first, [Some((b, on_b)), None, None, None]);
    let sources = [Some((b, on_b)), None, Some((a, on_a)), None];
    for thread in [s, t] {
        bench.register(thread, sources);
    }
    assert_eq!(bench.wait_on_set(first, 0, NOT_CALLED, 1), BLOCKED);
    assert_eq!(bench.wait_on_set(s, 9, NOT_CALLED, 1), BLOCKED);
    assert_eq!(bench.wait_on(d, on_a, 8, 1), BLOCKED);
    assert_eq!(bench.wait_on_set(t, 7, NOT_CALLED, 1), BLOCKED);
    assert_eq!(bench.signal(b, 1), ended(first, report(0b0001, 0)));
    let drain = Call::Drain(DrainTarget::Notification(a));
    let removed = report(0b0001, 0b0100);
    for (thread, outcome, left) in [
        (s, removed, &[d, t][..]),
        (d, Outcome::PeerClosed, &[t]),
        (t, removed, &[]),
    ] {
        assert_eq!(bench.call(drain), ended(thread, outcome));
        assert_eq!(bench.queues(a).1[0], slots(left));
    }
    for thread in [s, t] {
        let left = [sources[0], None, None, None];
        assert_eq!(bench.registrations(thread), unlinked(left));
    }
    assert_eq!(bench.queues(b), (1, [Vec::new(), Vec::new()]));
    let before = bench.view();
    assert_eq!(bench.call(drain), NOTHING);
    assert_eq!(bench.view(), before);
    let new = bench.reuse(a);
    assert_eq!(bench.call(drain), Err(WaitsError::StaleReference));
    assert_eq!(bench.queues(new), held(0, &[]));
}

/// A drain of an endpoint ends the wait of its bound thread on its wait set
/// with the report of that position as removed, once. It gives none for a bound
/// thread that does not wait on it and for one that is not live, and refuses a
/// reference of another pool.
#[test]
fn a_drain_of_an_endpoint_ends_the_wait_of_its_bound_thread() {
    let mut store = Store::new();
    let (mut bench, [bound, other], a, [_, on_a]) = Bench::notified(&mut store);
    let sources = [Some((a, on_a)), Some(bench.endpoint()), None, None];
    bench.register(bound, sources);
    let drain = |thread| Call::Drain(DrainTarget::Endpoint(ENDPOINT, thread));
    assert_eq!(bench.call(drain(bound)), NOTHING);
    assert_eq!(bench.wait_on(other, on_a, 0, 1), BLOCKED);
    assert_eq!(bench.wait_on_set(bound, 5, NOT_CALLED, 1), BLOCKED);
    assert_eq!(bench.call(drain(other)), NOTHING);
    let ended = ended(bound, report(0, 0b0010));
    assert_eq!(bench.call(drain(bound)), ended);
    let left = [sources[0], None, None, None];
    assert_eq!(bench.registrations(bound), unlinked(left));
    assert_eq!(bench.queues(a), held(0, &[other]));
    assert_eq!(bench.call(drain(bound)), NOTHING);
    bench.reuse(bound);
    assert_eq!(bench.call(drain(bound)), NOTHING);
    assert_eq!(bench.call(drain(a)), Err(WaitsError::WrongPool));
}

impl Bench<'_> {
    /// The handle of a capability derived from that of the handle `source`,
    /// with its right to be derived again and the right 2, into the slot of the
    /// table of the process.
    pub(super) fn derive(&mut self, source: u64, slot: u64) -> u64 {
        let (table, buffer, process) = (&self.table, &mut self.buffer, self.process);
        let rights = (Rights::GRANT.0 | Rights::WAIT.0) as u64;
        let derived = (self.tables).derive(table, buffer, process, Handle(source), rights, slot, 0);
        self.commit_table();
        self.tables.write_counts(&mut self.table);
        derived.expect("a capability").0
    }

    /// The deletion of the capability of the handle by its process.
    pub(super) fn close(&mut self, handle: u64) {
        let (table, buffer, process) = (&self.table, &mut self.buffer, self.process);
        let closed = self.tables.close(table, buffer, process, Handle(handle));
        assert_eq!(closed, Ok(()));
        self.commit_table();
        self.tables.write_counts(&mut self.table);
    }

    /// The pending transition of the revocation of the capability of the handle
    /// by its process, or the next step of a pending one.
    pub(super) fn revoke(&mut self, handle: u64) -> RevokeResult {
        let (table, buffer, process) = (&self.table, &mut self.buffer, self.process);
        let revoked = (self.tables).revoke(table, buffer, process, Handle(handle));
        self.commit_table();
        self.tables.write_counts(&mut self.table);
        revoked.expect("a capability with REVOKE")
    }

    /// What a pending revocation of the capability of the handle ends of the
    /// wait of `thread`. The entry has no buffer and no copies to change.
    pub(super) fn revoked(
        &mut self,
        thread: ObjectRef,
        target: u64,
    ) -> Result<Option<Revocation>, WaitsError> {
        let (waits, copies, tables) = (&self.waits, &self.copies, &self.tables);
        let target = entry_of(target);
        revoked(waits, copies, tables, &mut self.table, thread, target)
    }

    /// Begins a call of `thread` on the endpoint through the capability of a
    /// handle, with that of another one as the source of its transfer.
    fn send(&mut self, thread: ObjectRef, through: u64, source: u64) {
        let (waits, copies) = (&self.waits, &mut self.copies);
        let (table, buffer) = (&mut self.table, &mut self.buffer);
        let (through, source) = (entry_of(through), Some(entry_of(source)));
        let kind = IpcWait::Call;
        let begun = begin(
            waits, copies, table, buffer, thread, kind, ENDPOINT, through, source, 0, 1,
        );
        assert_eq!((begun, self.commit()), (Ok(()), None));
    }
}

/// A revocation finds a pending wait through a descendant of its target, near
/// or far, and not through the target itself or another capability of the
/// object: it gives the generation of the wait and the entry, and for a wait
/// set the positions of the sources in the subtree. The registrations of a
/// thread that does not wait on them are no part of its wait. The composer
/// completes the wait with what it gives, and the thread is paused until that
/// entry is removed. A wait through a capability that is closed meanwhile is in
/// no subtree, though the next capability of its slot is in one.
#[test]
fn a_revocation_finds_the_waits_through_its_subtree() {
    let mut store = Store::new();
    let (mut bench, threads, a, _) = Bench::notified(&mut store);
    let [direct, own, set, idle, old] = threads;
    let b = bench.occupy(Pool::Notification);
    let derives = Rights(Rights::GRANT.0 | Rights::WAIT.0);
    let (on_a, on_b) = (bench.grant(2, a, derives), bench.grant(5, b, derives));
    let child = bench.derive(on_a, 3);
    let leaf = bench.derive(child, 4);
    let beside = bench.derive(on_b, 6);
    let sources = [None, Some((a, leaf)), None, Some((b, beside))];
    for thread in [set, idle, own] {
        bench.register(thread, sources);
    }
    assert_eq!(bench.wait_on(own, on_a, 0, 1), BLOCKED);
    assert_eq!(bench.wait_on(direct, leaf, 0, 1), BLOCKED);
    bench.complete(direct, Outcome::Timeout);
    assert_eq!(bench.wait_on(direct, leaf, 0, 1), BLOCKED);
    assert_eq!(bench.wait_on_set(set, 0, NOT_CALLED, 1), BLOCKED);
    let before = bench.view();
    let found = |generation, entry, positions| {
        let entry = entry_of(entry);
        Ok(Some(Revocation {
            generation,
            entry,
            positions,
        }))
    };
    let (second, fourth) = ([false, true, false, false], [false, false, false, true]);
    for (thread, target, expected) in [
        (direct, on_a, found(2, leaf, NO_POSITION)),
        (direct, child, found(2, leaf, NO_POSITION)),
        (direct, leaf, Ok(None)),
        (direct, on_b, Ok(None)),
        (own, on_a, Ok(None)),
        (own, on_b, Ok(None)),
        (set, child, found(1, leaf, second)),
        (set, on_b, found(1, beside, fourth)),
        (set, beside, Ok(None)),
        (idle, on_a, Ok(None)),
    ] {
        assert_eq!(bench.revoked(thread, target), expected, "{thread:?}");
    }
    assert_eq!(bench.view(), before);

    assert_eq!(bench.signal(a, 1), ended(own, success(1)));
    let Ok(Some(revoked)) = bench.revoked(set, on_b) else {
        panic!("a wait of the subtree");
    };
    let outcome = Outcome::Revoked(revoked.entry, revoked.positions);
    let end = bench.call(Call::Complete(set, revoked.generation, outcome));
    let completion = ended(set, report(0, 0b1000)).expect("an end").1;
    assert_eq!(end, Ok((None, completion)));
    assert_eq!(bench.revoked(set, on_b), Ok(None));
    let left = [None, sources[1], None, None];
    assert_eq!(bench.registrations(set), unlinked(left));
    let ended = bench.call(Call::Unpause(set, entry_of(beside)));
    assert_eq!(ended, Ok((Some(set), None)));

    bench.close(leaf);
    assert_eq!(bench.derive(child, 4), leaf + (1 << 16));
    assert_eq!(bench.revoked(direct, child), Ok(None));

    bench.reuse(old);
    let stale = Err(WaitsError::StaleReference);
    assert_eq!(bench.revoked(old, on_a), stale);
    assert_eq!(bench.revoked(a, on_a), Err(WaitsError::WrongPool));
}

/// The first entry of a wait in the subtree is the one that a revocation gives:
/// the capability of a call before the source of its transfer, which a delivery
/// drops, and the first position of a wait set, with every position in the
/// subtree. No two positions register one object, so the test puts the second
/// entry of the subtree into the state.
#[test]
fn a_revocation_gives_the_first_entry_of_a_wait() {
    let mut store = Store::new();
    let (mut bench, threads, a, _) = Bench::notified(&mut store);
    let [both, source, set] = threads;
    assert_eq!(bench.occupy(Pool::Endpoint), ENDPOINT);
    let derives = Rights(Rights::GRANT.0 | Rights::RECEIVE.0);
    let root = bench.grant(2, ENDPOINT, derives);
    let (first, second) = (bench.derive(root, 3), bench.derive(root, 4));
    let below = bench.derive(second, 5);
    let found = |entry, positions| {
        let (generation, entry) = (1, entry_of(entry));
        Ok(Some(Revocation {
            generation,
            entry,
            positions,
        }))
    };
    bench.send(both, first, below);
    bench.send(source, root, below);
    assert_eq!(bench.revoked(both, root), found(first, NO_POSITION));
    assert_eq!(bench.revoked(both, second), found(below, NO_POSITION));
    assert_eq!(bench.revoked(source, root), found(below, NO_POSITION));
    assert_eq!(bench.call(Call::Deliver(both)), NOTHING);
    assert_eq!(bench.revoked(both, second), Ok(None));
    assert_eq!(bench.revoked(both, root), found(first, NO_POSITION));

    let on_a = bench.grant(6, a, Rights::WAIT);
    let endpoint = Some((ENDPOINT, below));
    bench.register(set, [None, None, endpoint, Some((a, on_a))]);
    assert_eq!(bench.wait_on_set(set, 0, NOT_CALLED, 1), BLOCKED);
    let positions = &mut bench.waits.sets[set.slot as usize].positions;
    let held = positions[3].held.as_mut().expect("a registration");
    held.source.entry = entry_of(first);
    let within = [false, false, true, true];
    assert_eq!(bench.revoked(set, root), found(below, within));
    let within = [false, false, true, false];
    assert_eq!(bench.revoked(set, second), found(below, within));
}

/// The pause of a thread ends with the removal of the entry that it names,
/// every part of the reference, and the thread is made ready once. A thread
/// without a pause and one that waits stay as they are.
#[test]
fn a_pause_ends_with_the_removal_of_its_entry() {
    let mut store = Store::new();
    let (mut bench, [paused, waiting, old]) = Bench::new(&mut store);
    bench.begin(paused, 0);
    bench.begin(waiting, 0);
    bench.complete(paused, Outcome::Revoked(CAPABILITY, NO_POSITION));
    let before = bench.view();
    let others = [
        EntryRef {
            process: 1,
            ..CAPABILITY
        },
        EntryRef {
            epoch: 2,
            ..CAPABILITY
        },
        SOURCE,
        EntryRef {
            generation: 8,
            ..CAPABILITY
        },
    ];
    for entry in others {
        assert_eq!(bench.call(Call::Unpause(paused, entry)), NOTHING);
    }
    for thread in [waiting, old] {
        assert_eq!(bench.call(Call::Unpause(thread, CAPABILITY)), NOTHING);
    }
    assert_eq!(bench.view(), before);
    let ended = bench.call(Call::Unpause(paused, CAPABILITY));
    assert_eq!(ended, Ok((Some(paused), None)));
    assert_eq!(bench.wait(paused).pause, None);
    assert_eq!(bench.call(Call::Unpause(paused, CAPABILITY)), NOTHING);
    bench.reuse(old);
    let stale = Err(WaitsError::StaleReference);
    assert_eq!(bench.call(Call::Unpause(old, CAPABILITY)), stale);
}
