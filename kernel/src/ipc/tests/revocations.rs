//! The revocations through whose subtree a thread waits: the settlements of the
//! pending transition, which pause their threads, the steps that remove the
//! capabilities and end the pauses, and the events, the kills and the faults
//! between them.
//!
//! Feature: krepi.kernel.ipc
//!
//! The capabilities that a step removes come from the derivations that the test
//! made, read in post-order, and are compared with what the capability tables say
//! before the step and with the copies of the step in the buffer.

use super::sources::{at_once, report};
use super::transitions::{NOTIFICATION, On, WAITS, bits};
use super::*;
use crate::waits::{self, DrainTarget, Revocation, WaitKind};

/// Every right of a capability to a notification or to an endpoint.
const EVERY: Rights = Rights(1 | 2 | Rights::GRANT.0 | Rights::REVOKE.0);

/// The entry of a capability.
fn entry_of((party, handle): Holder) -> EntryRef {
    EntryRef {
        process: party.process.slot,
        epoch: party.process.generation,
        slot: handle as u16,
        generation: handle >> 16,
    }
}

/// The capabilities that a test derives, each with the number of its source; the
/// first is the target of the revocation, with no source among them.
struct Tree {
    /// The capabilities, in the order of their derivations.
    nodes: Vec<(Holder, usize)>,
    /// Those that the revocation has not removed, in the order of the removal.
    left: Vec<usize>,
}

impl Tree {
    /// A capability of `party` to the object with every right, in the slot 0.
    fn new(bench: &mut Bench, party: Party, kind: ObjectKind, object: ObjectRef) -> Tree {
        let handle = bench.grant(party, 0, kind, object, EVERY);
        Tree {
            nodes: std::vec![((party, handle), 0)],
            left: Vec::new(),
        }
    }

    /// A copy of the capability `source` in the slot of the table of `party`; its
    /// handle.
    fn child(&mut self, bench: &mut Bench, source: usize, party: Party, slot: u64) -> u64 {
        let (from, mode) = (self.nodes[source].0, TransferMode::Copy);
        let reservation = bench.reserve(from, party, slot, EVERY, mode);
        let (table, buffer) = (&bench.table, &mut bench.buffer);
        let handle = bench.tables.commit(table, buffer, reservation);
        bench.end(true);
        let handle = handle.expect("a capability").0;
        self.nodes.push(((party, handle), source));
        handle
    }

    /// The descendants of a capability, the children of each before it and in
    /// the order of their derivations.
    fn below(&self, source: usize) -> Vec<usize> {
        let mut all = Vec::new();
        for at in 1..self.nodes.len() {
            if self.nodes[at].1 == source {
                all.extend(self.below(at));
                all.push(at);
            }
        }
        all
    }
}

impl Bench {
    /// The pending transition of the revocation of the tree: the mark, and then
    /// for each of `parties`, in the order of their threads, the settlement of
    /// its wait when `revoked` gives one. It gives those that it settled.
    fn revoke(&mut self, tree: &mut Tree, parties: &[Party], now: u64) -> Vec<Party> {
        let (target, handle) = tree.nodes[0].0;
        self.mark(target, handle);
        tree.left = tree.below(0);
        let settles = |party: &Party| self.settle_revoked(tree, *party, now).is_some();
        parties.iter().copied().filter(settles).collect()
    }

    /// The settlement of the wait of `party` through the tree, in a write set of
    /// its own that makes no thread ready, with what `revoked` gives; or none.
    fn settle_revoked(&mut self, tree: &Tree, party: Party, now: u64) -> Option<Revocation> {
        let (thread, target) = (party.thread, entry_of(tree.nodes[0].0));
        let (waits, copies, tables) = (&self.waits, &self.w_copies, &self.tables);
        let found = waits::revoked(waits, copies, tables, &mut self.table, thread, target);
        let found = found.expect("a live thread")?;
        let kind = waits.waiting(copies, thread).kind;
        if matches!(kind, WaitKind::Call | WaitKind::Receive) {
            let outcome = SettleOutcome::Revoked(found.entry);
            assert_eq!(self.stage_settle(thread, outcome, now), SETTLED);
        } else {
            let outcome = Outcome::Revoked(found.entry, found.positions);
            let given = self.stage_complete(thread, found.generation, outcome);
            assert_eq!(given, None);
        }
        self.end(true);
        assert_eq!(self.pause(party), Some(found.entry));
        assert!(!self.is_ready(party));
        Some(found)
    }

    /// The next step of the revocation of the tree, on the copies, without the
    /// ends of the pauses. It removes the first four that are left, which it
    /// gives: of the capabilities of the tree the buffer has these at the next
    /// generation of their slots, and no other.
    fn stage_step(&mut self, tree: &mut Tree) -> Vec<Holder> {
        let (target, handle) = tree.nodes[0].0;
        let (table, buffer) = (&self.table, &mut self.buffer);
        let named = Handle(handle);
        let told = (self.tables).revoke_removals(table, buffer, target.process, named);
        let places = told.places.map(|place| place.map(|removal| removal.entry));
        let left = |at: usize| Some(entry_of(tree.nodes[*tree.left.get(at)?].0));
        assert_eq!(told.target, entry_of((target, handle)));
        assert_eq!(places, core::array::from_fn(left));
        let revoked = (self.tables).revoke(table, buffer, target.process, named);
        let gone = |at: &usize| {
            let entry = entry_of(tree.nodes[*at].0);
            let copy = self.buffer.entry(entry.process, entry.slot as u32);
            copy.is_some_and(|copy| copy.words[1] == entry.generation + 1)
        };
        let batch = tree.left.len().min(REVOKE_BATCH);
        let removed: Vec<bool> = tree.left.iter().map(gone).collect();
        let expected: Vec<bool> = (0..removed.len()).map(|at| at < batch).collect();
        assert_eq!(removed, expected);
        let batch: Vec<usize> = tree.left.drain(..batch).collect();
        let result = if tree.left.is_empty() {
            RevokeResult::Complete
        } else {
            RevokeResult::Again
        };
        assert_eq!(revoked, Ok(result));
        batch.into_iter().map(|at| tree.nodes[at].0).collect()
    }

    /// The end of the pause of the thread of `party` by the removal of the
    /// capability, with its readiness, on the copies; the thread, or none.
    fn stage_unpause(&mut self, party: Party, removed: Holder, now: u64) -> Option<ObjectRef> {
        let (waits, copies) = (&self.waits, &mut self.w_copies);
        let (table, buffer, entry) = (&mut self.table, &mut self.buffer, entry_of(removed));
        let given = waits::unpause(waits, copies, table, buffer, party.thread, entry);
        let given = given.expect("a live thread");
        self.wake(given, now);
        given
    }

    /// The next step of the revocation of the tree with the ends of the pauses
    /// of the holders, in the order of the removal, in one write set; the threads
    /// that it makes ready, in their order.
    fn step(&mut self, tree: &mut Tree, now: u64) -> Vec<ObjectRef> {
        let removed = self.stage_step(tree);
        let ends = removed.into_iter();
        let woken = ends.filter_map(|holder| self.stage_unpause(holder.0, holder, now));
        let woken = woken.collect();
        self.end(true);
        woken
    }

    /// The entry whose removal ends the pause of the thread of `party`.
    fn pause(&self, party: Party) -> Option<EntryRef> {
        self.waits.limits(&self.w_copies, party.thread).1
    }
}

/// A server waits on a notification of another process, whose capability it has
/// from there, and on its own endpoint. The revocation of the capability of the
/// owner names the wait, the capability of the server and its position. The
/// server gets success with that position as removed, that registration alone is
/// cleared, and it is paused, not ready, until the step that removes its
/// capability gives it, once.
#[test]
fn a_revocation_removes_a_source_of_a_wait_set() {
    let (mut bench, _, server, endpoint) = pair();
    let (owner, party) = (bench.party(), server.0);
    let object = bench.notification(owner);
    let mut tree = Tree::new(&mut bench, owner, NOTIFICATION, object);
    let on_object = tree.child(&mut bench, 0, party, 1);
    bench.register(party, &[on_object, server.1]);
    assert_eq!(bench.wait(party, On::Set, 90, 1), WAITS);
    assert_eq!(bench.revoke(&mut tree, &[], 10), []);
    let expected = Revocation {
        generation: 1,
        entry: entry_of((party, on_object)),
        positions: [true, false, false, false],
    };
    let settled = bench.settle_revoked(&tree, party, 10);
    assert_eq!(settled, Some(expected));
    assert_eq!(bench.registers(party), report(0, 0b01));
    let left = [None, Some(endpoint), None, None];
    assert_eq!(bench.registered(party), left);
    assert_eq!(bench.queues_of(object), (0, [Vec::new(), Vec::new()]));
    assert_eq!(bench.settle_revoked(&tree, party, 10), None);
    assert_eq!(bench.first(), None);
    assert_eq!(bench.step(&mut tree, 20), [party.thread]);
    assert!(bench.is_ready(party));
    let again = bench.stage_unpause(party, (party, on_object), 20);
    assert_eq!((again, bench.items()), (None, 0));
    assert_eq!(bench.wait(party, On::Set, 90, 21), WAITS);
}

/// Each kind of wait but a sleep, through a capability of the subtree, while
/// another thread waits through a capability beside it and a third one sleeps:
/// the pending transition settles the first alone, with `Revoked` or for a wait
/// set with its report, and pauses it. The subtree takes two steps, and the pause
/// ends at the second, which removes the capability of the wait. A step that
/// fails at a fault leaves the settlement and the pause as they were. No thread is
/// paused at the end, and the other wait ends by its own event.
#[test]
fn a_revocation_settles_the_waits_through_its_subtree() {
    use WaitKind::{Call, Notification, Receive, WaitSet};
    for kind in [Notification, WaitSet, Call, Receive] {
        let (mut bench, client, server, endpoint) = pair();
        let [owner, other, asleep] = bench.parties();
        let (object, word) = bench.waited(other, 0);
        let on_endpoint = matches!(kind, Call | Receive);
        let mut tree = if on_endpoint {
            Tree::new(&mut bench, owner, ObjectKind::Endpoint, endpoint)
        } else {
            Tree::new(&mut bench, owner, NOTIFICATION, object)
        };
        let party = if kind == Receive { server.0 } else { client.0 };
        // Below the target a capability with three of its own, and after it that
        // of the wait with one: six in the order 2, 3, 4, 1, then 6 and 5.
        tree.child(&mut bench, 0, owner, 1);
        for slot in 2..5 {
            tree.child(&mut bench, 1, asleep, slot);
        }
        let through = tree.child(&mut bench, 0, party, 5);
        tree.child(&mut bench, 5, asleep, 5);
        let begun = match kind {
            Call => bench.call((party, through), [7, 8], 80, None, 1) == BLOCKED,
            Receive => bench.receive((party, through), 80, [2, 3], 1) == BLOCKED,
            Notification => bench.wait(party, On::Handle(through), 80, 1) == WAITS,
            _ => {
                bench.register(party, &[through]);
                bench.wait(party, On::Set, 80, 1) == WAITS
            }
        };
        assert!(begun, "{kind:?}");
        let beside = if kind == Call {
            let send = bench.grant(other, 1, ObjectKind::Endpoint, endpoint, SEND);
            bench.call((other, send), [9, 9], 0, None, 1) == BLOCKED
        } else {
            bench.wait(other, On::Handle(word), 0, 1) == WAITS
        };
        assert!(beside, "{kind:?}");
        assert_eq!(bench.wait(asleep, On::Nothing, 70, 1), WAITS);

        let parties = [client.0, server.0, owner, other, asleep];
        assert_eq!(bench.revoke(&mut tree, &parties, 10), [party]);
        let result = [code(CODES.revoked), report(0, 0b1)][(kind == WaitSet) as usize];
        let first = bench.first().map(|first| first.thread);
        assert_eq!(first, Some(asleep.thread));
        for woken in [&[][..], &[party.thread]] {
            assert_eq!(bench.registers(party), result, "{kind:?}");
            assert_eq!(bench.pause(party), Some(entry_of((party, through))));
            let (before, left) = (bench.state(), tree.left.clone());
            for removed in bench.stage_step(&mut tree) {
                bench.stage_unpause(removed.0, removed, 20);
            }
            assert_eq!(bench.finish(true, FaultPoint::armed()), FAULT);
            assert_eq!(bench.state().changed(&before), NOTHING);
            tree.left = left;
            assert_eq!(bench.step(&mut tree, 20), woken, "{kind:?}");
        }
        assert!(tree.left.is_empty() && bench.is_ready(party));
        assert!(parties.iter().all(|party| bench.pause(*party).is_none()));
        assert_eq!(bench.registers(party), result, "{kind:?}");
        assert_eq!(bench.registers(other), NO_RESULT);
        if kind == Call {
            assert_eq!(bench.drain_step(endpoint, 30), Ok(DrainResult::More));
            assert_eq!(bench.registers(other), code(CODES.peer_closed));
        } else {
            assert_eq!(bench.notify(object, 4, 30), Some(other.thread));
        }
        assert_eq!(bench.expire(70), [asleep.thread]);
    }
}

/// A wait until 10 on a notification of another process, whose release or whose
/// revocation comes at 9 or at 10. At 9 it ends the wait: the release with
/// `PeerClosed` and the thread ready, the revocation with `Revoked` and the
/// thread paused. At 10 the expiry comes before either, which then finds no wait:
/// the result is the timeout, and the thread is not paused.
#[test]
fn an_expiry_comes_before_a_release_and_a_revocation() {
    for (releases, at) in [(true, 9), (true, 10), (false, 9), (false, 10)] {
        let mut bench = Bench::new();
        let [owner, party] = bench.parties();
        let object = bench.notification(owner);
        let mut tree = Tree::new(&mut bench, owner, NOTIFICATION, object);
        let on_object = tree.child(&mut bench, 0, party, 0);
        assert_eq!(bench.wait(party, On::Handle(on_object), 10, 1), WAITS);
        let expires = at == 10;
        let expired = bench.expire(at);
        assert_eq!(expired, [party.thread][..expires as usize]);
        let ends = if releases {
            let given = bench.drain(DrainTarget::Notification(object), at);
            given == Some(party.thread)
        } else {
            bench.revoke(&mut tree, &[owner, party], at) == [party]
        };
        assert_eq!(ends, !expires);
        let result = match (expires, releases) {
            (true, _) => code(CODES.timeout),
            (_, true) => code(CODES.peer_closed),
            _ => code(CODES.revoked),
        };
        assert_eq!(bench.registers(party), result);
        let paused = !expires && !releases;
        assert_eq!(bench.pause(party).is_some(), paused);
        assert_eq!(bench.is_ready(party), !paused);
        assert_eq!(bench.expire(10), []);
    }
}

/// The events of its sources pass a paused thread, which is in no queue: a signal
/// leaves its bits, and a call queues. The step that removes the capability makes
/// the thread ready once, with the result of the revocation, and its next waits
/// take the bits and report the call at once.
#[test]
fn an_event_during_a_pause_waits_for_the_thread() {
    for set in [false, true] {
        let (mut bench, client, server, _) = pair();
        let (owner, party) = (bench.party(), server.0);
        let object = bench.notification(owner);
        let mut tree = Tree::new(&mut bench, owner, NOTIFICATION, object);
        let through = tree.child(&mut bench, 0, party, 1);
        let beside = bench.grant(party, 2, NOTIFICATION, object, Rights::WAIT);
        bench.register(party, &[through, server.1]);
        let on = if set { On::Set } else { On::Handle(through) };
        assert_eq!(bench.wait(party, on, 0, 1), WAITS);
        assert_eq!(bench.revoke(&mut tree, &[party], 10), [party]);
        assert_eq!(bench.notify(object, 4, 11), None);
        assert_eq!(bench.queues_of(object), (4, [Vec::new(), Vec::new()]));
        assert_eq!(bench.call(client, [7, 8], 0, None, 12), BLOCKED);
        assert!(!bench.is_ready(party));
        assert_eq!(bench.step(&mut tree, 20), [party.thread]);
        let result = [code(CODES.revoked), report(0, 0b01)][set as usize];
        assert_eq!(bench.registers(party), result);
        let taken = bench.wait(party, On::Handle(beside), 0, 21);
        assert_eq!(taken, at_once(bits(4)));
        let removed = if set { 0 } else { 0b01 };
        let reported = bench.wait(party, On::Set, 0, 21);
        assert_eq!(reported, at_once(report(0b10, removed)));
    }
}

/// The kill of a paused thread clears its pause, one item, and leaves its result;
/// the step that removes the capability after it gives no thread. After that step
/// the kill takes the thread, which is ready, out of the run queue. Neither leaves
/// a pause when the revocation is complete.
#[test]
fn a_kill_before_or_after_the_end_of_a_pause_leaves_none() {
    for kills_first in [true, false] {
        let mut bench = Bench::new();
        let [owner, party] = bench.parties();
        let object = bench.notification(owner);
        let mut tree = Tree::new(&mut bench, owner, NOTIFICATION, object);
        let through = tree.child(&mut bench, 0, party, 0);
        assert_eq!(bench.wait(party, On::Handle(through), 0, 1), WAITS);
        assert_eq!(bench.revoke(&mut tree, &[party], 10), [party]);
        if kills_first {
            bench.stage_cancel(party);
            assert_eq!(bench.items(), 1);
        } else {
            assert_eq!(bench.step(&mut tree, 20), [party.thread]);
            assert!(bench.is_ready(party));
        }
        bench.stage_kill(party, 20);
        bench.end(true);
        assert_eq!(bench.pause(party), None);
        if kills_first {
            assert_eq!(bench.step(&mut tree, 20), []);
        }
        assert_eq!(bench.pause(party), None);
        assert!(tree.left.is_empty() && !bench.is_ready(party));
        assert_eq!(bench.registers(party), code(CODES.revoked));
    }
}

/// The process that revokes dies before the first step of its revocation. The
/// teardown of its table takes those steps, and the one that removes the
/// capability of a paused thread makes it ready with the result of the
/// revocation; the steps after it make no thread ready.
#[test]
fn the_teardown_of_the_revoker_ends_the_pauses() {
    let mut bench = Bench::new();
    let [owner, party] = bench.parties();
    let object = bench.notification(owner);
    let mut tree = Tree::new(&mut bench, owner, NOTIFICATION, object);
    let through = tree.child(&mut bench, 0, party, 0);
    assert_eq!(bench.wait(party, On::Handle(through), 0, 1), WAITS);
    assert_eq!(bench.revoke(&mut tree, &[party], 10), [party]);
    assert_eq!(bench.kill(owner, 20), Ok(SettleResult::None));
    assert!(bench.pause(party).is_some() && !bench.is_ready(party));
    let (ends, next) = bench.teardown_step(owner, 0, 20);
    assert!(ends.is_empty() && next.is_some());
    assert!(bench.pause(party).is_none() && bench.is_ready(party));
    assert_eq!(bench.teardown(owner, 20), []);
    let ready = bench.queues.ready(Class::Interactive).0;
    assert_eq!(ready, [party.thread.slot]);
    assert_eq!(bench.registers(party), code(CODES.revoked));
}

/// Four threads wait through capabilities of one subtree and a fifth through one
/// beside it. The pending transition settles the four one by one, and one step
/// removes their capabilities and ends their pauses: each run queue has its
/// threads in the order of the removal, which is not that of the waits. The
/// removal of another capability ends none of them. The ends of the pauses add
/// the slots of the threads, the last thread of each run queue that they join
/// and the scheduler record: with one class 6 items, and with all three, of
/// which there are no more, 8 of the 9 of the contract.
#[test]
fn one_step_ends_four_pauses_in_the_order_of_its_removals() {
    use Class::{Background, Control, Interactive};
    for (classes, items) in [
        ([Interactive; 4], 4 + 1 + 1),
        ([Control, Interactive, Interactive, Background], 4 + 3 + 1),
    ] {
        let mut bench = Bench::new();
        let owner = bench.party();
        let object = bench.notification(owner);
        let mut tree = Tree::new(&mut bench, owner, NOTIFICATION, object);
        let fifth = bench.party();
        let beside = bench.grant(fifth, 0, NOTIFICATION, object, Rights::WAIT);
        assert_eq!(bench.wait(fifth, On::Handle(beside), 0, 1), WAITS);
        assert_eq!(bench.wait(owner, On::Nothing, 90, 1), WAITS);
        // The third and the fourth are below the first.
        let mut waiters = Vec::new();
        for (class, source) in classes.into_iter().zip([0, 0, 1, 1]) {
            let party = bench.party_of(class, 1_000);
            let through = tree.child(&mut bench, source, party, 0);
            assert_eq!(bench.wait(party, On::Handle(through), 0, 1), WAITS);
            waiters.push(party);
        }
        // A thread that is ready in each class.
        let tails =
            [Control, Interactive, Background].map(|class| (class, bench.party_of(class, 1_000)));
        let parties = [&[owner, fifth], &waiters[..]].concat();
        assert_eq!(bench.revoke(&mut tree, &parties, 10), waiters);
        let order = [2, 3, 0, 1];

        let left = tree.left.clone();
        let mut staged = Vec::new();
        for own in [None, Some(false), Some(true)] {
            for (party, handle) in bench.stage_step(&mut tree) {
                let Some(own) = own else { continue };
                let removed = [(fifth, beside), (party, handle)][own as usize];
                let given = bench.stage_unpause(party, removed, 20);
                assert_eq!(given, own.then_some(party.thread));
            }
            staged.push(bench.items());
            tree.left = left.clone();
        }
        assert_eq!(staged, [staged[0], staged[0], staged[0] + items]);
        assert!(items <= 9);
        let woken = bench.step(&mut tree, 20);
        assert_eq!(woken, order.map(|at| waiters[at].thread));
        for (class, tail) in tails {
            let of_class = order.into_iter().filter(|at| classes[*at] == class);
            let mut expected = std::vec![tail.thread.slot];
            expected.extend(of_class.map(|at| waiters[at].thread.slot));
            assert_eq!(bench.queues.ready(class).0, expected);
        }
        assert!(parties.iter().all(|party| bench.pause(*party).is_none()));
        assert_eq!(bench.registers(fifth), NO_RESULT);
        assert_eq!(bench.notify(object, 2, 30), Some(fifth.thread));
    }
}
