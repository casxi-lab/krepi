//! The property test of the derivation links: installations, derivations,
//! copies, closes, the parts of transfers and the steps of revocations and
//! of teardowns over the tables of several processes, one to three in a
//! write set, against an independent model of the derivation trees, whose
//! state is compared with every entry, count and quota record after each
//! write set. Before each step the tables say what it removes, which is
//! compared with the model and with what the step then takes away.
//!
//! Feature: krepi.kernel.capabilities
//!
//! The model keeps what the contract defines and none of the links that the
//! code keeps: every capability that was ever made, with its source and its
//! children in the order in which they were made, whether it is still there,
//! whether it is a reservation and whether its revocation is pending. The
//! ancestors, the sibling chains, the source of a pending move, the
//! post-order of a subtree and the counts are read from that by their
//! definitions. The model calls nothing of the code under test; the objects
//! component gives it the references of the objects that the test makes. The
//! inputs are drawn from fixed seeds.

use super::*;
use std::collections::BTreeMap;
use std::string::String;

/// The processes of a run, and the slots of each table.
const PROCESSES: usize = 3;
const SLOTS: u64 = 24;

/// The seeds of the runs, and the write sets of each.
const SEEDS: [u64; 12] = [1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233];
const WRITE_SETS: usize = 960;

/// A generator with a fixed seed: xorshift64*.
struct Draw(u64);

impl Draw {
    /// The next value.
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    /// A value below `n`.
    fn below(&mut self, n: usize) -> usize {
        ((self.next() >> 32) % n as u64) as usize
    }

    /// True once in `n`.
    fn once_in(&mut self, n: usize) -> bool {
        self.below(n) == 0
    }

    /// One of the values.
    fn of<T: Copy>(&mut self, values: &[T]) -> T {
        values[self.below(values.len())]
    }
}

/// An object of the model.
#[derive(Clone, Copy)]
struct Thing {
    kind: ObjectKind,
    reference: ObjectRef,
    /// The process slot of the owner, or none for the kernel domain.
    owner: Option<usize>,
    live: bool,
}

/// A capability of the model, which stays in it when it is closed.
#[derive(Clone)]
struct Node {
    /// The process slot and the reference of its entry.
    process: usize,
    entry: EntryRef,
    kind: ObjectKind,
    object: ObjectRef,
    rights: u64,
    badge: u64,
    /// The capability from which it was made, or none for an installation.
    source: Option<usize>,
    /// The capabilities made from it, in the order in which they were made.
    made: Vec<usize>,
    /// The live ancestors when it was made, nearest first.
    path: Vec<usize>,
    live: bool,
    /// The mode of the transfer that it is the reservation of, until its
    /// commit.
    reserved: Option<TransferMode>,
    /// Whether the revocation of its descendants is pending.
    marked: bool,
}

/// A slot of a table of the model as its last write left it.
#[derive(Clone, Copy)]
struct Place {
    generation: u64,
    epoch: u64,
    retired: bool,
    node: Option<usize>,
}

impl Place {
    /// A slot without a capability.
    fn empty(generation: u64, epoch: u64) -> Place {
        Place {
            generation,
            epoch,
            retired: false,
            node: None,
        }
    }
}

/// The trees of capabilities, the tables that name their nodes, the
/// generation of the process of each table and the objects.
#[derive(Clone)]
struct Model {
    nodes: Vec<Node>,
    places: Vec<[Place; SLOTS as usize]>,
    epochs: [u64; PROCESSES],
    objects: Vec<Thing>,
}

/// A call of an entry on the table of a process slot.
#[derive(Clone, Copy, Debug)]
enum Call {
    /// With the rights and the record.
    Install(usize, u64, ObjectKind, ObjectRef, (u64, u64)),
    Derive(usize, Handle, u64, u64, u64),
    Copy(usize, Handle, u64),
    Close(usize, Handle),
    /// Into a slot of the table of another process slot.
    Reserve(usize, Handle, u64, TransferMode, (usize, u64)),
    Commit(EntryRef),
    Abort(EntryRef),
    Revoke(usize, Handle),
    Teardown(usize, u64),
}

impl Call {
    /// Whether the call is a step of several deletions, of which a write set
    /// has room for one beside two other calls.
    fn is_step(self) -> bool {
        matches!(self, Call::Revoke(..) | Call::Teardown(..))
    }
}

/// What a call gives.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Given {
    /// The handle of a new or a received capability.
    Handle(Handle),
    Reservation(EntryRef),
    Closed,
    Aborted(AbortResult),
    Revoked(RevokeResult),
    Torn(TeardownResult),
}

impl Model {
    /// The model without a capability: every slot empty at generation 1.
    fn new() -> Model {
        Model {
            nodes: Vec::new(),
            places: std::vec![[Place::empty(1, 0); SLOTS as usize]; PROCESSES],
            epochs: [0; PROCESSES],
            objects: Vec::new(),
        }
    }

    /// The slot of the table as its process sees it: that of an earlier
    /// process is empty at generation 1.
    fn seen(&self, process: usize, slot: u64) -> Place {
        let place = self.places[process][slot as usize];
        if place.epoch == self.epochs[process] {
            return place;
        }
        Place::empty(1, self.epochs[process])
    }

    /// Whether the object is live.
    fn is_live(&self, object: ObjectRef) -> bool {
        let named = |thing: &&Thing| thing.reference == object;
        self.objects
            .iter()
            .find(named)
            .is_some_and(|thing| thing.live)
    }

    /// The live capabilities of the object but replies.
    fn count(&self, object: ObjectRef) -> u64 {
        let named =
            |node: &&Node| node.live && node.object == object && node.kind != ObjectKind::Reply;
        self.nodes.iter().filter(named).count() as u64
    }

    /// The live ancestors, nearest first: the sources, one after another,
    /// with the closed ones left out.
    fn ancestors(&self, node: usize) -> Vec<usize> {
        let mut ancestors = Vec::new();
        let mut above = self.nodes[node].source;
        while let Some(source) = above {
            if self.nodes[source].live {
                ancestors.push(source);
            }
            above = self.nodes[source].source;
        }
        ancestors
    }

    /// The live capabilities below the node with no live one between, in the
    /// order of the tree by creation: what each closed one made stands in
    /// its place.
    fn chain(&self, node: usize) -> Vec<usize> {
        let mut chain = Vec::new();
        for &made in &self.nodes[node].made {
            if self.nodes[made].live {
                chain.push(made);
            } else {
                chain.extend(self.chain(made));
            }
        }
        chain
    }

    /// The live capabilities below the node in post-order: below each child
    /// its own first, and then the child.
    fn below(&self, node: usize) -> Vec<usize> {
        let mut below = Vec::new();
        for child in self.chain(node) {
            below.extend(self.below(child));
            below.push(child);
        }
        below
    }

    /// The reservation of the pending move whose source is the node.
    fn moving(&self, node: usize) -> Option<usize> {
        let moves = |made: &&usize| {
            let made = &self.nodes[**made];
            made.live && made.reserved == Some(TransferMode::Move)
        };
        self.nodes[node].made.iter().find(moves).copied()
    }

    /// The error of the pending revocation of an ancestor of the node.
    fn below_no_mark(&self, node: usize) -> Result<(), CapabilityError> {
        let marked = |above: usize| self.nodes[above].marked;
        if self.ancestors(node).into_iter().any(marked) {
            return Err(CapabilityError::RevocationPending);
        }
        Ok(())
    }

    /// The error of a pending revocation or a pending move for the use of a
    /// capability.
    fn free(&self, node: usize) -> Result<(), CapabilityError> {
        self.below_no_mark(node)?;
        if self.nodes[node].marked {
            return Err(CapabilityError::RevocationPending);
        }
        match self.moving(node) {
            Some(_) => Err(CapabilityError::TransferPending),
            None => Ok(()),
        }
    }

    /// The capability that a handle names, or the error of the checks that a
    /// lookup makes of its entry before the kind.
    fn named(&self, process: usize, handle: Handle) -> Result<usize, CapabilityError> {
        let (slot, generation) = (handle.0 % 65_536, handle.0 / 65_536);
        if slot >= SLOTS {
            return Err(CapabilityError::InvalidHandle);
        }
        let place = self.seen(process, slot);
        let usable = |node: &usize| self.nodes[*node].reserved.is_none();
        let node = place.node.filter(usable);
        let node = node.ok_or(CapabilityError::NoCapability)?;
        if place.generation != generation {
            return Err(CapabilityError::StaleHandle);
        }
        Ok(node)
    }

    /// The target slot of a new capability, or the error of its state.
    fn target(&self, process: usize, slot: u64) -> Result<EntryRef, CapabilityError> {
        let place = self.seen(process, slot);
        if place.node.is_some() {
            return Err(CapabilityError::SlotOccupied);
        }
        if place.retired {
            return Err(CapabilityError::GenerationExhausted);
        }
        Ok(EntryRef {
            process: process as u32,
            epoch: place.epoch,
            slot: slot as u16,
            generation: place.generation,
        })
    }

    /// Adds the node and gives its entry.
    fn add(&mut self, node: Node) -> EntryRef {
        let (process, entry, index) = (node.process, node.entry, self.nodes.len());
        if let Some(source) = node.source {
            self.nodes[source].made.push(index);
        }
        self.nodes.push(node);
        self.places[process][entry.slot as usize] = Place {
            generation: entry.generation,
            epoch: entry.epoch,
            retired: false,
            node: Some(index),
        };
        entry
    }

    /// Deletes the node: its slot is empty at the next generation or retired,
    /// and the last capability of an endpoint or a notification takes the
    /// object with it.
    fn delete(&mut self, index: usize) {
        self.nodes[index].live = false;
        let Node {
            process,
            entry,
            kind,
            object,
            ..
        } = self.nodes[index];
        let place = &mut self.places[process][entry.slot as usize];
        place.node = None;
        place.retired = place.generation == LAST_GENERATION;
        place.generation += !place.retired as u64;
        let releases = [ObjectKind::Endpoint, ObjectKind::Notification].contains(&kind);
        if releases && self.count(object) == 0 {
            let named = |thing: &&mut Thing| thing.reference == object;
            let thing = self.objects.iter_mut().find(named);
            thing.expect("an object").live = false;
        }
    }

    /// A step of the pending revocation of the node: it takes the first four
    /// capabilities below it away, and the mark when none is left. It gives
    /// whether the revocation is complete.
    fn strip(&mut self, node: usize) -> bool {
        let below = self.below(node);
        for removed in below.iter().take(4) {
            self.delete(*removed);
        }
        self.nodes[node].marked = below.len() > 4;
        below.len() <= 4
    }

    /// What a step that passes removes, none for another call: the target of the
    /// revocation that it begins or goes on with, and the first four capabilities
    /// below a marked target or, in a teardown without one, those of its four slots.
    fn removals(&self, call: Call) -> Option<Removed> {
        let marked = |node: &usize| self.nodes[*node].marked;
        let below = |target: usize| self.below(target).into_iter().map(Some).collect();
        let (target, removed): (_, Vec<Option<usize>>) = match call {
            Call::Revoke(process, handle) => {
                let target = self.named(process, handle).ok();
                let target = target.filter(|node| marked(node) || !self.chain(*node).is_empty());
                (target, target.filter(marked).map_or(Vec::new(), below))
            }
            Call::Teardown(process, next) => {
                let slot = |slot| self.seen(process, (slot < SLOTS).then_some(slot)?).node;
                let held: Vec<_> = (next..next + 4).map(slot).collect();
                let target = held.iter().flatten().copied().find(marked);
                (target, target.map_or(held, below))
            }
            _ => return None,
        };
        let removal = |node: usize| Removal {
            entry: self.nodes[node].entry,
            kind: self.nodes[node].kind,
            object: self.nodes[node].object,
            badge: self.nodes[node].badge,
        };
        let places = core::array::from_fn(|at| removed.get(at).copied().flatten().map(removal));
        let target = target.map_or(EntryRef::NONE, |target| self.nodes[target].entry);
        Some((target, places))
    }

    /// The live reservation of the reference, or the error of a commit.
    fn reservation(&self, reservation: EntryRef) -> Result<usize, CapabilityError> {
        let named = |node: &Node| node.live && node.entry == reservation && node.reserved.is_some();
        let index = self.nodes.iter().position(named);
        index.ok_or(CapabilityError::TransferGone)
    }

    /// A child of the capability of a handle in a slot of the table of a
    /// process, with the rights of `mask` and the badge `badge`, or for none,
    /// those of its source; for a mode, its reservation.
    fn child(
        &mut self,
        process: usize,
        source: Handle,
        asked: Option<(u64, u64)>,
        (receiver, slot): (usize, u64),
        reserved: Option<TransferMode>,
    ) -> Result<EntryRef, CapabilityError> {
        if asked.is_some_and(|(mask, _)| mask == 0 || mask >= 32) {
            return Err(CapabilityError::InvalidRights);
        }
        if slot >= SLOTS {
            return Err(CapabilityError::InvalidSlot);
        }
        let source = self.named(process, source)?;
        let node = self.nodes[source].clone();
        if !self.is_live(node.object) {
            return Err(CapabilityError::StaleReference);
        }
        let (mask, badge) = asked.unwrap_or((node.rights, 0));
        if (mask | 4) & !node.rights != 0 {
            return Err(CapabilityError::PermissionDenied);
        }
        self.free(source)?;
        let mints = node.kind == ObjectKind::Endpoint && node.badge == 0 && mask % 2 == 1;
        if badge != 0 && !mints {
            return Err(CapabilityError::InvalidBadge);
        }
        let entry = self.target(receiver, slot)?;
        let mut path = self.ancestors(source);
        if path.len() == 16 {
            return Err(CapabilityError::DepthExceeded);
        }
        path.insert(0, source);
        Ok(self.add(Node {
            process: receiver,
            entry,
            rights: mask,
            badge: if badge == 0 { node.badge } else { badge },
            source: Some(source),
            made: Vec::new(),
            path,
            reserved,
            ..node
        }))
    }

    /// The result of a call by the rules of the contract, and its effect.
    fn call(&mut self, call: Call) -> Result<Given, CapabilityError> {
        let named = |entry: EntryRef| Given::Handle(handle(entry.slot as u64, entry.generation));
        match call {
            Call::Install(process, slot, kind, object, (rights, record)) => {
                let defined = KINDS.into_iter().find(|(named, _)| *named == kind);
                if rights == 0 || rights & !defined.expect("a kind").1 != 0 {
                    return Err(CapabilityError::InvalidRights);
                }
                if slot >= SLOTS {
                    return Err(CapabilityError::InvalidSlot);
                }
                let pooled = match kind {
                    ObjectKind::Reply => ObjectKind::Thread,
                    kind => kind,
                };
                if POOLS[object.pool as usize - 1].1 != pooled {
                    return Err(CapabilityError::WrongPool);
                }
                if !self.is_live(object) {
                    return Err(CapabilityError::StaleReference);
                }
                if record != 0 && kind != ObjectKind::Reply {
                    return Err(CapabilityError::InvalidBadge);
                }
                let entry = self.target(process, slot)?;
                Ok(named(self.add(Node {
                    process,
                    entry,
                    kind,
                    object,
                    rights,
                    badge: record,
                    source: None,
                    made: Vec::new(),
                    path: Vec::new(),
                    live: true,
                    reserved: None,
                    marked: false,
                })))
            }
            Call::Derive(process, source, rights, slot, badge) => {
                let asked = Some((rights, badge));
                self.child(process, source, asked, (process, slot), None)
                    .map(named)
            }
            Call::Copy(process, source, slot) => self
                .child(process, source, None, (process, slot), None)
                .map(named),
            Call::Close(process, handle) => {
                let node = self.named(process, handle)?;
                self.free(node)?;
                self.delete(node);
                Ok(Given::Closed)
            }
            Call::Reserve(process, source, rights, mode, to) => {
                let asked = Some((rights, 0));
                self.child(process, source, asked, to, Some(mode))
                    .map(Given::Reservation)
            }
            Call::Commit(reservation) => {
                let node = self.reservation(reservation)?;
                let source = self.nodes[node].source.expect("a source");
                let moves = self.nodes[node].reserved == Some(TransferMode::Move);
                if moves && !self.nodes[source].live {
                    return Err(CapabilityError::TransferGone);
                }
                self.below_no_mark(node)?;
                self.nodes[node].reserved = None;
                if moves {
                    self.delete(source);
                }
                Ok(named(reservation))
            }
            Call::Abort(reservation) => Ok(Given::Aborted(match self.reservation(reservation) {
                Ok(node) => {
                    self.delete(node);
                    AbortResult::Aborted
                }
                Err(_) => AbortResult::Gone,
            })),
            Call::Revoke(process, handle) => {
                let node = self.named(process, handle)?;
                if self.nodes[node].rights & 8 == 0 {
                    return Err(CapabilityError::PermissionDenied);
                }
                self.below_no_mark(node)?;
                if self.moving(node).is_some() {
                    return Err(CapabilityError::TransferPending);
                }
                let complete = if self.nodes[node].marked {
                    self.strip(node)
                } else {
                    self.nodes[node].marked = !self.chain(node).is_empty();
                    !self.nodes[node].marked
                };
                Ok(Given::Revoked(match complete {
                    true => RevokeResult::Complete,
                    false => RevokeResult::Again,
                }))
            }
            Call::Teardown(process, next) => {
                if next >= SLOTS {
                    return Err(CapabilityError::InvalidSlot);
                }
                let slots = next..SLOTS.min(next + 4);
                let held: Vec<usize> = slots
                    .filter_map(|slot| self.seen(process, slot).node)
                    .collect();
                let target = held.iter().find(|node| self.nodes[**node].marked);
                if let Some(target) = target {
                    self.strip(*target);
                    return Ok(Given::Torn(TeardownResult::Next(next)));
                }
                for node in held {
                    self.delete(node);
                }
                Ok(Given::Torn(match next + 4 < SLOTS {
                    true => TeardownResult::Next(next + 4),
                    false => TeardownResult::Complete,
                }))
            }
        }
    }

    /// The entry of the contract for a slot of a table.
    fn entry(&self, process: usize, slot: usize) -> Entry {
        let place = self.places[process][slot];
        let state = match place.node {
            Some(node) => match self.nodes[node].reserved {
                Some(TransferMode::Copy) => EntryState::ReservedCopy,
                Some(TransferMode::Move) => EntryState::ReservedMove,
                None => EntryState::Usable,
            },
            None if place.retired => EntryState::Retired,
            None => EntryState::Empty,
        };
        let mut entry = blank(state, place.generation, place.epoch);
        let Some(index) = place.node else {
            return entry;
        };
        let node = &self.nodes[index];
        let named = |node: Option<&usize>| node.map_or(EntryRef::NONE, |n| self.nodes[*n].entry);
        // The chain of the nearest live ancestor, or, without one, of the
        // installation that the capability comes from.
        let mut above = node.source;
        while let Some(source) = above {
            let upper = self.nodes[source].source;
            if self.nodes[source].live || upper.is_none() {
                break;
            }
            above = upper;
        }
        let siblings = above.map_or(std::vec![index], |above| self.chain(above));
        let at = siblings.iter().position(|sibling| *sibling == index);
        let at = at.expect("a place in its chain");
        let children = self.chain(index);
        entry.kind = node.kind;
        entry.rights = Rights(node.rights as u8);
        entry.object = node.object;
        entry.badge = node.badge;
        if node.marked {
            entry.revocation = RevocationMark::Removing;
        }
        entry.moving = named(self.moving(index).as_ref());
        for (place, ancestor) in entry.path.iter_mut().zip(&node.path) {
            *place = self.nodes[*ancestor].entry;
        }
        entry.previous = named(at.checked_sub(1).map(|at| &siblings[at]));
        entry.next = named(siblings.get(at + 1));
        entry.first_child = named(children.first());
        entry.last_child = named(children.last());
        entry
    }
}

/// Whether the reference names a filled entry of the tables at both of its
/// generations.
fn is_live(bench: &Bench<'_>, reference: EntryRef) -> bool {
    let entry = bench.entry(reference.process, reference.slot as u32);
    reference.generation != 0
        && ![EntryState::Empty, EntryState::Retired].contains(&entry.state)
        && (entry.epoch, entry.generation) == (reference.epoch, reference.generation)
}

/// Compares the tables, the counts and the records with the model.
fn compare(bench: &Bench<'_>, model: &Model, processes: &[ObjectRef], place: &str) {
    for (process, owner) in processes.iter().enumerate() {
        for slot in 0..SLOTS as usize {
            let entry = bench.entry(process as u32, slot as u32);
            assert_eq!(
                entry,
                model.entry(process, slot),
                "{place}: {process} {slot}"
            );
            let Some(node) = model.places[process][slot].node else {
                continue;
            };
            // The properties of the contract on the stored entries alone:
            // the live references of the path are the ancestors, and none of
            // them lacks a right of the entry.
            let live = entry.path.into_iter().filter(|r| is_live(bench, *r));
            let live: Vec<EntryRef> = live.collect();
            let ancestors = model.ancestors(node).into_iter();
            let ancestors: Vec<EntryRef> = ancestors.map(|n| model.nodes[n].entry).collect();
            assert_eq!(live, ancestors, "{place}: {process} {slot}");
            for above in live {
                let above = bench.entry(above.process, above.slot as u32);
                assert_eq!(
                    entry.rights.0 & !above.rights.0,
                    0,
                    "{place}: {process} {slot}"
                );
            }
        }
        let owned = |kind: ObjectKind| {
            let owned =
                |thing: &&Thing| thing.live && thing.owner == Some(process) && thing.kind == kind;
            model.objects.iter().filter(owned).count() as u64
        };
        let filled = |place: &&Place| place.node.is_some();
        let used = model.places[process].iter().filter(filled).count() as u64;
        for (item, limit, ordinary) in [
            (QuotaItem::CapabilitySlots, SLOTS, used),
            (QuotaItem::Endpoints, 3, owned(ObjectKind::Endpoint)),
            (QuotaItem::Notifications, 2, owned(ObjectKind::Notification)),
        ] {
            let expected = ItemQuota {
                limit,
                ordinary,
                control: 0,
            };
            assert_eq!(bench.usage(*owner, item), expected, "{place}");
        }
    }
    let mut counts = BTreeMap::new();
    for thing in model.objects.iter().filter(|thing| thing.live) {
        let ObjectRef { pool, slot, .. } = thing.reference;
        counts.insert((pool, slot), model.count(thing.reference));
        assert_eq!(
            bench.count(thing.reference),
            Ok(counts[&(pool, slot)]),
            "{place}"
        );
    }
    for (number, (pool, _)) in (1..).zip(POOLS) {
        for slot in 0.. {
            let Some(count) = bench.table.capability_count(pool, slot) else {
                break;
            };
            let expected = counts.get(&(number, slot)).copied().unwrap_or(0);
            assert_eq!(count, expected, "{place}: {pool:?} {slot}");
        }
    }
}

/// What the calls of a part of a run tend to: long chains, every entry of a
/// filling and of a close as often as the others, revocations of what the
/// chains left, or empty tables.
#[derive(Clone, Copy, PartialEq)]
enum Part {
    Chains,
    Mixed,
    Revokes,
    Closes,
}

/// A run: the bench, the model, the draws and the cases that it has met.
struct Run<'r, 'a> {
    bench: &'r mut Bench<'a>,
    model: Model,
    draw: Draw,
    /// The processes and their threads by their slots.
    processes: BTreeMap<usize, (ObjectRef, ObjectRef)>,
    met: &'r mut BTreeMap<String, usize>,
}

impl Run<'_, '_> {
    /// Notes a case, which the end of the test expects.
    fn meets(&mut self, case: &str) {
        *self.met.entry(String::from(case)).or_default() += 1;
    }

    /// A new object of the model.
    fn thing(&mut self, kind: ObjectKind, reference: ObjectRef, owner: Option<usize>) {
        self.model.objects.push(Thing {
            kind,
            reference,
            owner,
            live: true,
        });
    }

    /// A process and its thread in the slot that the objects component
    /// chooses.
    fn starts(&mut self) {
        let (process, thread) = self.bench.process();
        let slot = process.slot as usize;
        self.model.epochs[slot] = process.generation;
        self.thing(ObjectKind::Process, process, None);
        self.thing(ObjectKind::Thread, thread, None);
        self.processes.insert(slot, (process, thread));
    }

    /// Takes an object of the model away, as its component releases it.
    fn ends(&mut self, object: ObjectRef) {
        let named = |thing: &&mut Thing| thing.reference == object;
        let thing = self.model.objects.iter_mut().find(named);
        thing.expect("an object").live = false;
    }

    /// Changes what the entries of this module do not: a new endpoint or
    /// notification; another process in the place of one without a
    /// capability and an object, or now and then another thread in the place
    /// of one; or an empty slot at its last generation.
    fn turns(&mut self) {
        let process = self.draw.below(PROCESSES);
        let (own, thread) = self.processes[&process];
        match self.draw.below(8) {
            0..=2 => {
                let kinds = [ObjectKind::Endpoint, ObjectKind::Notification];
                let kind = self.draw.of(&kinds);
                if let Some(object) = self.bench.create(own, kind) {
                    self.thing(kind, object, Some(process));
                }
            }
            3..=6 => {
                let owns = |thing: &&Thing| thing.live && thing.owner == Some(process);
                let empty = self.model.places[process]
                    .iter()
                    .all(|place| place.node.is_none());
                let mut ended = std::vec![thread];
                if empty && !self.model.objects.iter().any(|thing| owns(&thing)) {
                    ended.push(own);
                } else if !self.draw.once_in(4) {
                    return;
                }
                assert_eq!(self.bench.release(&ended), Ok(()));
                for object in &ended {
                    self.ends(*object);
                }
                if ended.len() == 2 {
                    self.starts();
                    self.meets("process");
                } else {
                    let next = self.bench.kernel_object(1);
                    self.thing(ObjectKind::Thread, next, None);
                    self.processes.insert(process, (own, next));
                    self.meets("thread");
                }
            }
            _ => {
                let slot = self.draw.below(SLOTS as usize);
                // A slot that has retired never takes its last generation
                // again: a path may hold the reference of its capability.
                let place = self.model.seen(process, slot as u64);
                if place.node.is_none() && place.generation < LAST_GENERATION {
                    let epoch = self.model.epochs[process];
                    let last = Place::empty(LAST_GENERATION, epoch);
                    self.model.places[process][slot] = last;
                    let last = blank(EntryState::Empty, LAST_GENERATION, epoch);
                    self.bench
                        .put(process as u32, slot as u32, |entry| *entry = last);
                }
            }
        }
    }

    /// A handle for the process: mostly that of one of its capabilities, for
    /// a chain more often the deepest from which another is made, and else a
    /// value beside them.
    fn names(&mut self, process: usize, deep: bool) -> Handle {
        let own = |node: &&Node| node.live && node.process == process;
        let own: Vec<&Node> = self.model.nodes.iter().filter(own).collect();
        let slot = self.draw.below(SLOTS as usize + 1) as u64;
        if own.is_empty() || self.draw.once_in(12) {
            return handle(slot, 1 + self.draw.below(3) as u64);
        }
        let grants = own.iter().filter(|node| node.rights & 4 != 0);
        let deepest = grants.max_by_key(|node| node.path.len());
        let entry = match deepest {
            Some(deepest) if deep && !self.draw.once_in(8) => deepest.entry,
            _ => self.draw.of(&own).entry,
        };
        let stale = self.draw.once_in(16) as u64;
        handle(entry.slot as u64, entry.generation - stale)
    }

    /// A target slot: mostly an empty one of the process, half the time the
    /// lowest that has not retired, so that the capabilities of an object
    /// stand together.
    fn target(&mut self, process: usize) -> u64 {
        let empty = |slot: &u64| self.model.seen(process, *slot).node.is_none();
        let empty: Vec<u64> = (0..SLOTS).filter(empty).collect();
        if empty.is_empty() || self.draw.once_in(12) {
            return self.draw.below(SLOTS as usize + 2) as u64;
        }
        let fresh = |slot: &&u64| !self.model.seen(process, **slot).retired;
        match empty.iter().find(fresh) {
            Some(lowest) if self.draw.once_in(2) => *lowest,
            _ => self.draw.of(&empty),
        }
    }

    /// A mask: mostly every right, for a chain more often.
    fn mask(&mut self, deep: bool) -> u64 {
        match self.draw.below(if deep { 16 } else { 4 }) {
            0 => self.draw.below(34) as u64,
            1 => 5,
            _ => ALL,
        }
    }

    /// An object for an installation: mostly a live one, and half the time
    /// one without a capability or with one, whose last it may become.
    fn object(&mut self) -> Thing {
        let all = self.model.objects.clone();
        let live: Vec<Thing> = all.iter().filter(|thing| thing.live).copied().collect();
        let most = self.draw.below(2) as u64;
        let new = |thing: &&Thing| self.model.count(thing.reference) <= most;
        let new: Vec<Thing> = live.iter().filter(new).copied().collect();
        match self.draw.below(12) {
            0 => self.draw.of(&all),
            1..=6 if !new.is_empty() => self.draw.of(&new),
            _ => self.draw.of(&live),
        }
    }

    /// Now and then, and less often where revocations are to meet what is
    /// pending, the call that goes on with a pending revocation or ends a
    /// pending transfer, when there is one.
    fn goes_on(&mut self, part: Part) -> Option<Call> {
        let open = |node: &&Node| node.live && (node.marked || node.reserved.is_some());
        let open: Vec<&Node> = self.model.nodes.iter().filter(open).collect();
        let often = if part == Part::Revokes { 8 } else { 4 };
        if open.is_empty() || !self.draw.once_in(often) {
            return None;
        }
        let node = self.draw.of(&open);
        let entry = node.entry;
        Some(match self.draw.below(3) {
            _ if node.marked => {
                Call::Revoke(node.process, handle(entry.slot as u64, entry.generation))
            }
            0 => Call::Abort(entry),
            _ => Call::Commit(entry),
        })
    }

    /// The capability of a revocation: half the time an ancestor of one whose
    /// revocation is pending, which it takes over, or of a reservation, whose
    /// commit it stops, when there is one.
    fn revokes(&mut self, process: usize) -> Call {
        let nodes = &self.model.nodes;
        let open = |node: &usize| {
            let node = &nodes[*node];
            node.live && (node.marked || node.reserved.is_some())
        };
        let open = (0..nodes.len()).filter(open);
        let above: Vec<usize> = open.flat_map(|node| self.model.ancestors(node)).collect();
        if above.is_empty() || self.draw.once_in(2) {
            return Call::Revoke(process, self.names(process, false));
        }
        let node = &self.model.nodes[self.draw.of(&above)];
        let named = handle(node.entry.slot as u64, node.entry.generation);
        Call::Revoke(node.process, named)
    }

    /// The reference of any capability that was ever made, or of none.
    fn any(&mut self) -> EntryRef {
        let made = self.model.nodes.len();
        let node = self.model.nodes.get(self.draw.below(made + 1));
        node.map_or(EntryRef::NONE, |node| node.entry)
    }

    /// A call of the part of the run.
    fn call(&mut self, part: Part) -> Call {
        if let Some(call) = self.goes_on(part) {
            return call;
        }
        let process = self.draw.below(PROCESSES);
        let places = &self.model.places[process];
        let holds = places.iter().any(|place| place.node.is_some());
        let entry = match (part, self.draw.below(24)) {
            (_, 0) => 0,
            (_, 1) => 1,
            _ if !holds => 0,
            (_, 2) => 4,
            (_, 3) => 5 + self.draw.below(2),
            (Part::Chains, _) => 2 + self.draw.once_in(3) as usize,
            (Part::Mixed | Part::Revokes, 4..=9) => 4,
            (Part::Mixed | Part::Revokes, 10..=12) => 7,
            (Part::Revokes, 13..=15) => 8,
            (Part::Mixed | Part::Revokes, entry) => entry % 4,
            (Part::Closes, 7..=14) => 8,
            (Part::Closes, _) => 1,
        };
        let deep = part == Part::Chains;
        match entry {
            0 => {
                let Thing {
                    mut kind,
                    reference,
                    ..
                } = self.object();
                if kind == ObjectKind::Thread && self.draw.once_in(4) {
                    kind = ObjectKind::Reply;
                }
                if self.draw.once_in(16) {
                    kind = self.draw.of(&KINDS).0;
                }
                let rights = match kind {
                    ObjectKind::Reply => 1,
                    ObjectKind::DeviceDirectory => 3,
                    _ => self.mask(deep),
                };
                let record = match kind {
                    ObjectKind::Reply => 1 + self.draw.below(9) as u64,
                    _ => self.draw.once_in(16) as u64,
                };
                let slot = self.target(process);
                Call::Install(process, slot, kind, reference, (rights, record))
            }
            1 => Call::Close(process, self.names(process, false)),
            2 => Call::Copy(process, self.names(process, deep), self.target(process)),
            4 => {
                let (source, rights) = (self.names(process, deep), self.mask(deep));
                let mode = self.draw.of(&[TransferMode::Copy, TransferMode::Move]);
                let receiver = self.draw.below(PROCESSES);
                let to = (receiver, self.target(receiver));
                Call::Reserve(process, source, rights, mode, to)
            }
            5 => Call::Commit(self.any()),
            6 => Call::Abort(self.any()),
            7 => self.revokes(process),
            8 => {
                // Half the time, from the slots before a target on or before
                // one of the last two capabilities of an object.
                let wanted = |node: &&Node| {
                    let releases = [ObjectKind::Endpoint, ObjectKind::Notification];
                    let last = releases.contains(&node.kind) && self.model.count(node.object) == 2;
                    node.live && node.process == process && (node.marked || last)
                };
                let wanted: Vec<&Node> = self.model.nodes.iter().filter(wanted).collect();
                let next = if wanted.is_empty() || self.draw.once_in(2) {
                    self.draw.below(SLOTS as usize + 1) as u64
                } else {
                    let slot = self.draw.of(&wanted).entry.slot as u64;
                    slot.saturating_sub(self.draw.below(4) as u64)
                };
                Call::Teardown(process, next)
            }
            _ => {
                let badge = [0, 0, 0, 7, u64::MAX][self.draw.below(5)];
                let source = self.names(process, deep);
                let (rights, slot) = (self.mask(deep), self.target(process));
                Call::Derive(process, source, rights, slot, badge)
            }
        }
    }

    /// Makes the call on the copies.
    fn gives(&mut self, call: Call) -> Result<Given, CapabilityError> {
        let bench = &mut *self.bench;
        let owner = |process: usize| self.processes[&process].0;
        match call {
            Call::Install(process, slot, kind, object, with) => bench
                .installs(owner(process), slot, kind, object, with)
                .map(Given::Handle),
            Call::Derive(process, source, rights, slot, badge) => bench
                .derive(owner(process), source, rights, slot, badge)
                .map(Given::Handle),
            Call::Copy(process, source, slot) => {
                bench.copy(owner(process), source, slot).map(Given::Handle)
            }
            Call::Close(process, handle) => {
                bench.close(owner(process), handle).map(|()| Given::Closed)
            }
            Call::Reserve(process, source, rights, mode, (receiver, slot)) => bench
                .reserve(
                    owner(process),
                    source,
                    rights,
                    mode,
                    (owner(receiver), slot),
                )
                .map(Given::Reservation),
            Call::Commit(reservation) => bench.receive(reservation).map(Given::Handle),
            Call::Abort(reservation) => bench.abort(reservation).map(Given::Aborted),
            Call::Revoke(process, handle) => {
                bench.revoke(owner(process), handle).map(Given::Revoked)
            }
            Call::Teardown(process, next) => {
                bench.teardown_step(owner(process), next).map(Given::Torn)
            }
        }
    }

    /// What the tables say that the step removes, none for another call.
    fn asks(&self, call: Call) -> Option<Removed> {
        let (tables, table) = (&self.bench.tables, &self.bench.table);
        let (buffer, owner) = (&self.bench.buffer, |of: usize| self.processes[&of].0);
        let said = match call {
            Call::Revoke(of, handle) => tables.revoke_removals(table, buffer, owner(of), handle),
            Call::Teardown(of, next) => tables.teardown_removals(table, buffer, owner(of), next),
            _ => return None,
        };
        Some((said.target, said.places))
    }

    /// Compares what the tables said of a step, the places, with the capabilities that
    /// they have lost.
    fn removes(&mut self, places: [Option<Removal>; REVOKE_BATCH], before: &Before) {
        let removed = places.iter().flatten();
        assert!(removed.clone().all(|r| !is_live(self.bench, r.entry)));
        let held = self.model.nodes.iter().zip(&before.nodes);
        let lost = held.filter(|(node, held)| **held && !is_live(self.bench, node.entry));
        assert_eq!(lost.count(), removed.count());
        if !places.is_sorted_by_key(Option::is_none) {
            self.meets("a gap in a step");
        }
    }

    /// Makes the call on the copies and in the model, whose results agree,
    /// and notes the cases that it met.
    fn makes(&mut self, call: Call, place: &str) -> bool {
        let before = Before::of(&self.model, call);
        let (said, told) = (self.asks(call), self.model.removals(call));
        let made = self.gives(call);
        let expected = self.model.call(call);
        assert_eq!(made, expected, "{place}: {call:?}");
        if let Some(said) = said {
            let told = told.filter(|_| made.is_ok());
            assert_eq!(said, told.unwrap_or((EntryRef::NONE, [None; REVOKE_BATCH])));
            self.removes(said.1, &before);
        }
        for case in before.cases(&self.model, call, expected) {
            self.meets(&case);
        }
        expected.is_ok()
    }
}

/// The target and the places of a step, the two fields of `Removals`.
type Removed = (EntryRef, [Option<Removal>; REVOKE_BATCH]);

/// What a call finds in the model, from which its cases are told.
struct Before {
    /// Whether each capability and each object is live.
    nodes: Vec<bool>,
    objects: Vec<bool>,
    /// For a commit and an abort of a live reservation, its mode, whether its
    /// source is live and whether an ancestor of the source has gone.
    transfer: Option<(TransferMode, bool, bool)>,
}

impl Before {
    fn of(model: &Model, call: Call) -> Before {
        let nodes: Vec<bool> = model.nodes.iter().map(|node| node.live).collect();
        let reservation = match call {
            Call::Commit(named) | Call::Abort(named) => model.reservation(named).ok(),
            _ => None,
        };
        let transfer = reservation.map(|index| {
            let node = &model.nodes[index];
            let (source, above) = node.path.split_first().expect("a source");
            let gap = above.iter().any(|above| !nodes[*above]);
            (node.reserved.expect("a mode"), nodes[*source], gap)
        });
        Before {
            objects: model.objects.iter().map(|thing| thing.live).collect(),
            nodes,
            transfer,
        }
    }

    /// The cases of the call, whose effect the model holds.
    fn cases(
        &self,
        model: &Model,
        call: Call,
        given: Result<Given, CapabilityError>,
    ) -> Vec<String> {
        let ended = |node: &usize| self.nodes[*node] && !model.nodes[*node].live;
        let gone: Vec<usize> = (0..self.nodes.len()).filter(ended).collect();
        let mut cases = Vec::new();
        let mut met = |case: &str| cases.push(String::from(case));
        for &node in &gone {
            if model.chain(node).len() > 1 {
                let below = !model.ancestors(node).is_empty();
                met(if below { "splice" } else { "orphans" });
            }
            if model.nodes[node].marked {
                met("taken over");
            }
        }
        for (index, thing) in model.objects.iter().enumerate() {
            let named = |node: &&usize| model.nodes[**node].object == thing.reference;
            let deleted = gone.iter().filter(named).count();
            match (self.objects.get(index), thing.live) {
                (Some(false), _) if deleted > 0 => met("stale"),
                (Some(true), false) => {
                    met("release");
                    if deleted > 1 {
                        met("two of an object");
                    }
                }
                _ => (),
            }
        }
        match (call, given) {
            (_, Err(error)) => met(&std::format!("{error:?}")),
            (_, Ok(Given::Aborted(AbortResult::Gone))) => met("gone"),
            (_, Ok(Given::Revoked(RevokeResult::Again))) if gone.is_empty() => met("pending"),
            (_, Ok(Given::Revoked(RevokeResult::Again))) => met("a step"),
            (_, Ok(Given::Revoked(_))) if !gone.is_empty() => met("the last step"),
            (Call::Teardown(_, asked), Ok(Given::Torn(TeardownResult::Next(next))))
                if next == asked =>
            {
                met("a target in a teardown")
            }
            (Call::Teardown(..), _) if gone.len() > 1 => met("a teardown"),
            _ => (),
        }
        if let Some((mode, source, gap)) = self.transfer {
            let way = match (call, given) {
                (Call::Abort(_), _) => "abort",
                (_, Ok(_)) => "commit",
                _ => "refusal",
            };
            met(&std::format!("{way} {mode:?} {source}"));
            if gap {
                met(&std::format!("{way} {mode:?} below a gap"));
            }
        }
        cases
    }
}

/// The cases that the runs meet, so that none of the properties holds for
/// want of an input: every error of the entries; a deletion with several
/// children below an ancestor and without one, one of a stale capability,
/// and the release of an object at its last capability, or at the last two
/// in one call; the calls of a revocation, one that takes another over, and
/// the steps of a teardown, one with an empty slot before a filled one among
/// them; the commit and the abort of either mode with the
/// source there and not, and with an ancestor of it gone, and the refused
/// commit of a move without its source; a thread and a process that are
/// replaced; and a write set that stops at a fault.
const CASES: [&str; 45] = [
    "InvalidRights",
    "InvalidSlot",
    "InvalidHandle",
    "NoCapability",
    "StaleHandle",
    "WrongPool",
    "StaleReference",
    "PermissionDenied",
    "RevocationPending",
    "TransferPending",
    "TransferGone",
    "InvalidBadge",
    "SlotOccupied",
    "GenerationExhausted",
    "DepthExceeded",
    "splice",
    "orphans",
    "stale",
    "release",
    "two of an object",
    "pending",
    "a step",
    "the last step",
    "taken over",
    "a target in a teardown",
    "a teardown",
    "a gap in a step",
    "gone",
    "commit Copy true",
    "commit Copy false",
    "commit Copy below a gap",
    "commit Move true",
    "commit Move below a gap",
    "refusal Copy true",
    "refusal Move true",
    "refusal Move false",
    "abort Copy true",
    "abort Copy false",
    "abort Move true",
    "abort Move false",
    "abort Move below a gap",
    "thread",
    "process",
    "fault",
    "refused after a change",
];

#[test]
fn the_links_are_those_of_the_derivation_trees() {
    let mut record = RECORD;
    (record[0], record[5]) = (PROCESSES as u32, SLOTS as u32);
    let mut met = BTreeMap::new();
    for seed in SEEDS {
        let mut store = Store::new(record);
        let mut bench = Bench::new(&mut store, record);
        let mut run = Run {
            bench: &mut bench,
            model: Model::new(),
            draw: Draw(seed),
            processes: BTreeMap::new(),
            met: &mut met,
        };
        for _ in 0..PROCESSES {
            run.starts();
        }
        let grant = run.bench.kernel_object(5);
        let directory = ObjectRef {
            pool: 5,
            slot: 0,
            generation: 1,
        };
        run.thing(ObjectKind::DeviceGrant, grant, None);
        run.thing(ObjectKind::DeviceDirectory, directory, None);
        for number in 0..WRITE_SETS {
            let place = std::format!("seed {seed}, write set {number}");
            let part = match number % 160 {
                0..=79 => Part::Chains,
                80..=99 => Part::Mixed,
                100..=127 => Part::Revokes,
                _ => Part::Closes,
            };
            if run.draw.once_in(6) {
                run.turns();
            }
            let before = run.model.clone();
            let calls = 1 + run.draw.below(3);
            let mut stepped = false;
            let refused = (0..calls).find(|_| {
                let call = run.call(part);
                if stepped && call.is_step() {
                    return false;
                }
                stepped |= call.is_step();
                !run.makes(call, &place)
            });
            if refused > Some(0) {
                run.meets("refused after a change");
            }
            if refused.is_some() {
                run.bench.discard();
                run.model = before;
            } else if run.draw.once_in(12) {
                let stopped = run.bench.commit(FaultPoint::armed());
                assert_eq!(stopped, Err(ObjectError::InjectedFault));
                run.meets("fault");
                run.model = before;
            } else {
                run.bench.commit(FaultPoint::NONE).expect("a commit");
            }
            let processes: Vec<ObjectRef> = run.processes.values().map(|pair| pair.0).collect();
            compare(run.bench, &run.model, &processes, &place);
        }
    }
    for case in CASES {
        assert!(
            met.get(case).is_some_and(|times| *times >= 4),
            "{case}: {met:?}"
        );
    }
}
