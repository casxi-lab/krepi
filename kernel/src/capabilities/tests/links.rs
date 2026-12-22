//! The property test of the derivation links: installations, derivations,
//! copies and closes over the tables of several processes, one to three in a
//! write set, against an independent model of the derivation trees, whose
//! state is compared with every entry, count and quota record after each
//! write set.
//!
//! Feature: krepi.kernel.capabilities
//!
//! The model keeps what the contract defines and none of the links that the
//! code keeps: every capability that was ever made, with its source and its
//! children in the order in which they were made, and whether it is still
//! there. The ancestors, the sibling chains and the counts are read from
//! that by their definitions. The model calls nothing of the code under
//! test; the objects component gives it the references of the objects that
//! the test makes. The inputs are drawn from fixed seeds.

use super::*;
use std::collections::BTreeMap;
use std::string::String;

/// The processes of a run, and the slots of each table.
const PROCESSES: usize = 3;
const SLOTS: u64 = 24;

/// The seeds of the runs, and the write sets of each.
const SEEDS: [u64; 12] = [1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233];
const WRITE_SETS: usize = 480;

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

    /// The capability that a handle names, or the error of the checks that a
    /// lookup makes of its entry before the kind.
    fn named(&self, process: usize, handle: Handle) -> Result<usize, CapabilityError> {
        let (slot, generation) = (handle.0 % 65_536, handle.0 / 65_536);
        if slot >= SLOTS {
            return Err(CapabilityError::InvalidHandle);
        }
        let place = self.seen(process, slot);
        let node = place.node.ok_or(CapabilityError::NoCapability)?;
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

    /// Adds the node and gives its handle.
    fn add(&mut self, node: Node) -> Handle {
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
        handle(entry.slot as u64, entry.generation)
    }

    /// A child of the capability of a handle with the rights of `mask` and
    /// the badge `badge`, or for none, those of its source.
    fn child(
        &mut self,
        process: usize,
        source: Handle,
        asked: Option<(u64, u64)>,
        slot: u64,
    ) -> Result<Handle, CapabilityError> {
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
        let mints = node.kind == ObjectKind::Endpoint && node.badge == 0 && mask % 2 == 1;
        if badge != 0 && !mints {
            return Err(CapabilityError::InvalidBadge);
        }
        let entry = self.target(process, slot)?;
        let mut path = self.ancestors(source);
        if path.len() == 16 {
            return Err(CapabilityError::DepthExceeded);
        }
        path.insert(0, source);
        Ok(self.add(Node {
            process,
            entry,
            rights: mask,
            badge: if badge == 0 { node.badge } else { badge },
            source: Some(source),
            made: Vec::new(),
            path,
            ..node
        }))
    }

    /// The result of a call by the rules of the contract, and its effect.
    fn call(&mut self, call: Call) -> Result<Option<Handle>, CapabilityError> {
        match call {
            Call::Install(process, slot, kind, object, (rights, record)) => {
                let named = KINDS.into_iter().find(|(named, _)| *named == kind);
                if rights == 0 || rights & !named.expect("a kind").1 != 0 {
                    return Err(CapabilityError::InvalidRights);
                }
                if slot >= SLOTS {
                    return Err(CapabilityError::InvalidSlot);
                }
                let named = match kind {
                    ObjectKind::Reply => ObjectKind::Thread,
                    kind => kind,
                };
                if POOLS[object.pool as usize - 1].1 != named {
                    return Err(CapabilityError::WrongPool);
                }
                if !self.is_live(object) {
                    return Err(CapabilityError::StaleReference);
                }
                if record != 0 && kind != ObjectKind::Reply {
                    return Err(CapabilityError::InvalidBadge);
                }
                let entry = self.target(process, slot)?;
                Ok(Some(self.add(Node {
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
                })))
            }
            Call::Derive(process, source, rights, slot, badge) => {
                let asked = Some((rights, badge));
                self.child(process, source, asked, slot).map(Some)
            }
            Call::Copy(process, source, slot) => self.child(process, source, None, slot).map(Some),
            Call::Close(process, handle) => {
                let index = self.named(process, handle)?;
                self.nodes[index].live = false;
                let place = &mut self.places[process][(handle.0 % 65_536) as usize];
                place.node = None;
                place.retired = place.generation == LAST_GENERATION;
                place.generation += !place.retired as u64;
                let (kind, object) = (self.nodes[index].kind, self.nodes[index].object);
                let releases = [ObjectKind::Endpoint, ObjectKind::Notification].contains(&kind);
                if releases && self.count(object) == 0 {
                    let named = |thing: &&mut Thing| thing.reference == object;
                    let thing = self.objects.iter_mut().find(named);
                    thing.expect("an object").live = false;
                }
                Ok(None)
            }
        }
    }

    /// The entry of the contract for a slot of a table.
    fn entry(&self, process: usize, slot: usize) -> Entry {
        let place = self.places[process][slot];
        let state = match place.node {
            Some(_) => EntryState::Usable,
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
        && entry.state == EntryState::Usable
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

/// What the calls of a part of a run tend to: long chains, every entry as
/// often as the others, or empty tables.
#[derive(Clone, Copy, PartialEq)]
enum Part {
    Chains,
    Mixed,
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
            0..=3 => {
                let kinds = [ObjectKind::Endpoint, ObjectKind::Notification];
                let kind = self.draw.of(&kinds);
                if let Some(object) = self.bench.create(own, kind) {
                    self.thing(kind, object, Some(process));
                }
            }
            4 | 5 => {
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
                if self.model.places[process][slot].node.is_none() {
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

    /// A target slot: mostly an empty one of the process.
    fn target(&mut self, process: usize) -> u64 {
        let empty = |slot: &u64| self.model.seen(process, *slot).node.is_none();
        let empty: Vec<u64> = (0..SLOTS).filter(empty).collect();
        if empty.is_empty() || self.draw.once_in(12) {
            return self.draw.below(SLOTS as usize + 2) as u64;
        }
        self.draw.of(&empty)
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
    /// one without a capability, whose first and last it may become.
    fn object(&mut self) -> Thing {
        let all = self.model.objects.clone();
        let live: Vec<Thing> = all.iter().filter(|thing| thing.live).copied().collect();
        let new = |thing: &&Thing| self.model.count(thing.reference) == 0;
        let new: Vec<Thing> = live.iter().filter(new).copied().collect();
        match self.draw.below(12) {
            0 => self.draw.of(&all),
            1..=6 if !new.is_empty() => self.draw.of(&new),
            _ => self.draw.of(&live),
        }
    }

    /// A call of the part of the run.
    fn call(&mut self, part: Part) -> Call {
        let process = self.draw.below(PROCESSES);
        let places = &self.model.places[process];
        let holds = places.iter().any(|place| place.node.is_some());
        let entry = match (part, self.draw.below(16)) {
            (_, 0) => 0,
            (_, 1) => 1,
            _ if !holds => 0,
            (Part::Chains, _) => 2 + self.draw.below(2),
            (Part::Mixed, entry) => entry % 4,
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
            _ => {
                let badge = [0, 0, 0, 7, u64::MAX][self.draw.below(5)];
                let source = self.names(process, deep);
                let (rights, slot) = (self.mask(deep), self.target(process));
                Call::Derive(process, source, rights, slot, badge)
            }
        }
    }

    /// Makes the call on the copies and in the model, whose results agree.
    fn makes(&mut self, call: Call, place: &str) -> bool {
        let bench = &mut *self.bench;
        let owner = |process: usize| self.processes[&process].0;
        let made = match call {
            Call::Install(process, slot, kind, object, with) => bench
                .installs(owner(process), slot, kind, object, with)
                .map(Some),
            Call::Derive(process, source, rights, slot, badge) => bench
                .derive(owner(process), source, rights, slot, badge)
                .map(Some),
            Call::Copy(process, source, slot) => bench.copy(owner(process), source, slot).map(Some),
            Call::Close(process, handle) => bench.close(owner(process), handle).map(|()| None),
        };
        let model = &mut self.model;
        let closed = match call {
            Call::Close(process, handle) => model.named(process, handle).ok(),
            _ => None,
        };
        let live = |model: &Model| closed.map(|node| model.is_live(model.nodes[node].object));
        let before = live(model);
        let expected = model.call(call);
        assert_eq!(made, expected, "{place}: {call:?}");
        if let (Some(node), Ok(None)) = (closed, expected) {
            let (after, below) = (live(model), !model.ancestors(node).is_empty());
            let several = model.chain(node).len() > 1;
            for (case, met) in [
                ("splice", several && below),
                ("orphans", several && !below),
                ("stale", before == Some(false)),
                ("release", before != after),
            ] {
                if met {
                    self.meets(case);
                }
            }
        }
        if let Err(error) = expected {
            self.meets(&std::format!("{error:?}"));
        }
        expected.is_ok()
    }
}

/// The cases that the runs meet, so that none of the properties holds for
/// want of an input: every error of the entries, a close with several
/// children below an ancestor and without one, one of a stale capability,
/// the release of an object at its last capability, a thread and a process
/// that are replaced, and a write set that stops at a fault.
const CASES: [&str; 20] = [
    "InvalidRights",
    "InvalidSlot",
    "InvalidHandle",
    "NoCapability",
    "StaleHandle",
    "WrongPool",
    "StaleReference",
    "PermissionDenied",
    "InvalidBadge",
    "SlotOccupied",
    "GenerationExhausted",
    "DepthExceeded",
    "splice",
    "orphans",
    "stale",
    "release",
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
                _ => Part::Closes,
            };
            if run.draw.once_in(6) {
                run.turns();
            }
            let before = run.model.clone();
            let calls = 1 + run.draw.below(3);
            let refused = (0..calls).find(|_| {
                let call = run.call(part);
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
