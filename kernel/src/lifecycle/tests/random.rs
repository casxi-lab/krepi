//! A property test of the life of processes: trees that fixed seeds draw, whose processes own
//! objects, pass capabilities, commit pages, wait, serve calls, revoke, exit, fault, and are
//! watched, killed and reaped by any holder, against a model that is written from the contract.
//! Some draws aim at states that are rare otherwise: a context that is lent through two servers,
//! and a pause that ends with the first or the fourth capability of a step.
//!
//! Feature: krepi.kernel.process-lifecycle
//!
//! The model gives for each call of this component the process at work, what is done to it, the
//! plans, the end, and the changes of the run queues and of the accounts. It calls no check of the
//! core, and it reads from the kernel which thread runs, a new process and the slot of a new
//! object. It has no wait set, no capability that moves with a call, no right that a holder lacks,
//! no cycle of calls, no loan beyond the limit, no device grant, no translation table and one
//! region for each process, which keeps the pages that it commits. The links of the callers at an
//! endpoint and of the deadlines are not compared, and neither are the keys of the links in the
//! ready queues, which a test of the scheduler has.

use super::LifecycleError as E;
use super::bounds::{Set, staged};
use super::*;
use crate::address_space::{EL0_END, EL0_START};
use crate::creation::tests::BITS;
use crate::ledger::Class;
use crate::objects::{CapabilityEntry, QuotaItem, WriteKey};
use crate::scheduler;
use crate::vm::VM_START;
use crate::waits::WaitKind;
use std::collections::{BTreeMap, VecDeque};
use std::iter::successors;
use std::mem::{replace, take};
use std::vec::Vec;

/// The runs, each with a seed of its own, and the turns of a run before its end.
const SEEDS: u64 = 50;
const TURNS: usize = 600;

/// No deadline, the ticks of a period, the classes with their caps, and the slot of the root.
const NEVER: u64 = u64::MAX;
const PERIOD: u64 = 100;
const CLASSES: [Class; 3] = [Class::Control, Class::Interactive, Class::Background];
const CAPS: [u64; 3] = [20, 50, 25];
const TOP: u32 = 11;

/// The slots of a table: those of the children, each with that of the thread after it, of the
/// objects that the process makes, of what others give it, and of the reply to a call.
const CHILDREN: [u64; 4] = [2, 4, 6, 8];
const OWN: core::ops::Range<u64> = 10..16;
const GIVEN: core::ops::Range<u64> = 16..28;
const REPLY_TO: u64 = 30;

/// A generator of fixed seeds: SplitMix64.
struct Draw(u64);

impl Draw {
    /// The next value, below `bound`.
    fn below(&mut self, bound: u64) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let value = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let value = (value ^ (value >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        (value ^ (value >> 31)) % bound
    }

    /// One of the items, or none when there is none.
    fn of<T: Copy>(&mut self, items: &[T]) -> Option<T> {
        let index = self.below(items.len().max(1) as u64);
        items.get(index as usize).copied()
    }
}

/// An object: the number of its pool, its slot and its generation. The numbers of the pools. A
/// capability: the process slot of its table, and its slot there.
type Key = (u64, u32, u64);
const PROCESS: u64 = 1;
const ENDPOINT: u64 = 3;
const NOTIFICATION: u64 = 4;
const THINGS: [Pool; 2] = [Pool::Endpoint, Pool::Notification];
type Place = (u32, u64);

/// The key of the object, and the reference of the key.
fn key(object: ObjectRef) -> Key {
    (object.pool, object.slot, object.generation)
}

fn named((pool, slot, generation): Key) -> ObjectRef {
    ObjectRef {
        pool,
        slot,
        generation,
    }
}

/// A filled slot of a table: the object, the capabilities that are derived from this one in
/// their order, and whether their revocation is pending.
struct Capability {
    key: Key,
    below: Vec<Place>,
    marked: bool,
}

/// The wait of a thread: for the reply to a call, with the process slot of the server unless the
/// call is queued; for a call; for a signal; asleep; or paused by a revocation.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
enum Wait {
    #[default]
    None,
    Reply(Key, Option<u32>),
    Call(Key),
    Signal(Key),
    Sleep,
    Paused,
}

/// A process of the model. The slot of its thread is its own plus 1.
#[derive(Clone, Debug, PartialEq)]
struct Process {
    who: Party,
    /// The slot of its owner, its own for the root.
    owner: u32,
    state: State,
    phase: Phase,
    end: (Reason, u32, Fault),
    children: Vec<u32>,
    /// The notification and the bits of each registration.
    watches: [Option<(Key, u64)>; WATCH_SLOTS],
    /// The frames in the order in which a kill returns them.
    frames: VecDeque<u64>,
    /// The limits and the usages of the items of its quota record.
    limits: [u64; 6],
    usages: [u64; 6],
    /// The ticks of its thread in each class, and the places of its class and of its ceiling.
    ticks: [u64; 3],
    class: [usize; 2],
    /// The wait, the slot of the capability through which it goes, and its deadline.
    wait: Wait,
    through: u64,
    until: u64,
    /// The context that the call lends which the thread serves: the process slot of its owner,
    /// the depth, and the class in which the thread then runs.
    loan: Option<(u32, u8, usize)>,
}

/// An endpoint or a notification: the process slot of its owner, the process of the bound
/// thread, the word, and the process slots of the callers or waiters from the first.
struct Thing {
    owner: u32,
    bound: Key,
    word: u64,
    queue: VecDeque<u32>,
}

/// What a call gives and what it changes of the scheduling and of the accounts, by process slots.
#[derive(Default)]
struct Changes {
    /// The threads that take the tail of a queue, in order, with the class and, at the end of a
    /// wait, the first two registers of its result.
    joins: Vec<(u32, usize, Option<[u64; 2]>)>,
    /// The thread that is removed, and the owner of the context that the dispatch charges.
    gone: Option<u32>,
    charged: Option<u32>,
    /// The thread to which the holdings of a child return, with its budget before that.
    repaid: Option<(u32, u64)>,
    /// The rare interleavings that came.
    rare: Vec<&'static str>,
    /// The death notifications, and each plan: its name, and a process slot or a frame.
    signals: Vec<(Key, u64)>,
    plans: Vec<(&'static str, u64)>,
}

/// The model.
#[derive(Default)]
struct Model {
    processes: BTreeMap<u32, Process>,
    things: BTreeMap<Key, Thing>,
    capabilities: BTreeMap<Place, Capability>,
    /// The free frames from the next one that is taken.
    free: VecDeque<u64>,
    /// The process slot of the current thread, and what the call in progress changes.
    current: u32,
    changes: Changes,
}

impl Model {
    /// The process of the slot.
    fn at(&mut self, slot: u32) -> &mut Process {
        self.processes.get_mut(&slot).expect("a process")
    }

    /// The endpoint or the notification.
    fn thing(&mut self, key: Key) -> &mut Thing {
        self.things.get_mut(&key).expect("an object")
    }

    /// The process and the thread of the process slot.
    fn who(&self, slot: u32) -> Party {
        self.processes[&slot].who
    }

    /// Whether the object exists, and whether it is an alive process.
    fn exists(&self, object: Key) -> bool {
        let process = self.processes.get(&object.1).map(|p| key(p.who.process));
        process == Some(object) || self.things.contains_key(&object)
    }

    fn alive(&self, process: Key) -> bool {
        self.exists(process) && self.processes[&process.1].state == State::Alive
    }

    /// The registrations of the process whose notification exists.
    fn live(&self, process: &Process) -> [Option<(Key, u64)>; WATCH_SLOTS] {
        (process.watches).map(|held| held.filter(|(key, _)| self.exists(*key)))
    }

    /// Whether the thread of the process is ready or the current one.
    fn runs(&self, slot: u32) -> bool {
        let process = &self.processes[&slot];
        (process.state, process.wait) == (State::Alive, Wait::None)
    }

    /// The class in which the thread of the process runs.
    fn runs_in(&self, slot: u32) -> usize {
        let process = &self.processes[&slot];
        process.loan.map_or(process.class[0], |loan| loan.2)
    }

    /// The thread of the process takes the tail of its queue.
    fn joins(&mut self, slot: u32, result: Option<[u64; 2]>) {
        let class = self.runs_in(slot);
        self.changes.joins.push((slot, class, result));
    }

    /// The process slots for which the test holds.
    fn those(&self, test: impl Fn(&Process) -> bool) -> Vec<u32> {
        let found = self.processes.iter().filter(|(_, p)| test(p));
        found.map(|(slot, _)| *slot).collect()
    }

    /// The budget of the thread of the process slot.
    fn budget(&self, slot: u32) -> u64 {
        let process = &self.processes[&slot];
        process.ticks[process.class[0]]
    }

    /// The usages of the process: its children, endpoints, notifications, committed and loaded
    /// pages and capabilities.
    fn usages(&self, slot: u32) -> [u64; 6] {
        let process = &self.processes[&slot];
        let mut usages = process.usages;
        usages[0] = process.children.len() as u64;
        usages[1..3].fill(0);
        let own = self.things.iter().filter(|(_, thing)| thing.owner == slot);
        own.for_each(|(key, _)| usages[key.0 as usize - 2] += 1);
        usages[5] = self.holds(slot, |_, _| true).len() as u64;
        usages
    }

    /// The capabilities of the process for which the test holds.
    fn holds(&self, slot: u32, test: impl Fn(Place, &Capability) -> bool) -> Vec<Place> {
        let own = self.capabilities.range((slot, 0)..(slot + 1, 0));
        let found = own.filter(|(place, capability)| test(**place, capability));
        found.map(|(place, _)| *place).collect()
    }

    /// The capability from which it is derived.
    fn above(&self, place: Place) -> Option<Place> {
        let mut all = self.capabilities.iter();
        all.find(|(_, held)| held.below.contains(&place))
            .map(|(above, _)| *above)
    }

    /// The capability and each one above it.
    fn path(&self, place: Place) -> impl Iterator<Item = Place> {
        successors(Some(place), |place| self.above(*place))
    }

    /// The capabilities of the process to live objects of the pool, without a pending revocation
    /// of one of them or of one above.
    fn usable(&self, slot: u32, pool: u64) -> Vec<Place> {
        let marked = |place| self.capabilities[&place].marked;
        self.holds(slot, |place, held| {
            held.key.0 == pool && self.exists(held.key) && !self.path(place).any(marked)
        })
    }

    /// What is derived from the capability, each after what is derived from it in turn.
    fn derived(&self, place: Place) -> Vec<Place> {
        let below = self.capabilities[&place].below.iter();
        let each = |place: &Place| [self.derived(*place), [*place].into()].concat();
        below.flat_map(each).collect()
    }

    /// The process slots whose threads wait through one of the capabilities.
    fn waiting(&self, places: &[Place]) -> Vec<u32> {
        let waits = |p: &Process| ![Wait::None, Wait::Sleep, Wait::Paused].contains(&p.wait);
        self.those(|p| waits(p) && places.contains(&(p.who.process.slot, p.through)))
    }

    /// Whether the thread of the process waits for the reply of one that waits for a reply.
    fn calls_on(&self, slot: u32) -> bool {
        let server = |slot: u32| match self.processes[&slot].wait {
            Wait::Reply(_, server) => server,
            _ => None,
        };
        server(slot).and_then(server).is_some()
    }

    /// A new capability, the last one that is derived from that above it.
    fn adds(&mut self, place: Place, key: Key, above: Option<Place>) {
        let (below, marked) = (Vec::new(), false);
        let new = Capability { key, below, marked };
        assert!(self.capabilities.insert(place, new).is_none(), "{place:?}");
        let above = above.and_then(|above| self.capabilities.get_mut(&above));
        above.into_iter().for_each(|above| above.below.push(place));
    }

    /// The capability goes. Those derived from it take its place, and with the last one to an
    /// endpoint or a notification the object goes, on which no thread waits then.
    fn deletes(&mut self, place: Place) {
        let (gone, above) = (self.capabilities.remove(&place), self.above(place));
        let gone = gone.expect("a capability");
        if let Some(above) = above.and_then(|above| self.capabilities.get_mut(&above)) {
            let at = above.below.iter().take_while(|at| **at != place).count();
            above.below.splice(at..=at, gone.below);
        }
        if self.capabilities.values().all(|held| held.key != gone.key) {
            let thing = self.things.remove(&gone.key);
            assert!(thing.is_none_or(|thing| thing.queue.is_empty()), "a wait");
        }
    }

    /// One step of the revocation: the first 4 of what is derived go, and a pause ends with its
    /// capability. With the last of them the revocation is complete.
    fn revokes(&mut self, target: Place) {
        let names = ["the first pause", "a pause", "a pause", "the fourth pause"];
        for (place, name) in self.derived(target).into_iter().zip(names) {
            self.deletes(place);
            let holder = &self.processes[&place.0];
            if (holder.wait, holder.through) == (Wait::Paused, place.1) {
                self.ends(place.0, Some([CODES.revoked, 0]));
                self.changes.rare.push(name);
            }
        }
        let target = self.capabilities.get_mut(&target).expect("the target");
        target.marked = !target.below.is_empty();
    }

    /// The end of the wait of the process, whose thread is ready then if it gets a result. The
    /// context that a delivered call lent returns before.
    fn ends(&mut self, slot: u32, result: Option<[u64; 2]>) {
        self.at(slot).until = NEVER;
        match take(&mut self.at(slot).wait) {
            Wait::None => return,
            Wait::Reply(key, None) | Wait::Signal(key) => {
                self.thing(key).queue.retain(|waiter| *waiter != slot);
            }
            Wait::Reply(_, Some(server)) => self.returns(server),
            _ => {}
        }
        if result.is_some() {
            self.joins(slot, result);
        }
    }

    /// The server loses the context of its call, and so does each thread to which that went on.
    /// The last one takes the tail of its queue if it is ready, and is charged if it runs.
    fn returns(&mut self, server: u32) {
        let (mut last, mut next) = (None, Some(server));
        while let Some(slot) = next
            && let Some((owner, ..)) = take(&mut self.at(slot).loan)
        {
            last = Some((slot, owner));
            next = match self.processes[&slot].wait {
                Wait::Reply(_, server) => server,
                _ => None,
            };
        }
        let chain = last.is_some_and(|(slot, _)| slot != server);
        chain.then(|| self.changes.rare.push("a chain of loans"));
        match last.filter(|(slot, _)| self.runs(*slot)) {
            Some((slot, owner)) if slot == self.current => self.changes.charged = Some(owner),
            Some((slot, _)) => self.joins(slot, None),
            None => {}
        }
    }

    /// The server takes the call to the endpoint, with the context of the caller and a reply.
    fn delivers(&mut self, endpoint: Key, caller: u32, server: u32) {
        let lender = self.at(caller);
        lender.wait = Wait::Reply(endpoint, Some(server));
        let (thread, own) = (key(lender.who.thread), (caller, 0, lender.class[0]));
        let (owner, depth, class) = lender.loan.unwrap_or(own);
        let process = self.at(server);
        (process.wait, process.until) = (Wait::None, NEVER);
        let class = class.max(process.class[1]).min(process.class[0]);
        process.loan = Some((owner, depth + 1, class));
        self.adds((server, REPLY_TO), thread, None);
    }

    /// A signal: the first waiter takes the bits with the word, or they stay there.
    fn signal(&mut self, key: Key, bits: u64) {
        let thing = self.thing(key);
        thing.word |= bits;
        if let Some(first) = thing.queue.front().copied() {
            let word = take(&mut thing.word);
            self.ends(first, Some([CODES.success, word]));
        }
    }

    /// The process leaves Alive: its thread goes without a result, and then each registration
    /// whose notification exists is signalled.
    fn leaves(&mut self, slot: u32, reason: Reason, code: u32, fault: Option<Fault>) {
        self.ends(slot, None);
        let watches = self.live(&self.processes[&slot]);
        let process = self.at(slot);
        process.end = (reason, code, fault.unwrap_or(process.end.2));
        (process.state, process.phase) = (State::Dying, Phase::Devices);
        process.watches = [None; WATCH_SLOTS];
        let owner = process.loan.map_or(slot, |loan| loan.0);
        let charged = (slot == self.current).then_some(owner);
        self.changes.charged = charged.or(self.changes.charged);
        self.changes.gone = Some(slot);
        for (key, bits) in watches.into_iter().flatten() {
            self.changes.signals.push((key, bits));
            self.signal(key, bits);
        }
    }

    /// The process where the descent from the target stops, and the length of the way.
    fn work(&self, target: u32) -> (u32, usize) {
        let process = &self.processes[&target];
        match process.children.first() {
            Some(child) if process.phase == Phase::Children => {
                let (work, levels) = self.work(*child);
                (work, levels + 1)
            }
            _ => (target, 0),
        }
    }

    /// One execution of the kill of the target by the current thread for the process `work`: what
    /// it does and to which object.
    fn kills(&mut self, target: u32, work: u32) -> (&'static str, Option<Key>) {
        let what = match self.processes[&work].state {
            State::Alive => {
                self.leaves(work, Reason::Killed, 0, None);
                ["phase 0", "phase 0 of the caller"][(work == self.current) as usize]
            }
            State::Dying => return self.scans(work),
            State::Dead if work == target => "nothing",
            State::Dead => {
                self.reaps(work);
                "7 a reap in a step"
            }
        };
        (what, None)
    }

    /// One step of the phase of the process. The phases 2 and 4 look for its next endpoint and
    /// notification, and phase 3 for the next endpoint to which its thread is bound. A drain ends
    /// the wait of the receiver, or else the first queued call, or else the served one.
    fn scans(&mut self, slot: u32) -> (&'static str, Option<Key>) {
        let process = &self.processes[&slot];
        let (at, from, this, next): (usize, u32, fn(u32) -> Phase, Phase) = match process.phase {
            Phase::Endpoints(from) => (0, from, Phase::Endpoints, Phase::Bindings(0)),
            Phase::Bindings(from) => (1, from, Phase::Bindings, Phase::Notifications(0)),
            Phase::Notifications(from) => (2, from, Phase::Notifications, Phase::Table(0)),
            _ => return (self.follows(slot), None),
        };
        let (own, pool) = (key(process.who.process), ENDPOINT + at as u64 / 2);
        let mut found = self.things.range((pool, from, 0)..(pool + 1, 0, 0));
        let sought = |thing: &Thing| [thing.owner == slot, thing.bound == own][at % 2];
        let Some((key, thing)) = found.find(|(_, thing)| sought(thing)) else {
            self.at(slot).phase = next;
            return (["2 the end", "3 the end", "4 the end"][at], None);
        };
        let (key, server) = (*key, thing.bound.1);
        let on = |wait| self.those(|p| p.wait == wait).first().copied();
        let first = on(Wait::Call(key)).or(thing.queue.front().copied());
        let first = first.or_else(|| on(Wait::Reply(key, Some(server))));
        let (drains, closed) = (at < 2 && first.is_some(), [CODES.peer_closed, 0]);
        let what = if drains {
            self.ends(first.expect("a wait"), Some(closed));
            ["2 a drain", "3 a drain"][at]
        } else {
            // The waits on a notification end in the order of its queue.
            while let Some(slot) = self.things[&key].queue.front().copied() {
                self.ends(slot, Some(closed));
            }
            self.things.retain(|other, _| *other != key || at == 1);
            ["2 a release", "3 a passed endpoint", "4 a release"][at]
        };
        self.at(slot).phase = this(key.1 + !drains as u32);
        (what, Some(key))
    }

    /// One step of the other phases.
    fn follows(&mut self, slot: u32) -> &'static str {
        let process = self.processes.get_mut(&slot).expect("a process");
        let plans = &mut self.changes.plans;
        let (what, next) = match process.phase {
            Phase::Table(from) => {
                let places = self.holds(slot, |place, _| (from..from + 4).contains(&place.1));
                let marked = |place: &&Place| self.capabilities[*place].marked;
                if let Some(target) = places.iter().find(marked) {
                    self.revokes(*target);
                    return "5 a revocation";
                }
                places.into_iter().for_each(|place| self.deletes(place));
                let next = [Phase::Table(from + 4), Phase::Asid(false)];
                ("5 the table", next[(from == 28) as usize])
            }
            Phase::Asid(_) => {
                plans.push(("release", slot as u64));
                ("6 the ASID", Phase::Tables(false))
            }
            Phase::Tables(_) => {
                plans.push(("reset", slot as u64));
                ("6 the lower tables", Phase::Frames)
            }
            Phase::Frames if process.frames.is_empty() => ("6 no frame", Phase::Release),
            Phase::Frames => {
                let both = process.usages[3..5].iter().all(|usage| *usage > 0);
                both.then(|| self.changes.rare.push("frames of both kinds"));
                process.usages[3..5].fill(0);
                for frame in take(&mut process.frames) {
                    plans.push(("zero", frame));
                    self.free.push_front(frame);
                }
                ("6 the frames", Phase::Frames)
            }
            Phase::Release => ("6 the release", Phase::Children),
            Phase::Children => {
                process.state = State::Dead;
                ("8 the death", Phase::None)
            }
            _ => ("1 the grants", Phase::Endpoints(0)),
        };
        self.at(slot).phase = next;
        what
    }

    /// The reap of a dead process: its limits and its holdings return to its owner.
    fn reaps(&mut self, slot: u32) {
        let process = self.processes.remove(&slot).expect("a process");
        self.changes.repaid = Some((process.owner, self.budget(process.owner)));
        let owner = self.at(process.owner);
        owner.children.retain(|child| *child != slot);
        let own = owner.limits[..5].iter_mut().chain(&mut owner.ticks);
        let more = process.limits[..5].iter().chain(&process.ticks);
        own.zip(more).for_each(|(own, more)| *own += more);
    }

    /// What a watch of the target by the process with the notification gives.
    fn watches(&mut self, by: u32, target: u32, key: Key, bits: u64) -> Made<()> {
        let process = &self.processes[&target];
        if process.state != State::Alive {
            self.changes.signals.push((key, bits));
            self.signal(key, bits);
            return Ok(());
        }
        // The first slot is for the owner. A registration whose notification is gone is free.
        let owns = process.owner == by && target != by;
        let held = self.live(process);
        let same = (0..WATCH_SLOTS).find(|slot| held[*slot].is_some_and(|held| held.0 == key));
        let first = (!owns || held[0].is_some()) as usize;
        let free = (first..WATCH_SLOTS).find(|slot| held[*slot].is_none());
        let slot = same.or(free).ok_or(E::WatchCapacity)?;
        let bits = held[slot].map_or(0, |held| held.1) | bits;
        self.at(target).watches[slot] = Some((key, bits));
        Ok(())
    }
}

/// What is spent of the amount, of which `spent` was in the period `stamp`, at the time `now`,
/// when a dispatch runs on it since `since`. The amount is back at the end of each period.
fn spends(amount: u64, (mut spent, stamp): (u64, u64), since: u64, now: u64) -> (u64, u64) {
    for tick in stamp * PERIOD..now {
        spent += (tick >= since) as u64;
        if (tick + 1).is_multiple_of(PERIOD) {
            spent = spent.saturating_sub(amount);
        }
    }
    (spent, now / PERIOD)
}

/// The process of the slot as the kernel holds it, without the server and the way of its wait.
fn held(world: &World, slot: u32) -> Option<Process> {
    use QuotaItem::*;
    let (f, root) = (&*world.fixture, &world.fixture.root);
    let occupant = |pool, slot| root.objects.occupant(pool, slot);
    let Occupant { reference, owner } = occupant(Pool::Process, slot)?;
    let (process, thread) = (reference, occupant(Pool::Thread, slot + 1)?.reference);
    let record = &root.slots.records[slot as usize];
    let slot_of = root.objects.resolve(process, ObjectKind::Process).ok()?;
    let pages = [CommittedPages, LoadedPages, CapabilitySlots];
    let objects = [ChildProcesses, Endpoints, Notifications];
    let items = [objects, pages].concat();
    let item = |n: usize| slot_of.record.usage(items[n]);
    let (class, ceiling, ticks) = f.ledger.admitted().0[slot as usize + 1];
    let (waits, account) = (&root.calls.waits, f.ledger.account(thread));
    let (deadline, pause) = waits.limits(f.waits, thread);
    let wait = waits.waiting(f.waits, thread);
    let on = wait.source.map_or((0, 0, 0), key);
    let loan = account.source.map(|(owner, depth)| (owner.slot - 1, depth));
    let watch = |held: Registration| Some((key(held.notification), held.bits));
    Some(Process {
        who: Party { thread, process },
        owner: match owner {
            ObjectOwner::Process(owner) => owner.slot,
            ObjectOwner::Kernel => slot,
        },
        state: record.state,
        phase: record.progress.phase,
        end: (record.reason, record.code, record.fault),
        children: world.chain(slot),
        watches: record.watches.map(watch),
        frames: world.frames_of(slot),
        limits: core::array::from_fn(|n| item(n).limit),
        usages: core::array::from_fn(|n| item(n).ordinary),
        ticks: [ticks.control, ticks.interactive, ticks.background],
        class: [class as usize, ceiling as usize],
        wait: match wait.kind {
            WaitKind::None if pause.is_some() => Wait::Paused,
            WaitKind::None => Wait::None,
            WaitKind::Call => Wait::Reply(on, None),
            WaitKind::Receive => Wait::Call(on),
            WaitKind::Notification => Wait::Signal(on),
            _ => Wait::Sleep,
        },
        through: 0,
        until: [deadline, NEVER][(wait.kind == WaitKind::None) as usize],
        loan: loan.map(|(owner, depth)| (owner, depth, account.effective as usize)),
    })
}

/// An endpoint or a notification as the kernel holds it: its owner, and of a notification the
/// word with the thread slots of the waiters and of those that wait on it alone.
type Held = (ObjectRef, ObjectOwner, (u64, [Vec<u32>; 2]));

/// What the kernel holds before or after a call.
struct Seen {
    /// The process of each slot, with the links of its record.
    processes: Vec<(Option<Process>, [Option<u32>; 4])>,
    things: Vec<Held>,
    entries: Vec<CapabilityEntry>,
    /// The thread slots in the run queue of each class.
    queues: [Vec<u32>; 3],
    /// What is spent of the budget of each process slot and then of the cap of each class.
    spent: Vec<(u64, u64)>,
}

impl Seen {
    /// The state of the world.
    fn of(world: &World) -> Seen {
        let (f, root) = (&*world.fixture, &world.fixture.root);
        let things = (0..16).filter_map(|at| {
            let pool = THINGS[at as usize / 8];
            let Occupant { reference, owner } = root.objects.occupant(pool, at % 8)?;
            let waits = (pool == Pool::Notification).then(|| world.notified(reference));
            Some((reference, owner, waits.unwrap_or_default()))
        });
        let accounts = (1..13).map(|slot| f.ledger.account(named((2, slot, 0))).spent);
        let classes = CLASSES.map(|class| f.ledger.class_spent(class));
        let links = |slot| links(&root.slots.records, slot);
        Seen {
            processes: (0..12).map(|at| (held(world, at), links(at))).collect(),
            things: things.collect(),
            entries: root.objects.entries().to_vec(),
            queues: CLASSES.map(|class| f.queues.ready(class).0),
            spent: accounts.chain(classes).collect(),
        }
    }

    /// The keys of the slots and of the capabilities that differ.
    fn differ(&self, new: &Seen) -> Vec<WriteKey> {
        let mut keys = Vec::new();
        for slot in 0..12 {
            let fields = |seen: &Seen| {
                // The links of the waiters on a notification are in their own slots.
                let lists = seen.things.iter().flat_map(|thing| &thing.2.1);
                let pairs = lists.flat_map(|list| list.windows(2));
                let beside = pairs.filter(|pair| pair.contains(&(slot as u32 + 1)));
                let beside: Vec<Vec<u32>> = beside.map(<[u32]>::to_vec).collect();
                let (p, links) = &seen.processes[slot];
                let own = p.as_ref().map(|p| (p.state, p.phase, p.end, p.watches));
                let quota = p.as_ref().map(|p| (p.limits, p.usages));
                let thread = p.as_ref().map(|p| (p.wait, p.until, p.loan, p.ticks));
                ((own, quota, *links), (thread, seen.spent[slot], beside))
            };
            let (old, new, slot) = (fields(self), fields(new), slot as u32);
            let process = (old.0 != new.0).then_some(WriteKey::Slot(Pool::Process, slot));
            let thread = (old.1 != new.1).then_some(WriteKey::Slot(Pool::Thread, slot + 1));
            keys.extend([process, thread].into_iter().flatten());
        }
        let thing = |(object, owner, (word, lists)): &Held| {
            let ends = [0, 1].map(|n| (lists[n].first().copied(), lists[n].last().copied()));
            (*object, *owner, *word, ends)
        };
        let things: Vec<_> = new.things.iter().map(thing).collect();
        let old = self.things.iter();
        let lost = old.filter(|old| !things.contains(&thing(old)));
        let pool = |object: &ObjectRef| THINGS[(object.pool - ENDPOINT) as usize];
        keys.extend(lost.map(|(object, ..)| WriteKey::Slot(pool(object), object.slot)));
        let entries = (0..).zip(self.entries.iter().zip(&new.entries));
        let entries = entries.filter(|(_, (old, new))| old != new);
        keys.extend(entries.map(|(at, _)| WriteKey::Entry(at / 32, at % 32)));
        keys
    }
}

/// Calls the entry with the state of the world at its time. The calls of the fixture also compare
/// the whole state, which takes too long for each step of a run.
macro_rules! enter {
    ($world:expr, $entry:ident($($given:expr),+) $(, $segments:ident)?) => {{
        let (now, f) = ($world.now, &mut *$world.fixture);
        let length = EL0_END - EL0_START;
        let window = Bounds::new(EL0_START, length, EL0_START, length);
        let (bounds, codes) = (&window.expect("the window"), &CODES);
        let (buffers, copies, waits) = (&mut f.buffers, &mut *f.copies, &mut *f.waits);
        $(let $segments = Segments::new(&mut f.segments, &f.kernel, f.kernel_base, BITS);)?
        $entry(
            &mut f.root, &mut f.ledger, &mut f.queues, buffers, copies, waits, bounds, codes,
            $($segments,)? $($given,)+ now,
        )
    }};
}

/// A run: the kernel, the model and the draw.
struct Run {
    world: World,
    model: Model,
    draw: Draw,
    /// The turns so far.
    turns: usize,
    /// The process slot and the CPU time of the dispatch, and since when it is not charged.
    dispatch: Option<(u32, u64)>,
    since: u64,
    /// The next calls and receives of some processes, each with its endpoint.
    planned: Vec<(u32, Key)>,
    /// How often each case came, and the most items of a write set of it.
    cases: BTreeMap<&'static str, (u32, usize)>,
}

impl Run {
    /// The state after the boot of the root, with the model of it.
    fn new(seed: u64, cases: BTreeMap<&'static str, (u32, usize)>) -> Run {
        let (world, []) = World::new::<0>();
        let mut model = Model::default();
        model.free.extend(world.free());
        let root = held(&world, TOP).map(|root| (TOP, root));
        model.processes.extend(root);
        model.adds((TOP, 0), key(world.root.process), None);
        model.adds((TOP, 1), key(world.root.thread), None);
        Run {
            since: world.now,
            world,
            model,
            draw: Draw(seed),
            turns: 0,
            dispatch: None,
            planned: Vec::new(),
            cases,
        }
    }

    /// Notes that the case came.
    fn came(&mut self, name: &'static str) {
        self.cases.entry(name).or_default().0 += 1;
    }

    /// The handle of the capability.
    fn handle(&self, (process, slot): Place) -> u64 {
        let entry = self.world.fixture.root.objects.entry(process, slot as u32);
        entry.expect("a slot of a table").words[1] << 16 | slot
    }

    /// Checks the result of each wait that has ended, and reads the current dispatch. One that is
    /// new or charged now is not charged from now on.
    fn looks(&mut self, changes: &Changes) {
        let f = &self.world.fixture;
        for (slot, _, result) in &changes.joins {
            let x = &f.root.slots.contexts[*slot as usize + 1].x;
            assert!(result.is_none_or(|wants| x[..2] == wants), "{slot}: {x:?}");
        }
        let thread = scheduler::running(&f.queues).map(|runs| runs.thread);
        let dispatch = thread.map(|thread| (thread.slot - 1, f.ledger.account(thread).cpu));
        if replace(&mut self.dispatch, dispatch) != dispatch {
            self.since = self.world.now;
        }
    }

    /// An interrupt after the ticks: the waits whose deadline has passed end. The slot of the
    /// process that runs then, or none when the CPU waits.
    fn enters(&mut self, ticks: u64) -> Option<u32> {
        self.world.now += ticks;
        self.world.returns();
        let now = self.world.now;
        for slot in self.model.those(|process| process.until <= now) {
            let sleeps = self.model.processes[&slot].wait == Wait::Sleep;
            let code = [CODES.timeout, CODES.success][sleeps as usize];
            self.model.ends(slot, Some([code, 0]));
        }
        let changes = take(&mut self.model.changes);
        self.looks(&changes);
        self.model.current = self.dispatch?.0;
        Some(self.model.current)
    }

    /// Makes the call of the current thread, whose write sets hold the keys `held`. Nothing
    /// changes without its key, and the queues, the accounts and the flag are as the model says.
    fn makes<T>(&mut self, held: &[WriteKey], call: impl FnOnce(&mut World) -> T) -> T {
        let (now, since, ran) = (self.world.now, self.since, self.dispatch.map(|ran| ran.0));
        let (changes, before) = (take(&mut self.model.changes), Seen::of(&self.world));
        let given = call(&mut self.world);
        self.world.fixture.settled();
        let after = Seen::of(&self.world);
        self.looks(&changes);
        for key in before.differ(&after) {
            assert!(held.contains(&key), "{key:?} changed without its key");
        }
        let (model, mut queues) = (&self.model, before.queues);
        let joins = |slot| changes.joins.iter().any(|join| join.0 == slot);
        for queue in &mut queues {
            queue.retain(|slot| changes.gone != Some(slot - 1) && !joins(slot - 1));
        }
        for (slot, class, _) in &changes.joins {
            queues[*class].push(slot + 1);
        }
        assert_eq!(after.queues, queues, "the run queues");
        // A charge brings the accounts of the context and of its class up to now, and the return
        // of holdings that of the owner.
        let mut spent = before.spent;
        let charges = changes.charged.is_some() as usize;
        let charged = changes.charged.map(|owner| (owner, model.budget(owner)));
        if let Some((owner, budget)) = changes.repaid.or(charged) {
            let class = model.processes[&owner].class[0];
            let accounts = [(owner as usize, budget), (12 + class, CAPS[class])];
            for (place, amount) in accounts.into_iter().take(1 + charges) {
                spent[place] = spends(amount, spent[place], [now, since][charges], now);
            }
        }
        // The record of a slot without a thread is clear.
        for slot in (0..12).filter(|slot| !model.processes.contains_key(slot)) {
            spent[slot as usize] = (0, 0);
        }
        assert_eq!(after.spent, spent, "the accounts");
        // The flag says that the current thread was charged or that a thread with credit in a
        // higher class became ready.
        let credit = |slot: u32| {
            let owner = model.processes[&slot].loan.map_or(slot, |loan| loan.0);
            let class = model.processes[&owner].class[0];
            let left = |place: usize, amount| spends(amount, spent[place], now, now).0 < amount;
            left(owner as usize, model.budget(owner)) && left(12 + class, CAPS[class])
        };
        let runs = scheduler::running(&self.world.fixture.queues);
        if let (Some(runs), Some(ran)) = (runs, ran) {
            let own = model.runs_in(ran);
            let mut above = changes.joins.iter().filter(|join| join.1 < own);
            let flag = charges > 0 || above.any(|join| credit(join.0));
            assert_eq!(runs.flag, flag, "the reschedule flag");
        }
        let classes = ["control ready", "interactive ready", "background ready"];
        for (_, class, result) in changes.joins.iter().filter(|join| join.2.is_some()) {
            let pause = *result == Some([CODES.revoked, 0]);
            (!pause).then(|| self.came(classes[*class]));
        }
        for name in changes.rare {
            self.came(name);
        }
        given
    }

    /// The keys of the write sets of a step for the process `work`, of which each has at most the
    /// items of the contract. The state is that before the step.
    fn measures(&mut self, work: Party, what: &'static str, object: Option<Key>) -> Vec<WriteKey> {
        let (world, model) = (&mut self.world, &self.model);
        let (changes, object) = (&model.changes, object.map(named));
        let own = WriteKey::Slot(Pool::Process, work.process.slot);
        // Before the step only the end of the first wait on a notification can be staged. So the
        // keys of the later ones are given: at a release, and at the signal of a notification on
        // which the process that leaves is the first to wait.
        let (mut held, mut sets) = (Vec::new(), Vec::new());
        let signals = changes.signals.iter();
        let signalled = signals.clone().map(|signal| named(signal.0));
        for on in signalled.chain(object.filter(|_| what == "4 a release")) {
            let queue = &world.notified(on).1[0];
            if what == "4 a release" || queue.first() == Some(&work.thread.slot) {
                let later = queue.iter().skip(1);
                held.extend(later.map(|slot| WriteKey::Slot(Pool::Thread, *slot)));
            }
        }
        sets.extend(signals.map(|(key, bits)| ("a signal", 13, Set::Signal(named(*key), *bits))));
        let owner = changes.repaid.map(|(owner, _)| model.who(owner));
        let set = match (what, object, world.phase(work.process), owner) {
            ("phase 0", ..) => Some((16, Set::Leave(work))),
            ("phase 0 of the caller", ..) => Some((5, Set::Leave(work))),
            ("2 a drain" | "3 a drain", Some(on), ..) => Some((18, Set::Drain(work, on))),
            ("2 a release", Some(on), ..) => Some((3, Set::Release(work, Pool::Endpoint, on))),
            ("4 a release", Some(on), ..) => {
                let wake = ("a wake", 13, Set::Wake(on));
                sets.extend((!changes.joins.is_empty()).then_some(wake));
                Some((3, Set::Release(work, Pool::Notification, on)))
            }
            ("5 the table", _, Phase::Table(from), _) => Some((54, Set::Table(work, from))),
            ("5 a revocation", _, Phase::Table(from), _) => Some((46, Set::Table(work, from))),
            ("a reap", .., Some(owner)) => Some((10, Set::Reap(work, owner, true))),
            (.., Some(owner)) => Some((7, Set::Reap(work, owner, false))),
            _ => None,
        };
        // Another step writes the slot of its process alone, whose key the tests of `bounds` check.
        held.extend((set.is_none() && changes.signals.is_empty()).then_some(own));
        sets.extend(set.map(|(most, set)| (what, most, set)));
        for (name, most, set) in sets {
            let (count, keys) = staged(world, set);
            assert!(count <= most, "{name}: {count} items");
            assert!(name != what || keys.contains(&own), "{name}: no key");
            held.extend(keys);
            let case = self.cases.entry(name).or_default();
            *case = (case.0 + (name != what) as u32, case.1.max(count));
        }
        held
    }

    /// One execution, by the current thread, of the kill of the target of the capability, with
    /// its plans. Whether it is to be made again.
    fn kill(&mut self, place: Place) -> bool {
        let (who, process) = (self.model.who(place.0), Handle(self.handle(place)));
        let target = self.model.capabilities[&place].key;
        let (work, levels) = self.model.work(target.1);
        let party = self.model.who(work);
        let (what, object) = self.model.kills(target.1, work);
        let plans = take(&mut self.model.changes.plans);
        let end = match self.model.processes[&target.1].state {
            State::Dead => Step::Done,
            _ if what == "phase 0 of the caller" => Step::NoReturn,
            _ => Step::Again,
        };
        let held = self.measures(party, what, object);
        let given = self.makes(&held, |world| {
            let root = &world.fixture.root;
            let space = root.slots.spaces[work as usize].as_ref();
            let own = space.and_then(|space| root.asids.release_plan(space).ok());
            let mut given = enter!(world, kill(who, process), segments).expect("a step");
            let mut plans = Vec::new();
            loop {
                plans.push(match given {
                    Step::Release(plan) if Some(plan) == own => ("release", work as u64),
                    Step::Reset(_, slot) => ("reset", slot as u64),
                    Step::Zero(FramePlan::Zero { frame }) => ("zero", frame),
                    _ => break (given, plans),
                });
                let (_, frame) = plans[plans.len() - 1];
                assert!(!world.free().contains(&frame), "{frame:#x}: a free frame");
                world.held = Some(given);
                world.execute();
                let f = &mut *world.fixture;
                let segments = Segments::new(&mut f.segments, &f.kernel, f.kernel_base, BITS);
                let next = acknowledge(&mut f.root, &mut f.buffers, segments, named(target));
                given = next.expect("a plan in flight");
            }
        });
        assert_eq!(given, (end, plans), "{what}");
        self.came(what);
        self.came(["at the target", "one level down", "two down", "three down"][levels.min(3)]);
        self.compares();
        end == Step::Again
    }

    /// The current thread makes some executions of the kill of a process while it goes on to run,
    /// or its reap, which only the owner can make and only after the death. It may have to be one
    /// whose end takes a context back through more than one server.
    fn destroys(&mut self, by: u32, calls_on: bool) -> Option<()> {
        let mut places = self.model.usable(by, PROCESS);
        let of = |place: &Place| self.model.capabilities[place].key.1;
        places.retain(|place| of(place) != TOP && (!calls_on || self.model.calls_on(of(place))));
        let place = self.draw.of(&places)?;
        let target = self.model.capabilities[&place].key.1;
        let Process { owner, state, .. } = self.model.processes[&target];
        let dead = state == State::Dead && owner == by;
        if self.draw.below(20) < [1, 18][dead as usize] {
            return self.reap(place);
        }
        let rare = target != by || self.draw.below(8) == 0;
        for _ in 0..rare as u64 * (1 + self.draw.below(16)) {
            let ticks = self.draw.below(3) / 2;
            if !self.kill(place) || self.enters(ticks) != Some(by) {
                break;
            }
        }
        Some(())
    }

    /// The reap of the target of the capability by the current thread.
    fn reap(&mut self, place: Place) -> Option<()> {
        let (who, process) = (self.model.who(place.0), Handle(self.handle(place)));
        let target = self.model.capabilities[&place].key.1;
        let child = &self.model.processes[&target];
        let (work, mut held) = (child.who, Vec::new());
        let (expected, name) = match (child.owner == place.0, child.state) {
            (false, _) => (Err(E::NotOwner), "a reap by another process"),
            (true, State::Dead) => (Ok(()), "a reap"),
            _ => (Err(E::InvalidState), "a reap before the death"),
        };
        if expected.is_ok() {
            self.model.reaps(target);
            let own = self.model.processes[&place.0].loan.is_none();
            self.model.changes.charged = own.then_some(place.0);
            held = self.measures(work, name, None);
        }
        let given = self.makes(&held, |world| enter!(world, reap(who, process)));
        assert_eq!(given, expected, "{name}");
        self.came(name);
        Some(())
    }

    /// The current process exits or faults at a read, and then the other cause changes nothing.
    fn end(&mut self, by: u32) -> Option<()> {
        let (who, code) = (self.model.who(by), self.draw.below(1 << 32));
        let (record, mut read) = (FaultRecord::DataTranslation(code), self.model.at(by).end.2);
        (read.cause, read.flags, read.ec, read.address) = (1, 3, 0x24, code);
        let exits = self.draw.below(2) == 0;
        match exits {
            true => self.model.leaves(by, Reason::Exited, code as u32, None),
            false => self.model.leaves(by, Reason::Faulted, 0, Some(read)),
        }
        let held = self.measures(who, "phase 0 of the caller", None);
        for (held, exits) in [(&held[..], exits), (&[], !exits)] {
            let given = self.makes(held, |world| match exits {
                true => enter!(world, exit(who, code)),
                false => Ok(enter!(world, fault(who.process, record))),
            });
            assert_eq!(given, Ok(Step::NoReturn));
        }
        self.came(["a fault", "an exit"][exits as usize]);
        Some(())
    }

    /// The current thread registers one of its notifications for a process, or gets its signal at
    /// once when that has left Alive.
    fn watch(&mut self, by: u32) -> Option<()> {
        let pools = [PROCESS, NOTIFICATION].map(|pool| self.model.usable(by, pool));
        let [process, notification] = pools.map(|places| self.draw.of(&places));
        let places = [process?, notification?];
        let [target, key] = places.map(|place| self.model.capabilities[&place].key);
        let (who, bits) = (self.model.who(by), 1 << self.draw.below(3));
        let alive = self.model.alive(target);
        let expected = self.model.watches(by, target.1, key, bits);
        let held = self.measures(self.model.who(target.1), "a watch", None);
        let [p, n] = places.map(|place| Handle(self.handle(place)));
        let given = self.makes(&held, |world| enter!(world, watch(who, p, n, bits)));
        assert_eq!(given, expected, "a watch");
        self.came(match (alive, given) {
            (true, Ok(())) => "a registration",
            (true, _) => "a registration without room",
            (false, _) => "a watch after the end",
        });
        Some(())
    }

    /// The current process creates a child with a part of what it has left, of its own class or a
    /// lower one. Its image has a page of code and, in some, loaded ones.
    fn spawn(&mut self, by: u32) -> Option<()> {
        let (usages, mut slots) = (self.model.usages(by), CHILDREN.into_iter());
        let empty = |slot| self.world.is_empty(by, slot);
        let slot = slots.find(|slot| empty(*slot) && empty(slot + 1))?;
        let parent = self.model.processes[&by].clone();
        let (who, own, limits, ticks) = (parent.who, parent.class[0], parent.limits, parent.ticks);
        let [class, ceiling] = [0; 2].map(|_| own + self.draw.below(3 - own as u64) as usize);
        let room = usages[0] < limits[0] && self.model.processes.len() < 12;
        let least = 1 + (class == own) as u64;
        let first = self.model.usable(by, PROCESS).first() == Some(&(by, 0));
        (room && first && ticks[class] >= least).then_some(())?;
        let mut shares = ticks.map(|ticks| ticks / 4 + self.draw.below(ticks / 2 + 1));
        shares[..class].fill(0);
        shares[class] = shares[class].max(1);
        let left: [u64; 6] = core::array::from_fn(|n| limits[n] - usages[n]);
        let mut parts = left.map(|left| self.draw.below(left.min(16) / 2 + 1));
        (parts[0], parts[5]) = (self.draw.below(left[0]), 0);
        let [children, endpoints, notifications, committed, loaded, _] = parts;
        let pages = self.draw.below(4).min(loaded);
        let (own, text) = (self.handle((by, 0)), 0x40_2000_0000);
        let slots = slot | (slot + 1) << 16 | 31 << 32 | 15 << 37;
        let objects = children | endpoints << 21 | notifications << 42;
        let begin = [own, slots, loaded << 32 | committed, objects, 1];
        self.world.ok(who, SPAWN_BEGIN, &begin);
        for (at, pages, flags) in [(0, 1, 5), (1, pages, 6)] {
            let segment = [0, 0x1000 * pages, text + 0x1000 * at, 0x1000 * pages, flags];
            (pages > 0).then(|| self.world.ok(who, SPAWN_SEGMENT, &segment));
        }
        let classes = (2 - ceiling as u64) << 8 | (2 - class as u64);
        let [control, interactive, background] = shares;
        let commit = [own, text, classes, control, interactive, background];
        self.world.ok(who, SPAWN_COMMIT, &commit);
        let [process, thread] = [0, 1].map(|n| object(&self.world.fixture, by, slot + n));
        let child = held(&self.world, process.slot).expect("the child");
        self.model.free.drain(..pages as usize);
        self.model.processes.insert(process.slot, child);
        let parent = self.model.at(by);
        parent.children.push(process.slot);
        let own = parent.limits.iter_mut().chain(&mut parent.ticks);
        let less = parts.iter().chain(&shares);
        own.zip(less).for_each(|(own, less)| *own -= less);
        for (n, object) in [(0, process), (1, thread)] {
            let (above, own) = ((by, slot + n), (process.slot, n));
            self.model.adds(above, key(object), None);
            self.model.adds(own, key(object), Some(above));
        }
        Some(())
    }

    /// The current process makes a notification, or an endpoint that its thread or, more often,
    /// that of a child serves, `of` a given one or any, and each alive process gets a copy of the
    /// capability.
    fn create(&mut self, by: u32, pool: u64, of: Option<Place>) -> Option<Key> {
        let (who, mut slots) = (self.model.who(by), OWN);
        let slot = slots.find(|slot| self.world.is_empty(by, *slot))?;
        let (item, usages) = ((pool - ENDPOINT) as usize + 1, self.model.usages(by));
        let mut threads = self.model.usable(by, PROCESS);
        let alive = |place: &Place| self.model.alive(self.model.capabilities[place].key);
        threads.retain(|place| place.1 < OWN.start && alive(place));
        let of = of.or_else(|| self.draw.of(&threads).max(self.draw.of(&threads)))?;
        let room = usages[item] < self.model.processes[&by].limits[item];
        (room && threads[0].1 == 0).then_some(())?;
        let [own, thread] = [0, of.1 + 1].map(|slot| self.handle((by, slot)));
        match pool {
            ENDPOINT => self.world.ok(who, CREATE_ENDPOINT, &[own, thread, slot]),
            _ => self.world.ok(who, CREATE_NOTIFICATION, &[own, slot]),
        };
        let key = key(object(&self.world.fixture, by, slot));
        let thing = Thing {
            owner: by,
            bound: self.model.capabilities[&of].key,
            word: 0,
            queue: VecDeque::new(),
        };
        self.model.things.insert(key, thing);
        self.model.adds((by, slot), key, None);
        for to in self.model.those(|process| process.state == State::Alive) {
            self.gives((by, slot), to);
        }
        Some(key)
    }

    /// The current process makes an endpoint for each of two of its children. The first is to serve
    /// a call of a third process next and to call the second then, which lends a context twice.
    fn lines_up(&mut self, by: u32) -> Option<()> {
        let model = &self.model;
        let mut free = model.those(|p| {
            let slot = p.who.process.slot;
            let runs = slot != TOP && model.runs(slot) && p.loan.is_none();
            runs && self.world.is_empty(slot, REPLY_TO)
        });
        let of = |place: Place| model.capabilities[&place].key.1;
        let mut children = model.usable(by, PROCESS);
        children.retain(|place| (1..OWN.start).contains(&place.1) && free.contains(&of(*place)));
        let places = [self.draw.of(&children)?, self.draw.of(&children)?];
        let [first, second] = places.map(of);
        free.retain(|slot| ![first, second].contains(slot));
        let caller = self.draw.of(&free).filter(|_| first != second)?;
        let made = places.map(|place| self.create(by, ENDPOINT, Some(place)));
        let [one, other] = [made[0]?, made[1]?];
        self.planned = [(caller, one), (first, one), (first, other), (second, other)].into();
        Some(())
    }

    /// The current process, but not the root, commits the next pages of its region and writes to
    /// each of them. It reserves the region first, where no earlier process of its slot left one.
    fn commit(&mut self, by: u32) -> Option<()> {
        let (who, process) = (self.model.who(by), &self.model.processes[&by]);
        let (held, free) = (process.usages[3], self.model.free.len() as u64);
        let (most, next) = (
            (process.limits[3] - held).min(free),
            VM_START + 0x1000 * held,
        );
        let pages = 1 + self.draw.below(most.clamp(1, 4));
        (by != TOP && most > 0).then_some(())?;
        if held == 0 {
            assert_eq!(self.world.ok(who, RESERVE, &[0, 16]), VM_START);
        }
        self.world.ok(who, COMMIT_PAGES, &[next, pages]);
        let base = self.world.fixture.root.pool.range().0;
        for frame in self.model.free.drain(..pages as usize).collect::<Vec<_>>() {
            self.world.frames[((frame - base) / 0x1000) as usize] = 1;
            self.model.at(by).frames.push_front(frame);
        }
        self.model.at(by).usages[3] += pages;
        Some(())
    }

    /// The process gets a copy of the capability, as with a message.
    fn gives(&mut self, from: Place, to: u32) -> Option<()> {
        let (mut slots, key) = (GIVEN, self.model.capabilities[&from].key);
        let slot = slots.find(|slot| self.world.is_empty(to, *slot))?;
        (self.model.path(from).count() < 13).then_some(())?;
        let rights = [15, 31][(key.0 == PROCESS) as usize];
        let parties = [from.0, to].map(|slot| self.model.who(slot));
        self.world.give(parties, self.handle(from), rights, slot);
        self.model.adds((to, slot), key, Some(from));
        Some(())
    }

    /// The current thread gives a capability, but none to the root, to an alive process.
    fn give(&mut self, by: u32) -> Option<()> {
        let pool = [PROCESS, ENDPOINT, ENDPOINT, NOTIFICATION][self.draw.below(4) as usize];
        let mut places = self.model.usable(by, pool);
        places.retain(|place| pool != PROCESS || self.model.capabilities[place].key.1 != TOP);
        let alive = self.model.those(|process| process.state == State::Alive);
        let (from, to) = (self.draw.of(&places)?, self.draw.of(&alive)?);
        self.gives(from, to)
    }

    /// The current thread waits: asleep, for a signal, for the reply to a call, or for a call.
    fn wait(&mut self, by: u32) -> Option<()> {
        let until = self.world.now + 1 + self.draw.below(90);
        if by == TOP || self.draw.below(10) == 0 {
            self.world.svc(by + 1, SLEEP, &[until]);
            let process = self.model.at(by);
            (process.wait, process.until) = (Wait::Sleep, until);
            return Some(());
        }
        let until = [until, NEVER][(self.draw.below(4) > 0) as usize];
        let pools = [ENDPOINT, NOTIFICATION].map(|pool| self.model.usable(by, pool));
        let (mut places, model) = (pools.concat(), &self.model);
        let (own, loan) = (key(model.who(by).process), model.processes[&by].loan);
        let deep = loan.is_some_and(|loan| loan.1 == 7);
        let calls = model.those(|process| matches!(process.wait, Wait::Reply(..)));
        let wait = |place: &Place| match model.capabilities[place].key {
            key if key.0 == NOTIFICATION => Wait::Signal(key),
            key if model.things[&key].bound == own => Wait::Call(key),
            key => Wait::Reply(key, None),
        };
        places.retain(|place| match wait(place) {
            Wait::Reply(key, _) => !deep && !calls.contains(&model.things[&key].bound.1),
            Wait::Call(_) => loan.is_none() && self.world.is_empty(by, REPLY_TO),
            _ => true,
        });
        if let Some(at) = self.planned.iter().position(|planned| planned.0 == by) {
            let (_, key) = self.planned.remove(at);
            places.retain(|place| model.capabilities[place].key == key);
        }
        let place = self.draw.of(&places)?;
        let (wait, key) = (wait(&place), model.capabilities[&place].key);
        let handle = self.handle(place);
        let (number, arguments): (u64, &[u64]) = match wait {
            Wait::Reply(..) => (CALL, &[handle, 0, 0, until, 0, 0]),
            Wait::Call(_) => (RECEIVE, &[handle, until, REPLY_TO, REPLY_TO + 1]),
            _ => (WAIT, &[handle, until]),
        };
        self.world.svc(by + 1, number, arguments);
        let model = &mut self.model;
        let (owner, bound) = (model.things[&key].owner, model.things[&key].bound);
        let serves = model.processes[&owner].state == State::Alive && model.alive(bound);
        let receives = serves && model.processes[&bound.1].wait == Wait::Call(key);
        let process = model.at(by);
        (process.wait, process.through, process.until) = (wait, place.1, until);
        let thing = model.thing(key);
        match wait {
            // The wait ends at once when the owner or the server of the endpoint is not alive.
            Wait::Reply(..) | Wait::Call(_) if !serves => {
                model.ends(by, Some([CODES.peer_closed, 0]));
                self.came("a wait without a server");
            }
            Wait::Reply(..) if receives => model.delivers(key, by, bound.1),
            Wait::Call(_) => {
                if let Some(caller) = thing.queue.pop_front() {
                    model.delivers(key, caller, by);
                }
            }
            _ => {
                thing.queue.push_back(by);
                if thing.word != 0 {
                    model.signal(key, 0);
                }
            }
        }
        Some(())
    }

    /// The current thread closes a capability, first one of those to a child that is gone, or the
    /// reply to the call that it serves, which ends then, or it answers this call.
    fn close(&mut self, by: u32) -> Option<()> {
        let (who, reply, model) = (self.model.who(by), (by, REPLY_TO), &self.model);
        let serves = |p: &Process| matches!(p.wait, Wait::Reply(_, Some(server)) if server == by);
        let caller = model.those(serves).first().copied();
        let held = |slot| model.capabilities.get(&(by, slot));
        let gone = |slot| held(slot).is_none_or(|held| !model.exists(held.key));
        let marked = |place| model.capabilities[&place].marked;
        let places = model.holds(by, |place, _| {
            let closes = place.1 >= OWN.start || place.1 > 1 && gone(place.1 & !1);
            closes && !model.path(place).any(marked)
        });
        let (first, answers) = (places.first().copied(), self.draw.below(3) > 0);
        let first = first.filter(|place| place.1 < OWN.start);
        let served = caller.filter(|_| answers).map(|_| reply);
        let place = first.or(served).or_else(|| self.draw.of(&places))?;
        let live = caller.filter(|_| place == reply);
        let ends = [(CLOSE, CODES.peer_closed), (REPLY, CODES.success)];
        let (number, code) = ends[(live.is_some() && answers) as usize];
        self.world.ok(who, number, &[self.handle(place), 0, 0]);
        self.model.deletes(place);
        if let Some(caller) = live {
            self.model.ends(caller, Some([code, 0]));
        }
        Some(())
    }

    /// The current thread makes a step of the revocation of what is derived from a capability.
    /// The first one marks it and pauses each thread whose wait goes through one of these. One that
    /// `leaves` ends after that, so that its destruction makes the steps, and it takes a capability
    /// for which the first or the fourth one that a step removes ends a pause.
    fn revoke(&mut self, by: u32, leaves: bool) -> Option<()> {
        let model = &self.model;
        let marked = |place| model.capabilities[&place].marked;
        let places = model.holds(by, |place, held| {
            let wanted = held.marked || place.1 >= OWN.start && !held.below.is_empty();
            let derived = model.derived(place);
            let every = |n| derived.iter().skip(n).step_by(4).copied();
            let pauses = !model
                .waiting(&every(0).chain(every(3)).collect::<Vec<_>>())
                .is_empty();
            wanted && !model.path(place).skip(1).any(marked) && (pauses || !leaves)
        });
        let place = self.draw.of(&places)?;
        self.world.svc(by + 1, REVOKE, &[self.handle(place)]);
        let model = &mut self.model;
        if model.capabilities[&place].marked {
            model.revokes(place);
            return Some(());
        }
        let derived = model.derived(place);
        for slot in model.waiting(&derived) {
            model.ends(slot, None);
            model.at(slot).wait = Wait::Paused;
        }
        let target = model.capabilities.get_mut(&place).expect("the target");
        target.marked = !derived.is_empty();
        let changes = take(&mut model.changes);
        self.looks(&changes);
        (leaves && self.dispatch.is_some_and(|ran| ran.0 == by)).then(|| self.end(by));
        Some(())
    }

    /// The kernel holds what the model says.
    fn compares(&self) {
        let (world, model, f) = (&self.world, &self.model, &*self.world.fixture);
        let (root, slots, seen) = (&f.root, &f.root.slots, Seen::of(world));
        for (slot, (mut held, _)) in (0..).zip(seen.processes) {
            let mut says = model.processes.get(&slot).cloned();
            if let Some(says) = &mut says {
                (says.usages, says.through) = (model.usages(slot), 0);
                if let Wait::Reply(key, _) = says.wait {
                    says.wait = Wait::Reply(key, None);
                }
            }
            for process in [&mut held, &mut says].into_iter().flatten() {
                process.watches = model.live(process);
            }
            assert_eq!(held, says, "the process {slot}");
            let empty = slots.records[slot as usize] == Record::EMPTY;
            assert!(says.is_some() || empty, "{slot}: the record of a free slot");
            let current = self.dispatch.is_some_and(|dispatch| dispatch.0 == slot);
            let mut places = seen.queues.iter().map(|queue| queue.contains(&(slot + 1)));
            let queue = places.position(|ready| ready).or(current.then_some(3));
            let runs = says.is_some() && model.runs(slot);
            let place = runs.then(|| if current { 3 } else { model.runs_in(slot) });
            assert_eq!(queue, place, "{slot}: the run queue or the CPU");
        }
        // An ASID is in use until its release in phase 6.
        let spaces = (0..12).filter(|slot| slots.spaces[*slot as usize].is_some());
        let spaces: Vec<u32> = spaces.collect();
        let freed = |p: &Process| p.phase == Phase::Children || p.state == State::Dead;
        assert_eq!(spaces, model.those(|p| !freed(p)), "the address spaces");
        assert_eq!(world.uses()[2], spaces.len() as u64, "the ASIDs");
        let entries = seen.entries.iter().zip(0..);
        let entries = entries.filter(|(entry, _)| entry.words[0] != 0);
        let entries = entries.map(|(CapabilityEntry { words, .. }, at): (_, u64)| {
            let key = (words[4], words[5] as u32, words[6]);
            (((at / 32) as u32, at % 32), key, words[3] >> 16 & 1 == 1)
        });
        let says = model.capabilities.iter();
        let says = says.map(|(place, held)| (*place, held.key, held.marked));
        assert!(entries.eq(says), "the capabilities");
        let says = model.things.iter().map(|(key, thing)| {
            let owner = ObjectOwner::Process(model.who(thing.owner).process);
            let queue: Vec<u32> = thing.queue.iter().map(|slot| slot + 1).collect();
            let waits = (key.0 == NOTIFICATION).then(|| (thing.word, [queue.clone(), queue]));
            (named(*key), owner, waits.unwrap_or_default())
        });
        assert_eq!(seen.things, says.collect::<Vec<Held>>(), "the objects");
        assert_eq!(world.free(), model.free, "the free frames");
        let base = root.pool.range().0;
        let clear = |frame: &u64| world.frames[((frame - base) / 0x1000) as usize] == 0;
        assert!(model.free.iter().all(clear), "a frame that is not clear");
        let first = waits::first_deadline(&root.calls.waits, f.waits).map(|first| first.deadline);
        let until = model.processes.values().map(|p| p.until).min();
        assert_eq!(first.or(Some(NEVER)), until, "the first deadline");
    }

    /// What the current thread does, if that is possible now: in the first part of each round of
    /// turns what makes the tree grow, and then what ends it, as at the end of the run.
    fn acts(&mut self, by: u32) -> Option<()> {
        if self.planned.iter().any(|planned| planned.0 == by) {
            return self.wait(by);
        }
        let starts = self.turns < TURNS && self.turns % 200 < 40 && self.planned.is_empty();
        if starts && self.lines_up(by).or_else(|| self.spawn(by)).is_some() {
            return Some(());
        }
        if self.draw.below(2) == 0
            && (self.destroys(by, true).is_some() || by != TOP && self.revoke(by, true).is_some())
        {
            return Some(());
        }
        let grows = self.turns < TURNS && self.turns % 200 < 150;
        let (least, draws) = if grows { (0, 35) } else { (29, 20) };
        match least + self.draw.below(draws) {
            0..7 => self.spawn(by),
            7..10 => self.create(by, ENDPOINT, None).and(Some(())),
            10..14 => self.create(by, NOTIFICATION, None).and(Some(())),
            14..17 => self.give(by),
            17..27 => self.wait(by),
            27..29 => self.commit(by),
            29..31 => self.revoke(by, false),
            31..34 => self.watch(by),
            34..39 => self.close(by),
            39..41 if by != TOP => self.end(by),
            _ => self.destroys(by, false),
        }
    }

    /// A turn: the time goes on, sometimes to the end of a period or to the tick before it, and
    /// the process that runs then acts once.
    fn turn(&mut self) {
        let (draw, left) = (self.draw.below(128), PERIOD - self.world.now % PERIOD);
        let ends = draw < 2 || self.dispatch.is_none();
        let ticks = if ends { left - draw % 2 } else { draw % 3 };
        if let Some(by) = self.enters(ticks) {
            self.acts(by);
            let changes = take(&mut self.model.changes);
            self.looks(&changes);
        }
        self.compares();
        self.turns += 1;
    }
}

/// A failure names its turn, beside the seed that the test prints.
impl Drop for Run {
    fn drop(&mut self) {
        if std::thread::panicking() {
            std::println!("turn {}", self.turns);
        }
    }
}

/// The cases to which the runs come at least five times.
const CASES: &str = "phase 0, phase 0 of the caller, 1 the grants, 2 a drain, 2 a release, \
    2 the end, 3 a drain, 3 a passed endpoint, 3 the end, 4 a release, a wake, 4 the end, \
    5 a revocation, 5 the table, 6 the ASID, 6 the lower tables, 6 the frames, 6 no frame, \
    6 the release, 7 a reap in a step, 8 the death, nothing, a signal, at the target, \
    one level down, two down, three down, an exit, a fault, a wait without a server, \
    a registration, a registration without room, a watch after the end, a reap, \
    a reap by another process, a reap before the death, control ready, interactive ready, \
    background ready, a pause, the first pause, the fourth pause, a chain of loans, \
    frames of both kinds";

/// Each tree dies as the model says, and all that it had returns to the root.
#[test]
fn each_tree_dies_as_the_model_of_the_contract_says() {
    let mut cases = BTreeMap::new();
    for seed in 0..SEEDS {
        std::println!("seed {seed}");
        let mut run = Run::new(seed, cases);
        let (root, free) = (run.model.at(TOP).clone(), run.model.free.len());
        while run.turns < TURNS || run.model.capabilities.len() > 2 {
            run.turn();
        }
        let end = &run.model.processes[&TOP];
        assert_eq!((end.limits, end.ticks), (root.limits, root.ticks));
        assert_eq!((run.model.processes.len(), run.model.free.len()), (1, free));
        cases = take(&mut run.cases);
    }
    std::println!("{cases:?}");
    let rare = |name: &&str| cases.get(name).is_none_or(|case| case.0 < 5);
    let rare: Vec<&str> = CASES.split(", ").filter(rare).collect();
    assert!(rare.is_empty(), "less than five times: {rare:?}");
}
