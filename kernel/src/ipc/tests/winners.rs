//! The property test of the single winner: signals, waits, waits on a wait set,
//! expiries, kills, drains and calls that queue, which fixed seeds draw, made on
//! the bench and on an independent model, which are compared after every
//! write-back.
//!
//! Feature: krepi.kernel.ipc
//!
//! The model has no queue and no link: it keeps the waits in one list, in the
//! order in which they began, and the queues of a notification, the calls of the
//! endpoint and the order of the deadlines are what the rules of the contract
//! select from that list. There are two notifications, each with up to four
//! direct and four wait-set waiters, and an endpoint of the first of the wait-set
//! waiters, with three callers.

use super::sources::{at_once, report};
use super::transitions::{NOTIFICATION, On, WAITS, bits};
use super::*;
use crate::waits::{DrainTarget, WaitReturn};

/// The seeds of the runs.
const SEEDS: [u64; 4] = [0x9e37, 0x79b9, 0x7f4a, 0x7c15];

/// The operations of each run, a transition each.
const OPERATIONS: usize = 1_000;

/// The threads: the wait-set waiters, the direct waiters after them and then the
/// callers.
const THREADS: usize = 11;

/// The number of the first direct waiter.
const DIRECT: usize = 4;

/// The number of the first caller.
const CALLERS: usize = 8;

/// The number of the endpoint, after those of the two notifications.
const ENDPOINT: usize = 2;

/// What a thread waits on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Wait {
    /// The notification of the number.
    Direct(usize),
    /// Its wait set.
    Set,
    /// The reply to its call.
    Call,
}

/// A wait of the model.
#[derive(Clone, Copy, Debug)]
struct Pending {
    /// The number of the thread.
    at: usize,
    /// What it waits on.
    wait: Wait,
    /// The deadline, or 0.
    until: u64,
}

/// The events that a run must have made for its comparisons to mean anything: a
/// signal that took a direct waiter behind a wait set, and one that took a wait
/// set; a call that ended a wait; an expiry of a wait, not of a call; the kill of
/// a thread that waited; a drain that ended a wait of each kind; a wait that ended
/// at once with bits or a report; and two waiters of each kind or more on one
/// notification.
const EVENTS: [&str; 9] = [
    "overtaken",
    "reported",
    "called",
    "expired",
    "killed",
    "closed",
    "removed",
    "at once",
    "crowded",
];

/// A generator with a fixed seed: xorshift64*.
struct Draw(u64);

impl Draw {
    /// A value below `bound`.
    fn below(&mut self, bound: usize) -> usize {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        (self.0.wrapping_mul(0x2545_f491_4f6c_dd1d) >> 32) as usize % bound
    }
}

/// The bench with the model.
struct World {
    /// The bench.
    bench: Bench,
    /// The threads, by number.
    parties: Vec<Party>,
    /// The handles of each thread, by the number of the object.
    handles: Vec<[u64; 3]>,
    /// The two notifications and the endpoint.
    objects: [ObjectRef; 3],
    /// The words of the notifications.
    words: [u64; 2],
    /// The waits, in the order in which they began.
    pending: Vec<Pending>,
    /// The numbers of the objects that each wait set registers, by position.
    sets: [[Option<usize>; 4]; DIRECT],
    /// The result registers of each thread.
    results: [[u64; 6]; THREADS],
    /// The events, one for each time.
    events: Vec<&'static str>,
}

impl World {
    /// The threads, none of which waits; no wait set registers a source.
    fn new() -> World {
        let mut bench = Bench::new();
        let parties: [Party; THREADS] = bench.parties();
        let objects = [
            bench.notification(parties[0]),
            bench.notification(parties[0]),
            bench.endpoint(parties[0]),
        ];
        let mut world = World {
            bench,
            parties: parties.to_vec(),
            handles: Vec::new(),
            objects,
            words: [0; 2],
            pending: Vec::new(),
            sets: [[None; 4]; DIRECT],
            results: [NO_RESULT; THREADS],
            events: Vec::new(),
        };
        for at in 0..THREADS {
            let handles = world.equip(at);
            world.handles.push(handles);
        }
        world
    }

    /// The capabilities of the thread `at` to the objects.
    fn equip(&mut self, at: usize) -> [u64; 3] {
        let (party, right) = (self.parties[at], if at == 0 { RECEIVE } else { SEND });
        let [a, b, endpoint] = self.objects;
        [
            (0, NOTIFICATION, a, Rights::WAIT),
            (1, NOTIFICATION, b, Rights::WAIT),
            (2, ObjectKind::Endpoint, endpoint, right),
        ]
        .map(|(slot, kind, object, rights)| self.bench.grant(party, slot, kind, object, rights))
    }

    /// Whether the wait is in the waiter queue of the notification.
    fn is_on(&self, pending: &Pending, object: usize) -> bool {
        match pending.wait {
            Wait::Direct(on) => on == object,
            Wait::Set => self.sets[pending.at].contains(&Some(object)),
            Wait::Call => false,
        }
    }

    /// The place in the list of the first wait that passes.
    fn first(&self, passes: impl Fn(&Pending) -> bool) -> Option<usize> {
        self.pending.iter().position(passes)
    }

    /// Whether a call is queued.
    fn has_call(&self) -> bool {
        self.first(|pending| pending.wait == Wait::Call).is_some()
    }

    /// The report of the wait set of `at`, with the endpoint ready when `called`
    /// and the source `removed`.
    fn report(&self, at: usize, called: bool, removed: Option<usize>) -> [u64; 6] {
        let mut sets = [0, 0];
        for (position, object) in self.sets[at].iter().enumerate() {
            let Some(object) = *object else { continue };
            if removed == Some(object) {
                sets[1] += 1 << position;
            } else if called && object == ENDPOINT || object < ENDPOINT && self.words[object] != 0 {
                sets[0] += 1 << position;
            }
        }
        report(sets[0], sets[1])
    }

    /// Takes the wait at the place out of the list and gives its thread the
    /// results, none for a kill; the thread.
    fn end(&mut self, place: usize, results: Option<[u64; 6]>) -> ObjectRef {
        let at = self.pending.remove(place).at;
        self.results[at] = results.unwrap_or(self.results[at]);
        self.parties[at].thread
    }

    /// Compares the bench with the model after a write-back: the word and the
    /// queues of each notification, no direct waiter beside a word that is not 0,
    /// the calls, the registrations, the results of every thread, those that were
    /// written before among them, and the threads that are ready.
    fn check(&mut self) {
        for object in 0..ENDPOINT {
            let slots = |passes: &dyn Fn(&Pending) -> bool| -> Vec<u32> {
                let waits = self.pending.iter().filter(|pending| passes(pending));
                waits
                    .map(|pending| self.parties[pending.at].thread.slot)
                    .collect()
            };
            let waiters = slots(&|pending| self.is_on(pending, object));
            let direct = slots(&|pending| pending.wait == Wait::Direct(object));
            if direct.len() >= 2 && waiters.len() >= direct.len() + 2 {
                self.events.push("crowded");
            }
            let (word, queues) = self.bench.queues_of(self.objects[object]);
            assert_eq!((word, &queues), (self.words[object], &[waiters, direct]));
            assert!(word == 0 || queues[1].is_empty(), "{object}: {word}");
        }
        let has_call = self.bench.has_call(self.objects[ENDPOINT]);
        assert_eq!(has_call, Ok(self.has_call()));
        for (at, set) in self.sets.iter().enumerate() {
            let set = set.map(|object| object.map(|object| self.objects[object]));
            assert_eq!(self.bench.registered(self.parties[at]), set, "{at}");
        }
        let mut idle = Vec::new();
        for (at, party) in self.parties.iter().enumerate() {
            assert_eq!(self.bench.registers(*party), self.results[at], "{at}");
            if self.first(|pending| pending.at == at).is_none() {
                idle.push(party.thread.slot);
            }
        }
        let (mut ready, _) = self.bench.queues.ready(Class::Interactive);
        ready.extend(self.bench.current.map(|thread| thread.slot));
        ready.sort();
        idle.sort();
        assert_eq!(ready, idle);
    }

    /// The expiry at the entry of a transition: the earliest deadline first and
    /// equal ones in the order of the list.
    fn expire(&mut self, now: u64) {
        loop {
            let waits = self.pending.iter().enumerate();
            let first = waits.filter(|(_, pending)| pending.until != 0);
            let first = first.min_by_key(|(_, pending)| pending.until);
            let expected = first.map(|(_, p)| (self.parties[p.at].thread, p.until));
            let given = self.bench.first();
            assert_eq!(given.map(|first| (first.thread, first.deadline)), expected);
            let (Some((place, pending)), Some(expiry)) = (first, given) else {
                return;
            };
            if pending.until > now {
                return;
            }
            if pending.wait != Wait::Call {
                self.events.push("expired");
            }
            self.bench.stage_expiry(expiry, now);
            self.bench.end(true);
            self.end(place, Some(code(CODES.timeout)));
            self.check();
        }
    }

    /// A signal: the first direct waiter takes the word; without one the first
    /// wait set gets its report.
    fn signal(&mut self, object: usize, added: u64, now: u64) {
        let given = self.bench.notify(self.objects[object], added, now);
        self.words[object] |= added;
        let waiter = self.first(|pending| self.is_on(pending, object));
        let direct = self.first(|pending| pending.wait == Wait::Direct(object));
        let ended = if let Some(place) = direct {
            if direct != waiter {
                self.events.push("overtaken");
            }
            let word = core::mem::take(&mut self.words[object]);
            Some(self.end(place, Some(bits(word))))
        } else if let Some(place) = waiter {
            self.events.push("reported");
            let results = self.report(self.pending[place].at, false, None);
            Some(self.end(place, Some(results)))
        } else {
            None
        };
        assert_eq!(given, ended);
        self.check();
    }

    /// The drain of a notification until it gives none: each ends the first wait
    /// of the waiter queue.
    fn drain(&mut self, object: usize, now: u64) {
        let target = DrainTarget::Notification(self.objects[object]);
        while let Some(place) = self.first(|pending| self.is_on(pending, object)) {
            let Pending { at, wait, .. } = self.pending[place];
            let results = if wait == Wait::Set {
                self.events.push("removed");
                let results = self.report(at, false, Some(object));
                self.sets[at] = self.sets[at].map(|source| source.filter(|on| *on != object));
                results
            } else {
                self.events.push("closed");
                code(CODES.peer_closed)
            };
            let given = self.bench.drain(target, now);
            assert_eq!(given, Some(self.end(place, Some(results))));
            self.check();
        }
        assert_eq!(self.bench.drain(target, now), None);
        self.check();
    }

    /// A wait of the thread `at` on a notification or on its wait set.
    fn wait(&mut self, at: usize, wait: Wait, until: u64, now: u64) {
        let none = report(0, 0);
        let (on, ready) = match wait {
            Wait::Direct(object) => {
                let on = On::Handle(self.handles[at][object]);
                (on, bits(self.words[object]))
            }
            _ => (On::Set, self.report(at, self.has_call(), None)),
        };
        let given = self.bench.wait(self.parties[at], on, until, now);
        if until != 0 && until <= now {
            assert_eq!(given, Ok(WaitReturn::Results(Outcome::Timeout)));
        } else if ready != none {
            assert_eq!(given, at_once(ready));
            if let Wait::Direct(object) = wait {
                self.words[object] = 0;
            }
            self.events.push("at once");
        } else {
            assert_eq!(given, WAITS);
            self.pending.push(Pending { at, wait, until });
        }
        self.check();
    }

    /// A call of the thread `at` that queues, which ends the wait of the bound
    /// thread on its wait set with the endpoint.
    fn call(&mut self, at: usize, until: u64, now: u64) {
        let caller = (self.parties[at], self.handles[at][ENDPOINT]);
        let called = self.bench.call(caller, [at as u64, 0], until, None, now);
        assert_eq!(called, BLOCKED);
        let called = self.sets[0].contains(&Some(ENDPOINT));
        if let Some(place) = self.first(|pending| called && pending.at == 0) {
            self.events.push("called");
            let results = self.report(0, true, None);
            self.end(place, Some(results));
        }
        let wait = Wait::Call;
        self.pending.push(Pending { at, wait, until });
        self.check();
    }

    /// The receive of the first call by the bound thread, and its reply.
    fn serve(&mut self, now: u64) {
        let first = self.first(|pending| pending.wait == Wait::Call);
        let place = first.expect("a call");
        let server = (self.parties[0], self.handles[0][ENDPOINT]);
        let received = self.bench.receive(server, 0, [8, 9], now);
        let Ok(Returned::Results(Outcome::Success([reply, _, caller, ..]))) = received else {
            panic!("{received:?}");
        };
        assert_eq!(caller, self.pending[place].at as u64);
        assert!(self.bench.reply(server.0, reply, [now, 5], now).is_ok());
        self.end(place, Some([CODES.success, now, 5, 0, 0, 0]));
        self.check();
    }

    /// The kill of the thread `at`, and a new one in its slots, which has none of
    /// its registrations; the bench keeps the registers of the saved context.
    fn kill(&mut self, at: usize, now: u64) {
        let party = self.parties[at];
        self.bench.stage_kill(party, now);
        self.bench.end(true);
        if self.bench.current == Some(party.thread) {
            self.bench.current = None;
        }
        if let Some(place) = self.first(|pending| pending.at == at) {
            self.events.push("killed");
            self.end(place, None);
        }
        self.bench.teardown(party, now);
        self.bench.reap(party, now);
        let new = self.bench.party();
        assert_eq!(new.thread.slot, party.thread.slot);
        self.parties[at] = new;
        self.handles[at] = self.equip(at);
        if at < DIRECT {
            self.sets[at] = [None; 4];
        }
        self.check();
    }

    /// The registration of the object at the position, when the position is free
    /// and no other one has the object; the endpoint for its bound thread alone.
    fn register(&mut self, at: usize, position: usize, object: usize) {
        let held = self.sets[at][position].is_some() || self.sets[at].contains(&Some(object));
        if held || object == ENDPOINT && at != 0 {
            return;
        }
        let source = (self.parties[at], self.handles[at][object]);
        let added = self.bench.stage_add(source, position as u64);
        assert_eq!(added, Ok(()));
        self.bench.end(true);
        self.sets[at][position] = Some(object);
        self.check();
    }

    /// The operation of the thread `at`, when it does not wait: a registration or
    /// a wait of a wait-set waiter, of which the bound one serves a call that is
    /// queued most of the times; a wait of a direct waiter; and a call, less often.
    fn operate(&mut self, at: usize, draw: &mut Draw, now: u64) {
        let later = now + 1 + draw.below(30) as u64;
        let (until, object) = ([0, now, later, later][draw.below(4)], draw.below(3));
        if self.first(|pending| pending.at == at).is_some() {
            return;
        }
        if at >= CALLERS {
            if draw.below(5) == 0 {
                self.call(at, if until == now { 0 } else { until }, now);
            }
        } else if at >= DIRECT {
            self.wait(at, Wait::Direct(object % 2), until, now);
        } else if self.sets[at] == [None; 4] || draw.below(3) == 0 {
            self.register(at, draw.below(4), object);
        } else if at == 0 && self.has_call() && draw.below(5) != 0 {
            self.serve(now);
        } else {
            self.wait(at, Wait::Set, until, now);
        }
    }
}

/// Each event completes at most one wait, that of the first direct waiter or,
/// without one, of the wait set whose wait began first; no direct waiter is
/// blocked while the word is not 0; and no result changes once it is written.
/// Every run makes every event.
#[test]
fn each_event_has_a_single_winner() {
    for seed in SEEDS {
        let (mut world, mut draw, mut now) = (World::new(), Draw(seed), 1);
        for _ in 0..OPERATIONS {
            now += draw.below(3) as u64;
            world.expire(now);
            let at = draw.below(THREADS);
            match draw.below(40) {
                0..4 => world.signal(draw.below(2), 1 << draw.below(3), now),
                4 => world.drain(draw.below(2), now),
                5 if (1..CALLERS).contains(&at) => world.kill(at, now),
                _ => world.operate(at, &mut draw, now),
            }
        }
        let made = EVENTS.map(|event| world.events.iter().filter(|made| **made == event).count());
        assert!(!made.contains(&0), "{seed:#x}: {made:?} of {EVENTS:?}");
    }
}
