//! The frozen vectors of the waits: every line of
//! `verification/vectors/ipc-waits/waits.vectors` is read in the vector
//! notation of the specification of that component, its steps are made on the
//! code, and the output of the last is written in that notation and compared
//! with the expected output of the line. Each vector has a test of its own;
//! when `KREPI_VECTOR_RESULTS` names a directory, the outputs are written to
//! `ipc-waits/waits.results` below it, one line for each case in the order of
//! the vector file, for the comparison with the replay of the specification.
//!
//! Feature: krepi.kernel.waits
//!
//! The module `ipc` replays every vector of the file here, and the module
//! `waits` none: that module refers neither to this one nor to the scheduler,
//! and most of the vectors drive calls, receives, loans or the run queue beside
//! the waits. So the file has one replay, also for the vectors that need the
//! waits alone. What it reads and writes as the vectors of this module do is in
//! the module `results`.
//!
//! The expected outputs are the literals of the vector file; nothing here
//! computes them. An input that the notation does not allow gives `malformed`,
//! which no expected output is. Each line holds the whole test up to its case,
//! so each is run from a new fixture. The three vectors of a property are in
//! the module `orders`.
//!
//! The steps that are no entry stand for what a composer does: an expiry, a
//! kill, the drains before a release and the release, a call of `revoke` with
//! the settlements of its pending transition or the ends of the pauses of its
//! step, and the reap of a thread and its process, whose steps end pauses in the
//! same way. A step names the thread that makes it, also one that the scheduler
//! would not choose: the threads that the scheduler prefers block until that
//! thread runs, and are then ready again. A step by a thread that is neither
//! ready nor running fails the test.

use super::results::{
    self, VectorFile, all_registers, at_once, delivered, done, failed, fields, named, number,
    parsed, show, show_handle, vectors, whole,
};
use super::transitions::{NOTIFICATION, On, caller_of};
use super::*;
use crate::waits::{self, DrainTarget, SignalTarget, WaitKind, WaitReturn, WaitsError};
use std::format;
use std::string::ToString;

mod orders;

/// The vector file of the waits.
const VECTORS: VectorFile = VectorFile {
    file: "verification/vectors/ipc-waits/waits.vectors",
    results: "ipc-waits/waits.results",
    case,
};

/// The slots of the capability tables of the fixtures.
const TABLE: usize = 12;

/// The value of every general register of a saved context of the fixtures.
const SAVED: u64 = 5;

/// The time of a step whose notation has none. Every time of the file is in the
/// first period of the budgets, which is all that an entry reads of this one.
const UNTIMED: u64 = 0;

/// The names of the thread slots of the fixtures of numbered threads, the
/// root's first.
const THREADS: [&str; 5] = ["root", "T0", "T1", "T2", "T3"];

/// Their notifications, each with the thread slot of its owner.
const NOTIFICATIONS: [(&str, usize); 4] = [("N0", 1), ("N1", 2), ("N2", 3), ("N3", 4)];

/// Their endpoints, each with the thread slot of its owner, which it binds.
const ENDPOINTS: [(&str, usize); 4] = [("E0", 1), ("E1", 2), ("E2", 3), ("E3", 4)];

/// The caps of the classes in all fixtures but one.
const SHARES: [u64; 3] = [20, 50, 20];

/// The state from which a case starts.
struct Fixture {
    /// The names of the thread slots, the root's first.
    threads: &'static [&'static str],
    /// The names of the notifications from the slot 0, each with the thread
    /// slot of its owner.
    notifications: &'static [(&'static str, usize)],
    /// The same of the endpoints, each bound to the thread of its owner.
    endpoints: &'static [(&'static str, usize)],
    /// The class and the budget of each thread but the root's.
    budgets: Vec<(Class, u64)>,
    /// The caps of the classes.
    caps: [u64; 3],
    /// The time slice.
    slice: u64,
    /// The ceiling of the threads.
    ceiling: Class,
    /// The steps that install the capabilities.
    steps: String,
}

impl Fixture {
    /// The fixture of a name.
    fn of(name: &str) -> Option<Fixture> {
        use Class::{Background, Control, Interactive};
        let four = (Interactive, 4);
        // Each thread with its notification and its endpoint, and with a call to
        // the endpoint of the next thread, that of the first after the last.
        let ring = |n: usize| {
            let steps = (0..n).map(|i| {
                let next = (i + 1) % n;
                format!(
                    "install(T{i},0,N{i},3);install(T{i},1,E{i},2);\
                     install(T{i},3,E{next},5);derive(T{i},3@1,1,2,9)"
                )
            });
            steps.collect::<Vec<_>>().join(";")
        };
        Some(match name {
            "waits" => Fixture {
                threads: &THREADS,
                notifications: &NOTIFICATIONS,
                endpoints: &ENDPOINTS,
                budgets: std::vec![four; 4],
                caps: SHARES,
                slice: 10,
                ceiling: Interactive,
                steps: ring(4),
            },
            "transfer" => Fixture {
                steps: ring(4) + ";install(T0,6,2:3:1,15);derive(T0,3@1,1,7,17)",
                ..Fixture::of("waits")?
            },
            "budget" => Fixture {
                threads: &THREADS[..4],
                notifications: &NOTIFICATIONS[..3],
                endpoints: &ENDPOINTS[..3],
                budgets: std::vec![(Control, 20), (Background, 10), (Background, 10)],
                ceiling: Control,
                steps: ring(3),
                ..Fixture::of("waits")?
            },
            "notification" | "object" | "execution" | "model" => Fixture {
                threads: &["root", "T", "U"],
                notifications: &[("N", 2), ("N2", 2)],
                endpoints: &[("E", 2)],
                budgets: std::vec![(Interactive, 20); 2],
                steps: "install(T,0,N,3);install(T,1,E,1);install(U,0,N2,3);\
                        install(U,1,E,2);install(U,2,N,15)"
                    .to_string(),
                ..Fixture::of("waits")?
            },
            "dispatch" => Fixture {
                threads: &["root", "H", "Q"],
                notifications: &[("N", 2)],
                endpoints: &[],
                budgets: std::vec![(Interactive, 40); 2],
                caps: [5, 80, 5],
                slice: 20,
                ceiling: Interactive,
                steps: "install(H,0,N,2)".to_string(),
            },
            "abi-notification" => Fixture {
                threads: &["root", "R", "P"],
                notifications: &[("N", 2)],
                endpoints: &[],
                budgets: std::vec![four; 2],
                steps: "install(R,0,N,2);install(R,1,R,15);install(P,2,N,15)".to_string(),
                ..Fixture::of("waits")?
            },
            "abi-waits" => Fixture {
                threads: &THREADS[..4],
                notifications: &[("N", 3)],
                endpoints: &ENDPOINTS[..3],
                budgets: std::vec![four; 3],
                steps: "install(T0,0,N,2);install(T0,1,E0,2);install(T0,3,E1,5);\
                        derive(T0,3@1,1,2,77);install(T1,1,E1,2);install(T2,0,N,15)"
                    .to_string(),
                ..Fixture::of("waits")?
            },
            _ => return None,
        })
    }

    /// The bench of the fixture before its objects and its threads: the period
    /// 100 and the margin 10.
    fn bench(&self) -> Bench {
        let [control_cap, interactive_cap, background_cap] = self.caps;
        let mut context = Context::new(CODE, STACK);
        context.x = [SAVED; 31];
        Bench::of(Setup {
            slots: TABLE,
            budgets: ledger::Parameters {
                replenish_period: 100,
                control_cap,
                interactive_cap,
                background_cap,
                kernel_margin: 10,
            },
            slice: self.slice,
            ceiling: self.ceiling,
            context,
        })
    }
}

/// The kind of an object by the number of its pool.
fn kind_of(object: ObjectRef) -> ObjectKind {
    match object.pool {
        1 => ObjectKind::Process,
        2 => ObjectKind::Thread,
        3 => ObjectKind::Endpoint,
        _ => NOTIFICATION,
    }
}

/// Words joined by `,`, and `-` for none.
fn listed(words: Vec<String>) -> String {
    match words.is_empty() {
        true => "-".to_string(),
        false => words.join(","),
    }
}

/// The positions of a set of a report, whose bit $i$ stands for the position
/// $i$.
fn positions(set: u64) -> String {
    let held = (0..64).filter(|position| (set >> position) & 1 == 1);
    listed(held.map(|position| position.to_string()).collect())
}

/// Whether a step has ended a wait or a pause.
fn settled(ended: bool) -> String {
    match ended {
        true => "settled".to_string(),
        false => "none".to_string(),
    }
}

/// The status in the register `x0`: `ok` for success, the outcome, the error of
/// a refused delivery, or `none` before any result.
fn status(results: [u64; 6]) -> String {
    let names = [
        (CODES.success, "ok"),
        (CODES.timeout, "timeout"),
        (CODES.peer_closed, "peer-closed"),
        (CODES.revoked, "revoked"),
        (CODES.stale_reference, "err=StaleReference"),
        (CODES.loan_depth, "err=LoanDepth"),
        (SAVED, "none"),
    ];
    let name = names.iter().find(|(code, _)| *code == results[0]);
    name.expect("a status").1.to_string()
}

/// The result of a wait of the kind, a receive with the values of a call.
fn result(kind: WaitKind, results: [u64; 6]) -> String {
    let [code, first, second, ..] = results;
    if code != CODES.success {
        return status(results);
    }
    match kind {
        WaitKind::Notification => format!("ok bits={first}"),
        WaitKind::Call | WaitKind::Receive => format!("ok words=[{first}, {second}]"),
        WaitKind::WaitSet => {
            let (ready, removed) = (positions(first), positions(second));
            format!("ok ready={ready} removed={removed}")
        }
        WaitKind::None | WaitKind::Sleep => "ok".to_string(),
    }
}

/// The result of a receive.
fn received(results: [u64; 6]) -> String {
    match results[0] {
        code if code == CODES.success => delivered(results),
        _ => status(results),
    }
}

/// The output of an operation of a thread, with the form of its results.
fn returned(given: Operated, form: impl Fn([u64; 6]) -> String) -> String {
    match given {
        BLOCKED => "blocks".to_string(),
        given => at_once(given, form),
    }
}

/// The state of a case.
struct Replay {
    /// The bench, and the name and the party of each thread slot.
    ipc: results::Replay,
    /// The fixture.
    fixture: Fixture,
    /// The kind of the last wait of each thread slot that a completion ended,
    /// which gives its results their form.
    completed: Vec<WaitKind>,
    /// Whether the thread of each slot was killed.
    killed: Vec<bool>,
}

impl Replay {
    /// The fixture of a name. The process of the root takes the process slot 0,
    /// so each thread has the slot of its process.
    fn new(name: &str) -> Option<Replay> {
        let fixture = Fixture::of(name)?;
        let mut bench = fixture.bench();
        let (thread, process) = (bench.root, bench.process());
        bench.end(true);
        let mut parties = std::vec![Party { thread, process }];
        for (class, budget) in &fixture.budgets {
            parties.push(bench.party_of(*class, *budget));
        }
        for (_, owner) in fixture.notifications {
            bench.notification(parties[*owner]);
        }
        for (_, owner) in fixture.endpoints {
            bench.endpoint(parties[*owner]);
        }
        let mut replay = Replay {
            completed: std::vec![WaitKind::None; parties.len()],
            killed: std::vec![false; parties.len()],
            ipc: results::Replay {
                bench,
                names: fixture.threads,
                parties,
            },
            fixture,
        };
        for step in replay.fixture.steps.clone().split(';') {
            replay.step(step)?;
        }
        Some(replay)
    }

    /// An object: a name of the fixture, of the generation 1, or a reference.
    /// The name of a thread is its reference too.
    fn object(&self, text: &str) -> Option<ObjectRef> {
        let of = |pool, names: &[(&str, usize)]| {
            let slot = names.iter().position(|(name, _)| *name == text)? as u32;
            Some(ObjectRef {
                pool,
                slot,
                generation: 1,
            })
        };
        let object = of(4, self.fixture.notifications);
        let object = object.or_else(|| of(3, self.fixture.endpoints));
        object.or_else(|| self.ipc.thread(text))
    }

    /// The names of the threads of the slots.
    fn threads(&self, slots: &[u32]) -> String {
        let names = slots.iter().map(|slot| self.ipc.names[*slot as usize]);
        listed(names.map(|name| name.to_string()).collect())
    }

    /// The kind of the wait of a thread.
    fn kind(&self, thread: ObjectRef) -> WaitKind {
        let bench = &self.ipc.bench;
        bench.waits.waiting(&bench.w_copies, thread).kind
    }

    /// The pause of a thread.
    fn pause(&self, thread: ObjectRef) -> Option<EntryRef> {
        let bench = &self.ipc.bench;
        bench.waits.limits(&bench.w_copies, thread).1
    }

    /// Whether a thread waits or is paused.
    fn is_held(&self, thread: ObjectRef) -> bool {
        self.kind(thread) != WaitKind::None || self.pause(thread).is_some()
    }

    /// The slots of the threads that wait, each with the kind of its wait.
    fn waits(&self) -> Vec<(u32, WaitKind)> {
        let threads = self.ipc.parties.iter().map(|party| party.thread);
        let waits = threads.map(|thread| (thread.slot, self.kind(thread)));
        waits.filter(|(_, kind)| *kind != WaitKind::None).collect()
    }

    /// The result registers of the saved context of a thread. No completion
    /// writes another general register.
    fn registers(&self, party: Party) -> [u64; 6] {
        let context = &self.ipc.bench.contexts[party.thread.slot as usize];
        assert!(context.x[6..].iter().all(|x| *x == SAVED));
        core::array::from_fn(|x| context.x[x])
    }

    /// The notification that has the slot of `object`: the one that it names
    /// while it lives, and after its release the next one.
    fn standing(&self, object: ObjectRef) -> ObjectRef {
        let released = self.ipc.bench.table.resolve(object, NOTIFICATION).is_err();
        ObjectRef {
            generation: object.generation + released as u64,
            ..object
        }
    }

    /// Makes the thread of `party` the current one at `now`, unless it is
    /// already: the threads that the scheduler chooses before it block, and are
    /// ready again once it runs.
    fn run(&mut self, party: Party, now: u64) {
        let bench = &mut self.ipc.bench;
        let mut preferred = Vec::new();
        while bench.current != Some(party.thread) {
            if let Some(thread) = bench.current.take() {
                let (queues, ledger) = (&mut bench.queues, &mut bench.ledger);
                let (table, buffer) = (&bench.table, &mut bench.buffer);
                assert_eq!(scheduler::block(queues, ledger, table, buffer, now), Ok(()));
                bench.end(true);
                preferred.push(thread);
            }
            assert!(bench.next(now).is_some(), "{party:?} is not ready");
        }
        for thread in preferred {
            bench.wake(Some(thread), now);
            bench.end(true);
        }
    }

    /// Ends the write set of an entry that ended a wait or not, with the
    /// readiness of the thread that it gives.
    fn finish(
        &mut self,
        given: Result<Option<ObjectRef>, WaitsError>,
        now: u64,
        form: impl Fn(bool) -> String,
    ) -> String {
        let bench = &mut self.ipc.bench;
        bench.wake(given.ok().flatten(), now);
        bench.end(given.is_ok());
        given.map_or_else(
            |error| failed(IpcError::Waits(error)),
            |thread| form(thread.is_some()),
        )
    }

    /// `wait`, `wait_set_wait` or `sleep` by a thread, which runs first.
    fn wait(&mut self, x: &str, on: On, until: &str, now: &str) -> Option<String> {
        let (x, until, now) = (self.ipc.party(x)?, whole(until)?, whole(now)?);
        let kind = match on {
            On::Handle(_) => WaitKind::Notification,
            On::Set => WaitKind::WaitSet,
            On::Nothing => WaitKind::Sleep,
        };
        self.run(x, now);
        let given = self.ipc.bench.wait(x, on, until, now);
        let given = given.map_err(IpcError::Waits).map(|given| match given {
            WaitReturn::Results(outcome) => Returned::Results(outcome),
            WaitReturn::Blocked => Returned::Blocked,
        });
        Some(returned(given, |results| result(kind, results)))
    }

    /// `signal` through a handle of a thread, which runs first, or by the kernel
    /// through a reference.
    fn signal(&mut self, by: &str, target: &str, bits: &str, now: &str) -> Option<String> {
        let (bits, now) = (whole(bits)?, whole(now)?);
        let target = if by == "kernel" {
            SignalTarget::Reference(self.object(target)?)
        } else {
            let (x, handle) = (self.ipc.party(by)?, named(target)?);
            self.run(x, now);
            SignalTarget::Handle(caller_of(x), handle)
        };
        let bench = &mut self.ipc.bench;
        let (waits, copies, tables) = (&bench.waits, &mut bench.w_copies, &bench.tables);
        let (table, buffer) = (&mut bench.table, &mut bench.buffer);
        let given = waits::signal(waits, copies, tables, table, buffer, target, bits);
        Some(self.finish(given, now, |_| "ok".to_string()))
    }

    /// `complete`, with the readiness of the thread that it gives.
    fn complete(&mut self, x: &str, generation: &str, outcome: &str) -> Option<String> {
        let (thread, generation) = (self.ipc.thread(x)?, whole(generation)?);
        let outcome = match outcome.split_once(':') {
            None if outcome == "timeout" => Outcome::Timeout,
            None if outcome == "peer-closed" => Outcome::PeerClosed,
            Some(("bits", bits)) => Outcome::Success([whole(bits)?, 0, 0, 0, 0]),
            _ => return None,
        };
        let bench = &mut self.ipc.bench;
        let (waits, copies) = (&bench.waits, &mut bench.w_copies);
        let (table, buffer) = (&mut bench.table, &mut bench.buffer);
        let given = waits::complete(waits, copies, table, buffer, thread, generation, outcome);
        Some(self.finish(given, UNTIMED, settled))
    }

    /// `cancel` alone.
    fn cancel(&mut self, thread: ObjectRef) -> String {
        let held = self.is_held(thread);
        let bench = &mut self.ipc.bench;
        let (waits, copies) = (&bench.waits, &mut bench.w_copies);
        let (table, buffer) = (&mut bench.table, &mut bench.buffer);
        let given = waits::cancel(waits, copies, table, buffer, thread);
        bench.end(given.is_ok());
        match given {
            Ok(()) => settled(held && !self.is_held(thread)),
            Err(error) => failed(IpcError::Waits(error)),
        }
    }

    /// The part of a kill in the wait of a thread, `cancel` or for a call and a
    /// receive `settle`, with its removal from the scheduler; of a thread that
    /// was killed before, `cancel` alone.
    fn kill(&mut self, x: Party, now: u64) -> String {
        let (thread, held) = (x.thread, self.is_held(x.thread));
        if core::mem::replace(&mut self.killed[thread.slot as usize], true) {
            return self.cancel(thread);
        }
        let kind = self.kind(thread);
        let bench = &mut self.ipc.bench;
        if matches!(kind, WaitKind::Call | WaitKind::Receive) {
            assert_eq!(bench.kill(x, now), SETTLED);
        } else {
            bench.stage_kill(x, now);
            bench.end(true);
            bench.current = bench.current.filter(|current| *current != thread);
        }
        assert!(!self.is_held(thread));
        settled(held)
    }

    /// The release of an endpoint or of a notification after its drains, with
    /// the threads whose waits these ended.
    fn release(&mut self, object: ObjectRef, now: u64) -> Option<String> {
        let (kind, mut ended) = (kind_of(object), Vec::new());
        if let Err(error) = self.ipc.bench.table.resolve(object, kind) {
            return Some(failed(IpcError::Object(error)));
        }
        let mut target = DrainTarget::Notification(object);
        // Each step but the last ends the wait of a thread.
        let mut steps = 0..2 * PARTIES;
        while kind == ObjectKind::Endpoint && target == DrainTarget::Notification(object) {
            assert!(steps.next().is_some(), "a release without an end");
            let before = self.waits();
            match self.ipc.bench.drain_step(object, now) {
                Ok(DrainResult::Drained(bound)) => target = DrainTarget::Endpoint(object, bound),
                Ok(DrainResult::More) => {
                    let after = self.waits();
                    let done = before.iter().filter(|wait| !after.contains(wait));
                    ended.extend(done.map(|(slot, _)| *slot));
                }
                Err(error) => return Some(failed(error)),
            }
        }
        while let Some(thread) = self.ipc.bench.drain(target, now) {
            assert!(steps.next().is_some(), "a release without an end");
            ended.push(thread.slot);
        }
        self.ipc.bench.release(object, kind);
        Some(format!("settled={}", self.threads(&ended)))
    }

    /// The ends of the pauses that name a capability that the write set in
    /// progress removes, on the copies, with the readiness of their threads: the
    /// number of these capabilities and the slots of the threads. The order is
    /// that of the tables, as in the replay of the specification, with whose
    /// results these are compared. The contract and the dispatch have that of the
    /// removal; the model has no run queue, in which alone the two orders differ, so
    /// neither contradicts the other, and a host test of the dispatch holds the
    /// order of the removal.
    fn unpause(&mut self, now: u64) -> (usize, Vec<u32>) {
        let (bench, parties) = (&mut self.ipc.bench, &self.ipc.parties);
        let (mut removed, mut threads) = (0, Vec::new());
        for (process, slot) in (0..parties.len() * TABLE).map(|at| (at / TABLE, at % TABLE)) {
            let (thread, process, slot) = (parties[process].thread, process as u32, slot as u32);
            let before = bench.table.entry(process, slot).expect("a slot").words;
            let after = bench.buffer.entry(process, slot);
            // The deletion of a capability raises the generation of its slot.
            if after.is_none_or(|after| after.words[1] == before[1]) {
                continue;
            }
            let entry = EntryRef {
                process,
                epoch: before[2],
                slot: slot as u16,
                generation: before[1],
            };
            let (waits, copies) = (&bench.waits, &mut bench.w_copies);
            let (table, buffer) = (&mut bench.table, &mut bench.buffer);
            let given = waits::unpause(waits, copies, table, buffer, thread, entry);
            let given = given.expect("a live thread");
            bench.wake(given, now);
            removed += 1;
            threads.extend(given.map(|thread| thread.slot));
        }
        (removed, threads)
    }

    /// One call of `revoke` by a thread, which runs first, with the threads that
    /// its composer settles or makes ready: a call that marks the capability and
    /// removes none is the pending transition, after which each thread whose wait
    /// goes through the subtree is settled; a step ends in its write set the
    /// pauses that name a capability that it removes.
    fn revoke(&mut self, x: Party, handle: u64, now: u64) -> String {
        self.run(x, now);
        let bench = &mut self.ipc.bench;
        let (table, buffer) = (&bench.table, &mut bench.buffer);
        let revoked = (bench.tables).revoke(table, buffer, x.process, Handle(handle));
        let (removed, mut threads) = self.unpause(now);
        self.ipc.bench.end(revoked.is_ok());
        let word = match revoked {
            Ok(RevokeResult::Again) => "again",
            Ok(RevokeResult::Complete) => "complete",
            Err(error) => return failed(IpcError::Capability(error)),
        };
        if word == "again" && removed == 0 {
            let target = EntryRef {
                process: x.process.slot,
                epoch: x.process.generation,
                slot: handle as u16,
                generation: handle >> 16,
            };
            threads = self.settle_all(target, now);
        }
        format!("{word} threads={}", self.threads(&threads))
    }

    /// The settlement of each thread whose wait goes through the subtree of the
    /// target, in the order of the thread slots.
    fn settle_all(&mut self, target: EntryRef, now: u64) -> Vec<u32> {
        let bench = &mut self.ipc.bench;
        let mut threads = Vec::new();
        for thread in self.ipc.parties.iter().map(|party| party.thread) {
            let (waits, copies, tables) = (&bench.waits, &bench.w_copies, &bench.tables);
            let found = waits::revoked(waits, copies, tables, &mut bench.table, thread, target);
            let found = match found {
                Ok(Some(found)) => found,
                // No wait through the subtree, or a thread that was reaped.
                Ok(None) | Err(WaitsError::StaleReference) => continue,
                Err(error) => panic!("{error:?}"),
            };
            match waits.waiting(copies, thread).kind {
                WaitKind::Call | WaitKind::Receive => {
                    let outcome = SettleOutcome::Revoked(found.entry);
                    assert_eq!(bench.stage_settle(thread, outcome, now), SETTLED);
                }
                _ => {
                    let outcome = Outcome::Revoked(found.entry, found.positions);
                    let given = bench.stage_complete(thread, found.generation, outcome);
                    assert_eq!(given, None);
                }
            }
            bench.end(true);
            threads.push(thread.slot);
        }
        threads
    }

    /// A step of an entry of the waits or of this module, or of a composer.
    fn operation(&mut self, name: &str, arguments: &[&str]) -> Option<String> {
        Some(match (name, arguments) {
            ("wait", [x, handle, until, now]) => {
                self.wait(x, On::Handle(named(handle)?), until, now)?
            }
            ("sleep", [x, until, now]) => self.wait(x, On::Nothing, until, now)?,
            ("wait_set_wait", [x, until, now]) => self.wait(x, On::Set, until, now)?,
            ("signal", [by, target, bits, now]) => self.signal(by, target, bits, now)?,
            ("add_source", [x, position, handle]) => {
                let source = (self.ipc.party(x)?, named(handle)?);
                let added = self.ipc.bench.stage_add(source, whole(position)?);
                self.ipc.bench.end(added.is_ok());
                done(added)
            }
            ("complete", [x, generation, outcome]) => self.complete(x, generation, outcome)?,
            ("cancel", [x]) => self.cancel(self.ipc.thread(x)?),
            ("call", [x, handle, first, second, until, now, transfer @ ..]) => {
                let (caller, message) = (self.ipc.party(x)?, [whole(first)?, whole(second)?]);
                let caller = (caller, named(handle)?);
                let (until, now) = (whole(until)?, whole(now)?);
                let transfer = match transfer {
                    [] => None,
                    [source, rights, mode] => Some(Transfer {
                        source: named(source)?,
                        rights: whole(rights)?,
                        mode: match *mode {
                            "copy" => TransferMode::Copy,
                            "move" => TransferMode::Move,
                            _ => return None,
                        },
                    }),
                    _ => return None,
                };
                self.run(caller.0, now);
                self.ipc.serve(caller, SEND);
                let called = (self.ipc.bench).call(caller, message, until, transfer, now);
                returned(called, status)
            }
            ("receive", [x, handle, until, now]) => {
                let server = (self.ipc.party(x)?, named(handle)?);
                let (until, now) = (whole(until)?, whole(now)?);
                self.run(server.0, now);
                self.ipc.serve(server, RECEIVE);
                returned(self.ipc.bench.receive(server, until, [4, 5], now), received)
            }
            ("reply", [x, handle, first, second, now]) => {
                let (x, handle, now) = (self.ipc.party(x)?, named(handle)?, whole(now)?);
                let message = [whole(first)?, whole(second)?];
                self.run(x, now);
                returned(self.ipc.bench.reply(x, handle, message, now), status)
            }
            ("expire", [now]) => {
                let ended = self.ipc.bench.expire(whole(now)?);
                let ended: Vec<u32> = ended.iter().map(|thread| thread.slot).collect();
                format!("settled={}", self.threads(&ended))
            }
            ("kill", [x, now]) => self.kill(self.ipc.live(x)?, whole(now)?),
            ("release", [object, now]) => self.release(self.object(object)?, whole(now)?)?,
            ("revoke", [x, handle, now]) => {
                self.revoke(self.ipc.party(x)?, named(handle)?, whole(now)?)
            }
            _ => return None,
        })
    }

    /// A step of another component. `derive` and `send` are those of the vectors
    /// of this module, whose rights can have names too.
    fn other(&mut self, name: &str, arguments: &[&str]) -> Option<String> {
        let made = |object| format!("object={}", show(object));
        match (name, arguments) {
            ("run", [x, now]) => self.run(self.ipc.party(x)?, whole(now)?),
            ("stop", [now]) => {
                let (now, bench) = (whole(now)?, &mut self.ipc.bench);
                let (queues, ledger) = (&mut bench.queues, &mut bench.ledger);
                let (table, buffer) = (&bench.table, &mut bench.buffer);
                if bench.current.take().is_some() {
                    let stopped = scheduler::yield_now(queues, ledger, table, buffer, now);
                    assert_eq!(stopped, Ok(()));
                    bench.end(true);
                }
            }
            ("reap", [x, now]) if self.killed[self.ipc.slot_of(x)?] => {
                let (x, now) = (self.ipc.live(x)?, whole(now)?);
                let mut next = Some(0);
                while let Some(slot) = next {
                    (_, next) = self.ipc.bench.stage_teardown(x, slot, now);
                    self.unpause(now);
                    self.ipc.bench.end(true);
                }
                self.ipc.bench.reap(x, now);
            }
            ("respawn", [x]) if self.ipc.live(x).is_none() => {
                let slot = self.ipc.slot_of(x)?;
                let new = self.ipc.bench.party_of(Class::Interactive, 4);
                assert_eq!(new.thread.slot as usize, slot);
                // The creation of a thread writes its saved context.
                self.ipc.bench.contexts[slot].x = [SAVED; 31];
                (self.ipc.parties[slot], self.killed[slot]) = (new, false);
            }
            ("install", [x, slot, object, mask]) => {
                let (process, slot) = (self.ipc.party(x)?.process, number(slot, 16)?);
                let (object, mask) = (self.object(object)?, number(mask, 8)?);
                let handle = self.ipc.on_tables(|t, table, buffer| {
                    t.install(
                        table,
                        buffer,
                        process,
                        slot,
                        kind_of(object),
                        object,
                        mask,
                        0,
                    )
                });
                return handle.map(|handle| format!("handle={}", show_handle(handle.0)));
            }
            ("derive" | "send", _) => return self.ipc.other(name, arguments),
            ("lookup", [x, handle, object, mask]) => {
                let holder = (self.ipc.party(x)?, named(handle)?);
                let (kind, mask) = (kind_of(self.object(object)?), number(mask, 8)?);
                let found = (self.ipc.bench).lookup(holder, kind, Rights(mask as u8));
                return Some(done(found.map(|_| ()).map_err(IpcError::Capability)));
            }
            ("add_endpoint", [x]) => {
                return Some(made(self.ipc.bench.endpoint(self.ipc.live(x)?)));
            }
            ("add_notification", [x]) => {
                return Some(made(self.ipc.bench.notification(self.ipc.live(x)?)));
            }
            ("set_generation", [x, generation]) => {
                let (thread, generation) = (self.ipc.party(x)?.thread, whole(generation)?);
                self.ipc.bench.waits.set_generation(thread, generation);
            }
            _ => return None,
        }
        Some("ok".to_string())
    }

    /// A read of a test.
    fn read(&mut self, name: &str, arguments: &[&str]) -> Option<String> {
        if let ("word" | "queues", [object]) = (name, arguments) {
            let object = self.standing(self.object(object)?);
            let (word, [waiters, direct]) = self.ipc.bench.queues_of(object);
            return Some(match name {
                "word" => format!("word={word}"),
                _ => {
                    let (waiters, direct) = (self.threads(&waiters), self.threads(&direct));
                    format!("waiters={waiters} direct={direct}")
                }
            });
        }
        let (x, slot) = (
            self.ipc.party(arguments.first()?)?,
            self.ipc.slot_of(arguments[0])?,
        );
        if let ("register", [_, register]) = (name, arguments) {
            let register = number(register, 5)?;
            let value = self.ipc.bench.contexts[slot].x.get(register as usize)?;
            return Some(format!("x{register}={value}"));
        }
        let ([_], results) = (arguments, self.registers(x)) else {
            return None;
        };
        let bench = &self.ipc.bench;
        let account = bench.ledger.account(x.thread);
        Some(match name {
            "result" => result(self.completed[slot], results),
            "received" => received(results),
            "registers" if results[0] == SAVED => status(results),
            "registers" => all_registers(status(results), results),
            "record" => {
                let wait = bench.waits.waiting(&bench.w_copies, x.thread);
                let kind = match wait.kind {
                    WaitKind::None => "none",
                    WaitKind::Notification => "notification",
                    WaitKind::Call => "call",
                    WaitKind::Receive => "receive",
                    WaitKind::WaitSet => "wait-set",
                    WaitKind::Sleep => "sleep",
                };
                format!("kind={kind} generation={}", wait.generation)
            }
            "pause" => self.pause(x.thread).map_or("pause=none".to_string(), |e| {
                format!("pause={}:{}@{}", e.process, e.slot, e.generation)
            }),
            "state" => self.ipc.call_state(x),
            "scheduled" => self.ipc.run_state(x),
            "cpu" => {
                let ticks = ledger::cpu_time(&bench.ledger, &bench.table, x.thread);
                format!("cpu={}", ticks.ok()?)
            }
            "budget" => format!("spent={} remaining={}", account.spent.0, account.remaining),
            "class" => format!("class={:?}", account.effective).to_lowercase(),
            "source" => account.source.map_or("source=none".to_string(), |source| {
                let (owner, depth) = source;
                format!("source={} depth={depth}", self.threads(&[owner.slot]))
            }),
            _ => return None,
        })
    }

    /// The output of a step `<name>(<arguments>)`, or none for a malformed one.
    fn step(&mut self, text: &str) -> Option<String> {
        let (name, arguments) = parsed(text)?;
        let before = self.waits();
        let output = self.operation(name, &arguments);
        let output = output.or_else(|| self.other(name, &arguments));
        let output = output.or_else(|| self.read(name, &arguments));
        let after = self.waits();
        for wait in before.iter().filter(|wait| !after.contains(wait)) {
            // A kill ends the wait of its thread without a result.
            if !matches!(name, "kill" | "cancel") {
                self.completed[wait.0 as usize] = wait.1;
            }
        }
        output
    }
}

/// The output of a case, or none for a malformed input: of the last step of a
/// sequence, of an order of events or of every order of some actions.
fn case(input: &str) -> Option<String> {
    let mut replay = Replay::new(fields(input.split(' ').next()?, ["fixture"])?[0])?;
    if let Some([_, until, events]) = fields(input, ["fixture", "deadline", "events"]) {
        return orders::end_of(&mut replay, until, events);
    }
    if let Some([name, family, actions, check]) =
        fields(input, ["fixture", "family", "actions", "check"])
    {
        return orders::property(name, family, actions, check);
    }
    let [_, before, step] = fields(input, ["fixture", "do", "call"])?;
    for step in before.split(';').filter(|_| before != "-") {
        replay.step(step)?;
    }
    replay.step(step)
}

vectors! { VECTORS;
    waits_admission_2: "waits-admission-2", 8;
    waits_admission_3: "waits-admission-3", 7;
    waits_admission_4: "waits-admission-4", 3;
    waits_admission_5: "waits-admission-5", 9;
    waits_budgets_1: "waits-budgets-1", 10;
    waits_budgets_2: "waits-budgets-2", 17;
    waits_budgets_3: "waits-budgets-3", 33;
    waits_budgets_4: "waits-budgets-4", 18;
    waits_budgets_5: "waits-budgets-5", 8;
    waits_budgets_6: "waits-budgets-6", 9;
    waits_execution_1: "waits-execution-1", 10;
    waits_lifecycle_1: "waits-lifecycle-1", 28;
    waits_lifecycle_2: "waits-lifecycle-2", 21;
    waits_lifecycle_3: "waits-lifecycle-3", 8;
    waits_lifecycle_4: "waits-lifecycle-4", 7;
    waits_lifecycle_6: "waits-lifecycle-6", 6;
    waits_lifecycle_7: "waits-lifecycle-7", 12;
    waits_reuse_1: "waits-reuse-1", 14;
    waits_transfers_1: "waits-transfers-1", 38;
    waits_transfers_3: "waits-transfers-3", 52;
    waits_transfers_4: "waits-transfers-4", 13;
    waits_transfers_5: "waits-transfers-5", 6;
    notifications_1: "notifications-1", 9;
    notifications_2: "notifications-2", 4;
    notifications_3: "notifications-3", 7;
    notifications_4: "notifications-4", 7;
    notifications_6: "notifications-6", 16;
    notifications_7: "notifications-7", 9;
    notifications_8: "notifications-8", 5;
    notifications_9: "notifications-9", 9;
    notifications_10: "notifications-10", 13;
    notifications_11: "notifications-11", 5;
    notifications_12: "notifications-12", 13;
    notifications_cancellation_5: "notifications-cancellation-5", 8;
    notifications_cancellation_6: "notifications-cancellation-6", 48;
    notifications_cancellation_7: "notifications-cancellation-7", 8;
    notifications_quotas_2: "notifications-quotas-2", 2;
    notifications_quotas_6: "notifications-quotas-6", 15;
    objects_wait_contract_1: "objects-wait-contract-1", 11;
    objects_wait_contract_2: "objects-wait-contract-2", 16;
    objects_wait_contract_3: "objects-wait-contract-3", 4;
    execution_waits_1: "execution-waits-1", 28;
    execution_waits_4: "execution-waits-4", 14;
    execution_waits_5: "execution-waits-5", 6;
    execution_waits_7: "execution-waits-7", 13;
    abi_notification_1: "abi-notification-1", 6;
    abi_notification_2: "abi-notification-2", 6;
    abi_notification_4: "abi-notification-4", 6;
    abi_notification_7: "abi-notification-7", 3;
    abi_notification_8: "abi-notification-8", 6;
    abi_notification_cancellation_3: "abi-notification-cancellation-3", 10;
    abi_notification_cancellation_6: "abi-notification-cancellation-6", 13;
    abi_notification_quotas_2: "abi-notification-quotas-2", 3;
    abi_waits_4: "abi-waits-4", 10;
    abi_waits_5: "abi-waits-5", 7;
    abi_waits_7: "abi-waits-7", 11;
    verification_waits_1: "verification-waits-1", 2;
    verification_waits_2: "verification-waits-2", 2;
    verification_waits_3: "verification-waits-3", 6;
    verification_waits_5: "verification-waits-5", 6;
    verification_waits_6: "verification-waits-6", 29;
    objects_8: "objects-8", 5;
    objects_9: "objects-9", 43;
    objects_12: "objects-12", 18;
}

/// Every case of the vector file gives its expected output, in the order of
/// the file, and the outputs are written to the result file when
/// `KREPI_VECTOR_RESULTS` names a directory.
#[test]
fn results_of_the_frozen_vectors() {
    VECTORS.replay_all(FILE);
    assert_eq!(FILE.iter().map(|(_, cases)| cases).sum::<usize>(), 799);
}

/// An input that the notation does not allow gives `malformed`: an unknown
/// fixture, step, thread, object, outcome, mode, event, action or family, a
/// number or a handle out of its range, wrong arguments, a missing field or one
/// more, a read of a register beyond the last, and a step of another component
/// that fails.
#[test]
fn malformed_inputs_give_no_output() {
    for input in [
        "fixture=ipc do=- call=word(N)",
        "do=- call=word(N)",
        "fixture=model call=word(N)",
        "fixture=model do=- call=word(N) then=word(N)",
        "fixture=model do=- call=word",
        "fixture=model do=- call=word(N",
        "fixture=model do=- call=word(N0)",
        "fixture=waits do=- call=word(N)",
        "fixture=budget do=- call=word(N3)",
        "fixture=model do=- call=wake(T)",
        "fixture=model do=wake(T) call=word(N)",
        "fixture=model do=- call=result(T0)",
        "fixture=model do=- call=result(2:3:1)",
        "fixture=model do=- call=result(T,1)",
        "fixture=model do=- call=register(T,31)",
        "fixture=model do=- call=wait(T,0@1,0)",
        "fixture=model do=- call=wait(T,65536@1,0,1)",
        "fixture=model do=- call=wait(T,0@1,18446744073709551616,1)",
        "fixture=model do=- call=signal(kernel,M,1,1)",
        "fixture=model do=- call=signal(T,N,1,1)",
        "fixture=model do=- call=complete(T,1,revoked)",
        "fixture=model do=- call=complete(T,1,bits:-1)",
        "fixture=model do=- call=call(T,1@1,0,0,0,1,0@1)",
        "fixture=model do=- call=call(T,1@1,0,0,0,1,0@1,1,lend)",
        "fixture=model do=- call=install(T,0,N,1)",
        "fixture=model do=- call=install(T,3,N,256)",
        "fixture=model do=- call=derive(T,0@1,1,12,0)",
        "fixture=model do=- call=reap(T,1)",
        "fixture=model do=- call=respawn(T)",
        "fixture=model do=kill(U,1);release(E,1);release(N,1);release(N2,1);reap(U,1) call=cpu(U)",
        "fixture=model deadline=0 events=signal,wake",
        "fixture=model deadline=never events=signal",
        "fixture=waits deadline=0 events=signal",
        "fixture=model family=join actions=charge,block check=property",
        "fixture=model family=call actions=charge,wake check=property",
        "fixture=model family=call actions=charge,block check=outcomes",
        "fixture=waits family=call actions=charge,block check=property",
    ] {
        assert_eq!(VECTORS.output(input), "malformed", "{input}");
    }
}

/// Steps and outputs of the notation that no case of the file has: a wait on a
/// wait set that returns at once, and the ends of one that blocks by a signal, by
/// the release of a source and by a revocation; the queues of a notification with
/// both kinds of waiters; two waits that one expiry, one release and one
/// revocation end, in their order; two pauses that one step of a revocation ends,
/// or the reap of the thread that revoked; the registers before a result, and
/// those of a new thread; a result after the kill in a later wait; the thread of
/// a signal, which runs; and a stop without a dispatch.
#[test]
fn steps_that_no_case_makes_give_the_outputs_of_the_notation() {
    let one = "fixture=model do=add_source(T,2,0@1)";
    let set = "fixture=model do=add_source(T,2,0@1);wait_set_wait(T,10,1)";
    let bound = "fixture=waits do=add_source(T1,3,1@1);wait_set_wait(T1,0,1)";
    let sent = "fixture=abi-waits do=send(T2,0@1,2,T0,8);send(T2,0@1,2,T1,8)";
    let waits = "add_source(T0,1,8@1);wait(T1,8@1,0,1);wait_set_wait(T0,0,1)";
    let revoked = &format!("{waits};revoke(T2,0@1,2)");
    let reaped = &format!("{revoked};kill(T2,3);release(N,3);release(E2,3);reap(T2,3)");
    let others = "sleep(T0,4,1);wait(T2,0@1,3,1)";
    let bits = "fixture=model do=wait(T,0@1,10,1);signal(kernel,N,8,2)";
    let killed = "add_source(T,2,0@1);wait_set_wait(T,10,3);kill(T,4)";
    let new = &format!("{killed};reap(T,4);respawn(T)");
    for [first, then, step, expected] in [
        [
            one,
            "signal(U,2@1,1,1)",
            "wait_set_wait(T,10,1)",
            "ok ready=2 removed=-",
        ],
        [
            set,
            "signal(U,2@1,1,2)",
            "result(T)",
            "ok ready=2 removed=-",
        ],
        [set, "release(N,2)", "result(T)", "ok ready=- removed=2"],
        [bound, "record(T1)", "registers(T1)", "none"],
        [bound, "record(T1)", "stop(1)", "ok"],
        [bound, others, "expire(4)", "settled=T2,T0"],
        [bound, "record(T1)", "release(E1,2)", "settled=T1"],
        [bound, "release(E1,2)", "result(T1)", "ok ready=- removed=3"],
        [sent, waits, "queues(N)", "waiters=T1,T0 direct=T1"],
        [sent, waits, "release(N,2)", "settled=T1,T0"],
        [sent, waits, "revoke(T2,0@1,2)", "again threads=T0,T1"],
        [sent, revoked, "result(T0)", "ok ready=- removed=1"],
        [sent, revoked, "revoke(T2,0@1,2)", "complete threads=T0,T1"],
        [sent, reaped, "pause(T0)", "pause=none"],
        [sent, reaped, "scheduled(T1)", "ready"],
        [bits, killed, "result(T)", "ok bits=8"],
        [bits, new, "registers(T)", "none"],
        [one, "signal(T,0@1,1,1)", "scheduled(T)", "running"],
    ] {
        let input = format!("{first};{then} call={step}");
        assert_eq!(VECTORS.output(&input), expected, "{input}");
    }
}
