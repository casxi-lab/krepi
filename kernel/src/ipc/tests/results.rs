//! The frozen vectors of the component: every line of
//! `verification/vectors/ipc-waits/ipc.vectors` is read in the vector notation
//! of the specification, its steps are made on the code, and the output of the
//! last is written in that notation and compared with the expected output of
//! the line. Each vector has a test of its own; when `KREPI_VECTOR_RESULTS`
//! names a directory, the outputs are written to `ipc-waits/ipc.results` below
//! it, one line for each case in the order of the vector file, for the
//! comparison with the replay of the specification.
//!
//! Feature: krepi.kernel.ipc
//!
//! The expected outputs are the literals of the vector file; nothing here
//! computes them. An input that the notation does not allow gives `malformed`,
//! which no expected output is. Each line holds the whole test up to its case,
//! so each is run from a new fixture. The replay of the vectors of the waits, in
//! the module `waits_results`, shares the parts of this one that it can name.
//!
//! Two steps stand for what a composer does. A reap first ends the wait of the
//! thread as its kill does and takes the thread out of the scheduler. A
//! revocation, once it is complete, makes the threads ready whose pause names
//! an entry that is gone, without `waits::unpause` and with the pause left in
//! the record. A step by a thread that is neither ready nor running fails the
//! test.

use super::*;
use crate::waits::WaitKind;
use std::format;
use std::string::ToString;

/// The vector file of the component.
const VECTORS: VectorFile = VectorFile {
    file: "verification/vectors/ipc-waits/ipc.vectors",
    results: "ipc-waits/ipc.results",
    case,
};

/// The slots of the capability tables of the fixtures.
const TABLE: usize = 12;

/// The names of the threads of the fixture `ipc`, from the thread slot 0, and
/// the steps that install its capabilities.
const IPC: ([&str; 6], &str) = (
    ["R", "A", "B", "S", "D", "O"],
    "install(A,0,E,endpoint,send+grant);install(B,0,E,endpoint,send+grant);\
     install(D,0,E,endpoint,send+grant);install(S,0,E,endpoint,receive)",
);

/// The names and the steps of the fixture `abi`.
const ABI: ([&str; 5], &str) = (
    ["R", "C", "S", "N", "X"],
    "install(S,4,E,endpoint,all);install(S,0,E,endpoint,receive);\
     derive(S,4@1,send+grant+revoke,5,9833440827789222417);\
     move(S,5@1,send+grant+revoke,C,0)",
);

/// A number in decimal digits below `2^bits`.
pub(super) fn number(text: &str, bits: u32) -> Option<u64> {
    if text.is_empty() || !text.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let value: u128 = text.parse().ok()?;
    (value < 1u128 << bits).then_some(value as u64)
}

/// A number of 64 bits.
pub(super) fn whole(text: &str) -> Option<u64> {
    number(text, 64)
}

/// A reference `<pool>:<slot>:<generation>`.
pub(super) fn object(text: &str) -> Option<ObjectRef> {
    let parts: Vec<&str> = text.split(':').collect();
    let [pool, slot, generation] = parts[..] else {
        return None;
    };
    Some(ObjectRef {
        pool: whole(pool)?,
        slot: number(slot, 32)? as u32,
        generation: whole(generation)?,
    })
}

/// An endpoint: `E`, the one of the fixture, or a reference.
fn endpoint(text: &str) -> Option<ObjectRef> {
    object(if text == "E" { "3:0:1" } else { text })
}

/// A handle `<slot>@<generation>`.
pub(super) fn named(text: &str) -> Option<u64> {
    let (slot, generation) = text.split_once('@')?;
    Some(handle(number(slot, 16)?, number(generation, 48)?))
}

/// A mask: `all`, the rights of an endpoint or a thread, a decimal value, or
/// names of rights of an endpoint joined by `+`.
fn rights(text: &str) -> Option<u64> {
    let right = |name| match name {
        "send" => Some(1),
        "receive" => Some(2),
        "grant" => Some(4),
        "revoke" => Some(8),
        _ => None,
    };
    if text == "all" {
        return Some(15);
    }
    whole(text).or_else(|| {
        text.split('+')
            .try_fold(0, |mask, name| Some(mask | right(name)?))
    })
}

/// A reference in the notation.
pub(super) fn show(object: ObjectRef) -> String {
    format!("{}:{}:{}", object.pool, object.slot, object.generation)
}

/// A handle in the notation, 0 as `0`.
pub(super) fn show_handle(handle: u64) -> String {
    match handle {
        0 => "0".to_string(),
        _ => format!("{}@{}", handle % 65_536, handle / 65_536),
    }
}

/// The error of an entry. The two generations that can be exhausted, of a
/// table slot and of a wait, have one name.
pub(super) fn failed(error: IpcError) -> String {
    match error {
        IpcError::SlotGenerationExhausted | IpcError::WaitGenerationExhausted => {
            "err=GenerationExhausted".to_string()
        }
        IpcError::Object(error) => format!("err={error:?}"),
        IpcError::Capability(error) => format!("err={error:?}"),
        IpcError::Waits(error) => format!("err={error:?}"),
        error => format!("err={error:?}"),
    }
}

/// The status in the register `x0`: `ok` for success, the outcome, the error
/// of a refused delivery, or `none` before any result.
fn status(results: [u64; 6]) -> String {
    let names = [
        (CODES.success, "ok"),
        (CODES.timeout, "Timeout"),
        (CODES.peer_closed, "PeerClosed"),
        (CODES.revoked, "Revoked"),
        (CODES.stale_reference, "err=StaleReference"),
        (CODES.loan_depth, "err=LoanDepth"),
        (UNTOUCHED, "none"),
    ];
    let name = names.iter().find(|(code, _)| *code == results[0]);
    name.expect("a status").1.to_string()
}

/// The result of a call.
fn answered(results: [u64; 6]) -> String {
    match results[0] {
        code if code == CODES.success => format!("reply [{}, {}]", results[1], results[2]),
        _ => status(results),
    }
}

/// The result of a receive.
fn received(results: [u64; 6]) -> String {
    match results[0] {
        code if code == CODES.success => delivered(results),
        _ => status(results),
    }
}

/// The result of a receive that gets a call.
pub(super) fn delivered(results: [u64; 6]) -> String {
    let [_, reply, badge, first, second, transfer] = results;
    let (reply, transfer) = (show_handle(reply), show_handle(transfer));
    format!("ok reply={reply} badge={badge} words=[{first}, {second}] transfer={transfer}")
}

/// All result registers, with the status as it is given.
pub(super) fn all_registers(status: String, results: [u64; 6]) -> String {
    let [_, x1, x2, x3, x4, x5] = results;
    format!("x0={status} x1={x1} x2={x2} x3={x3} x4={x4} x5={x5}")
}

/// The output of a call, a receive or a reply that does not block, with the
/// form of its results.
pub(super) fn at_once(result: Operated, form: impl Fn([u64; 6]) -> String) -> String {
    match result {
        Ok(Returned::Results(Outcome::Success(v))) => {
            form([CODES.success, v[0], v[1], v[2], v[3], v[4]])
        }
        Ok(Returned::Results(Outcome::Timeout)) => form(code(CODES.timeout)),
        Ok(Returned::Results(Outcome::PeerClosed)) => form(code(CODES.peer_closed)),
        Ok(returned) => panic!("{returned:?}"),
        Err(error) => failed(error),
    }
}

/// The output of `settle` and `reply_deleted`.
fn settled(result: Settled) -> String {
    match result {
        Ok(SettleResult::Settled) => "settled".to_string(),
        Ok(SettleResult::None) => "none".to_string(),
        Err(error) => failed(error),
    }
}

/// The output of an entry without results.
pub(super) fn done(result: Result<(), IpcError>) -> String {
    result.map_or_else(failed, |()| "ok".to_string())
}

/// The state of a case: the bench, and the name and the party of each thread
/// slot of the fixture, the root's first.
pub(super) struct Replay {
    /// The bench.
    pub(super) bench: Bench,
    /// The names.
    pub(super) names: &'static [&'static str],
    /// The parties. One that was reaped stays until its slots are taken again.
    pub(super) parties: Vec<Party>,
}

impl Replay {
    /// The fixture of a name. The process of the root takes the process slot
    /// 0, so each thread has the slot of its process.
    fn new(fixture: &str) -> Option<Replay> {
        let (names, steps, owner, bound) = match fixture {
            "ipc" => (&IPC.0[..], IPC.1, 5, 3),
            "abi" => (&ABI.0[..], ABI.1, 2, 2),
            _ => return None,
        };
        let mut bench = Bench::with_slots(TABLE);
        let (thread, process) = (bench.root, bench.process());
        bench.end(true);
        let mut parties = std::vec![Party { thread, process }];
        parties.extend(names[1..].iter().map(|_| bench.party()));
        bench.endpoint_of(parties[owner], parties[bound]);
        let mut replay = Replay {
            bench,
            names,
            parties,
        };
        for step in steps.split(';') {
            replay.step(step)?;
        }
        Some(replay)
    }

    /// The thread slot of a name of the fixture or of a reference.
    pub(super) fn slot_of(&self, text: &str) -> Option<usize> {
        let slot = self.names.iter().position(|name| *name == text);
        let slot = slot.or_else(|| Some(object(text)?.slot as usize))?;
        (slot < self.parties.len()).then_some(slot)
    }

    /// The party of a thread.
    pub(super) fn party(&self, text: &str) -> Option<Party> {
        Some(self.parties[self.slot_of(text)?])
    }

    /// The party of a thread that lives.
    pub(super) fn live(&self, text: &str) -> Option<Party> {
        let party = self.party(text)?;
        let resolved = self.bench.table.resolve(party.thread, ObjectKind::Thread);
        resolved.ok().map(|_| party)
    }

    /// A thread: the reference of a name, or a reference as it is.
    pub(super) fn thread(&self, text: &str) -> Option<ObjectRef> {
        object(text).or_else(|| Some(self.party(text)?.thread))
    }

    /// The words of the state, of the generation and of the badge of a slot of
    /// the table of `party`, empty at the generation 1 for an entry of an
    /// earlier process.
    fn entry(&self, party: Party, slot: u64) -> Option<[u64; 3]> {
        let entry = self.bench.table.entry(party.process.slot, slot as u32)?;
        let words = entry.words;
        let own = words[2] == party.process.generation;
        Some(if own {
            [words[0], words[1], words[7]]
        } else {
            [0, 1, 0]
        })
    }

    /// The reply record of a thread.
    fn record(&self, party: Party) -> Reply {
        copies::reply_of(&self.bench.ipc, &self.bench.copies, party.thread)
    }

    /// Whether the thread runs, is ready or is blocked.
    pub(super) fn run_state(&mut self, party: Party) -> String {
        let state = if self.bench.current == Some(party.thread) {
            "running"
        } else if self.bench.is_ready(party) {
            "ready"
        } else {
            "blocked"
        };
        state.to_string()
    }

    /// The state of the call of a thread.
    pub(super) fn call_state(&self, party: Party) -> String {
        let state = match self.record(party).call {
            CallState::None => "none",
            CallState::Queued => "queued",
            CallState::Delivered => "delivered",
        };
        state.to_string()
    }

    /// Passes the endpoint of the operation that follows as served while its
    /// bound thread lives, and as served when the lookup fails.
    pub(super) fn serve(&mut self, holder: Holder, right: Rights) {
        let bench = &mut self.bench;
        let found = bench.lookup(holder, ObjectKind::Endpoint, right);
        bench.served = found.map_or(true, |found| {
            let target = copies::endpoint_of(&bench.ipc, &bench.copies, found.object);
            let bound = bench.table.resolve(target.bound, ObjectKind::Thread);
            bound.is_ok()
        });
    }

    /// An entry of the capabilities component in a write set of its own, none
    /// when it fails.
    pub(super) fn on_tables<T>(
        &mut self,
        entry: impl FnOnce(&mut Tables, &ObjectTable<'_>, &mut WriteSet) -> Result<T, CapabilityError>,
    ) -> Option<T> {
        let bench = &mut self.bench;
        let result = entry(&mut bench.tables, &bench.table, &mut bench.buffer);
        bench.end(result.is_ok());
        result.ok()
    }

    /// The handle of a child of a capability of `party` in the slot of its
    /// table.
    fn derive(
        &mut self,
        party: Party,
        source: u64,
        mask: u64,
        slot: u64,
        badge: u64,
    ) -> Option<u64> {
        let (process, source) = (party.process, Handle(source));
        let child = self.on_tables(|t, table, buffer| {
            t.derive(table, buffer, process, source, mask, slot, badge)
        });
        child.map(|handle| handle.0)
    }

    /// The handle `<handle>~<badge>` of a capability with SEND and the badge,
    /// derived into the lowest empty slot from the slot 5 on, or a handle.
    fn through(&mut self, party: Party, text: &str) -> Option<u64> {
        let Some((source, badge)) = text.split_once('~') else {
            return named(text);
        };
        let empty = |slot: &u64| self.entry(party, *slot).is_some_and(|words| words[0] == 0);
        let slot = (5..TABLE as u64).find(empty)?;
        self.derive(party, named(source)?, SEND.0 as u64, slot, whole(badge)?)
    }

    /// A step of this component.
    fn operation(&mut self, name: &str, arguments: &[&str]) -> Option<String> {
        Some(match (name, arguments) {
            ("call", [x, through, first, second, deadline, now]) => {
                let (x, message) = (self.party(x)?, [whole(first)?, whole(second)?]);
                let (deadline, now) = (whole(deadline)?, whole(now)?);
                let caller = (x, self.through(x, through)?);
                self.serve(caller, SEND);
                match self.bench.call(caller, message, deadline, None, now) {
                    BLOCKED => self.call_state(x),
                    result => at_once(result, status),
                }
            }
            ("receive", [x, through, deadline, now, slots @ ..]) => {
                let slots = match slots {
                    [] => [1, 2],
                    [reply, transfer] => [whole(reply)?, whole(transfer)?],
                    _ => return None,
                };
                let server = (self.party(x)?, named(through)?);
                let (deadline, now) = (whole(deadline)?, whole(now)?);
                self.serve(server, RECEIVE);
                match self.bench.receive(server, deadline, slots, now) {
                    BLOCKED => "blocked".to_string(),
                    result => at_once(result, received),
                }
            }
            ("reply", [x, reply, first, second, now]) => {
                let (x, reply, now) = (self.party(x)?, named(reply)?, whole(now)?);
                let message = [whole(first)?, whole(second)?];
                at_once(self.bench.reply(x, reply, message, now), status)
            }
            ("settle", [x, outcome, now]) => {
                let outcome = match outcome.split_once(':') {
                    None if *outcome == "timeout" => TIMEOUT,
                    None if *outcome == "cancelled" => SettleOutcome::Cancelled,
                    Some(("revoked", entry)) => {
                        let (process, entry) = (self.party(x)?.process, named(entry)?);
                        SettleOutcome::Revoked(EntryRef {
                            process: process.slot,
                            epoch: process.generation,
                            slot: entry as u16,
                            generation: entry >> 16,
                        })
                    }
                    _ => return None,
                };
                settled(self.bench.settle(self.thread(x)?, outcome, whole(now)?))
            }
            ("reply_deleted", [x, generation, now]) => {
                let (caller, generation) = (self.thread(x)?, whole(generation)?);
                settled(self.bench.reply_deleted(caller, generation, whole(now)?))
            }
            ("drain_step" | "drain", [e, now]) => {
                let (endpoint, now) = (endpoint(e)?, whole(now)?);
                let mut result = self.bench.drain_step(endpoint, now);
                // A thread waits once at most, so a longer drain does not end.
                for _ in 0..PARTIES {
                    if name == "drain" && result == Ok(DrainResult::More) {
                        result = self.bench.drain_step(endpoint, now);
                    }
                }
                match result {
                    Ok(DrainResult::More) => "more".to_string(),
                    Ok(DrainResult::Drained(bound)) => format!("drained bound={}", show(bound)),
                    Err(error) => failed(error),
                }
            }
            ("init_endpoint", [e, x]) => {
                let (endpoint, thread) = (endpoint(e)?, self.thread(x)?);
                let bench = &mut self.bench;
                let (copies, table) = (&mut bench.copies, &mut bench.table);
                let created = init_endpoint(copies, table, &mut bench.buffer, endpoint, thread);
                bench.end(created.is_ok());
                done(created)
            }
            ("check_receiver", [e, x]) => {
                done((self.bench).check_receiver(endpoint(e)?, self.thread(x)?))
            }
            ("has_call", [e]) => {
                let called = self.bench.has_call(endpoint(e)?);
                called.map_or_else(failed, |called| format!("has_call={called}"))
            }
            _ => return None,
        })
    }

    /// A read of a test.
    fn read(&mut self, name: &str, arguments: &[&str]) -> Option<String> {
        if let ("idle", [e]) = (name, arguments) {
            return Some(self.waited(endpoint(e)?).to_string());
        }
        let (party, slot) = match arguments {
            [x] => (self.party(x)?, None),
            [x, slot] => (self.party(x)?, Some(number(slot, 16)?)),
            _ => return None,
        };
        if let Some(slot) = slot {
            let words = self.entry(party, slot)?;
            let states = [
                "empty",
                "usable",
                "reserved_copy",
                "reserved_move",
                "retired",
            ];
            let (state, generation) = (states[words[0] as usize], words[1]);
            return match name {
                "slot" => Some(format!("state={state} generation={generation}")),
                "badge" => Some(format!("badge={}", words[2])),
                _ => None,
            };
        }
        let none = |field| format!("{field}=none");
        let results = self.bench.registers(party);
        let (waits, copies) = (&self.bench.waits, &self.bench.w_copies);
        let (deadline, pause) = waits.limits(copies, party.thread);
        Some(match name {
            "result" => answered(results),
            "received" => received(results),
            "registers" if results == NO_RESULT => status(results),
            "registers" => all_registers(status(results), results),
            "state" => self.call_state(party),
            "run" => self.run_state(party),
            "serving" => self.record(party).serving.map_or(none(name), |slot| {
                format!("serving={}", show(self.parties[slot as usize].thread))
            }),
            "source" => {
                let source = self.bench.ledger.account(party.thread).source;
                source.map_or(none(name), |(owner, depth)| {
                    format!("source={} depth={depth}", show(owner))
                })
            }
            "generation" => format!("generation={}", self.record(party).generation),
            "deadline" => format!("deadline={deadline}"),
            "pause" => pause.map_or(none(name), |entry| {
                format!("pause={}@{}", entry.slot, entry.generation)
            }),
            _ => return None,
        })
    }

    /// `idle` for an endpoint on which no thread waits, in a receive or in a
    /// queued or delivered call, and `busy` for another.
    fn waited(&self, endpoint: ObjectRef) -> &'static str {
        let bench = &self.bench;
        let record = copies::endpoint_of(&bench.ipc, &bench.copies, endpoint);
        let waits = self.parties.iter().any(|party| {
            let wait = bench.waits.waiting(&bench.w_copies, party.thread);
            wait.kind != WaitKind::None && wait.source == Some(endpoint)
        });
        match (waits, record.first, record.receiver) {
            (false, None, None) => "idle",
            _ => "busy",
        }
    }

    /// A step of another component.
    pub(super) fn other(&mut self, name: &str, arguments: &[&str]) -> Option<String> {
        let made = |handle: u64| format!("handle={}", show_handle(handle));
        match (name, arguments) {
            ("add", [owner, bound, callers]) => {
                let (holder, thread) = (self.live(owner)?, self.live(bound)?);
                let object = show(self.bench.endpoint_of(holder, thread));
                self.step(&format!("install({bound},3,{object},endpoint,receive)"))?;
                for caller in callers.split('+').filter(|caller| *caller != "-") {
                    self.step(&format!("install({caller},4,{object},endpoint,send+grant)"))?;
                }
                return Some(format!("object={object}"));
            }
            ("release", [e]) => {
                let (endpoint, kind) = (endpoint(e)?, ObjectKind::Endpoint);
                self.bench.table.resolve(endpoint, kind).ok()?;
                self.bench.release(endpoint, kind);
            }
            ("reap", [x, now]) => {
                let (x, now) = (self.live(x)?, whole(now)?);
                self.bench.kill(x, now).ok()?;
                self.bench.teardown(x, now);
                self.bench.reap(x, now);
            }
            ("respawn", [x]) if self.live(x).is_none() => {
                let slot = self.slot_of(x)?;
                self.parties[slot] = self.bench.party();
                assert_eq!(self.parties[slot].thread.slot as usize, slot);
            }
            ("install", [x, slot, object, kind, mask]) => {
                let (process, slot) = (self.party(x)?.process, number(slot, 16)?);
                let (object, mask) = (endpoint(object)?, rights(mask)?);
                let kind = match *kind {
                    "endpoint" => ObjectKind::Endpoint,
                    "thread" => ObjectKind::Thread,
                    _ => return None,
                };
                let handle = self.on_tables(|t, table, buffer| {
                    t.install(table, buffer, process, slot, kind, object, mask, 0)
                });
                return handle.map(|handle| made(handle.0));
            }
            ("derive", [x, source, mask, slot, badge @ ..]) => {
                let badge = match badge {
                    [] => 0,
                    [badge] => whole(badge)?,
                    _ => return None,
                };
                let (x, source, slot) = (self.party(x)?, named(source)?, whole(slot)?);
                return self.derive(x, source, rights(mask)?, slot, badge).map(made);
            }
            ("send" | "move", [x, source, mask, y, slot]) => {
                let (from, to) = (self.party(x)?.process, self.party(y)?.process);
                let (source, slot) = (Handle(named(source)?), number(slot, 16)?);
                let (mask, mode) = match name {
                    "send" => (rights(mask)?, TransferMode::Copy),
                    _ => (rights(mask)?, TransferMode::Move),
                };
                let reserved = self.on_tables(|t, table, buffer| {
                    t.reserve(table, buffer, from, source, mask, mode, to, slot)
                })?;
                let handle = self.on_tables(|t, table, buffer| t.commit(table, buffer, reserved));
                return handle.map(|handle| made(handle.0));
            }
            ("close", [x, capability]) => {
                let (process, handle) = (self.party(x)?.process, Handle(named(capability)?));
                self.on_tables(|t, table, buffer| t.close(table, buffer, process, handle))?;
            }
            ("revoke", [x, capability]) => {
                let (process, handle) = (self.party(x)?.process, Handle(named(capability)?));
                let mut result = RevokeResult::Again;
                while result == RevokeResult::Again {
                    result = self
                        .on_tables(|t, table, buffer| t.revoke(table, buffer, process, handle))?;
                }
                self.resume();
            }
            ("reply_generation", [x, generation]) => {
                let thread = self.party(x)?.thread;
                self.bench.set_replies(thread, whole(generation)?);
            }
            _ => return None,
        }
        Some("ok".to_string())
    }

    /// Makes each thread ready whose pause names an entry that is gone.
    fn resume(&mut self) {
        for party in self.parties.clone() {
            let (_, pause) = (self.bench.waits).limits(&self.bench.w_copies, party.thread);
            let Some(pause) = pause else {
                continue;
            };
            let words = self.entry(party, pause.slot as u64);
            if words.is_some_and(|words| words[0] == 1 && words[1] == pause.generation) {
                continue;
            }
            let bench = &mut self.bench;
            let (queues, ledger) = (&mut bench.queues, &bench.ledger);
            let (table, buffer) = (&bench.table, &mut bench.buffer);
            let ready = scheduler::enqueue(queues, ledger, table, buffer, party.thread, 0);
            bench.end(true);
            ready.expect("a blocked thread");
        }
    }

    /// The output of a step `<name>(<arguments>)`, or none for a malformed one.
    fn step(&mut self, text: &str) -> Option<String> {
        let (name, arguments) = parsed(text)?;
        let output = self.operation(name, &arguments);
        let output = output.or_else(|| self.read(name, &arguments));
        output.or_else(|| self.other(name, &arguments))
    }
}

/// The name and the arguments of a step `<name>(<arguments>)`.
pub(super) fn parsed(text: &str) -> Option<(&str, Vec<&str>)> {
    let (name, rest) = text.split_once('(')?;
    Some((name, rest.strip_suffix(')')?.split(',').collect()))
}

/// The values of the fields of an input, which has these keys alone, in this
/// order.
pub(super) fn fields<'a, const N: usize>(input: &'a str, keys: [&str; N]) -> Option<[&'a str; N]> {
    let (mut parts, mut values) = (input.split(' '), [""; N]);
    for (value, key) in values.iter_mut().zip(keys) {
        *value = parts.next()?.strip_prefix(key)?.strip_prefix('=')?;
    }
    parts.next().is_none().then_some(values)
}

/// The output of a case, or none for a malformed input: the fixture, the
/// earlier steps and the step.
fn case(input: &str) -> Option<String> {
    let [fixture, before, step] = fields(input, ["fixture", "do", "call"])?;
    let mut replay = Replay::new(fixture)?;
    for step in before.split(';').filter(|_| before != "-") {
        replay.step(step)?;
    }
    replay.step(step)
}

/// A vector file with its replay.
pub(super) struct VectorFile {
    /// The path of the file below the repository root.
    pub(super) file: &'static str,
    /// The path of its result file below the directory of
    /// `KREPI_VECTOR_RESULTS`.
    pub(super) results: &'static str,
    /// The output of an input, or none for a malformed one.
    pub(super) case: fn(&str) -> Option<String>,
}

impl VectorFile {
    /// The output of an input, `malformed` when it is so.
    pub(super) fn output(&self, input: &str) -> String {
        (self.case)(input).unwrap_or_else(|| "malformed".to_string())
    }

    /// The lines of the vector file: the id, the input and the expected output
    /// of each.
    fn lines(&self) -> Vec<(String, String, String)> {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
        let text = std::fs::read_to_string(root.join(self.file)).expect("the vector file");
        let lines = text.lines().filter(|line| !line.starts_with('#'));
        let lines = lines.map(|line| {
            let parts: Vec<&str> = line.split('\t').collect();
            let [id, input, expected] = parts[..] else {
                panic!("a malformed vector line: {line}");
            };
            (id.to_string(), input.to_string(), expected.to_string())
        });
        lines.collect()
    }

    /// Replays the cases of one vector and checks their number.
    pub(super) fn replay(&self, vector: &str, cases: usize) {
        let mut seen = 0;
        for (id, input, expected) in self.lines() {
            if vector_of(&id) == vector {
                assert_eq!(self.output(&input), expected, "{id}");
                seen += 1;
            }
        }
        assert_eq!(seen, cases, "{vector}");
    }

    /// Checks that every case gives its expected output and that the file has
    /// these vectors with their numbers of cases, in their order, and writes the
    /// outputs to the result file when `KREPI_VECTOR_RESULTS` names a directory.
    pub(super) fn replay_all(&self, file: &[(&str, usize)]) {
        let mut results = String::new();
        let mut vectors: Vec<(String, usize)> = Vec::new();
        for (id, input, expected) in self.lines() {
            let output = self.output(&input);
            assert_eq!(output, expected, "{id}");
            results.push_str(&format!("{id}\t{output}\n"));
            match vectors.last_mut() {
                Some((vector, cases)) if vector == vector_of(&id) => *cases += 1,
                _ => vectors.push((vector_of(&id).to_string(), 1)),
            }
        }
        let vectors: Vec<(&str, usize)> = vectors.iter().map(|(v, n)| (v.as_str(), *n)).collect();
        assert_eq!(vectors, file);
        if let Some(directory) = std::env::var_os("KREPI_VECTOR_RESULTS") {
            let path = std::path::Path::new(&directory).join(self.results);
            std::fs::create_dir_all(path.parent().expect("a directory")).expect("the directory");
            std::fs::write(&path, results).expect("the result file");
        }
    }
}

/// The vector of the id of a case, `<vector>.<n>`.
fn vector_of(id: &str) -> &str {
    id.rsplit_once('.').map_or(id, |(vector, _)| vector)
}

/// A test for each vector of a file, with its number of cases.
macro_rules! vectors {
    ($file:ident; $($test:ident: $vector:literal, $cases:literal;)*) => {
        $(
            #[test]
            fn $test() {
                $file.replay($vector, $cases);
            }
        )*

        /// The vectors of the file in their order, with their numbers of
        /// cases.
        const FILE: &[(&str, usize)] = &[$(($vector, $cases)),*];
    };
}
pub(super) use vectors;

vectors! { VECTORS;
    ipc_admission_1: "ipc-admission-1", 7;
    ipc_admission_2: "ipc-admission-2", 12;
    ipc_admission_3: "ipc-admission-3", 10;
    ipc_admission_4: "ipc-admission-4", 8;
    ipc_admission_5: "ipc-admission-5", 8;
    ipc_admission_6: "ipc-admission-6", 8;
    ipc_admission_7: "ipc-admission-7", 3;
    ipc_closure_1: "ipc-closure-1", 40;
    ipc_closure_2: "ipc-closure-2", 11;
    ipc_closure_3: "ipc-closure-3", 5;
    ipc_closure_4: "ipc-closure-4", 13;
    ipc_lifetime_1: "ipc-lifetime-1", 10;
    ipc_lifetime_2: "ipc-lifetime-2", 15;
    ipc_lifetime_3: "ipc-lifetime-3", 7;
    ipc_lifetime_4: "ipc-lifetime-4", 7;
    ipc_lifetime_6: "ipc-lifetime-6", 8;
    ipc_ordering_1: "ipc-ordering-1", 7;
    ipc_ordering_2: "ipc-ordering-2", 10;
    ipc_ordering_3: "ipc-ordering-3", 10;
    ipc_ordering_4: "ipc-ordering-4", 12;
    ipc_ordering_5: "ipc-ordering-5", 8;
    ipc_ordering_7: "ipc-ordering-7", 7;
    abi_ipc_authority_1: "abi-ipc-authority-1", 3;
    abi_ipc_authority_2: "abi-ipc-authority-2", 3;
    abi_ipc_authority_3: "abi-ipc-authority-3", 4;
    abi_ipc_authority_4: "abi-ipc-authority-4", 6;
    abi_ipc_authority_5: "abi-ipc-authority-5", 3;
    abi_ipc_authority_6: "abi-ipc-authority-6", 3;
    abi_ipc_authority_7: "abi-ipc-authority-7", 9;
    abi_ipc_lifecycle_1: "abi-ipc-lifecycle-1", 9;
    abi_ipc_lifecycle_2: "abi-ipc-lifecycle-2", 6;
    abi_ipc_lifecycle_3: "abi-ipc-lifecycle-3", 7;
    abi_ipc_lifecycle_4: "abi-ipc-lifecycle-4", 5;
    abi_ipc_lifecycle_5: "abi-ipc-lifecycle-5", 5;
    abi_ipc_lifecycle_6: "abi-ipc-lifecycle-6", 9;
    abi_ipc_lifecycle_7: "abi-ipc-lifecycle-7", 10;
    abi_ipc_lifecycle_9: "abi-ipc-lifecycle-9", 4;
    abi_ipc_validation_3: "abi-ipc-validation-3", 12;
    abi_ipc_validation_4: "abi-ipc-validation-4", 6;
    abi_ipc_validation_5: "abi-ipc-validation-5", 10;
    abi_ipc_validation_6: "abi-ipc-validation-6", 5;
}

/// Every case of the vector file gives its expected output, in the order of
/// the file, and the outputs are written to the result file when
/// `KREPI_VECTOR_RESULTS` names a directory.
#[test]
fn results_of_the_frozen_vectors() {
    VECTORS.replay_all(FILE);
}

/// An input that the notation does not allow gives `malformed`: an unknown
/// fixture, step, thread, endpoint, kind or right, a number or a handle out of
/// its range, wrong arguments, a missing field or one more, and a step of
/// another component that fails.
#[test]
fn malformed_inputs_give_no_output() {
    for input in [
        "fixture=fs do=- call=idle(E)",
        "do=- call=idle(E)",
        "fixture=ipc call=idle(E)",
        "fixture=ipc do=- call=idle(E) then=idle(E)",
        "fixture=ipc do=- call=idle",
        "fixture=ipc do=- call=idle(E",
        "fixture=ipc do=- call=idle(F)",
        "fixture=ipc do=- call=wake(A)",
        "fixture=ipc do=wake(A) call=idle(E)",
        "fixture=ipc do=- call=state(C)",
        "fixture=abi do=- call=state(A)",
        "fixture=ipc do=- call=state(2:6:1)",
        "fixture=ipc do=- call=state(A,1)",
        "fixture=ipc do=- call=call(A,0@1,0,0,0)",
        "fixture=ipc do=- call=call(A,65536@1,0,0,0,1)",
        "fixture=ipc do=- call=call(A,0@281474976710656,0,0,0,1)",
        "fixture=ipc do=- call=call(A,0@1,18446744073709551616,0,0,1)",
        "fixture=ipc do=- call=call(A,0@1,-1,0,0,1)",
        "fixture=ipc do=- call=call(A,0@2~1,0,0,0,1)",
        "fixture=ipc do=- call=receive(S,0@1,0,1,3)",
        "fixture=ipc do=- call=settle(A,closed,1)",
        "fixture=ipc do=- call=settle(A,revoked:0,1)",
        "fixture=ipc do=- call=slot(A,12)",
        "fixture=ipc do=- call=install(A,0,E,endpoint,send)",
        "fixture=ipc do=- call=install(A,3,E,reply,send)",
        "fixture=ipc do=- call=install(A,3,E,endpoint,see)",
        "fixture=ipc do=- call=derive(A,0@1,send,12)",
        "fixture=ipc do=- call=send(S,0@1,receive,A,3)",
        "fixture=ipc do=- call=add(O,A)",
        "fixture=ipc do=- call=close(A,3@1)",
        "fixture=ipc do=- call=revoke(A,0@1)",
        "fixture=ipc do=- call=release(3:0:2)",
        "fixture=ipc do=- call=respawn(A)",
        "fixture=ipc do=reap(A,1) call=reap(A,1)",
        "fixture=ipc do=reap(A,1) call=add(A,B,-)",
    ] {
        assert_eq!(VECTORS.output(input), "malformed", "{input}");
    }
}
