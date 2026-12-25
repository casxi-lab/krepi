//! The vectors of a property: the one end of a wait in every order of four
//! events, and every order of the actions of a bounded trace against a model of
//! one wait.
//!
//! Feature: krepi.kernel.waits
//!
//! The model follows the rules of the contract and calls nothing of the code: it
//! has flags and no queue, and gives the text of each read of the notation that
//! the entries must show.
//!
//! The eight actions have 40,320 orders and the seven 5,040, for each of two
//! families. An action that the model refuses at its place in an order changes
//! nothing and is passed over. `charge`, `deliver` and `advance` call no entry:
//! a thread stops in the call that blocks it, a completion makes its thread
//! ready in its own write set, and the time alone changes nothing. So an order
//! calls the entries for its other actions alone, each at the time that the
//! `advance` before it has set, and two orders with the same sequence of these
//! pairs of an action and a time make the same calls. One order of each sequence
//! is made: 274 and 110 for the eight actions, 300 and 300 for the seven.
//! `cancel` and `die` stay two actions, though each is the kill of the thread.
//!
//! Two checks go with this. The model has the same state after each call in
//! every order of a sequence. And for orders that a fixed seed draws the entries
//! show the model after every action, also one that calls no entry and one that
//! the model refuses, whose call fails when its object is released. These orders
//! have 229 of the 984 sequences.

use super::*;
use std::collections::BTreeMap;

/// The actions that a trace can have.
const ACTIONS: [&str; 9] = [
    "charge", "block", "publish", "cancel", "close", "advance", "poll", "deliver", "die",
];

/// The outcomes of a wait, in the order of the notation.
const OUTCOMES: [&str; 4] = ["ok", "timeout", "cancelled", "peer-closed"];

/// The deadline of the wait of a trace, and the time after `advance`.
const LATE: u64 = 10;

/// The reads of a trace, after each of its actions.
const READS: [&str; 7] = [
    "result(T)",
    "record(T)",
    "scheduled(T)",
    "cpu(T)",
    "word(N)",
    "queues(N)",
    "source(U)",
];

/// The output of an order of events: T waits on N at 1 until the deadline, and
/// the events follow from 2 on, each after the expiry at its time. The output is
/// the end that is found after every event, with no wait of T and no queue that
/// has it, and `fails` for another.
pub(super) fn end_of(replay: &mut Replay, until: &str, events: &str) -> Option<String> {
    replay.step(&format!("wait(T,0@1,{until},1)"))?;
    let mut ends = Vec::new();
    for (now, event) in (2..).zip(events.split(',')) {
        replay.step(&format!("expire({now})"))?;
        replay.step(&match event {
            "signal" => format!("signal(kernel,N,8,{now})"),
            "cancel" | "die" => format!("kill(T,{now})"),
            "release" => format!("release(N,{now})"),
            _ => return None,
        })?;
        let queues = replay.step("queues(N)")? == "waiters=- direct=-";
        let free = queues && replay.waits().is_empty() && replay.ipc.bench.first().is_none();
        let end = replay.step("result(T)")?;
        ends.push(match end.as_str() {
            _ if !free => "fails".to_string(),
            "none" => "cancelled".to_string(),
            _ => end,
        });
    }
    let same = ends.iter().all(|end| *end == ends[0]);
    Some(if same {
        ends.swap_remove(0)
    } else {
        "fails".to_string()
    })
}

/// One wait of T until 10, on the notification N or for the reply to its call on
/// the endpoint E of U. T runs from 0, and each action is made at 1, or at 10
/// after `advance`.
struct Model {
    /// Whether the wait is that of a call.
    call: bool,
    /// The time.
    now: u64,
    /// Whether the dispatch of T has stopped for the wait.
    charged: bool,
    /// Whether the wait has blocked T and is pending.
    pending: bool,
    /// The generation of T: 1 once the wait has blocked it.
    generation: u64,
    /// How the wait has ended.
    outcome: Option<&'static str>,
    /// Whether it ended at once, in the call that begins it.
    at_once: bool,
    /// Whether the end of the wait has made T ready, and whether that was
    /// observed.
    ready: [bool; 2],
    /// Whether T was killed.
    killed: bool,
    /// Whether the object was released.
    closed: bool,
    /// Whether the word holds the bits of a signal.
    word: bool,
    /// The CPU time of T.
    ticks: u64,
}

impl Model {
    /// T runs, and has not waited.
    fn new(call: bool) -> Model {
        Model {
            call,
            now: 1,
            charged: false,
            pending: false,
            generation: 0,
            outcome: None,
            at_once: false,
            ready: [false; 2],
            killed: false,
            closed: false,
            word: false,
            ticks: 0,
        }
    }

    /// The end of the pending wait, if there is one: it makes T ready, but for
    /// its kill.
    fn end(&mut self, outcome: &'static str) {
        if self.pending {
            (self.pending, self.outcome) = (false, Some(outcome));
            self.ready[0] = outcome != "cancelled";
        }
    }

    /// The start of a transition: the end of a wait whose deadline has passed.
    fn expire(&mut self) {
        if self.now >= LATE {
            self.end("timeout");
        }
    }

    /// Whether T runs.
    fn runs(&self) -> bool {
        !self.pending && !self.ready[0] && !self.killed
    }

    /// Whether T could begin its wait now, but for the state of the object.
    fn begins(&self) -> bool {
        self.charged && self.runs() && self.outcome.is_none()
    }

    /// One action; it gives false, and changes nothing, for one that it refuses.
    fn takes(&mut self, action: &str) -> bool {
        match action {
            "charge" if !self.charged && !self.killed => self.charged = true,
            "block" if self.begins() && !self.closed => {
                let taken = self.word && !self.call;
                if self.now >= LATE || taken {
                    self.at_once = true;
                    self.outcome = Some(if self.now >= LATE { "timeout" } else { "ok" });
                    self.word = self.word && self.now >= LATE;
                } else {
                    (self.pending, self.generation, self.ticks) = (true, 1, self.now);
                }
            }
            "publish" if self.call && self.pending => {
                self.expire();
                self.end("ok");
            }
            "publish" if !self.call && !self.closed => {
                self.expire();
                self.word = !self.pending;
                self.end("ok");
            }
            "cancel" | "die" => {
                self.expire();
                self.ticks = if self.runs() { self.now } else { self.ticks };
                self.end("cancelled");
                (self.killed, self.ready[0]) = (true, false);
            }
            "close" if !self.closed => {
                self.expire();
                self.end("peer-closed");
                (self.closed, self.word) = (true, false);
            }
            "advance" => self.now = LATE,
            "poll" => self.expire(),
            "deliver" if self.ready == [true, false] => self.ready[1] = true,
            _ => return false,
        }
        true
    }

    /// Everything that the reads depend on.
    fn seen(&self) -> Seen {
        let flags = [
            self.at_once,
            self.pending,
            self.ready[0],
            self.killed,
            self.word,
        ];
        (self.outcome, flags, [self.generation, self.ticks])
    }

    /// The outputs of the reads.
    fn shows(&self) -> [String; READS.len()] {
        let (kind, success) = match self.call {
            true => ("call", "ok words=[7, 11]"),
            false => ("notification", "ok bits=8"),
        };
        let result = match self.outcome {
            None | Some("cancelled") => "none",
            _ if self.at_once => "none",
            Some("ok") => success,
            Some(outcome) => outcome,
        };
        let kind = if self.pending { kind } else { "none" };
        let state = match self.ready[0] {
            true => "ready",
            false if self.runs() => "running",
            false => "blocked",
        };
        let waiter = if self.pending && !self.call { "T" } else { "-" };
        [
            result.to_string(),
            format!("kind={kind} generation={}", self.generation),
            state.to_string(),
            format!("cpu={}", self.ticks),
            format!("word={}", 8 * self.word as u64),
            format!("waiters={waiter} direct={waiter}"),
            "source=none".to_string(),
        ]
    }
}

/// What the reads of the model depend on: the outcome, the flags, and the
/// generation with the CPU time.
type Seen = (Option<&'static str>, [bool; 5], [u64; 2]);

/// An action with its time.
type Call<'a> = (&'a str, u64);

/// The calls that an order makes on the entries, with what the model has after
/// each.
fn sequence<'a>(call: bool, order: &[&'a str]) -> Vec<(Call<'a>, Seen)> {
    let mut model = Model::new(call);
    let mut calls = Vec::new();
    for action in order {
        if model.takes(action) && !matches!(*action, "charge" | "deliver" | "advance") {
            calls.push(((*action, model.now), model.seen()));
        }
    }
    calls
}

/// The orders of the actions, each action once.
fn orders<'a>(actions: &[&'a str]) -> Vec<Vec<&'a str>> {
    let Some((last, others)) = actions.split_last() else {
        return std::vec![Vec::new()];
    };
    let mut all = Vec::new();
    for order in orders(others) {
        for at in 0..=order.len() {
            let mut longer = order.clone();
            longer.insert(at, *last);
            all.push(longer);
        }
    }
    all
}

/// The orders of the actions, and by the sequence of its calls the first order
/// that makes it. The model has the same after each call in all orders of a
/// sequence.
fn distinct<'a>(call: bool, actions: &[&'a str]) -> [Vec<Vec<&'a str>>; 2] {
    let all = orders(actions);
    let mut firsts = BTreeMap::new();
    for order in &all {
        let (calls, seen): (Vec<Call>, Vec<Seen>) = sequence(call, order).into_iter().unzip();
        let first = firsts
            .entry(calls)
            .or_insert_with(|| (order.clone(), seen.clone()));
        assert_eq!(first.1, seen, "{order:?}");
    }
    let firsts = firsts.into_values().map(|(order, _)| order).collect();
    [all, firsts]
}

/// The entries beside the model.
struct Trace {
    /// The entries.
    replay: Replay,
    /// The model.
    model: Model,
}

impl Trace {
    /// Makes a step, whose output must be the expected one.
    fn step(&mut self, step: String, expected: &str) -> Option<()> {
        (self.replay.step(&step)? == expected).then_some(())
    }

    /// The call of an action at the time of the model on the entries, after the
    /// expiry at that time: `taken` with the output that the model expects, and
    /// otherwise refused for the released object. None when the output is another.
    /// The wait was `pending` before the action.
    fn act(&mut self, action: &str, pending: bool, taken: bool) -> Option<()> {
        let (call, now) = (self.model.call, self.model.now);
        let ended = |ended| if ended { "settled=T" } else { "settled=-" };
        self.step(format!("expire({now})"), ended(pending && now >= LATE))?;
        let pending = pending && now < LATE;
        let refused = "err=StaleReference";
        match action {
            "block" => {
                let step = match call {
                    true => format!("call(T,1@1,19,23,{LATE},{now})"),
                    false => format!("wait(T,0@1,{LATE},{now})"),
                };
                let output = match self.model.outcome {
                    _ if !taken => refused,
                    Some("ok") => "ok bits=8",
                    Some(outcome) => outcome,
                    None => "blocks",
                };
                self.step(step, output)
            }
            // The call has ended when its deadline has passed.
            "publish" if call && now >= LATE => Some(()),
            "publish" if call => {
                let received = "ok reply=4@1 badge=0 words=[19, 23] transfer=0";
                self.step(format!("receive(U,1@1,0,{now})"), received)?;
                // The server runs on the context of T, which stays blocked.
                self.step("source(U)".to_string(), "source=T depth=1")?;
                self.step("scheduled(T)".to_string(), "blocked")?;
                self.step(format!("reply(U,4@1,7,11,{now})"), "ok")
            }
            "publish" => {
                let output = if taken { "ok" } else { refused };
                self.step(format!("signal(kernel,N,8,{now})"), output)
            }
            "close" => {
                let object = if call { "E" } else { "N" };
                let output = if taken { ended(pending) } else { refused };
                self.step(format!("release({object},{now})"), output)
            }
            "cancel" | "die" => self.step(format!("kill(T,{now})"), &settled(pending)),
            _ => Some(()),
        }
    }

    /// Whether the entries show what the model has: its reads, T in the deadline
    /// table while it waits, and its call in the queue of the endpoint while the
    /// endpoint lives.
    fn agrees(&mut self) -> Option<bool> {
        let reads: Option<Vec<String>> = READS.iter().map(|read| self.replay.step(read)).collect();
        let bench = &self.replay.ipc.bench;
        let (pending, endpoint) = (self.model.pending, self.replay.object("E")?);
        let called = bench.has_call(endpoint) == Ok(true);
        Some(
            reads? == self.model.shows()
                && bench.first().is_some() == pending
                && called == (pending && self.model.call),
        )
    }
}

/// Makes an order on the entries beside the model, from the fixture, and gives
/// the outcomes of its wait, or none when the entries do not show the model. With
/// `every`, the actions that the model refuses for a released object are made too.
fn made(name: &str, call: bool, order: &[&str], every: bool) -> Option<Option<&'static str>> {
    let (mut replay, model) = (Replay::new(name)?, Model::new(call));
    replay.step("run(T,0)")?;
    let mut trace = Trace { replay, model };
    let mut agrees = trace.agrees()?;
    for action in order {
        let pending = trace.model.pending;
        let refusable = match *action {
            "block" => trace.model.begins(),
            "publish" => !call,
            other => other == "close",
        };
        let taken = trace.model.takes(action);
        let entered = !matches!(*action, "charge" | "deliver" | "advance");
        if taken && entered || !taken && every && refusable {
            trace.act(action, pending, taken)?;
        }
        if taken || every {
            agrees = agrees && trace.agrees()?;
        }
    }
    agrees.then_some(trace.model.outcome)
}

/// The output of a family of orders: `holds` when the entries show the model
/// after each action of an order of every sequence, with the outcomes that
/// occurred when the check asks for them, and otherwise `fails` with the first
/// order that fails.
pub(super) fn property(name: &str, family: &str, actions: &str, check: &str) -> Option<String> {
    let call = match family {
        "notification" => false,
        "call" => true,
        _ => return None,
    };
    let actions: Vec<&str> = actions.split(',').collect();
    let known = actions.iter().all(|action| ACTIONS.contains(action));
    if !known || !matches!(check, "property" | "property+outcomes") {
        return None;
    }
    Replay::new(name)?.step("run(T,0)")?;
    let mut outcomes = Vec::new();
    let [_, firsts] = distinct(call, &actions);
    for order in firsts {
        let Some(outcome) = made(name, call, &order, false) else {
            return Some(format!("fails {}", order.join(",")));
        };
        outcomes.extend(outcome);
    }
    let occurred = OUTCOMES.into_iter().filter(|name| outcomes.contains(name));
    let occurred: Vec<&str> = occurred.collect();
    Some(match check {
        "property" => "holds".to_string(),
        _ => format!("holds outcomes={}", occurred.join(",")),
    })
}

/// The four families of the two vectors: whether the wait is that of a call, the
/// actions, and the numbers of their orders and of the sequences of these.
const FAMILIES: [(bool, &str, [usize; 2]); 4] = [
    (
        false,
        "charge,block,publish,cancel,close,advance,poll,deliver",
        [40_320, 274],
    ),
    (
        true,
        "charge,block,publish,cancel,close,advance,poll,deliver",
        [40_320, 110],
    ),
    (
        false,
        "charge,block,cancel,close,advance,poll,die",
        [5_040, 300],
    ),
    (
        true,
        "charge,block,cancel,close,advance,poll,die",
        [5_040, 300],
    ),
];

/// The orders that the test draws of each family.
const DRAWN: u64 = 100;

/// The orders of each family have as many distinct sequences of calls as the
/// module states, 984 in all, and the lines of the vector file name these
/// families. For 100 orders of each that a fixed seed draws, the entries show the
/// model too, also after each action that it refuses: the call of one that it
/// refuses for a released object fails and changes nothing.
#[test]
fn drawn_orders_show_what_the_order_of_their_sequence_shows() {
    let mut seed = 0x9e37_79b9_7f4a_7c15_u64;
    for (call, actions, numbers) in FAMILIES {
        let actions: Vec<&str> = actions.split(',').collect();
        let [all, firsts] = distinct(call, &actions);
        assert_eq!([all.len(), firsts.len()], numbers);
        for _ in 0..DRAWN {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            let order = &all[(seed % all.len() as u64) as usize];
            assert!(made("model", call, order, true).is_some(), "{order:?}");
        }
    }
}
