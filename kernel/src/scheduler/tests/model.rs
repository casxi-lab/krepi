//! The property test of the run queues: random admissions, enqueues,
//! choices, preemptions with and without time slice left and with and
//! without credit, yields, blocks, removals, loans and withdrawals with
//! their requeues, and requeues alone, over the three classes, checked after
//! every write-back against an independent model of one FIFO for each
//! class.
//!
//! Feature: krepi.kernel.scheduling
//!
//! The model keeps its own queues, states, time slices left, dispatch and
//! reschedule flag, and computes the selection, the deadline, the wake time
//! and the placement after a stop from the rules of the contract. From the
//! budget ledger it reads only its inputs: the credit and the effective
//! class that `ledger::available` gives for a thread. It sums the intervals
//! of the dispatches of each thread, which every stop and every requeue of
//! the running thread charge, and checks them against `ledger::cpu_time`.

use super::*;
use Class::{Background, Control, Interactive};
use RunState::{Blocked, Ready, Removed, Running};
use std::collections::VecDeque;

/// The classes from the highest.
const CLASSES: [Class; 3] = [Control, Interactive, Background];

/// The place of a class in [`CLASSES`]: a lower place is a higher class.
fn place(class: Class) -> usize {
    match class {
        Control => 0,
        Interactive => 1,
        Background => 2,
    }
}

/// A thread that the model follows.
#[derive(Clone, Copy, Debug)]
struct Follow {
    /// Its reference.
    thread: ObjectRef,
    /// Its state.
    state: RunState,
    /// Its time slice left.
    left: u64,
    /// The thread that lends it its context, if any.
    lender: Option<ObjectRef>,
    /// The ticks that it has run.
    cpu: u64,
}

/// The dispatch of the model.
#[derive(Clone, Copy, Debug)]
struct Run {
    /// The index of the thread in the followed threads.
    at: usize,
    /// The start, or the time of the last requeue.
    start: u64,
    /// The deadline.
    deadline: u64,
    /// The effective class.
    class: Class,
}

/// How a dispatch stops.
#[derive(Clone, Copy, PartialEq)]
enum Stop {
    /// `preempt`.
    Preempt,
    /// `yield_now`.
    Yield,
    /// `block`.
    Block,
    /// `remove`.
    Remove,
}

/// The events that the runs must exercise, each counted in `Model::seen`.
#[derive(Clone, Copy, Debug)]
enum Event {
    /// A preemption to the head.
    Head,
    /// A preemption to the tail without credit.
    NoCredit,
    /// A preemption to the tail without time slice left.
    NoSlice,
    /// A requeue of the running thread.
    MovedRunning,
    /// A requeue of a ready thread.
    MovedReady,
    /// A loan.
    Loan,
    /// A withdrawal.
    Withdrawal,
    /// A removal.
    Removal,
    /// A refused admission.
    Refusal,
    /// An idle CPU with a throttled thread.
    Throttled,
    /// A reschedule flag set by a thread made ready.
    Flag,
}

/// The number of events.
const EVENTS: usize = Event::Flag as usize + 1;

/// The independent model: one FIFO of thread indexes for each class.
struct Model {
    /// The time slice.
    slice: u64,
    /// The period.
    period: u64,
    /// The followed threads.
    threads: Vec<Follow>,
    /// The FIFO of each class, by its place.
    fifos: [VecDeque<usize>; 3],
    /// The dispatch.
    current: Option<Run>,
    /// The reschedule flag.
    flag: bool,
    /// The count of each event.
    seen: [u32; EVENTS],
}

impl Model {
    /// Counts `event`.
    fn saw(&mut self, event: Event) {
        self.seen[event as usize] += 1;
    }

    /// Sets the flag when a thread made ready or moved with `given` raises
    /// it.
    fn raise(&mut self, given: Available) {
        if self.raises(given) {
            self.flag = true;
            self.saw(Event::Flag);
        }
    }

    /// The end of the period of `now`, with the epoch 0.
    fn end(&self, now: u64) -> u64 {
        (now / self.period + 1) * self.period
    }

    /// Whether a thread made ready or moved with `given` sets the flag.
    fn raises(&self, given: Available) -> bool {
        match self.current {
            Some(run) => given.credit > 0 && place(given.effective) < place(run.class),
            None => false,
        }
    }

    /// A thread at the tail of the FIFO of `class`.
    fn join(&mut self, at: usize, class: Class) {
        self.threads[at].state = Ready;
        self.fifos[place(class)].push_back(at);
    }

    /// A ready thread out of its FIFO.
    fn leave(&mut self, at: usize) {
        for fifo in self.fifos.iter_mut() {
            fifo.retain(|&other| other != at);
        }
    }

    /// The selection of `choose(now, external)`.
    fn choose(&mut self, bench: &Bench<'_>, now: u64, external: Option<u64>) -> Selection {
        let mut found = None;
        let mut throttled = false;
        for class in CLASSES {
            for &at in self.fifos[place(class)].iter() {
                let given = bench.available(self.threads[at].thread, now);
                if given.credit == 0 {
                    throttled = true;
                } else if found.is_none() {
                    found = Some((at, given));
                }
            }
        }
        let end = self.end(now);
        let Some((at, given)) = found else {
            if throttled {
                self.saw(Event::Throttled);
            }
            let wake = if throttled { Some(end) } else { None };
            return Selection::Idle(match (wake, external) {
                (Some(wake), Some(external)) => Some(wake.min(external)),
                (wake, external) => wake.or(external),
            });
        };
        self.leave(at);
        let follow = &mut self.threads[at];
        follow.state = Running;
        let limits = [now + follow.left, now + given.credit, end];
        let deadline = limits.into_iter().chain(external).min().unwrap_or(end);
        self.current = Some(Run {
            at,
            start: now,
            deadline,
            class: given.effective,
        });
        Selection::Thread(follow.thread, deadline)
    }

    /// The stop `stop` of the dispatch at `now`, with the credit after its
    /// charge.
    fn stop(&mut self, bench: &Bench<'_>, stop: Stop, now: u64) {
        let run = self.current.take().expect("a dispatch");
        self.flag = false;
        self.threads[run.at].cpu += now - run.start;
        let thread = self.threads[run.at].thread;
        let left = self.threads[run.at].left.saturating_sub(now - run.start);
        let given = bench.available(thread, now);
        match stop {
            Stop::Preempt if given.credit > 0 && left > 0 => {
                self.saw(Event::Head);
                self.threads[run.at].left = left;
                self.threads[run.at].state = Ready;
                self.fifos[place(given.effective)].push_front(run.at);
            }
            Stop::Preempt | Stop::Yield => {
                if stop == Stop::Preempt {
                    let event = if given.credit == 0 {
                        Event::NoCredit
                    } else {
                        Event::NoSlice
                    };
                    self.saw(event);
                }
                self.threads[run.at].left = self.slice;
                self.join(run.at, given.effective);
            }
            Stop::Block => {
                self.threads[run.at].left = left;
                self.threads[run.at].state = Blocked;
            }
            Stop::Remove => self.threads[run.at].state = Removed,
        }
    }

    /// `requeue` of a ready or the running thread at `now`, whose context
    /// is now that which `ledger::available` gives.
    fn requeue(&mut self, bench: &Bench<'_>, at: usize, now: u64) {
        let given = bench.available(self.threads[at].thread, now);
        match self.current {
            Some(run) if run.at == at => {
                let left = self.threads[at].left.saturating_sub(now - run.start);
                self.threads[at].left = left;
                self.threads[at].cpu += now - run.start;
                self.current = Some(Run {
                    start: now,
                    class: given.effective,
                    ..run
                });
                self.flag = true;
                self.saw(Event::MovedRunning);
            }
            _ => {
                self.leave(at);
                self.raise(given);
                self.join(at, given.effective);
                self.saw(Event::MovedReady);
            }
        }
    }

    /// Checks the scheduler record against the model.
    fn check(&self, bench: &Bench<'_>, step: usize) {
        let record = copies::record(&bench.queues);
        for class in CLASSES {
            let fifo = &self.fifos[place(class)];
            let slots: Vec<u32> = fifo
                .iter()
                .map(|&at| self.threads[at].thread.slot)
                .collect();
            assert_eq!(bench.queue(class), slots, "step {step}");
            let last = queues::queue(record.queues, class).last;
            assert_eq!(last, slots.last().copied(), "step {step}");
        }
        for follow in &self.threads {
            assert_eq!(bench.state(follow.thread), follow.state, "step {step}");
            if follow.state != Removed {
                assert_eq!(bench.left(follow.thread), follow.left, "step {step}");
            }
            assert_eq!(bench.cpu_time(follow.thread), follow.cpu, "step {step}");
        }
        let current = record
            .current
            .map(|run| (run.thread, run.start, run.deadline, run.class));
        let modelled = self.current.map(|run| {
            let thread = self.threads[run.at].thread;
            (thread, run.start, run.deadline, run.class)
        });
        assert_eq!(current, modelled, "step {step}");
        assert_eq!(record.flag, self.flag, "step {step}");
    }
}

/// The admission of a thread of `class` with `budget` and the ceiling
/// control at `now`, followed by the model.
fn admitted(model: &mut Model, bench: &mut Bench<'_>, class: Class, budget: u64, now: u64) {
    let root = bench.root;
    let thread = bench.admit_new(root, class, amounts(class, budget), Control, now);
    let thread = thread.expect("an admission");
    model.threads.push(Follow {
        thread,
        state: Ready,
        left: model.slice,
        lender: None,
        cpu: 0,
    });
    model.raise(bench.available(thread, now));
    model.join(model.threads.len() - 1, class);
}

/// The steps of one run from `seed`, with the budget fixture: six threads,
/// two of each class, and admissions of 1 tick while the root has holdings;
/// the count of each event.
fn run(seed: u64, steps: usize) -> [u32; EVENTS] {
    let mut store = Store::new();
    let mut bench = Bench::new(&mut store, BUDGET, 10);
    let mut model = Model {
        slice: 10,
        period: BUDGET.replenish_period,
        threads: Vec::new(),
        fifos: [VecDeque::new(), VecDeque::new(), VecDeque::new()],
        current: None,
        flag: false,
        seen: [0; EVENTS],
    };
    let mut holdings = [4, 10, 4];
    for (class, budget) in [(Control, 8), (Interactive, 20), (Background, 8)] {
        for _ in 0..2 {
            admitted(&mut model, &mut bench, class, budget, 0);
        }
    }
    let mut draw = Draw(seed);
    let mut now = 0;
    for step in 0..steps {
        now += draw.below(13);
        let at = draw.below(model.threads.len() as u64) as usize;
        let follow = model.threads[at];
        let live = matches!(follow.state, Ready | Running | Blocked);
        match draw.below(14) {
            0..=2 => {
                let external = match draw.below(2) {
                    0 => None,
                    _ => Some(now + 1 + draw.below(30)),
                };
                let expected = match model.current {
                    Some(_) => Err(SchedulerError::InvalidState),
                    None => Ok(model.choose(&bench, now, external)),
                };
                assert_eq!(bench.choose(now, external), expected, "step {step}");
            }
            3..=6 => {
                let (stop, result) = match draw.below(4) {
                    0 | 1 => (Stop::Preempt, bench.preempt(now)),
                    2 => (Stop::Yield, bench.yield_now(now)),
                    _ => (Stop::Block, bench.block(now)),
                };
                let valid = match model.current {
                    Some(run) => stop != Stop::Preempt || run.deadline <= now || model.flag,
                    None => false,
                };
                assert_eq!(result.is_ok(), valid, "step {step}: {result:?}");
                if valid {
                    model.stop(&bench, stop, now);
                }
            }
            7 | 8 => {
                let result = bench.enqueue(follow.thread, now);
                assert_eq!(result.is_ok(), follow.state == Blocked, "step {step}");
                if result.is_ok() {
                    let given = bench.available(follow.thread, now);
                    model.threads[at].left = model.slice;
                    model.raise(given);
                    model.join(at, given.effective);
                }
            }
            9 if draw.below(4) == 0 => {
                let result = bench.remove(follow.thread, now);
                assert_eq!(result.is_ok(), live, "step {step}");
                if live {
                    model.saw(Event::Removal);
                }
                match follow.state {
                    Running => model.stop(&bench, Stop::Remove, now),
                    Ready | Blocked => {
                        model.leave(at);
                        model.threads[at].state = Removed;
                    }
                    _ => {}
                }
            }
            10 | 11 => {
                let lend = draw.below(2) == 0;
                let other = draw.below(model.threads.len() as u64) as usize;
                let lender = model.threads[other];
                let borrower = follow.thread;
                let moves = matches!(follow.state, Ready | Running);
                let result: Result<bool, Refused> =
                    bench.compose(|queues, ledger, table, buffer| {
                        let changed = match (lend, follow.lender) {
                            (true, None) if lender.lender.is_none() && other != at && live => {
                                ledger::lend(ledger, table, buffer, lender.thread, borrower)
                            }
                            (false, Some(_)) => {
                                ledger::withdraw(ledger, table, buffer, borrower).map(|_| ())
                            }
                            _ => return Ok(false),
                        };
                        changed.map_err(Refused::Ledger)?;
                        if moves {
                            let requeued = requeue(queues, ledger, table, buffer, borrower, now);
                            requeued.map_err(Refused::Scheduler)?;
                        }
                        Ok(true)
                    });
                if result == Ok(true) {
                    model.saw(if lend { Event::Loan } else { Event::Withdrawal });
                    model.threads[at].lender = if lend { Some(lender.thread) } else { None };
                    if moves {
                        model.requeue(&bench, at, now);
                    }
                }
                assert!(result.is_ok(), "step {step}: {result:?}");
            }
            12 => {
                let result = bench.requeue(follow.thread, now);
                let moves = matches!(follow.state, Ready | Running);
                assert_eq!(result.is_ok(), moves, "step {step}");
                if moves {
                    model.requeue(&bench, at, now);
                }
            }
            13 if model.threads.len() < THREADS - 1 => {
                let class = CLASSES[draw.below(3) as usize];
                if holdings[place(class)] == 0 {
                    let error = Refused::Ledger(LedgerError::AdmissionRejected);
                    let root = bench.root;
                    let refused = bench.admit_new(root, class, amounts(class, 1), Control, now);
                    assert_eq!(refused, Err(error), "step {step}");
                    model.saw(Event::Refusal);
                } else {
                    holdings[place(class)] -= 1;
                    admitted(&mut model, &mut bench, class, 1, now);
                }
            }
            _ => {}
        }
        model.check(&bench, step);
    }
    model.seen
}

/// The run queues hold exactly the ready threads in the order of the model,
/// `choose` takes the thread of the model with its deadline, and each
/// thread has the CPU time of the model, after every write-back of eight
/// runs of 400 steps, which exercise every event.
#[test]
fn the_run_queues_follow_an_independent_model() {
    let mut seen = [0; EVENTS];
    for seed in 1..=8 {
        let counts = run(0x5eed_0000 + seed, 400);
        for (total, count) in seen.iter_mut().zip(counts) {
            *total += count;
        }
    }
    assert!(seen.iter().all(|&count| count > 0), "{seen:?}");
}
