//! An independent model of the calls, the loans and the budgets beside the
//! bench: each operation is made on both, its result is the one that the model
//! gives, and after each write-back the waits, the queues, the loans, the
//! accounts and the results of the model are compared with what the kernel
//! keeps. The words and the transfer of a call are compared at its delivery.
//!
//! Feature: krepi.kernel.ipc
//!
//! The model follows the contracts of this component, of the budget ledger and
//! of the scheduler, and reads nothing that the code computes but the slots
//! that a handle names. A thread waits for one thing at most. The context of a
//! thread is found by following the loans back to a thread that borrows
//! nothing, so the model stores no owner and no depth. An account takes the
//! ticks of one period after the other and gives the budget back at each
//! boundary, so there is no closed form. The ledger charges a dispatch when it
//! stops or its context changes, and so does the model.

use super::*;
use crate::waits::WaitKind;
use std::vec;

mod interleavings;
mod properties;

/// The slot of the reply capability of a receiver.
const REPLY: u64 = 0;

/// The slot of the capability that a receiver gets.
const RECEIVED: u64 = 1;

/// The slot of the source of a transfer.
const SOURCE: u64 = 2;

/// The first of the slots of the capabilities to endpoints.
const HANDLES: u64 = 3;

/// The result of a reply that passes.
const REPLIED: Operated = Ok(Returned::Results(Outcome::Success([0; 5])));

/// The result of an operation that ends at once at its deadline.
const LATE: Operated = Ok(Returned::Results(Outcome::Timeout));

/// The result of an operation on an endpoint that is not served.
const CLOSED: Operated = Ok(Returned::Results(Outcome::PeerClosed));

/// What a thread waits for, with the endpoint by its number.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Wait {
    /// Nothing.
    None,
    /// The delivery of its call.
    Queued(usize),
    /// The reply to its call, which the bound thread serves.
    Delivered(usize),
    /// A call.
    Receiving(usize),
}

/// A capability to a notification that the next call of a thread transfers.
#[derive(Clone, Copy)]
struct Offer {
    /// The notification.
    object: ObjectRef,
    /// The argument of the call.
    transfer: Transfer,
    /// Whether the notification has been released.
    gone: bool,
}

/// A thread of the model.
struct Thread {
    /// The thread and its process.
    party: Party,
    /// Its class. Its ceiling is interactive.
    class: Class,
    /// Its budget.
    budget: u64,
    /// The ticks that its own record has spent, less what was given back.
    spent: u64,
    /// The ticks that it has run.
    cpu: u64,
    /// What it waits for.
    wait: Wait,
    /// The deadline of its wait, or 0.
    deadline: u64,
    /// The thread whose call lent it the context on which it runs.
    lender: Option<usize>,
    /// The generation of its replies.
    replies: u64,
    /// The reply capability of the last call that it got, live or old.
    reply: Option<u64>,
    /// The caller and the generation of that capability.
    answers: (ObjectRef, u64),
    /// The words of its call.
    words: [u64; 2],
    /// The transfer of its call.
    offer: Option<Offer>,
    /// The result registers of its saved context.
    results: [u64; 6],
    /// Its capabilities to endpoints: the endpoint, the right and the handle.
    handles: Vec<(usize, Rights, u64)>,
    /// Its notification.
    signal: Option<ObjectRef>,
    /// Whether it was killed or paused.
    stopped: bool,
    /// The entry whose revocation paused it.
    paused: Option<EntryRef>,
    /// Whether it was reaped.
    reaped: bool,
}

/// An endpoint of the model.
struct Place {
    /// Its reference.
    object: ObjectRef,
    /// Its bound thread, whose process owns it.
    bound: usize,
    /// The threads whose calls it queues, the first first.
    queue: Vec<usize>,
    /// Whether the process of its bound thread is alive.
    served: bool,
}

/// The bench and the model. The endpoint of the number of a thread is bound to
/// that thread; others may follow them.
struct World {
    /// The bench.
    bench: Bench,
    /// The threads.
    threads: Vec<Thread>,
    /// The endpoints.
    places: Vec<Place>,
    /// The ticks that each class has spent, less what was given back.
    classes: [u64; 3],
    /// The time up to which the accounts go.
    charged: u64,
    /// The thread that runs.
    running: Option<usize>,
    /// The ends of delivered calls by the number of the loans that each
    /// withdrew in the model. The kernel counts none: its loans are compared.
    withdrawn: [usize; 9],
    /// The queued calls that a receive ended, since the source of the transfer
    /// was gone and since the loan would be too deep.
    refused: [usize; 2],
}

impl Bench {
    /// Whether the reschedule flag is set at `now`, before the deadline of the
    /// dispatch: only then does a preemption stop the thread that runs.
    fn reschedules(&mut self, now: u64) -> bool {
        let (queues, ledger) = (&mut self.queues, &mut self.ledger);
        let preempted =
            scheduler::preempt(queues, ledger, &self.table, &mut self.buffer, now).is_ok();
        self.end(false);
        preempted
    }

    /// Whether the object is live: the deletion of the last capability of an
    /// endpoint or a notification releases it.
    fn is_live(&self, object: ObjectRef, kind: ObjectKind) -> bool {
        self.table.resolve(object, kind).is_ok()
    }

    /// The queue of the endpoint, from its first call on, by thread slots.
    fn queue(&self, endpoint: &Endpoint) -> Vec<u32> {
        let (mut queue, mut next) = (Vec::new(), endpoint.first);
        while let Some(slot) = next {
            assert!(queue.len() < PARTIES, "a queue without an end");
            queue.push(slot);
            next = self.waits.queue(&self.w_copies, slot).next;
        }
        queue
    }
}

impl World {
    /// Threads of the classes with the budgets, each with an endpoint.
    fn new(threads: &[(Class, u64)]) -> World {
        let mut world = World {
            bench: Bench::new(),
            threads: Vec::new(),
            places: Vec::new(),
            classes: [0; 3],
            charged: 0,
            running: None,
            withdrawn: [0; 9],
            refused: [0; 2],
        };
        for (at, (class, budget)) in threads.iter().enumerate() {
            let thread = world.spawn(*class, *budget);
            world.threads.push(thread);
            world.bind(at);
        }
        world
    }

    /// `n` threads of the class interactive with a budget of 50,000 ticks.
    fn of(n: usize) -> World {
        World::new(&vec![(Class::Interactive, 50_000); n])
    }

    /// A new thread, which has got no result.
    fn spawn(&mut self, class: Class, budget: u64) -> Thread {
        let party = self.bench.party_of(class, budget);
        self.bench.contexts[party.thread.slot as usize].x = [UNTOUCHED; 31];
        Thread {
            party,
            class,
            budget,
            spent: 0,
            cpu: 0,
            wait: Wait::None,
            deadline: 0,
            lender: None,
            replies: 1,
            reply: None,
            answers: (party.thread, 0),
            words: [0; 2],
            offer: None,
            results: NO_RESULT,
            handles: Vec::new(),
            signal: None,
            stopped: false,
            paused: None,
            reaped: false,
        }
    }

    /// One more endpoint of a thread, and its number.
    fn bind(&mut self, at: usize) -> usize {
        let place = self.place(at);
        self.places.push(place);
        self.places.len() - 1
    }

    /// A new endpoint of a thread.
    fn place(&mut self, bound: usize) -> Place {
        Place {
            object: self.bench.endpoint(self.threads[bound].party),
            bound,
            queue: Vec::new(),
            served: true,
        }
    }

    /// The owner of the context of a thread, the number of the loans from it
    /// to the thread, and the effective class: that of the lender, or the own
    /// class when it is higher. The ceiling interactive lowers none here.
    fn context(&self, at: usize) -> (usize, u8, Class) {
        let class = self.threads[at].class;
        let Some(lender) = self.threads[at].lender else {
            return (at, 0, class);
        };
        let (owner, depth, lent) = self.context(lender);
        let higher = if (lent as u8) < class as u8 {
            lent
        } else {
            class
        };
        (owner, depth + 1, higher)
    }

    /// The ticks that a thread can run: what is left of the budget of the owner
    /// of its context and of the cap of the class of that owner.
    fn credit(&self, at: usize) -> u64 {
        let owner = &self.threads[self.context(at).0];
        let class = owner.class as usize;
        let shared = CAPS[class].saturating_sub(self.classes[class]);
        shared.min(owner.budget.saturating_sub(owner.spent))
    }

    /// Whether a thread is ready or runs.
    fn is_ready(&self, at: usize) -> bool {
        let thread = &self.threads[at];
        thread.wait == Wait::None && !thread.stopped && !thread.reaped
    }

    /// The caller whose delivered call a thread serves.
    fn served(&self, at: usize) -> Option<usize> {
        let serves = |caller: &Thread| matches!(caller.wait, Wait::Delivered(place) if self.places[place].bound == at);
        self.threads.iter().position(serves)
    }

    /// Whether the calls lead from a thread to another.
    fn reaches(&self, from: usize, to: usize) -> bool {
        match self.threads[from].wait {
            Wait::Queued(place) | Wait::Delivered(place) => {
                let next = self.places[place].bound;
                next == to || self.reaches(next, to)
            }
            _ => false,
        }
    }

    /// Brings the accounts to `now`: the ticks of the thread that runs go to
    /// it, to the owner of its context and to the class of that owner, and at
    /// each boundary every record and every class gets its budget back.
    fn charge(&mut self, now: u64) {
        while self.charged < now {
            let boundary = (self.charged / PERIOD + 1) * PERIOD;
            let ticks = now.min(boundary) - self.charged;
            if let Some(running) = self.running {
                let owner = self.context(running).0;
                self.threads[running].cpu += ticks;
                self.threads[owner].spent += ticks;
                self.classes[self.threads[owner].class as usize] += ticks;
            }
            self.charged += ticks;
            if self.charged == boundary {
                for thread in &mut self.threads {
                    thread.spent = thread.spent.saturating_sub(thread.budget);
                }
                for (spent, cap) in self.classes.iter_mut().zip(CAPS) {
                    *spent = spent.saturating_sub(cap);
                }
            }
        }
    }

    /// The thread that runs next at `now`, after a yield of the one that runs:
    /// a ready thread with credit of the highest effective class of all of
    /// them, or none when there is none.
    fn next(&mut self, now: u64) -> Option<usize> {
        let chosen = self.bench.next(now);
        self.charge(now);
        let named = |thread| (self.threads.iter()).position(|other| other.party.thread == thread);
        let chosen = chosen.map(|thread| named(thread).expect("a thread of the model"));
        let able = |at: &usize| self.is_ready(*at) && self.credit(*at) > 0;
        let class = |at: usize| self.context(at).2 as u8;
        let highest = (0..self.threads.len()).filter(able).map(class).min();
        assert_eq!(chosen.map(class), highest);
        assert!(chosen.is_none_or(|at| able(&at)));
        self.running = chosen;
        self.check();
        chosen
    }

    /// Makes a thread the one that runs at `now`.
    fn run(&mut self, at: usize, now: u64) {
        let mut yields = 0;
        while self.running != Some(at) {
            assert!(yields <= self.threads.len(), "{at} does not run");
            self.next(now);
            yields += 1;
        }
    }

    /// The handle of a thread with the right to an endpoint, installed when it
    /// has none.
    fn handle(&mut self, at: usize, place: usize, right: Rights) -> u64 {
        let thread = &self.threads[at];
        let known = |held: &&(usize, Rights, u64)| (held.0, held.1) == (place, right);
        if let Some(held) = thread.handles.iter().find(known) {
            return held.2;
        }
        let (party, endpoint, bench) = (thread.party, self.places[place].object, &self.bench);
        let empty = |slot: &u64| {
            let slot = (bench.tables).check_slot(&bench.table, &bench.buffer, party.process, *slot);
            slot.is_ok()
        };
        let slot = (HANDLES..SLOTS as u64).find(empty).expect("a slot");
        let handle = (self.bench).grant(party, slot, ObjectKind::Endpoint, endpoint, right);
        self.threads[at].handles.push((place, right, handle));
        handle
    }

    /// Deletes the capability in a slot of the table of a thread, if there is
    /// one, which is no live reply capability.
    fn clear(&mut self, at: usize, slot: u64) {
        let process = self.threads[at].party.process;
        let entry = self.bench.table.entry(process.slot, slot as u32);
        let words = entry.expect("a slot").words;
        if words[0] != 1 || words[2] != process.generation {
            return;
        }
        let (bench, capability) = (&mut self.bench, Handle(handle(slot, words[1])));
        let closed = (bench.tables).close(&bench.table, &mut bench.buffer, process, capability);
        assert_eq!(closed, Ok(()));
        bench.end(true);
        self.check();
    }

    /// Makes the next call of a thread transfer SIGNAL of its notification.
    fn offer(&mut self, at: usize, mode: TransferMode) {
        self.clear(at, SOURCE);
        let (party, kind) = (self.threads[at].party, ObjectKind::Notification);
        let object = self.threads[at].signal;
        let object = object.filter(|object| self.bench.is_live(*object, kind));
        let object = object.unwrap_or_else(|| self.bench.notification(party));
        let source = self.bench.grant(party, SOURCE, kind, object, GIVEN);
        let transfer = signal(source, mode).expect("a transfer");
        self.threads[at].signal = Some(object);
        self.threads[at].offer = Some(Offer {
            object,
            transfer,
            gone: false,
        });
    }

    /// Releases the notification of a thread, which its queued call may name.
    fn release_signal(&mut self, at: usize) {
        let (object, kind) = (self.threads[at].signal.take(), ObjectKind::Notification);
        if let Some(object) = object.filter(|object| self.bench.is_live(*object, kind)) {
            self.bench.release(object, kind);
            if let Some(offer) = &mut self.threads[at].offer {
                offer.gone = true;
            }
            self.check();
        }
    }

    /// `call` by a thread to an endpoint.
    fn call(&mut self, at: usize, place: usize, deadline: u64, now: u64) -> Operated {
        let caller = (self.threads[at].party, self.handle(at, place, SEND));
        self.run(at, now);
        let Place { bound, served, .. } = self.places[place];
        let waits = self.threads[bound].wait == Wait::Receiving(place);
        let expected = if bound == at {
            Err(IpcError::SelfCall)
        } else if self.reaches(bound, at) {
            Err(IpcError::Cycle)
        } else if deadline != 0 && deadline <= now {
            LATE
        } else if !served {
            CLOSED
        } else if waits && self.context(at).1 == 8 {
            Err(IpcError::LoanDepth)
        } else {
            BLOCKED
        };
        let (words, offer) = ([now, at as u64], self.threads[at].offer);
        self.bench.served = served;
        let transfer = offer.map(|offer| offer.transfer);
        let given = self.bench.call(caller, words, deadline, transfer, now);
        assert_eq!(given, expected, "{at} calls {place}");
        if given == BLOCKED {
            self.charge(now);
            self.running = None;
            let thread = &mut self.threads[at];
            (thread.words, thread.deadline) = (words, deadline);
            thread.wait = Wait::Queued(place);
            if waits {
                let results = self.bench.registers(self.threads[bound].party);
                self.threads[bound].results = results;
                self.deliver(at, place, results);
            } else {
                self.places[place].queue.push(at);
            }
        } else {
            self.threads[at].offer = None;
        }
        self.check();
        given
    }

    /// The delivery of the call of a thread, which lends its context to the
    /// bound thread of the endpoint. The results of the receive hold the words,
    /// a reply capability and the capability that the call transfers.
    fn deliver(&mut self, at: usize, place: usize, results: [u64; 6]) {
        let [status, reply, badge, first, second, received] = results;
        let caller = &mut self.threads[at];
        caller.wait = Wait::Delivered(place);
        assert_eq!((status, badge), (CODES.success, 0));
        assert_eq!([first, second], caller.words);
        let (answers, offer) = ((caller.party.thread, caller.replies), caller.offer.take());
        let server = &mut self.threads[self.places[place].bound];
        (server.wait, server.lender) = (Wait::None, Some(at));
        (server.reply, server.answers) = (Some(reply), answers);
        let party = server.party;
        assert_eq!(self.bench.answers(party, reply), answers);
        let Some(offer) = offer else {
            assert_eq!(received, 0);
            return;
        };
        let kind = ObjectKind::Notification;
        let found = (self.bench).lookup((party, received), kind, Rights::SIGNAL);
        assert_eq!(found.map(|found| found.object), Ok(offer.object));
    }

    /// `receive` by a thread from an endpoint. It ends the queued calls whose
    /// source is gone or whose loan would be too deep, and takes the next.
    fn receive(&mut self, at: usize, place: usize, deadline: u64, now: u64) -> Operated {
        let server = (self.threads[at].party, self.handle(at, place, RECEIVE));
        let serves = self.served(at).is_some();
        if !serves {
            self.threads[at].reply = None;
            self.clear(at, REPLY);
            self.clear(at, RECEIVED);
        }
        self.run(at, now);
        self.bench.served = self.places[place].served;
        let given = (self.bench).receive(server, deadline, [REPLY, RECEIVED], now);
        let expected = if serves {
            Err(IpcError::ReplyPending)
        } else if deadline != 0 && deadline <= now {
            LATE
        } else if !self.places[place].served {
            CLOSED
        } else {
            BLOCKED
        };
        while let (BLOCKED, Some(&caller)) = (expected, self.places[place].queue.first()) {
            if self.threads[caller].offer.is_some_and(|offer| offer.gone) {
                self.end(caller, Some(code(CODES.stale_reference)), now);
                self.refused[0] += 1;
            } else if self.context(caller).1 == 8 {
                self.end(caller, Some(code(CODES.loan_depth)), now);
                self.refused[1] += 1;
            } else {
                let Ok(Returned::Results(Outcome::Success(v))) = given else {
                    panic!("{at} takes no call of {place}: {given:?}");
                };
                self.charge(now);
                self.places[place].queue.remove(0);
                self.deliver(caller, place, [CODES.success, v[0], v[1], v[2], v[3], v[4]]);
                self.check();
                return given;
            }
        }
        assert_eq!(given, expected, "{at} receives from {place}");
        if given == BLOCKED {
            self.charge(now);
            self.running = None;
            let thread = &mut self.threads[at];
            (thread.wait, thread.deadline) = (Wait::Receiving(place), deadline);
        }
        self.check();
        given
    }

    /// `reply` by a thread with its last reply capability, which names no live
    /// object once its caller was reaped.
    fn reply(&mut self, at: usize, words: [u64; 2], now: u64) -> Operated {
        let reply = self.threads[at].reply.expect("a reply capability");
        self.run(at, now);
        let given = (self.bench).reply(self.threads[at].party, reply, words, now);
        if let Some(caller) = self.served(at) {
            assert_eq!(given, REPLIED);
            let results = [CODES.success, words[0], words[1], 0, 0, 0];
            self.end(caller, Some(results), now);
            self.threads[at].reply = None;
        } else {
            let caller = self.threads[at].answers.0;
            let gone = if self.bench.is_live(caller, ObjectKind::Thread) {
                IpcError::ReplyGone
            } else {
                IpcError::StaleReference
            };
            assert_eq!(given, Err(gone));
        }
        self.check();
        given
    }

    /// The end of what a thread waits for, with the results, or none. The end
    /// of a delivered call withdraws its loan first, with every loan further
    /// along the same context.
    fn end(&mut self, at: usize, results: Option<[u64; 6]>, now: u64) {
        let wait = core::mem::replace(&mut self.threads[at].wait, Wait::None);
        if let Wait::Queued(place) = wait {
            self.places[place].queue.retain(|caller| *caller != at);
        }
        if let Wait::Delivered(place) = wait {
            let (mut chain, mut lender) = (Vec::new(), at);
            let mut next = Some(self.places[place].bound);
            while let Some(borrower) = next {
                if self.threads[borrower].lender != Some(lender) {
                    break;
                }
                chain.push(borrower);
                next = match self.threads[borrower].wait {
                    Wait::Delivered(place) => Some(self.places[place].bound),
                    _ => None,
                };
                lender = borrower;
            }
            if self.running.is_some_and(|at| chain.contains(&at)) {
                self.charge(now);
            }
            for borrower in &chain {
                self.threads[*borrower].lender = None;
            }
            self.withdrawn[chain.len()] += 1;
            self.threads[at].replies += 1;
        }
        let thread = &mut self.threads[at];
        thread.offer = None;
        thread.results = results.unwrap_or(thread.results);
    }

    /// `settle` of a thread.
    fn settle(&mut self, at: usize, outcome: SettleOutcome, now: u64) -> Settled {
        let given = (self.bench).settle(self.threads[at].party.thread, outcome, now);
        if self.threads[at].wait == Wait::None {
            assert_eq!(given, Ok(SettleResult::None));
            return given;
        }
        assert_eq!(given, SETTLED);
        let results = match outcome {
            SettleOutcome::Timeout => Some(code(CODES.timeout)),
            SettleOutcome::Revoked(_) => Some(code(CODES.revoked)),
            SettleOutcome::Cancelled => None,
        };
        self.end(at, results, now);
        self.threads[at].stopped = outcome != TIMEOUT;
        if let SettleOutcome::Revoked(entry) = outcome {
            self.threads[at].paused = Some(entry);
        }
        self.check();
        given
    }

    /// Ends every wait whose deadline is not later than `now`, as the composer
    /// of the expiries does before each operation, but in the order of the
    /// threads and not of the deadlines.
    fn expire(&mut self, now: u64) {
        for at in 0..self.threads.len() {
            let Thread { wait, deadline, .. } = self.threads[at];
            if wait != Wait::None && deadline != 0 && deadline <= now {
                assert_eq!(self.settle(at, TIMEOUT, now), SETTLED);
            }
        }
    }

    /// `drain_step` of an endpoint: its receiver, its first queued call or the
    /// call to it that its bound thread serves ends with `PeerClosed`.
    fn drain(&mut self, place: usize, now: u64) -> DrainResult {
        let Place { object, bound, .. } = self.places[place];
        let receives = self.threads[bound].wait == Wait::Receiving(place);
        let served = |at: &usize| self.threads[*at].wait == Wait::Delivered(place);
        let first = (receives.then_some(bound))
            .or(self.places[place].queue.first().copied())
            .or(self.served(bound).filter(served));
        let given = self.bench.drain_step(object, now);
        let Some(first) = first else {
            let drained = DrainResult::Drained(self.threads[bound].party.thread);
            assert_eq!(given, Ok(drained));
            return drained;
        };
        assert_eq!(given, Ok(DrainResult::More));
        self.end(first, Some(code(CODES.peer_closed)), now);
        self.check();
        DrainResult::More
    }

    /// The deletion of the last reply capability of a thread, which ends the
    /// call that the thread still serves with `PeerClosed`.
    fn delete(&mut self, at: usize, now: u64) -> SettleResult {
        let reply = self.threads[at].reply.take().expect("a reply capability");
        let (caller, generation) = self.threads[at].answers;
        let given = if self.bench.is_live(caller, ObjectKind::Thread) {
            (self.bench).close_reply(self.threads[at].party, reply, now)
        } else {
            self.clear(at, REPLY);
            let deleted = self.bench.reply_deleted(caller, generation, now);
            deleted.expect("a deletion")
        };
        self.deleted(at, given, now);
        given
    }

    /// The result of a deletion of a reply capability of a thread.
    fn deleted(&mut self, at: usize, given: SettleResult, now: u64) {
        let served = self.served(at);
        let expected = served.map_or(SettleResult::None, |_| SettleResult::Settled);
        assert_eq!(given, expected);
        if let Some(caller) = served {
            self.end(caller, Some(code(CODES.peer_closed)), now);
        }
        self.check();
    }

    /// The first part of the destruction of a process: the kill of its thread,
    /// which leaves the scheduler. From then on its endpoints are not served.
    fn kill(&mut self, at: usize, now: u64) {
        self.settle(at, SettleOutcome::Cancelled, now)
            .expect("a kill");
        let killed = self.bench.kill(self.threads[at].party, now);
        assert_eq!(killed, Ok(SettleResult::None));
        if self.running == Some(at) {
            self.charge(now);
            self.running = None;
        }
        self.threads[at].stopped = true;
        for place in self.places.iter_mut().filter(|place| place.bound == at) {
            place.served = false;
        }
        self.check();
    }

    /// The teardown of the table of a process, step by step.
    fn teardown(&mut self, at: usize, now: u64) {
        let thread = &mut self.threads[at];
        let (party, mut next) = (thread.party, Some(0));
        thread.handles.clear();
        while let Some(slot) = next {
            let (ends, after) = self.bench.teardown_step(party, slot, now);
            for ended in ends {
                self.deleted(at, ended, now);
            }
            self.check();
            next = after;
        }
    }

    /// The last part of the destruction of a process whose table is empty: the
    /// release of its endpoints and its notification, and the reap.
    fn reap(&mut self, at: usize, now: u64) {
        self.release_signal(at);
        let kind = ObjectKind::Endpoint;
        for place in self.places.iter().filter(|place| place.bound == at) {
            if self.bench.is_live(place.object, kind) {
                self.bench.release(place.object, kind);
            }
        }
        self.check();
        self.bench.reap(self.threads[at].party, now);
        self.threads[at].reaped = true;
        self.check();
    }

    /// The deletion of every capability to an endpoint, as revocations make
    /// it: a thread that waits through one is paused first.
    fn forget(&mut self, place: usize, now: u64) {
        for at in 0..self.threads.len() {
            for held in self.threads[at].handles.clone() {
                let (to, right, capability) = held;
                if to != place {
                    continue;
                }
                let through = match self.threads[at].wait {
                    Wait::Queued(on) | Wait::Delivered(on) => (on, SEND),
                    Wait::Receiving(on) => (on, RECEIVE),
                    Wait::None => (usize::MAX, SEND),
                };
                if through == (place, right) {
                    let found = self
                        .bench
                        .found((self.threads[at].party, capability), right);
                    let revoked = SettleOutcome::Revoked(found.entry);
                    assert_eq!(self.settle(at, revoked, now), SETTLED);
                }
                self.threads[at].handles.retain(|other| *other != held);
                self.clear(at, capability & 0xffff);
            }
        }
        let slot = self.places[place].object.slot;
        let count = self.bench.table.capability_count(Pool::Endpoint, slot);
        assert_eq!(count, Some(0));
        self.renew();
    }

    /// A new endpoint in the place of each that the deletion of its last
    /// capability released, but for those of a dead thread.
    fn renew(&mut self) {
        for place in 0..self.places.len() {
            let Place { object, bound, .. } = self.places[place];
            let live = self.bench.is_live(object, ObjectKind::Endpoint);
            if self.places[place].served && !live {
                self.places[place] = self.place(bound);
            }
        }
    }

    /// The destruction of the process of a thread, and a new one with new
    /// endpoints in its place.
    fn replace(&mut self, at: usize, now: u64) {
        self.kill(at, now);
        let places: Vec<usize> = (0..self.places.len())
            .filter(|place| self.places[*place].bound == at)
            .collect();
        for &place in &places {
            while self.drain(place, now) == DrainResult::More {}
        }
        self.teardown(at, now);
        for &place in &places {
            self.forget(place, now);
        }
        self.reap(at, now);
        let Thread { class, budget, .. } = self.threads[at];
        self.threads[at] = self.spawn(class, budget);
        for place in places {
            self.places[place] = self.place(at);
        }
        self.check();
    }

    /// A call from a thread to the endpoint of another, which then receives it:
    /// the thread `to` runs on the context of the call.
    fn lend(&mut self, from: usize, to: usize, deadline: u64, now: u64) {
        assert_eq!(self.call(from, to, deadline, now), BLOCKED);
        self.receive(to, to, 0, now).expect("a call");
        assert_eq!(self.threads[from].wait, Wait::Delivered(to));
    }

    /// The spent of the own record of a thread with the period at which it is
    /// up to date, and the CPU time of the thread, as the ledger keeps them.
    fn account(&self, at: usize) -> ((u64, u64), u64) {
        let account = (self.bench.ledger).account(self.threads[at].party.thread);
        (account.spent, account.cpu)
    }

    /// The owner of the context that a thread borrows and the depth of the
    /// loan, as the ledger keeps them, or none.
    fn source(&self, at: usize) -> Option<(usize, u8)> {
        let account = (self.bench.ledger).account(self.threads[at].party.thread);
        let (owner, depth) = account.source?;
        let own = |thread: &Thread| thread.party.thread == owner;
        let owner = self.threads.iter().position(own);
        Some((owner.expect("a thread of the model"), depth))
    }

    /// Compares the model with what the kernel keeps after a write-back, but
    /// for the handles, the words and the transfers, which the operations
    /// compare where they use them. It also checks what holds after every one:
    /// each context has one holder that can run, each thread one call at most,
    /// the calls have no cycle, no capability is reserved and no thread waits
    /// on an endpoint without a capability.
    fn check(&mut self) {
        let boundaries = self.charged / PERIOD;
        let settled = |(spent, stamp): (u64, u64), budget: u64| {
            (stamp..boundaries).fold(spent, |spent, _| spent.saturating_sub(budget))
        };
        let slot = |at: usize| self.threads[at].party.thread.slot;
        let (mut holders, mut edges) = (Vec::new(), Vec::new());
        for (at, thread) in self.threads.iter().enumerate() {
            if thread.reaped {
                continue;
            }
            let (owner, depth, class) = self.context(at);
            let source = (depth > 0).then_some((owner, depth));
            assert_eq!(self.source(at), source, "the context of {at}");
            let kept = self.bench.ledger.account(thread.party.thread);
            assert_eq!(kept.effective, class, "the class of {at}");
            assert_eq!(kept.cpu, thread.cpu, "the time of {at}");
            let spent = settled(kept.spent, thread.budget);
            assert_eq!(spent, thread.spent, "the spent of {at}");
            let record = copies::reply_of(&self.bench.ipc, &self.bench.copies, thread.party.thread);
            let (call, kind, on) = match thread.wait {
                Wait::None => (CallState::None, WaitKind::None, None),
                Wait::Queued(on) => (CallState::Queued, WaitKind::Call, Some(on)),
                Wait::Delivered(on) => (CallState::Delivered, WaitKind::Call, Some(on)),
                Wait::Receiving(on) => (CallState::None, WaitKind::Receive, Some(on)),
            };
            assert_eq!(record.call, call, "the call of {at}");
            let receive = (kind == WaitKind::Receive).then_some(Receiver {
                party: thread.party,
                reply: REPLY,
                transfer: RECEIVED,
            });
            assert_eq!(record.receive, receive, "the receive of {at}");
            let wait = (self.bench.waits).waiting(&self.bench.w_copies, thread.party.thread);
            assert_eq!(wait.kind, kind, "the kind of the wait of {at}");
            let on = on.map(|on| self.places[on].object);
            assert!(on.is_none() || wait.source == on, "the endpoint of {at}");
            assert_eq!(record.generation, thread.replies, "the replies of {at}");
            assert_eq!(record.serving, self.served(at).map(slot), "served by {at}");
            edges.extend(record.serving.map(|caller| (caller, slot(at))));
            let (deadline, paused) =
                (self.bench.waits).limits(&self.bench.w_copies, thread.party.thread);
            assert_eq!(paused, thread.paused, "the pause of {at}");
            // A wait that has ended has no deadline, whatever its record keeps.
            let waits = thread.wait != Wait::None;
            assert!(!waits || deadline == thread.deadline, "the wait of {at}");
            let results = self.bench.registers(thread.party);
            assert_eq!(results, thread.results, "the results of {at}");
        }
        for (number, place) in self.places.iter().enumerate() {
            if self.threads[place.bound].reaped {
                continue;
            }
            let (bench, object) = (&self.bench, place.object);
            let record = copies::endpoint_of(&bench.ipc, &bench.copies, object);
            let queue = bench.queue(&record);
            assert!(
                queue
                    .iter()
                    .copied()
                    .eq(place.queue.iter().map(|at| slot(*at)))
            );
            assert_eq!(record.last, queue.last().copied());
            let receives = self.threads[place.bound].wait == Wait::Receiving(number);
            let receiver = receives.then_some(slot(place.bound));
            assert_eq!(record.receiver, receiver, "the receiver of {number}");
            edges.extend(queue.iter().map(|caller| (*caller, slot(place.bound))));
            if bench.table.capability_count(Pool::Endpoint, object.slot) == Some(0) {
                let on = [Wait::Queued, Wait::Delivered, Wait::Receiving].map(|on| on(number));
                let waits = self.threads.iter().any(|thread| on.contains(&thread.wait));
                assert!(!waits, "a wait on {number} without a capability");
            }
        }
        let next = |at: &u32| edges.iter().find(|edge| edge.0 == *at).map(|edge| edge.1);
        for (caller, server) in &edges {
            assert_eq!(edges.iter().filter(|edge| edge.0 == *caller).count(), 1);
            let mut path = core::iter::successors(Some(*server), next).take(edges.len());
            assert!(path.all(|at| at != *caller), "a cycle through {caller}");
        }
        for (class, cap) in [Class::Control, Class::Interactive, Class::Background]
            .into_iter()
            .zip(CAPS)
        {
            let spent = settled(self.bench.ledger.class_spent(class), cap);
            assert_eq!(spent, self.classes[class as usize], "{class:?}");
        }
        let entries = self.bench.table.entries().iter();
        assert!(
            entries
                .map(|entry| entry.words[0])
                .all(|state| state != 2 && state != 3)
        );
        for at in 0..self.threads.len() {
            let party = self.threads[at].party;
            let ready = !self.threads[at].reaped && self.bench.is_ready(party);
            assert_eq!(ready, self.is_ready(at), "{at} is ready");
            if ready {
                holders.push(self.context(at).0);
            }
        }
        for (at, owner) in holders.iter().enumerate() {
            assert!(!holders[..at].contains(owner), "two holders of {owner}");
        }
    }
}
