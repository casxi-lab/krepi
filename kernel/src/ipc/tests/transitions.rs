//! The transitions that compose the entries of the waits with those of this
//! module, of the scheduler and of the budget ledger: the settlement of the
//! deadlines that have passed before the operation, a wait or a sleep that
//! blocks, a signal, a drain, and the kill of a thread that waits.
//!
//! Feature: krepi.kernel.ipc
//!
//! The bench composes the entries in the order of the dispatch, also those that
//! no operation composes yet, and stands in for the lifecycle, which is
//! planned. A settlement takes the first wait of the deadline table while its
//! deadline has passed, each in a write set of its own. The times and the
//! budgets are small, so that a model counts them one tick after the other.

use super::*;
use crate::waits::{self, DrainTarget, Expiry, SignalTarget, WaitKind, WaitReturn, WaitsError};

/// The period of the small budgets.
const SMALL: u64 = 1_000;

/// The budgets of a period of 1,000 ticks, with a time slice of 900.
fn small(ceiling: Class) -> Setup {
    let budgets = ledger::Parameters {
        replenish_period: SMALL,
        control_cap: 200,
        interactive_cap: 100,
        background_cap: 600,
        kernel_margin: 100,
    };
    Setup {
        budgets,
        slice: 900,
        ceiling,
        ..Setup::standard()
    }
}

/// The kind of a capability to a notification.
pub(super) const NOTIFICATION: ObjectKind = ObjectKind::Notification;

/// What a wait gives.
pub(super) type Waited = Result<WaitReturn, WaitsError>;

/// What a wait gives that blocks its thread.
pub(super) const WAITS: Waited = Ok(WaitReturn::Blocked);

/// What a thread waits on.
#[derive(Clone, Copy, Debug)]
pub(super) enum On {
    /// The notification of a handle.
    Handle(u64),
    /// Its wait set.
    Set,
    /// Nothing: it sleeps.
    Nothing,
}

/// The results of a wait that ends with the bits.
pub(super) const fn bits(word: u64) -> [u64; 6] {
    [CODES.success, word, 0, 0, 0, 0]
}

/// The caller of an operation of the waits.
pub(super) fn caller_of(party: Party) -> waits::Party {
    let Party { thread, process } = party;
    waits::Party { thread, process }
}

impl Bench {
    /// A notification of `party`, and its handle with WAIT in the slot of its
    /// table.
    pub(super) fn waited(&mut self, party: Party, slot: u64) -> (ObjectRef, u64) {
        let object = self.notification(party);
        let handle = self.grant(party, slot, NOTIFICATION, object, Rights::WAIT);
        (object, handle)
    }

    /// Makes the thread that a completion gives ready, on the copies.
    pub(super) fn wake(&mut self, thread: Option<ObjectRef>, now: u64) {
        let (queues, ledger) = (&mut self.queues, &self.ledger);
        let (table, buffer) = (&self.table, &mut self.buffer);
        if let Some(thread) = thread {
            let woken = scheduler::enqueue(queues, ledger, table, buffer, thread, now);
            assert_eq!(woken, Ok(()));
        }
    }

    /// A signal of the kernel with the readiness of the thread that it gives, on
    /// the copies.
    pub(super) fn stage_signal(
        &mut self,
        object: ObjectRef,
        bits: u64,
        now: u64,
    ) -> Option<ObjectRef> {
        let (waits, copies, tables) = (&self.waits, &mut self.w_copies, &self.tables);
        let (table, buffer) = (&mut self.table, &mut self.buffer);
        let target = SignalTarget::Reference(object);
        let given = waits::signal(waits, copies, tables, table, buffer, target, bits);
        let given = given.expect("a live notification");
        self.wake(given, now);
        given
    }

    /// The same in a write set of its own.
    pub(super) fn notify(&mut self, object: ObjectRef, bits: u64, now: u64) -> Option<ObjectRef> {
        let given = self.stage_signal(object, bits, now);
        self.end(true);
        given
    }

    /// The wait of the running thread of `party`, on the copies, with its block
    /// when it blocks. For a wait set, whether a call is queued on each endpoint
    /// that it registers comes from `has_call`.
    pub(super) fn stage_wait(&mut self, party: Party, on: On, until: u64, now: u64) -> Waited {
        assert_eq!(self.current, Some(party.thread));
        let caller = caller_of(party);
        let sources = waits::sources(&self.waits, &self.w_copies, &mut self.table, caller);
        let has_call = |endpoint| self.has_call(endpoint).expect("a live endpoint");
        let queued = sources.map(|source| source.is_some_and(has_call));
        let (waits, copies, tables) = (&self.waits, &mut self.w_copies, &self.tables);
        let (table, buffer) = (&mut self.table, &mut self.buffer);
        let given = match on {
            On::Handle(handle) => waits::wait(
                waits, copies, tables, table, buffer, caller, handle, until, now,
            ),
            On::Set => waits::wait_set_wait(
                waits, copies, tables, table, buffer, caller, until, queued, now,
            ),
            On::Nothing => waits::sleep(waits, copies, table, buffer, caller, until, now),
        };
        if given == WAITS {
            let (queues, ledger) = (&mut self.queues, &mut self.ledger);
            assert_eq!(scheduler::block(queues, ledger, table, buffer, now), Ok(()));
        }
        given
    }

    /// The wait of the thread of `party`, which runs first, in a write set of
    /// its own.
    pub(super) fn wait(&mut self, party: Party, on: On, until: u64, now: u64) -> Waited {
        self.run(party, now);
        let given = self.stage_wait(party, on, until, now);
        self.end(given.is_ok());
        if given == WAITS {
            self.current = None;
        }
        given
    }

    /// A wait of the running thread of `party` through the handle, or its sleep
    /// without one, that blocks it, on the copies.
    fn stage_block(&mut self, party: Party, handle: Option<u64>, until: u64, now: u64) {
        let on = handle.map_or(On::Nothing, On::Handle);
        assert_eq!(self.stage_wait(party, on, until, now), WAITS);
    }

    /// The same in a write set of its own.
    fn block(&mut self, party: Party, handle: Option<u64>, until: u64, now: u64) {
        self.stage_block(party, handle, until, now);
        self.end(true);
        self.current = None;
    }

    /// The first wait of the deadline table.
    pub(super) fn first(&self) -> Option<Expiry> {
        waits::first_deadline(&self.waits, &self.w_copies)
    }

    /// The completion of the wait of `thread` at its generation, on the copies;
    /// the thread that it gives.
    pub(super) fn stage_complete(
        &mut self,
        thread: ObjectRef,
        generation: u64,
        outcome: Outcome,
    ) -> Option<ObjectRef> {
        let (waits, copies) = (&self.waits, &mut self.w_copies);
        let (table, buffer) = (&mut self.table, &mut self.buffer);
        let given = waits::complete(waits, copies, table, buffer, thread, generation, outcome);
        given.expect("a live thread")
    }

    /// The settlement of the first wait of the table, on the copies: `settle`
    /// for a call and a receive, and for the others the completion, with success
    /// for a sleep, and the readiness of the thread.
    pub(super) fn stage_expiry(&mut self, first: Expiry, now: u64) {
        let thread = first.thread;
        let outcome = match first.kind {
            WaitKind::Call | WaitKind::Receive => {
                assert_eq!(self.stage_settle(thread, TIMEOUT, now), SETTLED);
                return;
            }
            WaitKind::Sleep => Outcome::Success([0; 5]),
            _ => Outcome::Timeout,
        };
        let given = self.stage_complete(thread, first.generation, outcome);
        assert_eq!(given, Some(thread));
        self.wake(given, now);
    }

    /// `waits::drain` with the readiness of the thread that it gives, on the
    /// copies.
    pub(super) fn stage_release(&mut self, target: DrainTarget, now: u64) -> Option<ObjectRef> {
        let (waits, copies) = (&self.waits, &mut self.w_copies);
        let (table, buffer) = (&mut self.table, &mut self.buffer);
        let given = waits::drain(waits, copies, table, buffer, target);
        let given = given.expect("a live notification or an endpoint");
        self.wake(given, now);
        given
    }

    /// The same in a write set of its own.
    pub(super) fn drain(&mut self, target: DrainTarget, now: u64) -> Option<ObjectRef> {
        let given = self.stage_release(target, now);
        self.end(true);
        given
    }

    /// The expiry at the entry of a transition at `now`; the threads whose waits
    /// it ended, in their order.
    pub(super) fn expire(&mut self, now: u64) -> Vec<ObjectRef> {
        let mut settled = Vec::new();
        while let Some(first) = self.first().filter(|first| first.deadline <= now) {
            assert!(settled.len() < PARTIES, "an expiry without an end");
            self.stage_expiry(first, now);
            self.end(true);
            settled.push(first.thread);
        }
        settled
    }

    /// The return of a transition at `now`: a dispatch whose deadline has come,
    /// or that a readiness asks to stop, stops, and the CPU without one chooses,
    /// with the first deadline of the table as the external one. None when the
    /// dispatch goes on.
    fn turn(&mut self, now: u64) -> Option<Selection> {
        let external = self.first().map(|first| first.deadline);
        let (queues, ledger) = (&mut self.queues, &mut self.ledger);
        let (table, buffer) = (&self.table, &mut self.buffer);
        if self.current.is_some() && scheduler::preempt(queues, ledger, table, buffer, now).is_err()
        {
            self.end(false);
            return None;
        }
        let chosen = scheduler::choose(queues, ledger, table, buffer, now, external);
        let chosen = chosen.expect("no dispatch");
        self.end(true);
        self.current = match chosen {
            Selection::Thread(thread, _) => Some(thread),
            Selection::Idle(_) => None,
        };
        Some(chosen)
    }

    /// The kill of a thread that waits on this page, on the copies: the end of
    /// its wait with its removal from the scheduler.
    pub(super) fn stage_kill(&mut self, party: Party, now: u64) {
        self.stage_cancel(party);
        let (queues, ledger) = (&mut self.queues, &mut self.ledger);
        let (table, buffer) = (&self.table, &mut self.buffer);
        let removed = scheduler::remove(queues, ledger, table, buffer, party.thread, now);
        assert_eq!(removed, Ok(()));
    }

    /// `waits::cancel`, on the copies.
    pub(super) fn stage_cancel(&mut self, party: Party) {
        let (waits, copies) = (&self.waits, &mut self.w_copies);
        let (table, buffer) = (&mut self.table, &mut self.buffer);
        let ended = waits::cancel(waits, copies, table, buffer, party.thread);
        assert_eq!(ended, Ok(()));
    }

    /// The word of the notification and the slots of the threads in its waiter
    /// queue and in its direct queue.
    pub(super) fn queues_of(&self, object: ObjectRef) -> (u64, [Vec<u32>; 2]) {
        self.waits.notified(&self.w_copies, object)
    }

    /// The ticks that the thread of `party` can run at `now`.
    fn credit(&self, party: Party, now: u64) -> u64 {
        let available = ledger::available(&self.ledger, &self.table, party.thread, now);
        available.expect("a live thread").credit
    }
}

/// A budget of the model with the ticks spent of it: at each boundary it is
/// given back.
#[derive(Clone, Copy, Debug)]
struct Budget {
    /// The budget of a thread or the cap of a class.
    limit: u64,
    /// The ticks spent, less what was given back.
    spent: u64,
}

/// The model of the budgets: the ticks go one after the other to the thread
/// that runs, to the thread whose context it runs on and to the class of that
/// thread.
struct Model {
    /// The time up to which the ticks are counted.
    now: u64,
    /// Each thread with its class, its budget and the ticks that it has run.
    threads: Vec<(Party, Class, Budget, u64)>,
    /// The classes control, interactive and background.
    classes: [Budget; 3],
}

impl Model {
    /// The threads with their budgets, at the time 0.
    fn new(threads: &[(Party, Class, u64)]) -> Model {
        let of = |limit| Budget { limit, spent: 0 };
        let threads = threads.iter();
        Model {
            now: 0,
            threads: threads
                .map(|(p, class, b)| (*p, *class, of(*b), 0))
                .collect(),
            classes: [of(200), of(100), of(600)],
        }
    }

    /// The time goes on to `now` while the first thread runs on the context of
    /// the second, by their numbers, or while no thread runs.
    fn pass(&mut self, now: u64, runs: Option<(usize, usize)>) {
        while self.now < now {
            if let Some((thread, owner)) = runs {
                self.threads[thread].3 += 1;
                self.threads[owner].2.spent += 1;
                self.classes[self.threads[owner].1 as usize].spent += 1;
            }
            self.now += 1;
            if self.now.is_multiple_of(SMALL) {
                let budgets = self.threads.iter_mut().map(|thread| &mut thread.2);
                for budget in budgets.chain(&mut self.classes) {
                    budget.spent = budget.spent.saturating_sub(budget.limit);
                }
            }
        }
    }

    /// Checks that the ledger keeps the budgets of the model, while no dispatch
    /// has an interval that is not charged. It keeps each spent with the period
    /// up to which it is given back.
    fn check(&self, bench: &Bench) {
        let period = self.now / SMALL;
        let current = |(spent, stamp): (u64, u64), budget: Budget| {
            (stamp..period).fold(spent, |spent, _| spent.saturating_sub(budget.limit))
        };
        for (party, class, budget, cpu) in &self.threads {
            let account = bench.ledger.account(party.thread);
            assert_eq!(current(account.spent, *budget), budget.spent, "{class:?}");
            assert_eq!(account.cpu, *cpu, "{class:?}");
        }
        for class in [Class::Control, Class::Interactive, Class::Background] {
            let (spent, budget) = (
                bench.ledger.class_spent(class),
                self.classes[class as usize],
            );
            assert_eq!(current(spent, budget), budget.spent, "{class:?}");
        }
    }
}

/// A call of a thread of the class control to a thread of the class background,
/// which serves it on the context of the caller, up to the ceiling of its own
/// class, until the deadline: in the same period, and in the next one, after the
/// budget of the caller was used up and given back. The settlement gives the
/// caller its context with what the server has spent of it, and the server its
/// own record and class with its own spent as it was. The reply after it, in the
/// same transition, is refused and withdraws nothing. The budgets are those of
/// the model.
#[test]
fn a_call_that_expires_returns_the_lent_budget_whole() {
    for (deadline, ceiling) in [(80, Class::Control), (1_040, Class::Interactive)] {
        let mut bench = Bench::of(small(ceiling));
        let caller = bench.party_of(Class::Control, 100);
        let server = bench.party_of(Class::Background, 50);
        let other = bench.party_of(Class::Interactive, 60);
        let mut model = Model::new(&[
            (caller, Class::Control, 100),
            (server, Class::Background, 50),
            (other, Class::Interactive, 60),
        ]);
        let endpoint = bench.endpoint(server);
        let send = bench.grant(caller, 1, ObjectKind::Endpoint, endpoint, SEND);
        let receive = bench.grant(server, 0, ObjectKind::Endpoint, endpoint, RECEIVE);

        // The caller runs to 30, the other to 40 and the server to 45.
        assert_eq!(bench.turn(0), Some(Selection::Thread(caller.thread, 100)));
        let called = bench.call((caller, send), [7, 8], deadline, None, 30);
        assert_eq!(called, BLOCKED);
        let first = Selection::Thread(other.thread, deadline.min(90));
        assert_eq!(bench.turn(30), Some(first));
        bench.block(other, None, 9_000, 40);
        let second = Selection::Thread(server.thread, deadline.min(90));
        assert_eq!(bench.turn(40), Some(second));
        let before = bench.ledger.account(server.thread);
        let taken = bench.receive((server, receive), 0, [2, 3], 45);
        let values = [handle(2, 1), 0, 7, 8, 0];
        assert_eq!(taken, Ok(Returned::Results(Outcome::Success(values))));
        model.pass(30, Some((0, 0)));
        model.pass(40, Some((2, 2)));
        model.pass(45, Some((1, 1)));
        model.check(&bench);
        let own = bench.ledger.account(server.thread);
        assert_eq!((before.spent, own.spent), ((0, 0), (5, 0)));
        assert_eq!(
            (own.source, own.effective),
            (Some((caller.thread, 1)), ceiling)
        );
        assert_eq!(bench.credit(server, 45), 70);

        // The server runs on what is left of the budget of the caller.
        let stop = deadline.min(45 + 70);
        assert_eq!(bench.turn(45), Some(Selection::Thread(server.thread, stop)));
        model.pass(stop, Some((1, 0)));
        if stop < deadline {
            let idle = Selection::Idle(Some(SMALL));
            assert_eq!(bench.turn(stop), Some(idle));
            model.pass(SMALL, None);
            let again = Selection::Thread(server.thread, deadline);
            assert_eq!(bench.turn(SMALL), Some(again));
            model.pass(deadline, Some((1, 0)));
        }

        let first = bench
            .first()
            .map(|first| (first.thread, first.deadline, first.kind));
        assert_eq!(first, Some((caller.thread, deadline, WaitKind::Call)));
        assert_eq!(bench.expire(deadline), [caller.thread]);
        assert_eq!(bench.registers(caller), code(CODES.timeout));
        assert!(bench.is_ready(caller));
        model.check(&bench);
        let left = if deadline < SMALL {
            100 - 30 - 35
        } else {
            100 - 40
        };
        assert_eq!(bench.credit(caller, deadline), left);
        let after = bench.ledger.account(server.thread);
        assert_eq!((after.source, after.effective), (None, Class::Background));
        assert_eq!(after.spent, own.spent);
        bench.keeps(Err(IpcError::ReplyGone), |bench| {
            bench.stage_reply(server, handle(2, 1), [1, 2], deadline)
        });

        // Each runs on its own budget again.
        let next = Selection::Thread(caller.thread, deadline + left);
        assert_eq!(bench.turn(deadline), Some(next));
        bench.block(caller, None, 9_000, deadline + 10);
        model.pass(deadline + 10, Some((0, 0)));
        let credit = if deadline < SMALL { 45 } else { 50 };
        let next = Selection::Thread(server.thread, deadline + 10 + credit);
        assert_eq!(bench.turn(deadline + 10), Some(next));
        bench.block(server, None, 9_000, deadline + 30);
        model.pass(deadline + 30, Some((1, 1)));
        model.check(&bench);
    }
}

/// The kill of a thread that waits until 10. After the expiry at 10, in the same
/// transition, its wait has ended with the timeout and it was ready: its kill
/// changes no field of the waits. At 9 the kill ends the wait without a result
/// and without a thread that is ready, and nothing expires at 10. In neither
/// case does a later signal find a waiter.
#[test]
fn an_expiry_and_a_kill_end_a_wait_once_in_each_order() {
    for expires in [true, false] {
        let mut bench = Bench::new();
        let party = bench.party();
        let (object, handle) = bench.waited(party, 0);
        bench.run(party, 1);
        bench.block(party, Some(handle), 10, 1);
        let waiting = bench.queues_of(object);
        let slots = std::vec![party.thread.slot];
        assert_eq!(waiting, (0, [slots.clone(), slots]));
        if expires {
            assert_eq!(bench.expire(10), [party.thread]);
            assert_eq!(bench.registers(party), code(CODES.timeout));
            assert!(bench.is_ready(party));
            let before = bench.state();
            bench.stage_cancel(party);
            assert_eq!(bench.state().changed(&before), NOTHING);
            assert_eq!(bench.items(), 0);
        }
        let results = bench.registers(party);
        let before = bench.state();
        bench.stage_kill(party, if expires { 10 } else { 9 });
        bench.end(true);
        let changed = if expires {
            "scheduler"
        } else {
            "waits scheduler"
        };
        assert_eq!(bench.state().changed(&before), changed);
        assert_eq!(bench.registers(party), results);
        assert_eq!(results == NO_RESULT, !expires);
        assert!(!bench.is_ready(party));
        assert_eq!((bench.first(), bench.expire(10)), (None, Vec::new()));
        assert_eq!(bench.queues_of(object), (0, [Vec::new(), Vec::new()]));
        assert_eq!(bench.notify(object, 4, 10), None);
        assert_eq!(bench.queues_of(object), (4, [Vec::new(), Vec::new()]));
    }
}

/// A thread of the class control has used up its budget and waits, while one of
/// the class background runs. The budget that its readiness reads is that at the
/// time of the transition, not at the deadline or at the beginning of the wait.
/// A signal in the same period makes it ready at the tail, behind another thread
/// without budget, and asks for no stop. A signal in the next period, and there
/// too the transition that settles the deadline of the period before, make it
/// ready with its whole budget: the running thread stops, and it runs.
#[test]
fn a_wake_reads_the_budget_at_the_time_of_its_transition() {
    for (until, signal, now) in [(700, true, 200), (0, true, 1_050), (700, false, 1_050)] {
        let throttled = now < SMALL;
        let mut bench = Bench::of(small(Class::Interactive));
        let peer = bench.party_of(Class::Control, 50);
        let party = bench.party_of(Class::Control, 100);
        let lower = bench.party_of(Class::Background, 600);
        let (object, handle) = bench.waited(party, 0);
        assert_eq!(bench.turn(0), Some(Selection::Thread(peer.thread, 50)));
        if !throttled {
            bench.block(peer, None, 9_000, 50);
        }
        assert_eq!(bench.turn(50), Some(Selection::Thread(party.thread, 150)));
        bench.block(party, Some(handle), until, 150);
        assert_eq!(bench.credit(party, 150), 0);
        let stop = if until == 0 { 750 } else { until };
        assert_eq!(bench.turn(150), Some(Selection::Thread(lower.thread, stop)));
        if until == 0 {
            // The running thread uses its budget up and goes on in the next period.
            let idle = Selection::Idle(Some(SMALL));
            assert_eq!(bench.turn(750), Some(idle));
            let again = Selection::Thread(lower.thread, SMALL + 600);
            assert_eq!(bench.turn(SMALL), Some(again));
        }
        assert!(!bench.queues.ready(Class::Control).1);

        let (settled, result) = if signal {
            (Vec::new(), bits(6))
        } else {
            (std::vec![party.thread], code(CODES.timeout))
        };
        assert_eq!(bench.expire(now), settled);
        if signal {
            assert_eq!(bench.notify(object, 6, now), Some(party.thread));
        }
        assert_eq!(bench.registers(party), result);
        let (queue, asks) = bench.queues.ready(Class::Control);
        if throttled {
            assert_eq!(bench.credit(party, now), 0);
            assert_eq!(queue, [peer.thread.slot, party.thread.slot]);
            assert_eq!((asks, bench.turn(now)), (false, None));
        } else {
            assert_eq!(bench.credit(party, now), 100);
            assert_eq!((queue, asks), (std::vec![party.thread.slot], true));
            let chosen = Selection::Thread(party.thread, now + 100);
            assert_eq!(bench.turn(now), Some(chosen));
        }
    }
}

/// The largest write set that each composition reaches while no thread waits on
/// a wait set, with the bound of the contract. A signal and an expiry
/// that end a wait on a notification: the thread, its neighbours in the queues
/// and in the deadline table, the last thread of the run queue and the scheduler
/// record. A wait and a sleep that block a thread on the context of another: the
/// items of the entry, the scheduler record, the owner of the context and its
/// class. The compositions with a wait set, a drain or a revocation are in the
/// module `compositions`.
#[test]
fn the_largest_write_sets_of_the_compositions() {
    let mut bench = Bench::new();
    let owner = bench.party();
    let (object, handle) = bench.waited(owner, 0);
    let kind = ObjectKind::Notification;
    let [first, second, before, after] = bench.parties();
    let blocks = |bench: &mut Bench, party, handle, until, now| {
        bench.run(party, now);
        bench.block(party, handle, until, now);
    };
    for (party, until) in [(first, 1_000), (second, 3_000)] {
        let handle = bench.grant(party, 0, kind, object, Rights::WAIT);
        blocks(&mut bench, party, Some(handle), until, 10);
    }
    for (party, until) in [(before, 500), (after, 2_000)] {
        blocks(&mut bench, party, None, until, 10);
    }
    let count = |bench: &mut Bench, reached: usize, bound: usize| {
        let staged = bench.items();
        assert_eq!(staged, reached);
        assert!(staged <= bound);
    };
    // The thread, its notification, the next waiter and two sleepers.
    assert_eq!(bench.stage_signal(object, 1, 20), Some(first.thread));
    count(&mut bench, 5 + 2, 13);
    // The first of the table has the item of the table before it.
    assert_eq!(bench.expire(500), [before.thread]);
    let expiry = bench.first().expect("a wait with a deadline");
    assert_eq!(expiry.thread, first.thread);
    bench.stage_expiry(expiry, 1_000);
    count(&mut bench, 5 + 2, 13);

    // A server on the context of its caller, behind a waiter without a deadline.
    let server = bench.chain(1, 0, 500)[1];
    let own = bench.grant(server, 4, kind, object, Rights::WAIT);
    blocks(&mut bench, owner, Some(handle), 0, 500);
    bench.run(server, 500);
    bench.stage_block(server, Some(own), 4_000, 500);
    count(&mut bench, 5 + 3, 9);
    bench.stage_block(server, None, 4_000, 500);
    count(&mut bench, 3 + 3, 6);
}

/// A saved context that `validate` refuses takes no result of a signal or of an
/// expiry, and its thread is ready all the same.
#[test]
fn a_thread_with_a_refused_context_wakes_without_a_result() {
    let mut context = Setup::standard().context;
    context.elr = CODE - 4;
    let mut bench = Bench::of(Setup {
        context,
        ..Setup::standard()
    });
    let [woken, late, asleep] = bench.parties();
    let (object, handle) = bench.waited(woken, 0);
    let (_, other) = bench.waited(late, 0);
    for (party, handle) in [(woken, Some(handle)), (late, Some(other)), (asleep, None)] {
        bench.run(party, 1);
        bench.block(party, handle, 10, 1);
    }
    assert_eq!(bench.notify(object, 4, 9), Some(woken.thread));
    assert_eq!(bench.expire(10), [late.thread, asleep.thread]);
    for party in [woken, late, asleep] {
        assert_eq!(bench.registers(party), NO_RESULT);
        assert!(bench.is_ready(party));
    }
}
