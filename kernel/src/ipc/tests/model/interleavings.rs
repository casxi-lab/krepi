//! Two events that meet at one call, in each order that can happen, and the
//! budgets of the threads of a call that ends. The model of the parent module
//! is compared with the kernel after every write-back; the values below are
//! those that the contract gives for the case.
//!
//! Feature: krepi.kernel.ipc

use super::*;

impl World {
    /// The result registers of a thread.
    fn registers(&self, at: usize) -> [u64; 6] {
        self.bench.registers(self.threads[at].party)
    }

    /// The ticks that the own record of a thread has spent.
    fn spent(&self, at: usize) -> u64 {
        self.account(at).0.0
    }

    /// The ticks that a thread can run at `now`.
    fn available(&self, at: usize, now: u64) -> u64 {
        let (bench, thread) = (&self.bench, self.threads[at].party.thread);
        let available = ledger::available(&bench.ledger, &bench.table, thread, now);
        available.expect("a live thread").credit
    }

    /// The items of the write set in which the call of a thread times out.
    fn items(&mut self, at: usize, now: u64) -> usize {
        let thread = self.threads[at].party.thread;
        assert_eq!(self.bench.stage_settle(thread, TIMEOUT, now), SETTLED);
        self.bench.items()
    }

    /// Checks that a reply of the thread that runs is refused, since its call
    /// has ended, and changes nothing.
    fn refuses_the_reply(&mut self, at: usize, now: u64) {
        let (party, reply) = (self.threads[at].party, self.threads[at].reply);
        let reply = reply.expect("a reply capability");
        assert_eq!(self.running, Some(at));
        self.bench.keeps(Err(IpcError::ReplyGone), |bench| {
            bench.stage_reply(party, reply, [1, 2], now)
        });
    }
}

/// The deadline of a delivered call and the reply of its server at one time:
/// the call ends with `Timeout`, and the reply is refused. The server goes on
/// under its own class, below that of its caller, which runs next.
#[test]
fn a_timeout_comes_before_a_reply_at_its_time() {
    let mut world = World::new(&[(Class::Interactive, 50_000), (Class::Background, 20_000)]);
    let [caller, server] = [0, 1];
    world.run(caller, 0);
    world.lend(caller, server, 10, 1);
    assert_eq!(world.source(server), Some((caller, 1)));
    assert_eq!(world.next(3), Some(server));
    assert!(!world.bench.reschedules(9));
    assert_eq!(world.settle(caller, TIMEOUT, 10), SETTLED);
    assert_eq!(world.registers(caller), code(CODES.timeout));
    assert_eq!((world.spent(caller), world.source(server)), (10, None));
    assert!(world.bench.reschedules(10));
    world.refuses_the_reply(server, 10);
    assert_eq!(world.next(12), Some(caller));
    assert_eq!((world.spent(caller), world.spent(server)), (10, 2));
}

/// The kill of a caller and the reply to its call: the first of them ends the
/// call, the other finds no call, and the budget that comes back is the same.
#[test]
fn a_kill_and_a_reply_end_a_call_once_in_either_order() {
    let [caller, server] = [0, 1];
    let budgets = [true, false].map(|killed_first| {
        let mut world = World::of(2);
        world.lend(caller, server, 0, 5);
        if killed_first {
            let killed = world.settle(caller, SettleOutcome::Cancelled, 20);
            assert_eq!(killed, SETTLED);
            assert!(!world.bench.is_ready(world.threads[caller].party));
            world.refuses_the_reply(server, 20);
            assert_eq!(world.registers(caller), NO_RESULT);
        } else {
            assert_eq!(world.reply(server, [5, 6], 20), REPLIED);
            let killed = world.settle(caller, SettleOutcome::Cancelled, 20);
            assert_eq!(killed, Ok(SettleResult::None));
            let results = [CODES.success, 5, 6, 0, 0, 0];
            assert_eq!(world.registers(caller), results);
        }
        assert_eq!(world.withdrawn[..2], [0, 1]);
        [caller, server].map(|at| world.account(at))
    });
    assert_eq!(budgets[0], budgets[1]);
    assert_eq!(budgets[0].map(|(spent, _)| spent), [(15, 0), (0, 0)]);
}

/// The destruction of a server with a served call and a queued one, where the
/// deletion of the reply capability and the drain of the endpoint can come in
/// either order: both calls end with `PeerClosed`, the served one once, and a
/// call between two steps ends at once.
#[test]
fn the_deleted_reply_and_the_drain_of_a_dead_server_end_its_call_once() {
    let [caller, queued, server, other] = [0, 1, 2, 3];
    for drained_first in [true, false] {
        let mut world = World::of(4);
        world.lend(caller, server, 0, 5);
        assert_eq!(world.call(queued, server, 0, 5), BLOCKED);
        world.run(server, 5);
        world.kill(server, 20);
        assert_eq!(world.source(server), Some((caller, 1)));
        let deleted = if drained_first {
            SettleResult::None
        } else {
            SettleResult::Settled
        };
        let mut left = vec![queued];
        if drained_first {
            left.push(caller);
        } else {
            assert_eq!(world.delete(server, 20), deleted);
        }
        while !left.is_empty() {
            assert_eq!(world.call(other, server, 0, 20), CLOSED);
            assert_eq!(world.drain(server, 20), DrainResult::More);
            let ended = left.remove(0);
            assert_eq!(world.registers(ended), code(CODES.peer_closed));
        }
        assert_eq!(world.call(other, server, 0, 20), CLOSED);
        let bound = world.threads[server].party.thread;
        assert_eq!(world.drain(server, 20), DrainResult::Drained(bound));
        if drained_first {
            assert_eq!(world.delete(server, 20), deleted);
        }
        assert_eq!(world.withdrawn[..2], [0, 1]);
        assert_eq!(
            [caller, queued, server].map(|at| world.spent(at)),
            [15, 0, 0]
        );
        assert_eq!(world.registers(caller), code(CODES.peer_closed));
        assert_eq!(world.source(server), None);
    }
}

/// The calls of A to B, B to C and C to D run on the context of A until that
/// of B to C ends. D then lends its own context along eight more calls. The
/// end of the call of C to D withdraws none of them, and that of the call of D
/// all eight in one write set; the calls after it end without a loan.
#[test]
fn a_thread_lends_its_own_context_after_the_end_of_a_call_upstream() {
    let [a, b, c, d] = [0, 1, 2, 3];
    let mut world = World::of(13);
    for at in a..d {
        world.lend(at, at + 1, 0, 10);
    }
    assert_eq!(
        [b, c, d].map(|at| world.source(at)),
        [1, 2, 3].map(|n| Some((a, n)))
    );
    assert_eq!(world.settle(b, TIMEOUT, 20), SETTLED);
    let sources = [b, c, d].map(|at| world.source(at));
    assert_eq!(sources, [Some((a, 1)), None, None]);
    for at in d..d + 8 {
        world.lend(at, at + 1, 0, 30);
    }
    assert_eq!(world.receive(12, 12, 0, 30), BLOCKED);
    assert_eq!(world.call(11, 12, 0, 30), Err(IpcError::LoanDepth));
    let lent = |world: &World| (1..=8).all(|n| world.source(d + n as usize) == Some((d, n)));
    assert!(lent(&world));
    assert_eq!(world.settle(c, TIMEOUT, 40), SETTLED);
    assert!(lent(&world));
    assert!(world.bench.is_ready(world.threads[c].party));
    assert!(world.items(d, 50) <= 17);
    for at in d..d + 8 {
        assert_eq!(world.settle(at, TIMEOUT, 50), SETTLED);
        assert!((d..=d + 8).all(|at| world.source(at).is_none()));
    }
    let mut withdrawn = [0; 9];
    // The call of B withdrew two, that of D eight, and eight calls none.
    (withdrawn[2], withdrawn[8], withdrawn[0]) = (1, 1, 8);
    assert_eq!(world.withdrawn, withdrawn);
}

/// A chain of eight loans. The last thread calls a receiver that waits, which
/// is refused and changes nothing, and then an endpoint whose thread receives
/// later: that call ends with the error, and the receive takes the next. The
/// timeout of the first call withdraws the eight loans in one write set.
#[test]
fn the_ninth_loan_is_refused_and_the_eight_end_with_the_first_call() {
    let mut world = World::of(12);
    let [first, last, waits, late, next] = [0, 8, 9, 10, 11];
    for at in first..last {
        world.lend(at, at + 1, if at == first { 40 } else { 0 }, 10);
    }
    assert_eq!(world.receive(waits, waits, 0, 10), BLOCKED);
    let caller = (world.threads[last].party, world.handle(last, waits, SEND));
    world.run(last, 20);
    world.bench.keeps(Err(IpcError::LoanDepth), |bench| {
        bench.stage_call(caller, [0, 0], 0, None, 20)
    });
    for at in [last, next] {
        assert_eq!(world.call(at, late, 0, 20), BLOCKED);
    }
    let taken = Outcome::Success([handle(REPLY, 1), 0, 20, next as u64, 0]);
    assert_eq!(
        world.receive(late, late, 0, 30),
        Ok(Returned::Results(taken))
    );
    assert_eq!(world.registers(last), code(CODES.loan_depth));
    assert!(world.bench.is_ready(world.threads[last].party));
    assert_eq!(world.source(late), Some((next, 1)));
    assert!((1..=8).all(|n| world.source(n as usize) == Some((first, n))));
    assert!(world.items(first, 40) <= 17);
    assert_eq!(world.settle(first, TIMEOUT, 40), SETTLED);
    assert!((1..=8).all(|at| world.source(at).is_none()));
    assert_eq!(world.withdrawn, [0, 0, 0, 0, 0, 0, 0, 0, 1]);
}

/// Three queued calls, where the second times out and the object that the
/// first transfers is released before the receive: the second leaves the
/// queue, the first ends with the error and the receive takes the third. The
/// two calls that end have lent nothing, so no budget changes until then.
#[test]
fn a_receive_takes_the_call_that_a_timeout_and_a_released_source_leave() {
    let mut world = World::of(4);
    let [first, second, third, server] = [0, 1, 2, 3];
    world.offer(first, TransferMode::Copy);
    for (at, deadline) in [(first, 0), (second, 5), (third, 0)] {
        assert_eq!(world.call(at, server, deadline, 1), BLOCKED);
    }
    let budgets = world.bench.ledger.snapshot();
    assert_eq!(world.settle(second, TIMEOUT, 5), SETTLED);
    assert_eq!(world.places[server].queue, [first, third]);
    world.release_signal(first);
    assert!(world.bench.ledger.snapshot() == budgets);
    let accounts = [first, second, third].map(|at| world.account(at));
    let taken = Outcome::Success([handle(REPLY, 1), 0, 1, third as u64, 0]);
    assert_eq!(
        world.receive(server, server, 0, 5),
        Ok(Returned::Results(taken))
    );
    assert_eq!(world.registers(first), code(CODES.stale_reference));
    assert_eq!(world.registers(second), code(CODES.timeout));
    assert_eq!([first, second, third].map(|at| world.account(at)), accounts);
    assert_eq!(world.source(server), Some((third, 1)));
}

/// A pending revocation of the parent of the capability of a delivered call: the
/// caller is paused through its own entry and gets its context back in the same
/// write set, so the server goes on with its own budget, and its reply is
/// refused.
#[test]
fn a_revocation_pauses_a_caller_that_has_its_context_back() {
    let mut world = World::of(2);
    let [caller, server] = [0, 1];
    let (party, endpoint) = (world.threads[caller].party, world.places[server].object);
    let all = Rights(SEND.0 | Rights::GRANT.0 | Rights::REVOKE.0);
    let parent = (world.bench).grant(party, 14, ObjectKind::Endpoint, endpoint, all);
    let send = (party, world.bench.derive((party, parent), 15, SEND, 0));
    world.threads[caller].handles.push((server, SEND, send.1));
    world.lend(caller, server, 0, 5);
    let entry = world.bench.found(send, SEND).entry;
    world.bench.mark(party, parent);
    let revoked = world.settle(caller, SettleOutcome::Revoked(entry), 20);
    assert_eq!(revoked, SETTLED);
    assert_eq!((world.spent(caller), world.source(server)), (15, None));
    let (waits, copies) = (&world.bench.waits, &world.bench.w_copies);
    assert_eq!(waits.limits(copies, send.0.thread).1, Some(entry));
    assert!(!world.bench.is_ready(send.0));
    assert_eq!(world.registers(caller), code(CODES.revoked));
    world.refuses_the_reply(server, 30);
    assert_eq!(world.next(40), Some(server));
    assert_eq!((world.spent(caller), world.spent(server)), (15, 20));
}

/// A server on the context of a caller whose budget is used up does not run,
/// not on its own budget either, until the next period. Its time across the
/// boundary after that is charged to its caller, period by period.
#[test]
fn a_server_waits_for_the_budget_of_its_caller() {
    let mut world = World::of(2);
    let [caller, server] = [0, 1];
    world.run(caller, 0);
    world.lend(caller, server, 0, 20_000);
    assert_eq!(world.next(50_000), None);
    assert!(world.bench.is_ready(world.threads[server].party));
    assert_eq!((world.spent(caller), world.spent(server)), (50_000, 0));
    assert_eq!(world.next(999_999), None);
    assert_eq!(world.available(server, 999_999), 0);
    assert_eq!(world.available(server, 1_000_000), 50_000);
    assert_eq!(world.next(1_940_000), Some(server));
    // 60,000 ticks before the boundary, of which the budget covers 50,000, and
    // 10 after it.
    assert_eq!(world.reply(server, [1, 2], 2_000_010), REPLIED);
    assert_eq!(world.account(caller).0, (10_010, 2));
    assert_eq!(world.bench.ledger.class_spent(Class::Interactive), (10, 2));
    assert_eq!(world.account(server).1, 30_000 + 60_010);
    assert_eq!(world.spent(server), 0);
    assert_eq!(world.available(caller, 2_000_010), 50_000 - 10_010);
}

/// A thread whose budget was used up, and whose queued call, delivered call or
/// receive ends in the next period, is ready with its new budget and preempts a
/// thread of a lower class: the credit at the time of the end counts, not that
/// of an earlier period. The flag shows it for these ends alone: a call blocks
/// its caller after it has made the receiver ready, and a receive that has
/// refused a call blocks or moves to the context of the next one, so what
/// either leaves in the flag does not depend on the thread that it wakes.
#[test]
fn a_thread_that_wakes_with_a_new_budget_preempts_a_lower_class() {
    let lower = (Class::Background, 20_000);
    let [waiter, server, other] = [0, 1, 2];
    let waits = [
        Wait::Queued(server),
        Wait::Delivered(server),
        Wait::Receiving(waiter),
    ];
    for wait in waits {
        let mut world = World::new(&[(Class::Interactive, 50_000), lower, lower]);
        world.run(waiter, 0);
        let blocked = match wait {
            Wait::Receiving(place) => world.receive(waiter, place, 1_000_100, 50_000),
            _ => world.call(waiter, server, 1_000_100, 50_000),
        };
        assert_eq!(blocked, BLOCKED);
        if wait == Wait::Delivered(server) {
            world.receive(server, server, 0, 50_000).expect("a call");
            // The server waits as well, so only the third thread can run.
            assert_eq!(world.call(server, other, 0, 50_000), BLOCKED);
        }
        assert_eq!(world.threads[waiter].wait, wait);
        assert_eq!(world.available(waiter, 50_000), 0);
        let runs = world.next(1_000_000);
        assert!(runs == Some(server) || runs == Some(other), "{runs:?}");
        assert!(!world.bench.reschedules(1_000_100));
        assert_eq!(world.settle(waiter, TIMEOUT, 1_000_100), SETTLED);
        assert!(world.bench.reschedules(1_000_100));
        assert_eq!(world.next(1_000_100), Some(waiter));
    }
}

/// The destruction of a server that waits in a call of its own, with a served
/// call and queued calls on two endpoints: each step leaves one holder for
/// each context, and the caller of the served call gets its budget back, less
/// the ticks of the threads that ran on it.
#[test]
fn the_death_of_a_server_returns_the_budget_of_its_caller() {
    let mut world = World::of(5);
    let [caller, server, onward, first, second] = [0, 1, 2, 3, 4];
    let more = world.bind(server);
    world.run(server, 0);
    world.run(caller, 50);
    world.lend(caller, server, 0, 150);
    world.lend(server, onward, 0, 350);
    assert_eq!(world.source(onward), Some((caller, 2)));
    assert_eq!(world.call(first, server, 0, 650), BLOCKED);
    assert_eq!(world.call(second, more, 0, 650), BLOCKED);
    world.run(onward, 660);
    // 50 ticks of the server alone; on the context of the caller, 100 of its
    // own, 200 of the server and 300 of the thread that the server calls.
    assert_eq!([server, caller].map(|at| world.spent(at)), [50, 600]);
    world.kill(server, 700);
    assert_eq!(world.source(onward), None);
    assert_eq!(world.source(server), Some((caller, 1)));
    for (place, ends) in [(more, 1), (server, 2)] {
        for _ in 0..ends {
            assert_eq!(world.drain(place, 700), DrainResult::More);
        }
        assert_ne!(world.drain(place, 700), DrainResult::More);
    }
    assert_eq!((world.spent(caller), world.spent(server)), (640, 50));
    assert_eq!(world.source(server), None);
    world.teardown(server, 700);
    world.reap(server, 700);
    for ended in [caller, first, second] {
        assert_eq!(world.registers(ended), code(CODES.peer_closed));
        assert!(world.bench.is_ready(world.threads[ended].party));
    }
    assert_eq!(world.available(caller, 700), 50_000 - 640);
    world.run(caller, 800);
    assert_eq!((world.spent(caller), world.spent(onward)), (640, 100));
    let class = world.bench.ledger.class_spent(Class::Interactive);
    assert_eq!(class, (50 + 640 + 100, 0));
}

/// The destruction of a caller whose call was lent on to a second thread: the
/// kill returns the context in its write set, before the process is reaped,
/// and both servers go on with their own budgets.
#[test]
fn the_kill_of_a_caller_returns_its_budget_before_its_reap() {
    let mut world = World::of(3);
    let [caller, server, onward] = [0, 1, 2];
    world.run(caller, 0);
    world.lend(caller, server, 0, 100);
    world.lend(server, onward, 0, 300);
    assert_eq!(world.available(onward, 300), 50_000 - 300);
    let killed = world.settle(caller, SettleOutcome::Cancelled, 600);
    assert_eq!(killed, SETTLED);
    assert_eq!([server, onward].map(|at| world.source(at)), [None, None]);
    assert_eq!(world.available(caller, 600), 50_000 - 600);
    world.kill(caller, 600);
    world.teardown(caller, 600);
    world.reap(caller, 600);
    assert_eq!(world.next(1_000), Some(onward));
    assert_eq!([server, onward].map(|at| world.spent(at)), [0, 400]);
    let (party, reply) = (world.threads[server].party, world.threads[server].reply);
    assert_eq!(world.reply(onward, [1, 2], 1_000), REPLIED);
    world.run(server, 1_000);
    let reply = reply.expect("a reply capability");
    world.bench.keeps(Err(IpcError::StaleReference), |bench| {
        bench.stage_reply(party, reply, [1, 2], 1_000)
    });
}
