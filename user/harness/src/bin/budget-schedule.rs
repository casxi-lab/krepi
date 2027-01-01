//! The root program of the test image of budgets, scheduling, calls and waits: with two
//! children it makes each operation of calls and waits at EL0, and then the image judges
//! the schedule of the three threads, which spin.
//!
//! Feature: krepi.kernel.scheduling
//! Feature: krepi.kernel.ipc
//! Feature: krepi.kernel.waits
//!
//! The root, of the class control, serves a client, of the class interactive, and has a
//! waiter, of the class background, each with the cap of its class as its budget. A check
//! of a report fails for a check of the child too. None is about how far two readings of
//! the counter lie apart, and the order of two threads needs to hold once, since a stop of
//! the host may use the budget of the root up. The bits:
//!
//! - `ipc-round-trip`: the caller runs in a receive (0), which gives the reply, the badge,
//!   the words and no capability (1); the reply passes (2), the client has its words (3),
//!   and a second one is refused (4);
//! - `ipc-transfer`: with deadlines, a copy (0 to 3) and a move (4 to 7) come, signal and
//!   close, and the reply passes; the client keeps its handle (4) and loses it (8);
//! - `ipc-loan`: the server runs beyond its own budget in a period;
//! - `wait-sources`: with the notification and the endpoint in a wait set (0), a call makes
//!   the one ready (1) and comes (2), and a signal the other (3); the endpoint leaves the
//!   set once (4), not twice (5); the client signals (6), and the bits stay (7) until a
//!   wait takes them (8);
//! - `revoked`: a wait without a deadline (0), whose capability the root withdraws (1),
//!   ends with that status, and the handle is then refused (2);
//! - `refused`: `call`, `receive`, `reply`, `signal`, `wait`, `wait_set_add`,
//!   `wait_set_remove` and `wait_set_wait` refuse an argument, and the later steps pass;
//! - `wait-timeout`: without bits a wait times out (0), not before its deadline (1), at an
//!   interrupt of a child at that time (2), while the client waits without one (3);
//! - `wait-set`: the client waits on its wait set (0), and a signal (1) makes its position
//!   alone ready (2);
//! - `wait-signal`: the client waits (0), a signal (1) gives it the bits (2), and the
//!   server first runs on until it blocks (3);
//! - `preemption`: a sleep passes (0), not before its deadline (1), and the root runs
//!   first after the interrupt of a child at that time (2); a signal of the client gives
//!   it the bits (3), and it runs on before the client does (4).
//!
//! The image writes the others at the end, two of them by its module `periods`.

#![cfg_attr(target_os = "none", no_std, no_main)]

#[cfg(target_os = "none")]
mod root {
    use krepi_abi::class::{BACKGROUND, INTERACTIVE};
    use krepi_abi::operation::{CLOSE, CREATE_ENDPOINT, CREATE_NOTIFICATION, DERIVE, REPLY};
    use krepi_abi::operation::{REVOKE, SLEEP, WAIT, WAIT_SET_WAIT};
    use krepi_abi::right::{self, GRANT, SEND, SIGNAL};
    use krepi_abi::status::{INVALID_ARGUMENT, INVALID_HANDLE, INVALID_STATE, OK, TIMED_OUT};
    use krepi_harness::{BITS, CLIENT, LAST, ROOT, THREAD, WAITER, WATCH, WORDS, call, check};
    use krepi_harness::{counter, ended, finish, handle, later, operate, receive, reply, signal};
    use krepi_harness::{spawn, wait, wait_set_add, wait_set_remove, wait_set_wait};

    const ENDPOINT: u64 = handle(2, 1);
    const NOTE: u64 = handle(3, 1);
    /// The notification of the waiter.
    const LENT: u64 = handle(4, 1);
    /// The slots for a reply and for a transfer.
    const REPLIES: u64 = 10;
    const GIVEN: u64 = 11;
    const PASSED: [u64; 6] = ended(OK);
    const REFUSED: [u64; 6] = ended(INVALID_ARGUMENT);

    /// The registers of a call that passes with the result `result`.
    const fn gives(result: u64) -> [u64; 6] {
        [OK, result, 0, 0, 0, 0]
    }

    /// The server, with the number of its receives and whether one of them has blocked: a
    /// stop of the host may take the budget of the root, and a child then runs before it.
    struct Server(u64, bool);

    impl Server {
        /// The next call, by a receive in which its caller runs.
        fn next(&mut self) -> [u64; 6] {
            self.0 += 1;
            let got = receive(ENDPOINT, later(800), REPLIES, GIVEN);
            self.1 |= call(LAST, 0, 0).0 == 2 * got[2];
            got
        }

        /// The counter of the child `child` in its report, the next call, with the
        /// capability `given`, or 0; none for a report with a failed check.
        fn report(&mut self, child: u64, given: u64) -> Option<u64> {
            let got = self.next();
            let asked = [OK, handle(REPLIES, self.0), child, 0, got[4], given];
            (got == asked).then_some(got[4])
        }

        /// Whether a report of the client has no failed check, and comes after `mine`.
        fn after(&mut self, mine: u64) -> [bool; 2] {
            let other = self.report(CLIENT, 0);
            [other.is_some(), other.is_some_and(|other| mine <= other)]
        }

        /// Whether the reply to the last call passes.
        fn reply(&self) -> bool {
            reply(handle(REPLIES, self.0), [0; 2]) == PASSED
        }
    }

    /// Sleeps until the child `child` has made `calls` calls: whether it has.
    fn blocked(child: u64, calls: u64) -> bool {
        (0..400).any(|_| {
            operate(SLEEP, [later(1), 0, 0, 0, 0]);
            call(LAST, child, 0).0 == calls
        })
    }

    /// The bits of an operation that ends at its deadline with `status`. It is made again
    /// when no child ran then, as on an idle CPU.
    fn timed(status: u64, operation: impl Fn(u64) -> [u64; 6]) -> [bool; 3] {
        let attempt = |_| {
            let deadline = later(1);
            let (results, now) = (operation(deadline), counter().0);
            let (entry, of) = call(LAST, 0, 0);
            let interrupt = entry > 1 && entry % 2 == 1 && of == deadline;
            [results == ended(status), now >= deadline, interrupt]
        };
        let idle = [true, true, false];
        let mut attempts = (0..400).map(attempt);
        attempts.find(|held| *held != idle).unwrap_or(idle)
    }

    /// Spins until the judgement is over or the root has run beyond its budget: whether
    /// it has. It asks once in 50 ms alone, so that an interrupt ends each budget.
    fn watch() -> bool {
        let mut state = call(WATCH, 1, 0);
        while state == (0, 0) {
            let pause = later(10);
            while counter().0 < pause {}
            state = call(WATCH, 0, 0);
        }
        state.1 == 1
    }

    /// The program's entry, which `_start` calls.
    #[unsafe(no_mangle)]
    extern "C" fn root_main(_: u64, _: u64, _: u64) -> ! {
        let made = [
            operate(CREATE_ENDPOINT, [ROOT, THREAD, 2, 0, 0]),
            operate(CREATE_NOTIFICATION, [ROOT, 3, 0, 0, 0]),
            operate(CREATE_NOTIFICATION, [ROOT, 4, 0, 0, 0]),
            operate(DERIVE, [ENDPOINT, SEND | GRANT, 5, CLIENT, 0]),
            operate(DERIVE, [ENDPOINT, SEND | GRANT, 6, WAITER, 0]),
        ];
        assert!(made == [2, 3, 4, 5, 6].map(|slot| gives(handle(slot, 1))));
        let (second, all) = (counter().2, SIGNAL | right::WAIT | GRANT);
        let client = [[handle(5, 1), SEND, 2, 0, 0], [NOTE, all, 3, 0, 0]];
        spawn(CLIENT, 16, INTERACTIVE, [0, second / 20, 0], &client);
        let waiter = [[handle(6, 1), SEND, 2, 0, 0], [LENT, right::WAIT, 3, 0, 0]];
        spawn(WAITER, 18, BACKGROUND, [0, 0, second / 50], &waiter);
        let waits = blocked(WAITER, 1);

        let (mut server, mut refused) = (Server(0, false), [true; 8]);
        refused[1] = receive(ENDPOINT, 0, REPLIES, REPLIES) == REFUSED;
        refused[0] = server.report(CLIENT, 0).is_some();
        let unused = operate(REPLY, [handle(REPLIES, 1), 0, 0, 1, 0]);
        refused[2] = unused == REFUSED && server.reply();
        let (got, own) = (server.next(), handle(REPLIES, 2));
        let words = got == [OK, own, CLIENT, WORDS[0], WORDS[1], 0];
        let replies = [0; 2].map(|_| reply(own, [WORDS[1], WORDS[0]]));
        let [passed, twice] = [replies[0] == PASSED, replies[1] == ended(INVALID_HANDLE)];
        let [[came, a, b, c], [d, e, f, g]] = [1, 2].map(|number| {
            let given = handle(GIVEN, number);
            let came = server.report(CLIENT, given).is_some();
            let signalled = signal(given, BITS) == PASSED;
            let closed = operate(CLOSE, [given, 0, 0, 0, 0]) == PASSED;
            [came, signalled, closed, server.reply()]
        });
        let moved = server.report(CLIENT, 0).is_some();
        check("ipc-round-trip", &[server.1, words, passed, came, twice]);
        check("ipc-transfer", &[came, a, b, c, d, e, f, g, moved]);
        check("ipc-loan", &[watch()]);

        let calls = call(LAST, CLIENT, 0).0;
        let blocks = server.reply() && blocked(CLIENT, calls + 1);
        refused[3] = signal(NOTE, 0) == REFUSED;
        let signalled = signal(NOTE, BITS) == PASSED;
        let [woken, first] = server.after(counter().0);
        let gets = server.reply() && wait(NOTE, 0) == gives(BITS);
        let [passed, before] = server.after(counter().0);

        refused[5] = wait_set_add(4, NOTE) == REFUSED;
        let added = [wait_set_add(0, NOTE), wait_set_add(1, ENDPOINT)] == [PASSED; 2];
        refused[6] = wait_set_remove(4) == REFUSED;
        refused[7] = operate(WAIT_SET_WAIT, [0, 1, 0, 0, 0]) == REFUSED;
        let called = server.reply() && wait_set_wait(0) == gives(1 << 1);
        let came = server.report(CLIENT, 0).is_some() && signal(NOTE, 1) == PASSED;
        let alone = wait_set_wait(0) == gives(1 << 0) && wait(NOTE, 0) == gives(1);
        let removed = wait_set_remove(1) == PASSED;
        let empty = wait_set_remove(1) == ended(INVALID_STATE);
        let other = server.reply() && wait_set_wait(0) == gives(1 << 0);
        let [told, again] = server.after(counter().0);
        let kept = told && wait_set_wait(0) == gives(1 << 0);
        refused[4] = operate(WAIT, [NOTE, 0, 1, 0, 0]) == REFUSED;
        let taken = wait(NOTE, 0) == gives(BITS) && wait_set_remove(0) == PASSED;
        let set = [
            added, called, came, alone, removed, empty, other, kept, taken,
        ];
        check("wait-sources", &set);

        let calls = call(LAST, CLIENT, 0).0;
        let set = server.reply() && blocked(CLIENT, calls + 2);
        let revoked = operate(REVOKE, [LENT, 0, 0, 0, 0]) == PASSED;
        let told = server.report(WAITER, 0).is_some() && server.reply();
        check("revoked", &[waits, revoked, told]);
        check("refused", &refused);

        let [a, b, c] = timed(TIMED_OUT, |deadline| wait(NOTE, deadline));
        let ends = signal(NOTE, BITS) == PASSED;
        let [ready, second] = server.after(counter().0);
        check("wait-timeout", &[a, b, c, ready]);
        check("wait-set", &[set, ends, ready && server.reply()]);
        check("wait-signal", &[blocks, signalled, woken, first || second]);
        let [a, b, c] = timed(OK, |deadline| operate(SLEEP, [deadline, 0, 0, 0, 0]));
        check("preemption", &[a, b, c, gets && passed, before || again]);
        watch();
        finish()
    }
}

#[cfg(not(target_os = "none"))]
fn main() {}
