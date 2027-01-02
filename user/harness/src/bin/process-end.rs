//! The root program of the test image of exits, kills and death notifications.
//!
//! Feature: krepi.kernel.process-lifecycle
//! Feature: krepi.kernel.ipc
//! Feature: krepi.kernel.waits
//!
//! Its children are of the program `roles`. A target checks that its memory is new, makes four
//! endpoints and four notifications, commits three pages and marks a word that it changes
//! whenever it runs; then it calls the root for each thing that it does. An ender, of the
//! lowest class, kills one process, and the image reads the word at each step of that. A round
//! has to give back every process, thread, endpoint, notification, page, capability and ASID.
//! Each self-check has a bit for each case:
//!
//! - `kept`, for a child that faults (0 to 4) and one that exits (5 to 9): it is dying with its
//!   reason, code and fault (0); an ender kills it while the root asks for these again and
//!   again, and they stay (1), at least once between every two steps (2); the kill passes (3),
//!   and the round gives all back (4).
//!
//! One child exits with each of the codes 0, 1, 2, 255 and 3, and the root then kills it:
//!
//! - `exited`: it is dying and then dead, with its reason and its code;
//! - `notified`: its notification makes a position of the wait set ready, has the bit of the
//!   case, and gets none later, by the kill or the reap;
//! - `late`: a registration gives its bit at once, while the child is dying and once it is dead;
//! - `closed`: a call to its endpoint ends with `PEER_CLOSED`, and after the kill the endpoint
//!   is gone;
//! - `again`: a second kill passes and changes nothing;
//! - `rounds`: the round gives all back.
//!
//! An ender kills a target with all that the root has of the class interactive but for the
//! share of a child that spins, in six states: in a busy loop (0), in a receive (1), in a call
//! that the root serves (2), in a wait (3), in a sleep (4), and with a child that has a child (5):
//!
//! - `began`: the target found its memory new, and has made the call that blocks it;
//! - `killed`: the kill passes, for the sleep before its deadline;
//! - `sentinel`: no word changes after the first step, or for the busy loop after the second
//!   entry, by when that loop would have run again; and each is 0 in the end;
//! - `silent`: two periods after the end, and for the sleep after its deadline, the target is
//!   dead, killed, with the same time, and no thread of it has entered the kernel;
//! - `outcome`: an endpoint of the root for its thread refuses a call with `PEER_CLOSED`; the
//!   root sees the target dying and has no call to reply to (2); a signal leaves its bits (3);
//!   and two processes and threads are gone before the reap (5);
//! - `returned`: the round gives all back.
//!
//! After each the root creates a target with the same budget again and kills it alive:
//!
//! - `reused`: it has the slots of the one before, and its memory is new;
//! - `denied`: a kill without the right is refused, and the target goes on;
//! - `baseline`: the round gives all back.
//!
//! `peers`: a server exits while a call is queued (0), which does not end that (1); the kill (2)
//! ends it with `PEER_CLOSED` (3); all is back (4). `observer`: a process registers its
//! notification with another (0) and is destroyed (1); the other exits (2), the notification
//! that has the slot by now gets no bit (3), and all is back (4). `all-gone`: the child that
//! spins is killed (0), and the counts are those of the start (1).
//!
//! `expiry`: with every process slot in use (0) the sleep of the root ends alone (1) and with
//! those of 62 children (2) at one interrupt, whose times the record `CASXI_SETTLE` has. The
//! image then writes its two, and after `root-exit`, that the root is alive, the root exits.

#![cfg_attr(target_os = "none", no_std, no_main)]

#[cfg(target_os = "none")]
mod root {
    use krepi_abi::class::{BACKGROUND, INTERACTIVE};
    use krepi_abi::operation::{CALL, CLOSE, CREATE_ENDPOINT, CREATE_NOTIFICATION, DERIVE, EXIT};
    use krepi_abi::operation::{KILL, QUERY, REAP, RECEIVE, SLEEP, WAIT, WATCH, YIELD};
    use krepi_abi::right::{self, CONTROL, GRANT, OBSERVE, SEND};
    use krepi_abi::status::{INVALID_STATE, OBJECT_GONE, OK, PEER_CLOSED, PERMISSION_DENIED};
    use krepi_abi::{FAULT_HAS_ADDRESS, FAULT_HAS_CLASS, IMAGE_BASE, QUERY_FAULT, QUERY_STATE};
    use krepi_abi::{REASON_EXITED, REASON_FAULTED, REASON_KILLED, status::TIMED_OUT};
    use krepi_abi::{STATE_ALIVE, STATE_DEAD, STATE_DYING};
    use krepi_harness::{BITS, COUNTS, Child, DEPTH, ENDER, FAULTING, HELD, HOLD, PARENT, ROOT};
    use krepi_harness::{BUSY, SEGMENT, SETTLED, TARGET, THREAD, WORKER, call, check, counter};
    use krepi_harness::{ended, first_image, handle, ipc_call, later, load_segments, operate};
    use krepi_harness::{pack, receive, reply, shares, signal, wait, wait_set_add, wait_set_wait};

    const ENDPOINT: u64 = handle(2, 1);
    const NOTE: u64 = handle(3, 1);
    /// The notification on which a target waits, and one for late registrations.
    const LENT: u64 = handle(4, 1);
    const QUIET: u64 = handle(5, 1);
    /// The capabilities to call the root, with the badges 1 and [`OTHER`].
    const SENDS: [u64; 2] = [handle(6, 1), handle(7, 1)];
    const OTHER: u64 = 2;
    /// Slots: for a capability of a step, a reply, and the endpoints that targets give.
    const STEP: u64 = 8;
    const REPLIES: u64 = 10;
    const PEERS: u64 = 11;
    /// The slots of a target, of an ender, of one more child and of the one that spins.
    const FIRST: u64 = 16;
    const SECOND: u64 = 18;
    const THIRD: u64 = 20;
    const SPINNING: u64 = 22;
    /// The shares of a child without objects.
    const PLAIN: [u64; 2] = [6 << 32, 0];
    /// The budgets, as parts of a second: what the root has of the class interactive beside that
    /// of the child that spins, half of it, that one, and all of the class background.
    const WHOLE: u64 = 25;
    const HALF: u64 = 50;
    const REST: u64 = 100;
    const LOWEST: u64 = 50;
    /// The children that sleep to one deadline, which with the root and one more fill the pool.
    const SLEEPERS: u64 = 62;
    const PASSED: [u64; 6] = ended(OK);
    const CLOSED: [u64; 6] = ended(PEER_CLOSED);
    /// What the targets do when an ender kills them.
    const STATES: [u64; 6] = [BUSY, RECEIVE, YIELD, WAIT, SLEEP, PARENT];

    /// The registers of a call that passes with the result `result`.
    const fn gives(result: u64) -> [u64; 6] {
        [OK, result, 0, 0, 0, 0]
    }

    /// The call of an operation with two arguments.
    fn ask(operation: u64, x0: u64, x1: u64) -> [u64; 6] {
        operate(operation, [x0, x1, 0, 0, 0])
    }

    fn watch(process: u64, notification: u64, bits: u64) -> bool {
        operate(WATCH, [process, notification, bits, 0, 0]) == PASSED
    }

    fn state(process: u64) -> [u64; 6] {
        ask(QUERY, process, QUERY_STATE)
    }

    fn close(handle: u64) -> bool {
        ask(CLOSE, handle, 0) == PASSED
    }

    fn counts() -> [u64; 6] {
        operate(COUNTS, [0; 5])
    }

    /// Whether `process` is in the state `state`, with the code of its exit.
    fn is_exited(process: u64, in_state: u64, code: u64) -> bool {
        state(process)[..4] == [OK, in_state, REASON_EXITED, code]
    }

    /// Whether a dead child is reaped, its object is then gone, and the two handles close.
    fn reaped([process, thread]: [u64; 2]) -> bool {
        let passed = ask(REAP, process, 0) == PASSED;
        let gone = state(process) == ended(OBJECT_GONE);
        [passed, gone, close(process), close(thread)] == [true; 4]
    }

    /// Whether one kill makes the child dead, and it is then reaped.
    fn destroyed(child: [u64; 2]) -> bool {
        let passed = ask(KILL, child[0], 0) == PASSED;
        let dead = state(child[0])[1] == STATE_DEAD;
        reaped(child) && passed && dead
    }

    /// Answers the call `got` with what its caller is to do.
    fn answer(got: &[u64; 6], job: u64, argument: u64) {
        assert!(reply(got[1], [job, argument]) == PASSED);
    }

    /// The ticks of a second, the image of the children with its number, the endpoints that
    /// targets have given, and the slots of the last one that an ender killed.
    struct Root {
        second: u64,
        image: (u64, &'static [u8]),
        peers: ([u64; 4], usize),
        slots: u64,
    }

    impl Root {
        /// A new child of `role` with the slot, the class and the part of a second in `place`:
        /// its process and its thread.
        fn child(
            &self,
            role: u64,
            place: [u64; 3],
            shares: [u64; 2],
            grants: &[[u64; 5]],
        ) -> [u64; 2] {
            let [slot, class, part] = place;
            let mut budgets = [0; 3];
            budgets[2 - class as usize] = self.second / part;
            let child = Child {
                role,
                slot,
                class,
                budgets,
                shares,
                grants,
            };
            let (number, file) = self.image;
            child.create(number, load_segments(file)).expect("a child")
        }

        /// A new target with `tasks` - 1 generations below it and, in its slot 3, the
        /// capability `other` with its rights, or 0 for none.
        fn target(&self, slot: u64, part: u64, tasks: u64, other: [u64; 2]) -> [u64; 2] {
            let [source, rights] = other;
            let grants = [[SENDS[0], SEND | GRANT, 2, 0, 0], [source, rights, 3, 0, 0]];
            let grants = if source == 0 {
                &grants[..1]
            } else {
                &grants[..]
            };
            self.child(TARGET, [slot, INTERACTIVE, part], shares(tasks), grants)
        }

        /// A new ender of the process, whose end gives [`NOTE`] the bits.
        fn ender(&self, process: u64, bits: u64) -> [u64; 2] {
            let grants = [[process, CONTROL, 2, 0, 0]];
            let child = self.child(ENDER, [SECOND, BACKGROUND, LOWEST], PLAIN, &grants);
            assert!(watch(child[0], NOTE, bits));
            child
        }

        /// The next call of a child, after those that ask for a segment of the image. It keeps
        /// the endpoint that comes with it.
        fn next(&mut self) -> [u64; 6] {
            loop {
                let (given, count) = &mut self.peers;
                let got = receive(ENDPOINT, later(800), REPLIES, PEERS + *count as u64);
                assert!(got[0] == OK);
                if got[5] != 0 {
                    given[*count] = got[5];
                    *count += 1;
                }
                if got[3] != SEGMENT {
                    return got;
                }
                let segment = load_segments(self.image.1).nth(got[4] as usize);
                let [first, second] = segment.map_or([0; 2], pack);
                answer(&got, first, second);
            }
        }

        /// Whether the endpoints that targets have given close.
        fn dropped(&mut self) -> bool {
            let (given, count) = core::mem::take(&mut self.peers);
            given[..count].iter().all(|peer| close(*peer))
        }

        /// The results for `kept`.
        fn kept(&mut self, faults: bool) -> [bool; 5] {
            let before = counts();
            call(HOLD, 0, 0);
            let (child, expected) = if faults {
                let record = [0x24, IMAGE_BASE + 0x1f_bff8];
                let flags = FAULT_HAS_CLASS | FAULT_HAS_ADDRESS;
                let child = self.child(FAULTING, [FIRST, INTERACTIVE, WHOLE], PLAIN, &[]);
                (child, [REASON_FAULTED, 0, 1, flags, record[0], record[1]])
            } else {
                let child = self.target(FIRST, WHOLE, 1, [0; 2]);
                answer(&self.next(), EXIT, 3);
                (child, [REASON_EXITED, 3, 0, 0, 0, 0])
            };
            let reads = || [QUERY_STATE, QUERY_FAULT].map(|of| ask(QUERY, child[0], of));
            let told = watch(child[0], NOTE, 1) && wait(NOTE, later(800)) == gives(1);
            let mut first = reads();
            let [reason, code, cause, flags, ec, address] = expected;
            let state = [OK, STATE_DYING, reason, code, first[0][4], 0];
            let held = first == [state, [OK, cause, flags, ec, address, 0]];

            call(HOLD, 1, 0);
            let ender = self.ender(child[0], 2);
            let (mut stays, mut polls) = (true, 0);
            let end = loop {
                let end = wait(NOTE, counter().0 + self.second / 10_000);
                if end[0] != TIMED_OUT || polls == 10_000 {
                    break end;
                }
                let now = reads();
                stays &= now[0][1] >= first[0][1];
                first[0][1] = now[0][1];
                stays &= now == first;
                polls += 1;
            };
            first[0][1] = STATE_DEAD;
            stays &= reads() == first;
            let steps = ask(HELD, 0, 0)[1];
            let killed = end == gives(2) && is_exited(ender[0], STATE_DYING, 0);
            let back = reaped(child) & destroyed(ender) & self.dropped() && counts() == before;
            [
                told && held,
                stays,
                steps > 2 && polls + 1 >= steps,
                killed,
                back,
            ]
        }

        /// The results for a child that exits with `code`, with `bit` in the notification.
        fn exited(&mut self, code: u64, bit: u64) -> [bool; 6] {
            let before = counts();
            call(HOLD, 0, 0);
            let child = self.target(FIRST, WHOLE, 1, [0; 2]);
            let (process, hello) = (child[0], self.next());
            let ready = hello[3] == 0 && watch(process, NOTE, bit);
            answer(&hello, EXIT, code);
            let ready = ready && wait_set_wait(later(800)) == gives(1 << 2);
            let told = ready && wait(NOTE, later(1)) == gives(bit);
            let late = || watch(process, QUIET, bit) && wait(QUIET, later(1)) == gives(bit);
            let calls = || ipc_call(hello[5], [0; 2], later(1), [0; 2]);

            let first = (
                is_exited(process, STATE_DYING, code),
                late(),
                calls() == CLOSED,
            );
            let killed = ask(KILL, process, 0) == PASSED;
            let dead = (is_exited(process, STATE_DEAD, code), late(), calls());
            let all = || (state(process), ask(QUERY, process, QUERY_FAULT), counts());
            let was = all();
            let again = ask(KILL, process, 0) == PASSED && was == all();
            let gone = reaped(child);
            let quiet = [NOTE, QUIET].map(|note| wait(note, later(1))) == [ended(TIMED_OUT); 2];
            let back = self.dropped() && gone && counts() == before;
            [
                first.0 && killed && dead.0,
                told && quiet,
                first.1 && dead.1,
                first.2 && dead.2 == ended(OBJECT_GONE),
                again,
                back,
            ]
        }

        /// The results for a target that an ender kills while it does `job`.
        fn killed(&mut self, job: u64) -> [bool; 6] {
            let (before, number, until) = (counts(), self.image.0 << 8, later(100));
            call(HOLD, 0, u64::from(job == BUSY));
            let tasks = if job == PARENT { 3 } else { 1 };
            let child = self.target(FIRST, WHOLE, tasks, [LENT, right::WAIT]);
            let (process, hello) = (child[0], self.next());
            let argument = match job {
                SLEEP => until,
                PARENT => number | 2,
                _ => 0,
            };
            answer(&hello, job, argument);
            let bound = operate(CREATE_ENDPOINT, [ROOT, child[1], STEP, 0, 0])[1];
            // The calls of the target when it blocks: `hello` has those before its own.
            let (mut new, mut calls, mut served) = (hello[3] == 0, hello[4] + 2, 0);
            match job {
                BUSY => calls -= 1,
                RECEIVE => {
                    let given = [bound, right::RECEIVE];
                    new &= ipc_call(hello[5], [0; 2], later(800), given) == PASSED;
                    calls += 2;
                }
                YIELD => {
                    served = self.next()[1];
                    calls += 1;
                }
                PARENT => {
                    for below in [1, 0] {
                        let hello = self.next();
                        new &= hello[3] == 0;
                        answer(&hello, PARENT, number | below);
                    }
                }
                _ => {}
            }
            let blocks = (0..800).any(|_| {
                let made = ask(HELD, 0, 0)[3];
                made == calls || job == PARENT || ask(SLEEP, later(1), 0) != PASSED
            });

            let (ender, all) = (self.ender(process, 1), counts());
            // The root serves the call of the target on its budget, which it uses up, and has
            // its own again once the target has ended.
            let limit = later(800);
            while served != 0 && state(process)[1] == STATE_ALIVE && counter().0 < limit {}
            let left = served == 0
                || state(process)[1] == STATE_DYING
                    && reply(served, [0; 2]) == ended(INVALID_STATE);
            let told = wait(NOTE, later(800)) == gives(1);
            let passed = told && is_exited(ender[0], STATE_DYING, 0);
            let passed = passed && (job != SLEEP || counter().0 < until);
            let fewer = all[1].wrapping_sub(counts()[1]) & 0xffff_ffff;
            let outcome = match job {
                WAIT => signal(LENT, BITS) == PASSED && wait(LENT, later(1)) == gives(BITS),
                PARENT => fewer == 2 << 16 | 2,
                _ => left,
            };
            let closed = ipc_call(bound, [0; 2], later(1), [0; 2]) == CLOSED;

            if job == SLEEP {
                ask(SLEEP, until, 0);
            }
            let sees = || (state(process), ask(HELD, 0, 0));
            let first = sees();
            ask(SLEEP, later(40), 0);
            let (at, [flags, steps, .., slots, _]) = first;
            let silent = at == [OK, STATE_DEAD, REASON_KILLED, 0, at[4], 0] && at[4] > 0;
            let silent = silent && sees() == first;
            self.slots = slots;
            let gone = reaped(child) & destroyed(ender) & close(bound) & self.dropped();
            let over = served == 0 || reply(served, [0; 2]) == ended(OBJECT_GONE) && close(served);
            [
                new && blocks,
                passed,
                flags == 0 && steps > 2,
                silent,
                outcome && closed,
                gone && over && counts() == before,
            ]
        }

        /// The results for the next target, which the root kills while it serves its call.
        fn again(&mut self) -> [bool; 3] {
            let before = counts();
            call(HOLD, 0, 0);
            let child = self.target(FIRST, WHOLE, 1, [0; 2]);
            let hello = self.next();
            let reused = hello[3] == 0 && ask(HELD, 0, 0)[4] == self.slots;
            let weak = operate(DERIVE, [child[0], OBSERVE, STEP, 0, 0])[1];
            let denied = ask(KILL, weak, 0) == ended(PERMISSION_DENIED);
            let denied = denied && state(weak)[..2] == [OK, STATE_ALIVE] && close(weak);
            answer(&hello, YIELD, 0);
            let next = self.next();
            let gone = destroyed(child) & close(next[1]) & self.dropped();
            let back = gone && counts() == before;
            [reused, denied && next[3] == OK, back]
        }

        /// The results for `peers`. The caller has the badge [`OTHER`].
        fn peers(&mut self) -> [bool; 5] {
            let before = counts();
            call(HOLD, 0, 0);
            let server = self.target(FIRST, HALF, 1, [0; 2]);
            let hello = self.next();
            answer(&hello, SLEEP, later(40));
            let grants = [[SENDS[1], SEND, 2, 0, 0], [hello[5], SEND, 3, 0, 0]];
            let caller = self.child(WORKER, [THIRD, INTERACTIVE, HALF], PLAIN, &grants);
            answer(&self.next(), CALL, 0);
            let got = self.next();
            let told = got[2] != OTHER && watch(server[0], NOTE, 1);
            answer(&got, EXIT, 0);
            let told = told && wait(NOTE, later(800)) == gives(1);
            let silent = receive(ENDPOINT, later(4), REPLIES, STEP) == ended(TIMED_OUT);
            let queued = silent && state(caller[0])[1] == STATE_ALIVE;
            let killed = ask(KILL, server[0], 0) == PASSED;
            let got = self.next();
            let closed = got[2..4] == [OTHER, PEER_CLOSED];
            let gone = reaped(server) & destroyed(caller) & close(got[1]) & self.dropped();
            [told, queued, killed, closed, gone && counts() == before]
        }

        /// The results for `observer`. The pool gives its lowest free slot first, so the new
        /// notification of the root has that of the first one of the destroyed process.
        fn observer(&mut self) -> [bool; 5] {
            let before = counts();
            call(HOLD, 0, 0);
            let subject = self.target(FIRST, HALF, 1, [LENT, right::WAIT]);
            answer(&self.next(), WAIT, 0);
            let observer = self.target(THIRD, HALF, 1, [subject[0], OBSERVE]);
            answer(&self.next(), WATCH, BITS);
            let got = self.next();
            let gone = destroyed(observer) & close(got[1]);
            let fresh = ask(CREATE_NOTIFICATION, ROOT, STEP)[1];
            let told = watch(subject[0], NOTE, 1) && signal(LENT, 1) == PASSED;
            answer(&self.next(), EXIT, 0);
            let told = told && wait(NOTE, later(800)) == gives(1);
            let quiet = wait(fresh, later(1)) == ended(TIMED_OUT);
            let back = destroyed(subject) & close(fresh) & self.dropped();
            [got[3] == OK, gone, told, quiet, back && counts() == before]
        }

        /// Gives each sleeper the job `job` and the child with the badge [`OTHER`] the job
        /// `other`: whether what they did before passed and began by `time`.
        fn gather(&mut self, other: [u64; 2], job: [u64; 2], time: u64) -> bool {
            let mut passed = true;
            for _ in 0..=SLEEPERS {
                let got = self.next();
                passed &= got[3] == OK && got[4] <= time;
                let [job, argument] = if got[2] == OTHER { other } else { job };
                answer(&got, job, argument);
            }
            passed
        }

        /// The ticks from the timer interrupt that ends a sleep of the root to its next
        /// instruction, when those of the sleepers end `apart` later, or 0. A thread of the
        /// lowest class spins then, so that the interrupt comes from EL0. It is made again when
        /// a stop of the host lets another entry come first, or a sleep begin late.
        fn expiry(&mut self, apart: u64) -> u64 {
            let lead = self.second / 300;
            for _ in 0..8 {
                let at = later(80);
                self.gather([BUSY, at - lead], [SLEEP, at + apart], u64::MAX);
                ask(SLEEP, at, 0);
                let now = counter().0;
                let began = ask(HELD, at, 0)[5];
                // Each sleeps until all have called, so that none calls again before another.
                let rest = [SLEEP, later(20)];
                if self.gather(rest, rest, at - lead) && began != 0 {
                    return now - began;
                }
            }
            0
        }
    }

    /// Writes the self-checks `names`, each of a bit for each of `cases`.
    fn report<const N: usize, const M: usize>(names: [&str; N], cases: [[bool; N]; M]) {
        for (at, name) in names.iter().enumerate() {
            check(name, &cases.map(|held| held[at]));
        }
    }

    /// The program's entry, which `_start` calls.
    #[unsafe(no_mangle)]
    extern "C" fn root_main(_: u64, _: u64, _: u64) -> ! {
        let make = |operation, arguments| assert!(operate(operation, arguments)[0] == OK);
        make(CREATE_ENDPOINT, [ROOT, THREAD, 2, 0, 0]);
        for slot in [3, 4, 5] {
            make(CREATE_NOTIFICATION, [ROOT, slot, 0, 0, 0]);
        }
        make(DERIVE, [ENDPOINT, SEND | GRANT, 6, 1, 0]);
        make(DERIVE, [ENDPOINT, SEND | GRANT, 7, OTHER, 0]);
        assert!(wait_set_add(2, NOTE) == PASSED);
        let mut root = Root {
            second: counter().2,
            image: first_image(),
            peers: ([0; 4], 0),
            slots: 0,
        };
        let before = counts();

        let kept = [true, false].map(|faults| root.kept(faults));
        check("kept", kept.as_flattened());
        let mut bit = 1 << 62;
        let exits = [0, 1, 2, 255, 3].map(|code| {
            bit >>= 1;
            root.exited(code, bit)
        });
        report(
            ["exited", "notified", "late", "closed", "again", "rounds"],
            exits,
        );

        let grants = [[SENDS[0], SEND, 2, 0, 0]];
        let spinning = root.child(WORKER, [SPINNING, INTERACTIVE, REST], PLAIN, &grants);
        answer(&root.next(), BUSY, 0);
        let states = STATES.map(|job| (root.killed(job), root.again()));
        report(
            [
                "began", "killed", "sentinel", "silent", "outcome", "returned",
            ],
            states.map(|(killed, _)| killed),
        );
        report(
            ["reused", "denied", "baseline"],
            states.map(|(_, again)| again),
        );
        check("peers", &root.peers());
        check("observer", &root.observer());
        check("all-gone", &[destroyed(spinning), counts() == before]);

        let grants = [[SENDS[1], SEND, 2, 0, 0]];
        root.child(WORKER, [SECOND, BACKGROUND, LOWEST], PLAIN, &grants);
        for number in 0..SLEEPERS {
            let place = [64 + 2 * number, INTERACTIVE, 20 * SLEEPERS];
            root.child(WORKER, place, PLAIN, &[[SENDS[0], SEND, 2, 0, 0]]);
        }
        let full = counts()[1] & 0xffff == 64;
        let times = [root.second / 50, 0].map(|apart| root.expiry(apart));
        check("expiry", &[full, times[0] > 0, times[1] > 0]);
        operate(SETTLED, [SLEEPERS + 1, times[0], times[1], 0, 0]);

        call(DEPTH, 0, 0);
        check("root-exit", &[state(ROOT)[1] == STATE_ALIVE]);
        ask(EXIT, 0, 0);
        panic!("the root runs on")
    }
}

#[cfg(not(target_os = "none"))]
fn main() {}
