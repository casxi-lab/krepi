//! The root program of the test image of the ends of processes, whose children end one after
//! another by a fault, by a context that the kernel refuses and by an exit.
//!
//! Feature: krepi.kernel.process-lifecycle
//! Feature: krepi.kernel.user-execution
//!
//! The counter, a child that lives on, waits for the reply to its call while another runs.
//! After the last case the program reports, in a bit for each case:
//!
//! - `notified`: the end gives the notification the bit of the case and no other, and a
//!   registration after the end gives its bit at once;
//! - `state`: the process is dying, with the reason and the code, and has used the CPU;
//! - `fault`: `query` gives the cause, the flags, the class and the address;
//! - `sentinel`: the word of the kernel that one child writes to is what it was;
//! - `others`: the counter gets its reply, and its next call has the next number;
//! - `reaped`: one `kill` passes, the process is dead with the same reason, code and time,
//!   the reap passes, and the handle is then that of an object that is gone;
//! - `refused`: `watch` without a bit, which registers nothing, `query` of a third selector,
//!   and `reap` with a second argument, which reaps nothing.
//!
//! Then `alive`, of the counter: it calls (0); a `kill` with a second argument is refused (1)
//! and leaves it alive (2); `query` refuses a thread (3) and a capability without the right
//! (4); a `kill` passes (5) and ends it (6), with its bit (7); it calls no more (8) and is
//! reaped (9). `counts`: with the counter there are more processes and threads (0), ASIDs (1),
//! pages (2) and capabilities (3), and in the end as many as before (4). A child ends the root.

#![cfg_attr(target_os = "none", no_std, no_main)]

#[cfg(target_os = "none")]
mod root {
    use krepi_abi::class::{BACKGROUND, INTERACTIVE};
    use krepi_abi::operation::{CLOSE, CREATE_ENDPOINT, CREATE_NOTIFICATION, DERIVE, KILL};
    use krepi_abi::operation::{QUERY, REAP, WATCH};
    use krepi_abi::right::{CONTROL, GRANT, OBSERVE, SEND};
    use krepi_abi::status::{INVALID_ARGUMENT, OBJECT_GONE, OK, PERMISSION_DENIED, TIMED_OUT};
    use krepi_abi::{FAULT_HAS_ADDRESS, FAULT_HAS_CLASS, IMAGE_BASE, QUERY_FAULT, QUERY_STATE};
    use krepi_abi::{REASON_EXITED, REASON_FAULTED, REASON_KILLED, REASON_NONE};
    use krepi_abi::{STATE_ALIVE, STATE_DEAD, STATE_DYING, status::WRONG_TYPE};
    use krepi_harness::{COUNTER, COUNTS, DEPTH, EXITING, FAULTING, KILLER, ROOT, WORD};
    use krepi_harness::{SPOILED, STEP, STEPPED, THREAD, UNMAPPED, call, check, counter, ended};
    use krepi_harness::{handle, later, operate, receive, reply, spawn, wait};

    const ENDPOINT: u64 = handle(2, 1);
    const NOTE: u64 = handle(3, 1);
    /// A notification that gets no bit but by a registration after an end.
    const QUIET: u64 = handle(4, 1);
    /// The slots for a reply and for a transfer.
    const REPLIES: u64 = 10;
    const GIVEN: u64 = 11;
    const LAST: u64 = 1 << 63;
    const PASSED: [u64; 6] = ended(OK);
    const REFUSED: [u64; 6] = ended(INVALID_ARGUMENT);
    /// The top of the stack of a child, which has four pages.
    const STACK: u64 = IMAGE_BASE + 0x20_0000;
    /// The flags of a fault record with an address.
    const BOTH: u64 = FAULT_HAS_CLASS | FAULT_HAS_ADDRESS;
    /// The self-checks of the cases, in the order of the results of `case`.
    const CHECKS: [&str; 7] = [
        "notified", "state", "fault", "sentinel", "others", "reaped", "refused",
    ];

    /// The call of an operation with two arguments.
    fn ask(operation: u64, x0: u64, x1: u64) -> [u64; 6] {
        operate(operation, [x0, x1, 0, 0, 0])
    }

    fn watch(process: u64, notification: u64, bits: u64) -> [u64; 6] {
        operate(WATCH, [process, notification, bits, 0, 0])
    }

    /// Whether a dead process is reaped, its object is then gone, and the two handles close.
    fn reaped(process: u64, thread: u64) -> bool {
        ask(REAP, process, 0) == PASSED
            && ask(QUERY, process, QUERY_STATE) == ended(OBJECT_GONE)
            && [process, thread].map(|handle| ask(CLOSE, handle, 0)) == [PASSED; 2]
    }

    /// The budget of a child, the word of the kernel at the start, the number of the calls of
    /// the counter, the last of which waits for its reply, and that of the children before.
    struct Root([u64; 3], (u64, u64), u64, u64);

    impl Root {
        /// Whether the counter gets its reply and makes its next call.
        fn other_runs(&mut self) -> bool {
            let replied = self.2 == 0 || reply(handle(REPLIES, self.2), [0; 2]) == PASSED;
            self.2 += 1;
            let next = [OK, handle(REPLIES, self.2), COUNTER, self.2, 0, 0];
            replied && receive(ENDPOINT, later(800), REPLIES, GIVEN) == next
        }

        /// The results of a case for [`CHECKS`]: a child of the role `role` ends with the
        /// reason and the code `end` and the fault record `fault`, and gives `bit`.
        fn case(&mut self, role: u64, end: [u64; 2], fault: [u64; 4], bit: u64) -> [bool; 7] {
            let [cause, flags, ec, at] = fault;
            spawn(role, 18, INTERACTIVE, self.0, &[]);
            self.3 += 1;
            let (process, thread) = (handle(18, self.3), handle(19, self.3));
            let watched = watch(process, NOTE, bit) == PASSED;
            let empty = watch(process, QUIET, 0) == REFUSED;
            if role == STEPPED {
                call(STEP, 0, 0);
            }
            let told = wait(NOTE, later(800)) == [OK, bit, 0, 0, 0, 0];
            let state = ask(QUERY, process, QUERY_STATE);
            let (cpu, record) = (state[4], ask(QUERY, process, QUERY_FAULT));
            let is = |state| [OK, state, end[0], end[1], cpu, 0];
            let word = call(WORD, 0, 0) == self.1;
            let quiet = wait(QUIET, later(1)) == ended(TIMED_OUT);
            let late = watch(process, QUIET, bit) == PASSED;
            let late = late && wait(QUIET, later(800)) == [OK, bit, 0, 0, 0, 0];
            let third = ask(QUERY, process, 2) == REFUSED;
            let runs = self.other_runs();
            let killed = ask(KILL, process, 0) == PASSED;
            let dead = ask(QUERY, process, QUERY_STATE) == is(STATE_DEAD);
            let kept = ask(REAP, process, 1) == REFUSED;
            [
                watched && told && late,
                state == is(STATE_DYING) && cpu > 0,
                record == [OK, cause, flags, ec, at, 0],
                word,
                runs,
                killed && dead && reaped(process, thread),
                empty && quiet && third && kept,
            ]
        }
    }

    /// The program's entry, which `_start` calls.
    #[unsafe(no_mangle)]
    extern "C" fn root_main(_: u64, _: u64, _: u64) -> ! {
        let make = |operation, arguments| assert!(operate(operation, arguments)[0] == OK);
        make(CREATE_ENDPOINT, [ROOT, THREAD, 2, 0, 0]);
        make(CREATE_NOTIFICATION, [ROOT, 3, 0, 0, 0]);
        make(CREATE_NOTIFICATION, [ROOT, 4, 0, 0, 0]);
        make(DERIVE, [ENDPOINT, SEND | GRANT, 5, COUNTER, 0]);
        make(DERIVE, [ROOT, OBSERVE | CONTROL | GRANT, 6, 0, 0]);
        let counts = || operate(COUNTS, [0; 5]);
        let (second, word, before) = (counter().2, call(WORD, 0, 0), counts());
        let grant = [handle(5, 1), SEND, 2, 0, 0];
        spawn(COUNTER, 16, BACKGROUND, [0, 0, second / 50], &[grant]);
        let (counting, thread, more) = (handle(16, 1), handle(17, 1), counts());
        let mut root = Root([0, second / 20, 0], word, 0, 0);
        let calls = watch(counting, NOTE, LAST) == PASSED && root.other_runs();
        let refused = ask(KILL, counting, 1) == REFUSED;
        let state = ask(QUERY, counting, QUERY_STATE);
        let lives = state == [OK, STATE_ALIVE, REASON_NONE, 0, state[4], 0];
        let typed = ask(QUERY, thread, QUERY_STATE) == ended(WRONG_TYPE);
        let weak = operate(DERIVE, [counting, CONTROL, 7, 0, 0])[1];
        let denied = ask(QUERY, weak, QUERY_STATE) == ended(PERMISSION_DENIED);
        let denied = denied && ask(CLOSE, weak, 0) == PASSED;

        // The causes and the classes are those of the contract of the address space.
        let faults = [
            [1, BOTH, 0x24, STACK - 0x4008],
            [4, BOTH, 0x20, STACK - 16],
            [3, BOTH, 0x20, UNMAPPED],
            [5, BOTH, 0x22, IMAGE_BASE + 8 * (FAULTING + 3) + 2],
            [6, FAULT_HAS_CLASS, 0, 0],
            [7, FAULT_HAS_CLASS, 0x18, 0],
            [8, FAULT_HAS_CLASS, 0x3c, 0],
            [6, FAULT_HAS_CLASS, 0, 0],
            [8, FAULT_HAS_CLASS, 0x3c, 0],
            [2, BOTH, 0x24, word.0],
            [9, FAULT_HAS_CLASS, 0x32, 0],
            [9, 0, 0, 0],
            [0; 4],
        ];
        let roles = (FAULTING..).take(10).chain([STEPPED, SPOILED, EXITING]);
        let mut held = [[false; 7]; 13];
        for (index, (role, fault)) in roles.zip(faults).enumerate() {
            let end = match role {
                EXITING => [REASON_EXITED, u32::MAX as u64],
                _ => [REASON_FAULTED, 0],
            };
            // When a stop of the host uses the budget of the root up before its wait, the child
            // of the step runs without a step and exits. That case is then made again.
            let mut results = (0..50).map(|_| root.case(role, end, fault, 1 << index));
            let results = results.find(|results| results[1] || role != STEPPED);
            held[index] = results.unwrap_or_default();
        }
        for (at, name) in CHECKS.iter().enumerate() {
            check(name, &held.map(|results| results[at]));
        }

        reply(handle(REPLIES, root.2), [0; 2]);
        let killed = ask(KILL, counting, 0) == PASSED;
        let state = ask(QUERY, counting, QUERY_STATE);
        let dead = state == [OK, STATE_DEAD, REASON_KILLED, 0, state[4], 0];
        let told = wait(NOTE, later(800)) == [OK, LAST, 0, 0, 0, 0];
        let silent = receive(ENDPOINT, later(1), REPLIES, GIVEN) == ended(TIMED_OUT);
        let gone = reaped(counting, thread);
        let alive = [
            calls, refused, lives, typed, denied, killed, dead, told, silent, gone,
        ];
        check("alive", &alive);
        let [pools, rest] = [1, 2].map(|word| more[word] - before[word]);
        let [pair, asid] = [pools == 1 << 16 | 1, rest >> 48 == 1];
        let [pages, entries] = [rest as i32 > 0, rest << 16 >> 48 > 0];
        let back = counts() == before;
        check("counts", &[pair, asid, pages, entries, back]);
        call(DEPTH, 0, 0);
        let grant = [handle(6, 1), OBSERVE | CONTROL, 2, 0, 0];
        spawn(KILLER, 18, INTERACTIVE, [0, second / 20, 0], &[grant]);
        wait(QUIET, 0);
        panic!("the root runs on")
    }
}

#[cfg(not(target_os = "none"))]
fn main() {}
