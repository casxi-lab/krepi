//! The program of the children of each root program but `creation`, in the role that the
//! entry of a child gives it.
//!
//! Feature: krepi.kernel.ipc
//! Feature: krepi.kernel.waits
//! Feature: krepi.kernel.process-lifecycle
//!
//! A child reports to the root by a call to the endpoint in its slot 2, with the mask of
//! its failed checks and its counter, and spins at the end. Its slot 3 has a notification.
//! The program `budget-schedule` states what the checks are for. `process-faults` has the
//! next ones. The last three are of `process-end`: the children of its root do what it asks
//! for, and give it the outcome with their next call.

#![cfg_attr(target_os = "none", no_std, no_main)]

#[cfg(target_os = "none")]
mod child {
    use core::sync::atomic::{AtomicU64, Ordering::Relaxed};
    use krepi_abi::class::INTERACTIVE;
    use krepi_abi::operation::{CALL, COPY, CREATE_ENDPOINT, CREATE_NOTIFICATION, EXIT, KILL};
    use krepi_abi::operation::{QUERY, RECEIVE, SLEEP, WAIT, WATCH, YIELD};
    use krepi_abi::right::{GRANT, SEND, SIGNAL};
    use krepi_abi::status::{INVALID_ARGUMENT, INVALID_HANDLE, OK, REVOKED};
    use krepi_abi::{QUERY_STATE, TRANSFER_MOVE};
    use krepi_harness::{BITS, CLIENT, COUNTER, EXITING, KILLER, SPOIL, SPOILED, STATE, STEPPED};
    use krepi_harness::{BUSY, Child, ENDER, MARK, PARENT, SEGMENT, TARGET, WORKER, unpack};
    use krepi_harness::{ROOT, THREAD, commit, holds, receive, reply, reserve, shares, write};
    use krepi_harness::{WAITER, WORDS, call, check, counter, ended, failures, handle};
    use krepi_harness::{ipc_call, later, operate, signal, wait, wait_set_add, wait_set_wait};

    const ENDPOINT: u64 = handle(2, 1);
    const NOTE: u64 = handle(3, 1);
    const COPIED: u64 = handle(4, 1);
    const TAKEN: [u64; 6] = [OK, BITS, 0, 0, 0, 0];
    const PASSED: [u64; 6] = ended(OK);

    /// Whether the report of `held` passes, with two words 0 in the reply: with a deadline
    /// and the transfer of `source` by `mode`, or with neither for 0.
    fn report(held: &[bool], [source, mode]: [u64; 2]) -> bool {
        let deadline = if source == 0 { 0 } else { later(800) };
        let words = [failures(held), counter().0];
        ipc_call(ENDPOINT, words, deadline, [source, mode]) == PASSED
    }

    fn client() {
        let refused = ipc_call(ENDPOINT, WORDS, 0, [NOTE, 1 << 5]);
        report(&[refused == ended(INVALID_ARGUMENT)], [0; 2]);
        let replied = ipc_call(ENDPOINT, WORDS, 0, [0; 2]);
        let replied = replied == [OK, WORDS[1], WORDS[0], 0, 0, 0];
        let passed = report(&[replied], [NOTE, SIGNAL]);
        let kept = wait(NOTE, 0) == TAKEN;
        let copied = operate(COPY, [NOTE, 4, 0, 0, 0]) == [OK, COPIED, 0, 0, 0, 0];
        let passed = report(&[passed, kept, copied], [COPIED, SIGNAL | TRANSFER_MOVE]);
        let gone = signal(COPIED, BITS) == ended(INVALID_HANDLE);
        let taken = wait(NOTE, 0) == TAKEN;
        report(&[passed, gone, taken], [0; 2]);
        report(&[wait(NOTE, 0) == TAKEN], [0; 2]);
        report(&[signal(NOTE, BITS) == PASSED], [0; 2]);
        report(&[], [0; 2]);
        report(&[signal(NOTE, BITS) == PASSED], [0; 2]);
        let added = wait_set_add(2, NOTE) == PASSED;
        let ready = wait_set_wait(0) == [OK, 1 << 2, 0, 0, 0, 0];
        report(&[added, ready], [0; 2]);
    }

    fn waiter() {
        let revoked = wait(NOTE, 0) == ended(REVOKED);
        let gone = wait(NOTE, 0) == ended(INVALID_HANDLE);
        report(&[revoked, gone], [0; 2]);
    }

    /// Calls the root with the number of the call, until it is killed.
    fn counting() {
        for number in 1.. {
            ipc_call(ENDPOINT, [number, 0], 0, [0; 2]);
        }
    }

    /// Exits, with the largest code if its calls count from 1 and a larger code is refused.
    fn exiting() {
        let first = call(STATE, 0, 0) == (0, 1);
        let refused = operate(EXIT, [1 << 32, 0, 0, 0, 0]) == ended(INVALID_ARGUMENT);
        let code = u32::MAX as u64 - failures(&[first, refused]);
        operate(EXIT, [code, 0, 0, 0, 0]);
    }

    /// Kills the root, which is alive, by the capability in its slot 2.
    fn killer() {
        let state = operate(QUERY, [handle(2, 1), QUERY_STATE, 0, 0, 0]);
        check("root-kill", &[state == [OK, 0, 0, 0, state[4], 0]]);
        operate(KILL, [handle(2, 1), 0, 0, 0, 0]);
    }

    /// The word that [`target`] marks, 0 in a new process, and a word of the file.
    static WORD: AtomicU64 = AtomicU64::new(0);
    static FIRST: AtomicU64 = AtomicU64::new(BITS);

    /// Gives [`WORD`] a value that it has not had.
    fn turn() {
        WORD.store(WORD.load(Relaxed) + 1, Relaxed);
    }

    /// Checks that the memory of the process is new and uses it, makes four endpoints, in the
    /// slots from 4 on, and four notifications, and gives the root the first endpoint.
    fn target() {
        let new = WORD.load(Relaxed) == 0 && FIRST.load(Relaxed) == BITS;
        FIRST.store(!BITS, Relaxed);
        turn();
        let start = reserve(0, 3)[1];
        let committed = commit(start, 3) == PASSED;
        let zero = committed && holds(start, 3, |_| 0) && write(start, 3, |at| !at);
        let makes = |operation, second, third| operate(operation, [ROOT, second, third, 0, 0]);
        let endpoints = (4..8).all(|slot| makes(CREATE_ENDPOINT, THREAD, slot)[0] == OK);
        let notes = (8..12).all(|slot| makes(CREATE_NOTIFICATION, slot, 0)[0] == OK);
        let marked = call(MARK, WORD.as_ptr().expose_provenance() as u64, 0).0 == 0;
        let held = failures(&[new, zero, endpoints, notes, marked]);
        work([held, call(STATE, 0, 0).1], [handle(4, 1), SEND | GRANT]);
    }

    /// Calls the root with `report`, and with the transfer of `given`, and does what the reply
    /// asks for, again and again. A report has the status of that, with the other results
    /// above it, which are 0, and the time before it. [`WORD`] changes at each return.
    fn work(mut report: [u64; 2], mut given: [u64; 2]) {
        loop {
            let [status, job, argument, ..] = ipc_call(ENDPOINT, report, 0, given);
            turn();
            assert!(status == OK);
            let (began, _, second) = counter();
            let results = match job {
                YIELD | SLEEP | EXIT => operate(job, [argument, 0, 0, 0, 0]),
                WAIT => wait(NOTE, argument),
                CALL => ipc_call(NOTE, [0; 2], argument, [0; 2]),
                WATCH => operate(WATCH, [NOTE, handle(8, 1), argument, 0, 0]),
                // From the endpoint that a call of the root to the own one brings.
                RECEIVE => {
                    let brought = receive(handle(4, 1), 0, 20, 21);
                    reply(brought[1], [0; 2]);
                    receive(brought[5], argument, 22, 23)
                }
                BUSY if argument == 0 => loop {
                    turn();
                },
                BUSY => {
                    let slept = operate(SLEEP, [argument, 0, 0, 0, 0]);
                    while counter().0 < argument + second / 100 {}
                    slept
                }
                PARENT => parent(argument & 0xff, argument >> 8, second),
                _ => panic!("no such job"),
            };
            turn();
            let all = results[1..]
                .iter()
                .fold(results[0], |all, more| all | more << 8);
            (report, given) = ([all, began], [0; 2]);
        }
    }

    /// Creates a child, unless `below` is 0, with half the budget and a generation less, and
    /// waits without a deadline. The root gives the segments of the image, which the process
    /// does not see.
    fn parent(below: u64, image: u64, second: u64) -> [u64; 6] {
        if below > 0 {
            let child = Child {
                role: TARGET,
                slot: 16,
                class: INTERACTIVE,
                budgets: [0, second / (200 >> below), 0],
                shares: shares(below),
                grants: &[[ENDPOINT, SEND | GRANT, 2, 0, 0]],
            };
            let segments = (0..).map(|number| {
                let [_, first, second, ..] = ipc_call(ENDPOINT, [SEGMENT, number], 0, [0; 2]);
                [first, second]
            });
            let segments = segments.take_while(|words| words[1] != 0).map(unpack);
            assert!(child.create(image, segments).is_some());
        }
        wait(handle(8, 1), 0)
    }

    /// Kills the process of the capability in the slot 2, and exits with whether that passed.
    fn ender() {
        let passed = operate(KILL, [handle(2, 1), 0, 0, 0, 0]) == PASSED;
        operate(EXIT, [failures(&[passed]), 0, 0, 0, 0]);
    }

    /// The program's entry, which the table of entries calls.
    #[unsafe(no_mangle)]
    extern "C" fn root_main(role: u64, _: u64, _: u64) -> ! {
        match role {
            CLIENT => client(),
            WAITER => waiter(),
            COUNTER => counting(),
            EXITING => exiting(),
            SPOILED => _ = call(SPOIL, 0, 0),
            STEPPED => _ = operate(EXIT, [0; 5]),
            KILLER => killer(),
            TARGET => target(),
            WORKER => work([0; 2], [0; 2]),
            ENDER => ender(),
            _ => panic!("no such role"),
        }
        assert!(role <= WAITER, "the process runs on");
        loop {
            core::hint::spin_loop();
        }
    }
}

#[cfg(not(target_os = "none"))]
fn main() {}
