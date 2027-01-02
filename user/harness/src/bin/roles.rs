//! The program of the children of each root program but `creation`, in the role that the
//! entry of a child gives it.
//!
//! Feature: krepi.kernel.ipc
//! Feature: krepi.kernel.waits
//! Feature: krepi.kernel.process-lifecycle
//!
//! A child reports to the root by a call to the endpoint in its slot 2, with the mask of
//! its failed checks and its counter, and spins at the end. Its slot 3 has a notification.
//! The program `budget-schedule` states what the checks are for. `process-faults` has the rest.

#![cfg_attr(target_os = "none", no_std, no_main)]

#[cfg(target_os = "none")]
mod child {
    use krepi_abi::operation::{COPY, EXIT, KILL, QUERY};
    use krepi_abi::right::SIGNAL;
    use krepi_abi::status::{INVALID_ARGUMENT, INVALID_HANDLE, OK, REVOKED};
    use krepi_abi::{QUERY_STATE, TRANSFER_MOVE};
    use krepi_harness::{BITS, CLIENT, COUNTER, EXITING, KILLER, SPOIL, SPOILED, STATE, STEPPED};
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
