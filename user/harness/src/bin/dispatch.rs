//! The root program of the test image of the dispatch: it makes the operations
//! of the ABI at EL0, with the numbers and the statuses of `krepi-abi`.
//!
//! Feature: krepi.kernel.dispatch
//!
//! It first reports `root-handles`, about the two capabilities of its boot. Then
//! it makes the calls of `CALLS` in order, each with the whole of `x0` to `x8`,
//! and bit $n$ of each of four self-checks is about the call $n$:
//! `call-status` about its `x0`, `call-results` about its `x1` to `x5`,
//! `call-entries` about the number of times that it entered the kernel, and
//! `call-state` about the state after it: the root can still derive from its two
//! first capabilities, and the image finds its value of `TTBR0_EL1`. The bits
//! of the self-check `time` are: `sleep` passed; it did not end before its
//! deadline; the root stopped at the end of its budget and went on; and a call
//! passed after that. After its self-checks it makes a user fault, with which
//! the core halts.

#![cfg_attr(target_os = "none", no_std, no_main)]

#[cfg(target_os = "none")]
mod root {
    use krepi_abi::operation::{CLOSE, COPY, DERIVE, REVOKE, SLEEP, SPAWN_SEGMENT, YIELD};
    use krepi_abi::status::{INVALID_ARGUMENT, INVALID_HANDLE, INVALID_STATE, OK};
    use krepi_abi::status::{UNSUPPORTED_OPERATION, UNSUPPORTED_VERSION};
    use krepi_abi::{IMAGE_BASE, VERSION, right, segment::READ};
    use krepi_harness::{PAGE, ROOT, STATE, call, check, check_root_handles, counter};
    use krepi_harness::{fault, first_handles, handle, svc};

    /// `x0` to `x8` of a call, and the `x0` and `x1` that it gets; `x2` to `x5`
    /// are 0 after each.
    type Call = ([u64; 9], [u64; 2]);

    /// A call of `operation` with `x0` to `x4`, which gets `results`.
    const fn gets(operation: u64, [x0, x1, x2, x3, x4]: [u64; 5], results: [u64; 2]) -> Call {
        ([x0, x1, x2, x3, x4, 0, 0, VERSION, operation], results)
    }

    /// A copy of the first handle into the free slot `slot`.
    const fn copy(slot: u64, generation: u64) -> Call {
        gets(COPY, [ROOT, slot, 0, 0, 0], [OK, handle(slot, generation)])
    }

    /// A derivation from `source`, with fewer rights, into the free slot `slot`.
    const fn derive(source: u64, slot: u64, generation: u64) -> Call {
        let x = [source, right::OBSERVE | right::GRANT, slot, 0, 0];
        gets(DERIVE, x, [OK, handle(slot, generation)])
    }

    /// A derivation from the capability before into the free slot `slot`, each at
    /// the generation 1.
    const fn next(slot: u64) -> Call {
        derive(handle(slot - 1, 1), slot, 1)
    }

    /// The close of the slot `slot` at the generation 1.
    const fn close(slot: u64, status: u64) -> Call {
        gets(CLOSE, [handle(slot, 1), 0, 0, 0, 0], [status, 0])
    }

    /// A `spawn_segment` of one page at `address`.
    const fn page(address: u64, flags: u64, status: u64) -> Call {
        gets(SPAWN_SEGMENT, [0, PAGE, address, PAGE, flags], [status, 0])
    }

    /// The calls, by `SVC #0` but for the last, by `SVC #1`.
    const CALLS: [Call; 54] = [
        // 0 to 2.
        copy(2, 1),
        derive(ROOT, 3, 1),
        close(2, OK),
        // 3 to 6: the handle 0, no right, the handle 0, and a closed handle.
        gets(COPY, [0, 2, 0, 0, 0], [INVALID_HANDLE, 0]),
        gets(DERIVE, [ROOT, 0, 2, 0, 0], [INVALID_ARGUMENT, 0]),
        gets(CLOSE, [0; 5], [INVALID_HANDLE, 0]),
        gets(REVOKE, [handle(2, 1), 0, 0, 0, 0], [INVALID_HANDLE, 0]),
        // 7 to 10: writable and executable, below the window, off a page
        // boundary, and only without a staged image.
        page(IMAGE_BASE, 7, INVALID_ARGUMENT),
        page(IMAGE_BASE - PAGE, READ, INVALID_ARGUMENT),
        page(IMAGE_BASE + 8, READ, INVALID_ARGUMENT),
        page(IMAGE_BASE, READ, INVALID_STATE),
        // 11 to 13: a register that the operation does not use, last `x6`.
        gets(YIELD, [1, 0, 0, 0, 0], [INVALID_ARGUMENT, 0]),
        gets(SLEEP, [0, 1, 0, 0, 0], [INVALID_ARGUMENT, 0]),
        ([0, 0, 0, 0, 0, 0, 1, VERSION, SLEEP], [INVALID_ARGUMENT, 0]),
        // 14 to 17: two numbers of no operation, and two versions.
        gets(0x7fff, [0; 5], [UNSUPPORTED_OPERATION, 0]),
        gets(0, [0; 5], [UNSUPPORTED_OPERATION, 0]),
        ([0, 0, 0, 0, 0, 0, 0, 0, YIELD], [UNSUPPORTED_VERSION, 0]),
        ([0, 0, 0, 0, 0, 0, 0, 2, YIELD], [UNSUPPORTED_VERSION, 0]),
        // 18, 19: the refused calls took no slot.
        copy(2, 2),
        close(3, OK),
        // 20 to 24: 5 capabilities below the slot 2, which 25 revokes.
        derive(handle(2, 2), 4, 1),
        derive(handle(2, 2), 5, 1),
        derive(handle(2, 2), 6, 1),
        derive(handle(2, 2), 7, 1),
        derive(handle(2, 2), 8, 1),
        gets(REVOKE, [handle(2, 2), 0, 0, 0, 0], [OK, 0]),
        // 26 to 31: the 5 are gone, and the slot 2 derives again.
        close(4, INVALID_HANDLE),
        close(5, INVALID_HANDLE),
        close(6, INVALID_HANDLE),
        close(7, INVALID_HANDLE),
        close(8, INVALID_HANDLE),
        derive(handle(2, 2), 4, 2),
        // 32 to 36: an empty slot, the last one, the first number beyond the table
        // and the largest one, and the first generation of the slot 2.
        close(20, INVALID_HANDLE),
        close(255, INVALID_HANDLE),
        close(256, INVALID_HANDLE),
        close(65_535, INVALID_HANDLE),
        close(2, INVALID_HANDLE),
        // 37 to 47: a copy of the capability of the slot 2, which 36 has left there,
        // and a chain of 10 capabilities below the copy, which 48 revokes.
        gets(COPY, [handle(2, 2), 9, 0, 0, 0], [OK, handle(9, 1)]),
        next(10),
        next(11),
        next(12),
        next(13),
        next(14),
        next(15),
        next(16),
        next(17),
        next(18),
        next(19),
        gets(REVOKE, [handle(9, 1), 0, 0, 0, 0], [OK, 0]),
        // 49 to 51: its two ends are gone, and the slot 9 derives again.
        close(10, INVALID_HANDLE),
        close(19, INVALID_HANDLE),
        derive(handle(9, 1), 10, 2),
        // 52, 53: the last starts with `x1` to `x5` other than 0 and gets them 0.
        gets(YIELD, [0; 5], [OK, 0]),
        (
            [1, 2, 3, 4, 5, 6, 0, VERSION, YIELD],
            [UNSUPPORTED_OPERATION, 0],
        ),
    ];

    /// The number of times that the call with the operation and the `x0` enters
    /// the kernel. The two calls of `revoke` that pass, 25 and 48, enter it once to
    /// mark their target, and then once for each 4 capabilities below it, the
    /// `REVOKE_BATCH` of the core. Every other call enters it once.
    fn entries(operation: u64, x0: u64) -> u64 {
        const BRANCHES: u64 = handle(2, 2);
        const CHAIN: u64 = handle(9, 1);
        match (operation, x0) {
            (REVOKE, BRANCHES) => 1 + 5_u64.div_ceil(4),
            (REVOKE, CHAIN) => 1 + 10_u64.div_ceil(4),
            _ => 1,
        }
    }

    /// Whether the root, which spins for half a second, stops for more than half
    /// of it, where a read more than 5 ms after the one before is a stop. The
    /// root is of the class control, whose budget is 20 ms of each period of
    /// 100 ms, `CONTROL_CAP` of the board, so it stops for about 80 ms of each.
    fn runs_out() -> bool {
        let (start, _, frequency) = counter();
        let (mut last, mut stopped) = (start, 0);
        while last - start < frequency / 2 {
            let (now, _, _) = counter();
            if now - last > frequency / 200 {
                stopped += now - last;
            }
            last = now;
        }
        stopped > frequency / 4
    }

    /// The program's entry, which `_start` calls.
    #[unsafe(no_mangle)]
    extern "C" fn root_main(_: u64, _: u64, _: u64) -> ! {
        check_root_handles();
        let mut held = [[false; CALLS.len()]; 4];
        for (index, (x, [status, result])) in CALLS.into_iter().enumerate() {
            let last = index + 1 == CALLS.len();
            let make: fn([u64; 9]) -> [u64; 6] = if last { svc::<1> } else { svc::<0> };
            let (_, before) = call(STATE, 0, 0);
            let results = make(x);
            let (failed, after) = call(STATE, 0, 0);
            held[0][index] = results[0] == status;
            held[1][index] = results[1..] == [result, 0, 0, 0, 0];
            held[2][index] = after == before + entries(x[8], x[0]) + 1;
            held[3][index] = failed == 0 && first_handles() == [true; 2];
        }
        check("call-status", &held[0]);
        check("call-results", &held[1]);
        check("call-entries", &held[2]);
        check("call-state", &held[3]);
        // The deadline is more than two periods away, so that a stop of the root
        // before the call does not reach it.
        let (now, _, frequency) = counter();
        let deadline = now + frequency / 4;
        let passes = |(x, [status, result]): Call| svc::<0>(x) == [status, result, 0, 0, 0, 0];
        let held = [
            passes(gets(SLEEP, [deadline, 0, 0, 0, 0], [OK, 0])),
            counter().0 >= deadline,
            runs_out(),
            passes(gets(CLOSE, [handle(4, 2), 0, 0, 0, 0], [OK, 0])),
        ];
        check("time", &held);
        fault()
    }
}

#[cfg(not(target_os = "none"))]
fn main() {}
