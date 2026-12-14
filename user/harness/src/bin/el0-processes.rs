//! The root program of the test image of processes at EL0: each process of
//! the image runs it with its role in `x0`, the supervisor 0, its partner 1
//! and a faulting process 2 to 14.
//!
//! Feature: krepi.kernel.user-execution
//!
//! The supervisor and its partner each write a value of their own to
//! `MINE`, at the same address, and make three calls `REGISTERS` in turn
//! with every register they can set at a pattern of their role, checking
//! after each that the return gave every register back. The supervisor then
//! makes the call `RECORD` and an `SVC #1`, and spins with its registers at
//! the pattern until a deadline, during which the timer interrupt preempts
//! it and its partner runs; it blocks, and its partner completes the call
//! with two values and ends. The supervisor runs the thirteen faulting
//! roles in order, each of which but role 11 executes one instruction that
//! faults at EL0 with the address that the kernel should report in `x9` and
//! `x10`; role 11 executes none, as the kernel takes a software step
//! exception of it before its first instruction. The supervisor compares
//! the record of each fault that the kernel returns. It
//! reports `own-value`, `return-registers`, `svc`, `irq-loop`, `blocking`
//! and `faults`, and its partner `partner`. On the host it is an empty
//! program.

#![cfg_attr(target_os = "none", no_std, no_main)]

#[cfg(target_os = "none")]
mod processes {
    use core::arch::global_asm;
    use core::ptr::{read_volatile, write_volatile};
    use krepi_harness::{
        BLOCK, BUNDLE_WINDOW, CHECK, COMPLETE, EXIT, HEADER_BYTES, PAGE, RECORD, REGISTERS, RUN,
        RW, SENTINEL, SPIN, UNSUPPORTED_OPERATION, VERSION, YIELD, call, check, counter, finish,
        flags, le64, mapped, pattern, segments,
    };

    /// The value of `MINE` in the file.
    static mut MINE: u64 = 0x4d49_4e45;

    /// The two values with which the partner completes the blocked call.
    const VALUES: [u64; 2] = [0x434f_4d50_4c45_5445, 0x0123_4567_89ab_cdef];

    /// The guard page below the root's stack, which nothing maps.
    const GUARD: u64 = 0x40_001e_f000;
    /// The last page of the EL0 range, which nothing maps.
    const UNMAPPED: u64 = 0x7f_ffff_f000;

    /// The record of the fault of each faulting role, 2 to 14, that the
    /// kernel returns in `x0`: the cause value and the exception class,
    /// with whether it gives an address in `x1`, and that address when the
    /// program knows it.
    const FAULTS: [(u64, u64, bool, u64); 13] = [
        (1, 0x24, true, GUARD + PAGE - 8),
        (2, 0x24, true, 0),
        (4, 0x20, true, 0),
        (3, 0x20, true, UNMAPPED),
        (5, 0x22, true, 0),
        (7, 0x18, false, 0),
        (7, 0x18, false, 0),
        (8, 0x3c, false, 0),
        (6, 0x00, false, 0),
        (9, 0x32, false, 0),
        (7, 0x18, false, 0),
        (7, 0x18, false, 0),
        (7, 0x18, false, 0),
    ];

    unsafe extern "C" {
        /// Loads the 31 registers and `NZCV` from `input`, `x9` and `x10`
        /// with the return address and the stack pointer, calls the kernel
        /// with `SVC #0`, and stores the registers, `NZCV`, the stack
        /// pointer and the address after the `SVC` into `output`.
        fn exchange(input: *const [u64; 32], output: *mut [u64; 34]);
        /// As `exchange`, with `x11` and `x12` the bounds of a loop that
        /// reads the virtual counter into `x14` until it reaches `x13`.
        fn spin(input: *const [u64; 32], output: *mut [u64; 34]);
        /// `RECORD`, then `SVC #1` with `x8` the check operation, each with
        /// the address after the `SVC` in `x9`: the two results.
        fn calls() -> Pair;
        /// The faulting instructions of the roles 2 to 14 in order, each
        /// with the address that the kernel should report in `x9` and
        /// `x10`; the second takes the address of the sentinel, and the
        /// tenth, of role 11, is never reached.
        static TRIGGERS: [unsafe extern "C" fn(u64) -> !; 13];
    }

    /// Two values in `x0` and `x1`.
    #[repr(C)]
    struct Pair(u64, u64);

    global_asm!(
        r#"
        .macro LOAD
        stp x29, x30, [sp, #-112]!
        stp x19, x20, [sp, #16]
        stp x21, x22, [sp, #32]
        stp x23, x24, [sp, #48]
        stp x25, x26, [sp, #64]
        stp x27, x28, [sp, #80]
        str x1, [sp, #96]
        ldr x2, [x0, #248]
        msr nzcv, x2
        mov x30, x0
        ldp x0, x1, [x30, #0]
        ldp x2, x3, [x30, #16]
        ldp x4, x5, [x30, #32]
        ldp x6, x7, [x30, #48]
        ldp x8, x9, [x30, #64]
        ldp x10, x11, [x30, #80]
        ldp x12, x13, [x30, #96]
        ldp x14, x15, [x30, #112]
        ldp x16, x17, [x30, #128]
        ldp x18, x19, [x30, #144]
        ldp x20, x21, [x30, #160]
        ldp x22, x23, [x30, #176]
        ldp x24, x25, [x30, #192]
        ldp x26, x27, [x30, #208]
        ldp x28, x29, [x30, #224]
        ldr x30, [x30, #240]
        adr x9, 1f
        mov x10, sp
        .endm

        .macro STORE
        stp x0, x1, [sp, #-256]!
        stp x2, x3, [sp, #16]
        stp x4, x5, [sp, #32]
        stp x6, x7, [sp, #48]
        stp x8, x9, [sp, #64]
        stp x10, x11, [sp, #80]
        stp x12, x13, [sp, #96]
        stp x14, x15, [sp, #112]
        stp x16, x17, [sp, #128]
        stp x18, x19, [sp, #144]
        stp x20, x21, [sp, #160]
        stp x22, x23, [sp, #176]
        stp x24, x25, [sp, #192]
        stp x26, x27, [sp, #208]
        stp x28, x29, [sp, #224]
        str x30, [sp, #240]
        mrs x0, nzcv
        str x0, [sp, #248]
        ldr x1, [sp, #352]
        mov x2, #0
    2:  ldr x3, [sp, x2, lsl #3]
        str x3, [x1, x2, lsl #3]
        add x2, x2, #1
        cmp x2, #32
        b.ne 2b
        add sp, sp, #256
        mov x3, sp
        str x3, [x1, #256]
        adr x3, 1b
        str x3, [x1, #264]
        ldp x19, x20, [sp, #16]
        ldp x21, x22, [sp, #32]
        ldp x23, x24, [sp, #48]
        ldp x25, x26, [sp, #64]
        ldp x27, x28, [sp, #80]
        ldp x29, x30, [sp], #112
        ret
        .endm

        .macro FUNCTION name
        .section .text.\name, "ax"
        .global \name
        .type \name, %function
    \name:
        .endm

        FUNCTION exchange
        LOAD
        svc #0
    1:  STORE

        FUNCTION spin
        LOAD
        adr x11, 3f
        adr x12, 4f
        svc #0
    1:
    3:  mrs x14, cntvct_el0
        cmp x14, x13
        b.lo 3b
    4:  STORE

        FUNCTION calls
        mov x7, #1
        mov x8, #{record}
        adr x9, 1f
        svc #0
    1:  mov x2, x0
        mov x8, #{check}
        adr x9, 2f
        svc #1
    2:  mov x1, x0
        mov x0, x2
        ret

        FUNCTION guard_read
        mov x10, #0xfff8
        movk x10, #0x1e, lsl #16
        movk x10, #0x40, lsl #32
        adr x9, 1f
    1:  ldr x0, [x10]
        FUNCTION sentinel_write
        mov x10, x0
        adr x9, 1f
    1:  str xzr, [x10]
        FUNCTION execute_data
        sub x10, sp, #64
        mov x9, x10
        br x10
        FUNCTION branch_unmapped
        mov x10, #0xf000
        movk x10, #0xffff, lsl #16
        movk x10, #0x7f, lsl #32
        mov x9, x10
        br x10
        FUNCTION branch_misaligned
        adr x10, 1f
        add x10, x10, #2
        mov x9, x10
        br x10
    1:  nop
        nop
        .macro TRAP name, instruction:vararg
        FUNCTION \name
        adr x9, 1f
    1:  \instruction
        .endm
        TRAP physical_timer, mrs x0, cntp_ctl_el0
        TRAP cycle_counter, mrs x0, pmccntr_el0
        TRAP breakpoint, brk #0x76
        TRAP undefined, udf #0
        // Role 11 takes a software step exception before its first
        // instruction; reaching its trigger is a breakpoint, which fails
        // the case.
        FUNCTION stepped
        brk #0x0b
        TRAP physical_count, mrs x0, cntpct_el0
        TRAP monitor_control, mrs x0, pmcr_el0
        TRAP debug_channel, mrs x0, dbgdtrrx_el0

        .section .rodata.triggers, "a"
        .balign 8
        .global TRIGGERS
    TRIGGERS:
        .quad guard_read, sentinel_write, execute_data, branch_unmapped
        .quad branch_misaligned, physical_timer, cycle_counter, breakpoint
        .quad undefined, stepped, physical_count, monitor_control, debug_channel
        "#,
        record = const RECORD,
        check = const CHECK,
    );

    /// The value that the process of `role` writes to `MINE`.
    fn own(role: u64) -> u64 {
        pattern(role, 31)
    }

    /// Writes the value of `role` to `MINE`; whether `MINE` lies in the
    /// first page of the RW segment of the bundle.
    fn write_own(role: u64) -> bool {
        // SAFETY: the kernel maps the bundle, from its directory, for reads
        // at EL0, and nothing writes it.
        let header = unsafe { mapped(BUNDLE_WINDOW, HEADER_BYTES) };
        // SAFETY: as above, for the bytes that its header gives.
        let bundle = unsafe { mapped(BUNDLE_WINDOW, le64(header, 24)) };
        let mine = &raw mut MINE;
        // SAFETY: `MINE` is the process's own, and only this program uses it.
        unsafe { write_volatile(mine, own(role)) };
        let data = segments(bundle).find(|segment| segment.access == RW);
        data.is_some_and(|segment| (mine.addr() as u64) >> 12 == segment.address >> 12)
    }

    /// Whether `MINE` holds the value of `role`.
    fn holds_own(role: u64) -> bool {
        // SAFETY: as in `write_own`.
        unsafe { read_volatile(&raw const MINE) == own(role) }
    }

    /// The registers of `role` for the operation `operation`, with `x13`
    /// the deadline `deadline` of a spin.
    fn input(role: u64, operation: u64, deadline: u64) -> [u64; 32] {
        let mut input: [u64; 32] = core::array::from_fn(|n| pattern(role, n as u64));
        (input[7], input[8], input[13], input[31]) = (VERSION, operation, deadline, flags(role));
        input
    }

    /// Whether `output` gave back `input`, but the registers of `skip`,
    /// the stack pointer of `x10` and the address after the `SVC` of `x9`.
    fn returned(input: &[u64; 32], output: &[u64; 34], skip: u64) -> bool {
        let kept = (0..32).filter(|n| skip & 1 << n == 0);
        let sites = output[9] == output[33] && output[10] == output[32];
        kept.into_iter().all(|n| output[n] == input[n]) && sites
    }

    /// One call `REGISTERS` of `role`: whether the return gave every
    /// register back.
    fn registers(role: u64) -> bool {
        let input = input(role, REGISTERS, pattern(role, 13));
        let mut output = [0; 34];
        // SAFETY: the routine saves and restores what the C ABI keeps, and
        // writes only `output`.
        unsafe { exchange(&input, &mut output) };
        returned(&input, &output, 1 << 9 | 1 << 10)
    }

    /// The supervisor, role 0.
    fn supervisor() -> ! {
        let in_page = write_own(0);
        let rounds: [bool; 3] = core::array::from_fn(|_| registers(0));
        let after_rounds = holds_own(0);
        // SAFETY: the routine changes no memory and only registers that the
        // C ABI does not keep.
        let Pair(recorded, unsupported) = unsafe { calls() };
        let (start, _, frequency) = counter();
        let deadline = start + frequency;
        let input = input(0, SPIN, deadline);
        let mut output = [0; 34];
        // SAFETY: as for `exchange`.
        unsafe { spin(&input, &mut output) };
        let skip = 1 << 9 | 1 << 10 | 1 << 11 | 1 << 12 | 1 << 14 | 1 << 31;
        let bounds = output[11] == output[33] && output[12] == output[33] + 12;
        let looped = [
            returned(&input, &output, skip) && bounds,
            output[14] >= deadline,
        ];
        let (first, second) = call(BLOCK, 0, 0);
        let faults: [bool; 13] = core::array::from_fn(|index| {
            let (cause, class, has_address, address) = FAULTS[index];
            let (record, at) = call(RUN, 2 + index as u64, 0);
            let place = match (has_address, address) {
                (false, _) => at == 0,
                (true, 0) => at != 0,
                (true, known) => at == known,
            };
            record == cause | class << 8 && place
        });
        check("own-value", &[in_page, after_rounds, holds_own(0)]);
        check("return-registers", &rounds);
        check(
            "svc",
            &[recorded == 0, unsupported == UNSUPPORTED_OPERATION],
        );
        check("irq-loop", &looped);
        check("blocking", &[first == VALUES[0], second == VALUES[1]]);
        check("faults", &faults);
        finish()
    }

    /// The partner, role 1.
    fn partner() -> ! {
        let in_page = write_own(1);
        let rounds: [bool; 3] = core::array::from_fn(|_| registers(1));
        call(YIELD, 0, 0);
        let (completed, _) = call(COMPLETE, VALUES[0], VALUES[1]);
        let [a, b, c] = rounds;
        check("partner", &[in_page, holds_own(1), a, b, c, completed == 0]);
        call(EXIT, 0, 0);
        panic!("ended process ran")
    }

    /// The program's entry, which `_start` calls with the OR of `x0` to
    /// `x30`, the role, the stack pointer and `NZCV`.
    #[unsafe(no_mangle)]
    extern "C" fn root_main(role: u64, _: u64, _: u64) -> ! {
        match role {
            0 => supervisor(),
            1 => partner(),
            2..=14 => {
                let sentinel = if role == 3 { call(SENTINEL, 0, 0).0 } else { 0 };
                // SAFETY: the routine faults at its first access, and the
                // kernel ends the process there.
                unsafe { TRIGGERS[role as usize - 2](sentinel) }
            }
            _ => panic!("unknown role"),
        }
    }
}

#[cfg(not(target_os = "none"))]
fn main() {}
