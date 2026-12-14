//! The root program of the test image of the context switch: each of its
//! two processes checks the registers at its first instruction, then runs
//! 64 rounds that load every register of the saved context with values of
//! the process and the round and compare them after the other process ran.
//!
//! Feature: krepi.kernel.context
//!
//! `_start` folds `x0` to `x30` into one value and changes no FP/SIMD or
//! TLS register, so `root_main` stores `q0` to `q31`, FPCR, FPSR,
//! `TPIDR_EL0` and `TPIDRRO_EL0` as the first instruction found them before
//! the Rust code runs, which holds no FP or SIMD instruction. The process
//! then asks for its number with `NUMBER`. In each round it writes the
//! record of [`round_record`] for its number and the round, and a routine
//! loads `q0` to `q31`, FPCR, FPSR, `TPIDR_EL0`, `SP_EL0`, `NZCV` and `x0`
//! to `x30` from it. An even round ends with `YIELD`, whose `x7` and `x8`
//! the record holds; an odd round first calls `SPIN` with the address of a
//! branch to itself, which arms the timer, then loads the registers and
//! waits in that branch until the timer interrupt, at which the image moves
//! the saved return address past it. When the other process has run and the
//! round resumes, the routine stores every register, `TPIDRRO_EL0` among
//! them, and compares each word with the record in assembly, so the
//! expected values never come from the kernel. After the rounds the process
//! reports `first-clear`, `first-defaults` and `round-compare` and ends
//! with `EXIT`. On the host it is an empty program.

#![cfg_attr(target_os = "none", no_std, no_main)]

#[cfg(target_os = "none")]
mod switch {
    use core::arch::{asm, global_asm};
    use krepi_harness::{
        DEFAULT_FPCR, EXIT, NUMBER, ROOT_STACK_TOP, ROUND_WORDS, SPIN, VERSION, call, check,
        round_record,
    };

    /// The rounds of each process.
    const ROUNDS: u64 = 64;

    /// The record of a round, aligned to 16 bytes for the vector registers.
    #[repr(C, align(16))]
    struct Record([u64; ROUND_WORDS]);

    /// The FP/SIMD and TLS registers at the first instruction: `q0` to
    /// `q31`, each as its low and its high 64 bits, FPCR, FPSR, `TPIDR_EL0`
    /// and `TPIDRRO_EL0`.
    #[repr(C, align(16))]
    struct First {
        q: [u64; 64],
        fpcr: u64,
        fpsr: u64,
        tpidr: u64,
        tpidrro: u64,
    }

    /// What `root_main` stores, all ones until it does, so that a missing
    /// store fails the checks.
    static mut FIRST: First = First {
        q: [u64::MAX; 64],
        fpcr: u64::MAX,
        fpsr: u64::MAX,
        tpidr: u64::MAX,
        tpidrro: u64::MAX,
    };

    /// The record of the current round, which the routines load and compare
    /// with.
    static mut EXPECTED: Record = Record([0; ROUND_WORDS]);

    /// The registers that the routines store after the switch back.
    static mut ACTUAL: Record = Record([0; ROUND_WORDS]);

    /// The stack pointer of the program during a round, while `SP_EL0`
    /// holds the value of the record.
    static mut STACK: u64 = 0;

    unsafe extern "C" {
        /// Loads the registers from `EXPECTED`, calls `YIELD`, stores them
        /// into `ACTUAL` and returns the words of `ACTUAL` that differ from
        /// `EXPECTED`. It keeps the registers that the C ABI keeps.
        fn switch_yield() -> u64;
        /// As [`switch_yield`], with the call `SPIN` before the loads, which
        /// gives the image the address of a branch to itself, and a wait in
        /// that branch instead of the call `YIELD`.
        fn switch_wait() -> u64;
    }

    global_asm!(
        r#"
        .arch_extension fp
        .arch_extension simd

        .macro FUNCTION name
        .section .text.\name, "ax"
        .global \name
        .type \name, %function
    \name:
        .endm

        // The entry from `_start`: x0 the OR of x0 to x30, x1 the stack
        // pointer and x2 NZCV at the first instruction, and every FP/SIMD
        // and TLS register as it found them.
        FUNCTION root_main
        adrp x3, {first}
        add x3, x3, :lo12:{first}
        stp q0, q1, [x3, #0]
        stp q2, q3, [x3, #32]
        stp q4, q5, [x3, #64]
        stp q6, q7, [x3, #96]
        stp q8, q9, [x3, #128]
        stp q10, q11, [x3, #160]
        stp q12, q13, [x3, #192]
        stp q14, q15, [x3, #224]
        stp q16, q17, [x3, #256]
        stp q18, q19, [x3, #288]
        stp q20, q21, [x3, #320]
        stp q22, q23, [x3, #352]
        stp q24, q25, [x3, #384]
        stp q26, q27, [x3, #416]
        stp q28, q29, [x3, #448]
        stp q30, q31, [x3, #480]
        mrs x4, fpcr
        mrs x5, fpsr
        mrs x6, tpidr_el0
        mrs x7, tpidrro_el0
        add x3, x3, #512
        stp x4, x5, [x3]
        stp x6, x7, [x3, #16]
        b {main}

        // The registers of the round from EXPECTED, after the registers
        // that the C ABI keeps and the stack pointer of the program.
        .macro LOAD
        stp x29, x30, [sp, #-96]!
        stp x19, x20, [sp, #16]
        stp x21, x22, [sp, #32]
        stp x23, x24, [sp, #48]
        stp x25, x26, [sp, #64]
        stp x27, x28, [sp, #80]
        adrp x0, {stack}
        mov x1, sp
        str x1, [x0, :lo12:{stack}]
        adrp x30, {expected}
        add x30, x30, :lo12:{expected}
        ldr x0, [x30, #280]
        msr fpcr, x0
        ldr x0, [x30, #288]
        msr fpsr, x0
        ldp q0, q1, [x30, #304]
        ldp q2, q3, [x30, #336]
        ldp q4, q5, [x30, #368]
        ldp q6, q7, [x30, #400]
        ldp q8, q9, [x30, #432]
        ldp q10, q11, [x30, #464]
        ldp q12, q13, [x30, #496]
        ldp q14, q15, [x30, #528]
        ldp q16, q17, [x30, #560]
        ldp q18, q19, [x30, #592]
        ldp q20, q21, [x30, #624]
        ldp q22, q23, [x30, #656]
        ldp q24, q25, [x30, #688]
        ldp q26, q27, [x30, #720]
        ldp q28, q29, [x30, #752]
        ldp q30, q31, [x30, #784]
        ldr x0, [x30, #264]
        msr tpidr_el0, x0
        ldr x0, [x30, #248]
        mov sp, x0
        ldr x0, [x30, #256]
        msr nzcv, x0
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
        .endm

        // Every register into ACTUAL before any of them changes, x0 by way
        // of the 16 bytes below the stack pointer of the round, which lie in
        // the stack of the program below its frames; then the stack pointer
        // of the program, the count of the words that differ from EXPECTED
        // in x0, and the registers that the C ABI keeps.
        .macro STORE
        str x0, [sp, #-16]
        adrp x0, {actual}
        add x0, x0, :lo12:{actual}
        stp x1, x2, [x0, #8]
        stp x3, x4, [x0, #24]
        stp x5, x6, [x0, #40]
        stp x7, x8, [x0, #56]
        stp x9, x10, [x0, #72]
        stp x11, x12, [x0, #88]
        stp x13, x14, [x0, #104]
        stp x15, x16, [x0, #120]
        stp x17, x18, [x0, #136]
        stp x19, x20, [x0, #152]
        stp x21, x22, [x0, #168]
        stp x23, x24, [x0, #184]
        stp x25, x26, [x0, #200]
        stp x27, x28, [x0, #216]
        stp x29, x30, [x0, #232]
        mrs x1, nzcv
        ldr x2, [sp, #-16]
        mov x3, sp
        str x2, [x0, #0]
        stp x3, x1, [x0, #248]
        mrs x1, tpidr_el0
        mrs x2, tpidrro_el0
        stp x1, x2, [x0, #264]
        mrs x1, fpcr
        mrs x2, fpsr
        stp x1, x2, [x0, #280]
        stp q0, q1, [x0, #304]
        stp q2, q3, [x0, #336]
        stp q4, q5, [x0, #368]
        stp q6, q7, [x0, #400]
        stp q8, q9, [x0, #432]
        stp q10, q11, [x0, #464]
        stp q12, q13, [x0, #496]
        stp q14, q15, [x0, #528]
        stp q16, q17, [x0, #560]
        stp q18, q19, [x0, #592]
        stp q20, q21, [x0, #624]
        stp q22, q23, [x0, #656]
        stp q24, q25, [x0, #688]
        stp q26, q27, [x0, #720]
        stp q28, q29, [x0, #752]
        stp q30, q31, [x0, #784]
        adrp x1, {stack}
        ldr x1, [x1, :lo12:{stack}]
        mov sp, x1
        adrp x1, {expected}
        add x1, x1, :lo12:{expected}
        mov x2, x0
        mov x0, #0
        mov x3, #0
    2:  ldr x4, [x1, x3, lsl #3]
        ldr x5, [x2, x3, lsl #3]
        cmp x4, x5
        cinc x0, x0, ne
        add x3, x3, #1
        cmp x3, #{words}
        b.ne 2b
        ldp x19, x20, [sp, #16]
        ldp x21, x22, [sp, #32]
        ldp x23, x24, [sp, #48]
        ldp x25, x26, [sp, #64]
        ldp x27, x28, [sp, #80]
        ldp x29, x30, [sp], #96
        ret
        .endm

        FUNCTION switch_yield
        LOAD
        svc #0
        STORE

        // SPIN with the address of the branch to itself in x0, then the
        // registers of the round and the wait in that branch, which the
        // image ends at the timer interrupt by moving the saved return
        // address past it.
        FUNCTION switch_wait
        adr x0, 1f
        mov x7, #{version}
        mov x8, #{spin}
        svc #0
        LOAD
    1:  b 1b
        STORE
        "#,
        first = sym FIRST,
        main = sym context_main,
        stack = sym STACK,
        expected = sym EXPECTED,
        actual = sym ACTUAL,
        words = const ROUND_WORDS,
        version = const VERSION,
        spin = const SPIN,
    );

    /// The call `NUMBER`: the number of the process, 0 or 1, which the
    /// kernel writes into `x0` with `x1` to `x5` 0.
    fn number() -> u64 {
        let number: u64;
        // SAFETY: the call passes its values in registers and changes no
        // memory of the program; the kernel returns after the `SVC` with
        // every register as the call left it but `x0` to `x5`.
        unsafe {
            asm!(
                "svc #0",
                inlateout("x0") 0u64 => number,
                lateout("x1") _,
                lateout("x2") _,
                lateout("x3") _,
                lateout("x4") _,
                lateout("x5") _,
                in("x7") VERSION,
                in("x8") NUMBER,
                options(nostack),
            );
        }
        number
    }

    /// The program after `root_main`, with the OR of `x0` to `x30`, the
    /// stack pointer and `NZCV` at the first instruction.
    extern "C" fn context_main(registers: u64, stack: u64, nzcv: u64) -> ! {
        // SAFETY: `root_main` wrote `FIRST` before it branched here, and
        // nothing writes it afterwards.
        let first = unsafe { (&raw const FIRST).read() };
        let clear = [
            registers == 0,
            first.q.iter().all(|&word| word == 0),
            first.tpidr == 0,
            first.tpidrro == 0,
        ];
        let defaults = [
            first.fpcr == DEFAULT_FPCR,
            first.fpsr == 0,
            stack == ROOT_STACK_TOP,
            nzcv == 0,
        ];
        let process = number();
        let mut mismatches = [0; 2];
        for round in 0..ROUNDS {
            // SAFETY: only this program uses the record, and no reference to
            // it lives while a routine reads it.
            unsafe { (&raw mut EXPECTED).write(Record(round_record(process, round))) };
            let odd = !round.is_multiple_of(2);
            let differ = if odd {
                // SAFETY: the routine keeps what the C ABI keeps and its
                // stack pointer; the call `SPIN` that it makes first changes
                // only `x0` to `x5`, `x7` and `x8`, which the C ABI does not
                // keep; it writes only `ACTUAL`, `STACK` and the 16 bytes
                // below the stack pointer of the round, which lie in the
                // stack below the frames of the program.
                unsafe { switch_wait() }
            } else {
                // SAFETY: as for `switch_wait`.
                unsafe { switch_yield() }
            };
            mismatches[usize::from(odd)] += differ;
        }
        check("first-clear", &clear);
        check("first-defaults", &defaults);
        check("round-compare", &mismatches.map(|count| count == 0));
        call(EXIT, 0, 0);
        panic!("ended process ran")
    }
}

#[cfg(not(target_os = "none"))]
fn main() {}
