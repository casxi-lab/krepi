//! Feature: krepi.kernel.context
//
// The adapter of the context component: the save and the restore of the
// FP/SIMD and TLS registers of EL0, with the switch of CPACR_EL1.FPEN, bits
// 20 and 21, that they need. __fpsimd_save is a routine, which __el0_entry
// of el0.S calls with BL after it stored the general registers and before
// any Rust code. __fpsimd_restore is a macro, which __el0_return of el0.S
// expands in place after it loaded TTBR0_EL1 and before it loads the
// general registers, so that the return runs to its ERET without a call or
// a branch. Both run with every exception masked, check nothing and do not
// fail; their callers vouch for the address of the saved context, aligned
// to 16 bytes and mapped for reads and writes at EL1. The offsets of the
// saved context and the field FPEN are the constants that fpsimd.rs passes
// as the operands below, which it assembles with el0.S after this file.
// The kernel is built for a target without FP and SIMD; the macro and the
// routine each enable the two extensions for their own instructions and
// disable them again at their end, so that no other assembly of the
// kernel, el0.S among it, can hold one, and no Rust code of the kernel
// holds any.
.equ FPSIMD_CONTEXT_TPIDR, {OFFSET_TPIDR}
.equ FPSIMD_CONTEXT_TPIDRRO, {OFFSET_TPIDRRO}
.equ FPSIMD_CONTEXT_Q, {OFFSET_Q}
.equ FPSIMD_CONTEXT_FPCR, {OFFSET_FPCR}
.equ FPSIMD_CONTEXT_FPSR, {OFFSET_FPSR}
.equ FPSIMD_FPEN, {FPEN}

// __fpsimd_restore context, scratch: the restore for the saved context at
// the address in the register `context`, which it keeps; it changes the
// register `scratch` and no other general register.
.macro __fpsimd_restore context, scratch
    .arch_extension fp
    .arch_extension simd
    // fpen-window: FPEN 0b11 by a read-modify-write that keeps every other
    // field of CPACR_EL1, and ISB before the first FP/SIMD instruction.
    mrs \scratch, cpacr_el1
    orr \scratch, \scratch, #FPSIMD_FPEN
    msr cpacr_el1, \scratch
    isb
    // restore-fp: q0 to q31, all 128 bits of each, then FPCR and FPSR.
    ldp q0, q1, [\context, #(FPSIMD_CONTEXT_Q + 0)]
    ldp q2, q3, [\context, #(FPSIMD_CONTEXT_Q + 32)]
    ldp q4, q5, [\context, #(FPSIMD_CONTEXT_Q + 64)]
    ldp q6, q7, [\context, #(FPSIMD_CONTEXT_Q + 96)]
    ldp q8, q9, [\context, #(FPSIMD_CONTEXT_Q + 128)]
    ldp q10, q11, [\context, #(FPSIMD_CONTEXT_Q + 160)]
    ldp q12, q13, [\context, #(FPSIMD_CONTEXT_Q + 192)]
    ldp q14, q15, [\context, #(FPSIMD_CONTEXT_Q + 224)]
    ldp q16, q17, [\context, #(FPSIMD_CONTEXT_Q + 256)]
    ldp q18, q19, [\context, #(FPSIMD_CONTEXT_Q + 288)]
    ldp q20, q21, [\context, #(FPSIMD_CONTEXT_Q + 320)]
    ldp q22, q23, [\context, #(FPSIMD_CONTEXT_Q + 352)]
    ldp q24, q25, [\context, #(FPSIMD_CONTEXT_Q + 384)]
    ldp q26, q27, [\context, #(FPSIMD_CONTEXT_Q + 416)]
    ldp q28, q29, [\context, #(FPSIMD_CONTEXT_Q + 448)]
    ldp q30, q31, [\context, #(FPSIMD_CONTEXT_Q + 480)]
    ldr \scratch, [\context, #FPSIMD_CONTEXT_FPCR]
    msr fpcr, \scratch
    ldr \scratch, [\context, #FPSIMD_CONTEXT_FPSR]
    msr fpsr, \scratch
    // restore-tls: TPIDR_EL0 and TPIDRRO_EL0.
    ldr \scratch, [\context, #FPSIMD_CONTEXT_TPIDR]
    msr tpidr_el0, \scratch
    ldr \scratch, [\context, #FPSIMD_CONTEXT_TPIDRRO]
    msr tpidrro_el0, \scratch
    .arch_extension nosimd
    .arch_extension nofp
.endm

.section .text.krepi_fpsimd, "ax"
.balign 4
.global __fpsimd_save
.type __fpsimd_save, %function
__fpsimd_save:
    .arch_extension fp
    .arch_extension simd
    // x0: the saved context of the current thread, which the routine keeps;
    // it changes x1 and no other general register. FPEN is 0b11, as the
    // return to EL0 left it, and no FP/SIMD register has changed since the
    // exception.
    // save-fp: q0 to q31, all 128 bits of each, then FPCR and FPSR.
    stp q0, q1, [x0, #(FPSIMD_CONTEXT_Q + 0)]
    stp q2, q3, [x0, #(FPSIMD_CONTEXT_Q + 32)]
    stp q4, q5, [x0, #(FPSIMD_CONTEXT_Q + 64)]
    stp q6, q7, [x0, #(FPSIMD_CONTEXT_Q + 96)]
    stp q8, q9, [x0, #(FPSIMD_CONTEXT_Q + 128)]
    stp q10, q11, [x0, #(FPSIMD_CONTEXT_Q + 160)]
    stp q12, q13, [x0, #(FPSIMD_CONTEXT_Q + 192)]
    stp q14, q15, [x0, #(FPSIMD_CONTEXT_Q + 224)]
    stp q16, q17, [x0, #(FPSIMD_CONTEXT_Q + 256)]
    stp q18, q19, [x0, #(FPSIMD_CONTEXT_Q + 288)]
    stp q20, q21, [x0, #(FPSIMD_CONTEXT_Q + 320)]
    stp q22, q23, [x0, #(FPSIMD_CONTEXT_Q + 352)]
    stp q24, q25, [x0, #(FPSIMD_CONTEXT_Q + 384)]
    stp q26, q27, [x0, #(FPSIMD_CONTEXT_Q + 416)]
    stp q28, q29, [x0, #(FPSIMD_CONTEXT_Q + 448)]
    stp q30, q31, [x0, #(FPSIMD_CONTEXT_Q + 480)]
    mrs x1, fpcr
    str x1, [x0, #FPSIMD_CONTEXT_FPCR]
    mrs x1, fpsr
    str x1, [x0, #FPSIMD_CONTEXT_FPSR]
    // save-tls: TPIDR_EL0; TPIDRRO_EL0 holds what the restore loaded.
    mrs x1, tpidr_el0
    str x1, [x0, #FPSIMD_CONTEXT_TPIDR]
    // fpen-window: FPEN 0b00 by a read-modify-write that keeps every other
    // field of CPACR_EL1, and ISB before the return to the entry, after
    // which an FP/SIMD instruction at EL1 traps (el1-fp-trap).
    mrs x1, cpacr_el1
    bic x1, x1, #FPSIMD_FPEN
    msr cpacr_el1, x1
    isb
    ret
    .arch_extension nosimd
    .arch_extension nofp
.size __fpsimd_save, . - __fpsimd_save
