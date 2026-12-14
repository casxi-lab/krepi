//! Feature: krepi.kernel.user-execution
//
// The entry from EL0 and the return to EL0 of the address-space component.
// Vectors 8 and 9 of exception.S store x0 and x1 of EL0 below the top of
// the kernel stack, put their number into x0 and branch to __el0_entry,
// which stores the user registers into the saved context of the current
// thread and calls el0_dispatch(vector, ESR_EL1, FAR_EL1) at the top of the
// kernel stack. __el0_return(context, ttbr0, stack_top) loads a saved
// context and enters EL0 with ERET; it invalidates no TLB entry. Both run
// with every exception masked. The entry calls __fpsimd_save of fpsimd.S
// and the return expands its macro __fpsimd_restore, the save and the
// restore of the FP/SIMD and TLS registers of EL0 by the adapter of the
// context component. The offsets of the saved context are the constants of
// the module context of the core, which fpsimd.rs passes as the operands
// below; it assembles this file after fpsimd.S, which defines the macro.
.equ EL0_CONTEXT_X, {OFFSET_X}
.equ EL0_CONTEXT_SP, {OFFSET_SP}
.equ EL0_CONTEXT_ELR, {OFFSET_ELR}
.equ EL0_CONTEXT_SPSR, {OFFSET_SPSR}

// The address of the saved context of the current thread of the boot CPU,
// which __el0_return writes and __el0_entry reads, until the record of the
// CPU holds the current thread.
.section .bss.krepi_el0, "aw", %nobits
.balign 8
__el0_current:
    .zero 8

.section .text.krepi_el0, "ax"
.balign 4
.global __el0_entry
.type __el0_entry, %function
__el0_entry:
    // x0 holds the vector number; x0 and x1 of EL0 are on the kernel stack,
    // below its top.
    adrp x1, __el0_current
    ldr x1, [x1, :lo12:__el0_current]
    stp x2, x3, [x1, #(EL0_CONTEXT_X + 16)]
    stp x4, x5, [x1, #(EL0_CONTEXT_X + 32)]
    stp x6, x7, [x1, #(EL0_CONTEXT_X + 48)]
    stp x8, x9, [x1, #(EL0_CONTEXT_X + 64)]
    stp x10, x11, [x1, #(EL0_CONTEXT_X + 80)]
    stp x12, x13, [x1, #(EL0_CONTEXT_X + 96)]
    stp x14, x15, [x1, #(EL0_CONTEXT_X + 112)]
    stp x16, x17, [x1, #(EL0_CONTEXT_X + 128)]
    stp x18, x19, [x1, #(EL0_CONTEXT_X + 144)]
    stp x20, x21, [x1, #(EL0_CONTEXT_X + 160)]
    stp x22, x23, [x1, #(EL0_CONTEXT_X + 176)]
    stp x24, x25, [x1, #(EL0_CONTEXT_X + 192)]
    stp x26, x27, [x1, #(EL0_CONTEXT_X + 208)]
    stp x28, x29, [x1, #(EL0_CONTEXT_X + 224)]
    str x30, [x1, #(EL0_CONTEXT_X + 240)]
    // Take x0 and x1 of EL0 back from the stack, which leaves SP_EL1 at the
    // top of the kernel stack again.
    ldp x2, x3, [sp], #16
    stp x2, x3, [x1, #EL0_CONTEXT_X]
    mrs x2, sp_el0
    str x2, [x1, #EL0_CONTEXT_SP]
    mrs x2, elr_el1
    str x2, [x1, #EL0_CONTEXT_ELR]
    mrs x2, spsr_el1
    str x2, [x1, #EL0_CONTEXT_SPSR]
    // Save the FP/SIMD and TLS registers into the same context, with the
    // vector number in x19, whose value of EL0 is saved and which the save
    // keeps.
    mov x19, x0
    mov x0, x1
    bl __fpsimd_save
    mov x0, x19
    mrs x1, esr_el1
    mrs x2, far_el1
    bl el0_dispatch
    // el0_dispatch does not return; halt if it does.
    b .Lel0_halt
.size __el0_entry, . - __el0_entry

.global __el0_return
.type __el0_return, %function
__el0_return:
    // x0: the saved context; x1: the value of TTBR0_EL1; x2: the top of the
    // kernel stack.
    msr ttbr0_el1, x1
    isb
    adrp x3, __el0_current
    str x0, [x3, :lo12:__el0_current]
    // Load the FP/SIMD and TLS registers from the context, in place.
    __fpsimd_restore x0, x3
    ldr x3, [x0, #EL0_CONTEXT_SP]
    msr sp_el0, x3
    ldr x3, [x0, #EL0_CONTEXT_ELR]
    msr elr_el1, x3
    ldr x3, [x0, #EL0_CONTEXT_SPSR]
    msr spsr_el1, x3
    mov sp, x2
    ldp x2, x3, [x0, #(EL0_CONTEXT_X + 16)]
    ldp x4, x5, [x0, #(EL0_CONTEXT_X + 32)]
    ldp x6, x7, [x0, #(EL0_CONTEXT_X + 48)]
    ldp x8, x9, [x0, #(EL0_CONTEXT_X + 64)]
    ldp x10, x11, [x0, #(EL0_CONTEXT_X + 80)]
    ldp x12, x13, [x0, #(EL0_CONTEXT_X + 96)]
    ldp x14, x15, [x0, #(EL0_CONTEXT_X + 112)]
    ldp x16, x17, [x0, #(EL0_CONTEXT_X + 128)]
    ldp x18, x19, [x0, #(EL0_CONTEXT_X + 144)]
    ldp x20, x21, [x0, #(EL0_CONTEXT_X + 160)]
    ldp x22, x23, [x0, #(EL0_CONTEXT_X + 176)]
    ldp x24, x25, [x0, #(EL0_CONTEXT_X + 192)]
    ldp x26, x27, [x0, #(EL0_CONTEXT_X + 208)]
    ldp x28, x29, [x0, #(EL0_CONTEXT_X + 224)]
    ldr x30, [x0, #(EL0_CONTEXT_X + 240)]
    ldp x0, x1, [x0, #EL0_CONTEXT_X]
    eret
.size __el0_return, . - __el0_return

// The Rust entry of an exception from EL0 for an image that defines none:
// it masks every exception and waits forever. An image that enters EL0
// defines el0_dispatch, which replaces this one at the link.
.weak el0_dispatch
.type el0_dispatch, %function
el0_dispatch:
.Lel0_halt:
    msr daifset, #0xf
    wfe
    b .Lel0_halt
.size el0_dispatch, . - el0_dispatch
