//! Feature: krepi.platform.qemu-virt-boot
//! Feature: krepi.platform.pi5-boot
//
// The cold entry of a krepi image. Contract: one Cortex-A76 enters it at
// EL1h, or at EL2 with the MMU and both caches of EL2 off and EL2 data
// accesses little-endian, and in either case with the MMU and the caches
// of EL1 off. The link script provides __stack_top, __stack_bottom,
// __bss_start and __bss_end, each 8-byte aligned, exception.S provides
// __exception_vectors and the image provides kernel_main, which never
// returns. A CPU other than CPU 0, a CPU at EL3, and a CPU at EL2 whose
// SCTLR_EL2 has EE, M, C or I set park here and never enter Rust. A CPU at
// EL2 sets EL2 up for EL1 and drops to EL1h. kernel_main receives x0 as
// the machine gave it, which no instruction here writes, the exception
// level of the entry in x1, the SCTLR of that level at entry in x2 and the
// address at which _start runs in x3; x19 to x21 hold the last three until
// the call.
.section .text.boot, "ax"
.global _start
.type _start, %function
_start:
    msr daifset, #0xf
    mrs x1, mpidr_el1
    and x1, x1, #0xffffff
    cbnz x1, .Lpark
    adr x21, _start
    mrs x19, CurrentEL
    lsr x19, x19, #2
    cmp x19, #1
    b.eq .Lentry_el1
    cmp x19, #2
    b.ne .Lpark
    // EL2: park unless EL2 data accesses are little-endian (EE, bit 25) and
    // its MMU (M, bit 0), data cache (C, bit 2) and instruction cache (I,
    // bit 12) are off.
    mrs x20, sctlr_el2
    tbnz x20, #25, .Lpark
    mov x1, #0x1005
    tst x20, x1
    b.ne .Lpark
    // EL1 in AArch64 (HCR_EL2.RW), with E2H, TGE and every trap and route
    // of HCR_EL2 clear, so that EL1 runs without stage 2.
    mov x1, #(1 << 31)
    msr hcr_el2, x1
    isb
    msr vttbr_el2, xzr
    // MDCR_EL2: HPMN is PMCR_EL0.N, so that EL1 sees every event counter;
    // TPM, TPMCR and the debug traps are 0. The Cortex-A76 implements the
    // PMU and lacks FEAT_HPMN0, without which an HPMN of 0 is unpredictable.
    mrs x1, pmcr_el0
    ubfx x1, x1, #11, #5
    msr mdcr_el2, x1
    mrs x1, midr_el1
    msr vpidr_el2, x1
    mrs x1, mpidr_el1
    msr vmpidr_el2, x1
    // CPTR_EL2: its RES1 bits, with no trap of FP/SIMD to EL2; HSTR_EL2: no
    // trap of the AArch32 system registers.
    mov x1, #0x33ff
    msr cptr_el2, x1
    msr hstr_el2, xzr
    // EL1 reads the physical count and uses the physical timer
    // (CNTHCTL_EL2.EL1PCTEN and EL1PCEN), the virtual count equals the
    // physical count, and the EL2 physical timer is off.
    mov x1, #3
    msr cnthctl_el2, x1
    msr cntvoff_el2, xzr
    msr cnthp_ctl_el2, xzr
    // EL1 starts with SCTLR_EL1 at the RES1 bits of the Cortex-A76, 29, 28,
    // 23, 22, 20 and 11, so that its MMU, caches, alignment checks and
    // big-endian accesses are off, and with its FP/SIMD trap control,
    // thread ID, debug control, counter access control and timers cleared.
    mov x1, #0x0800
    movk x1, #0x30d0, lsl #16
    msr sctlr_el1, x1
    msr cpacr_el1, xzr
    msr tpidr_el1, xzr
    msr mdscr_el1, xzr
    msr cntkctl_el1, xzr
    msr cntp_ctl_el0, xzr
    msr cntv_ctl_el0, xzr
    isb
    // Drop the stage 1 and stage 2 TLB entries of VMID 0 of this CPU, now
    // that VTTBR_EL2 is replaced.
    dsb sy
    tlbi vmalls12e1
    dsb sy
    isb
    // Return to .Lel1 at EL1h with every exception masked.
    adr x1, .Lel1
    msr elr_el2, x1
    mov x1, #0x3c5
    msr spsr_el2, x1
    isb
    eret
.Lentry_el1:
    mrs x20, sctlr_el1
.Lel1:
    // Make FP/SIMD instructions trap by default (CPACR_EL1.FPEN = 0).
    mrs x1, cpacr_el1
    bic x1, x1, #(3 << 20)
    msr cpacr_el1, x1
    msr tpidr_el1, xzr
    isb
    msr spsel, #1
    adrp x1, __stack_top
    add x1, x1, :lo12:__stack_top
    mov sp, x1

    // Clear only BSS. The stack occupies a separate NOLOAD section.
    adrp x1, __bss_start
    add x1, x1, :lo12:__bss_start
    adrp x2, __bss_end
    add x2, x2, :lo12:__bss_end
.Lbss:
    cmp x1, x2
    b.hs .Lbss_done
    str xzr, [x1], #8
    b .Lbss
.Lbss_done:
    // Install the exception vectors of exception.S.
    adrp x1, __exception_vectors
    add x1, x1, :lo12:__exception_vectors
    msr vbar_el1, x1
    isb
    // Clear the whole stack before the first Rust frame is created, so that
    // a bounded read of frame records never finds stale bytes.
    adrp x1, __stack_bottom
    add x1, x1, :lo12:__stack_bottom
    mov x2, sp
.Lstack_clear:
    cmp x1, x2
    b.hs .Lstack_ready
    str xzr, [x1], #8
    b .Lstack_clear
.Lstack_ready:
    mov x1, x19
    mov x2, x20
    mov x3, x21
    mov x29, xzr
    mov x30, xzr
    bl kernel_main
.Lpark:
    wfe
    b .Lpark
.size _start, . - _start
