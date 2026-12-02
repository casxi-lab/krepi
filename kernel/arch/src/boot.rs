//! The cold entry of a krepi image: the assembly of `_start`, the ELF entry
//! point, in the section `.text.boot`, which the link script of the image
//! places first.
//!
//! Feature: krepi.platform.qemu-virt-boot
//! Feature: krepi.platform.pi5-boot
//!
//! `_start` runs before any Rust code. It masks every exception with
//! `DAIF`, parks every CPU whose `MPIDR_EL1` affinity 0 to 2 is not 0, and
//! keeps the address at which it runs, from `ADR`, the exception level of
//! the entry and the value of the `SCTLR` of that level. A CPU at EL1 goes
//! on at once. A CPU at EL2 parks unless `SCTLR_EL2` has its EE, M, C and I
//! bits clear, little-endian data with the MMU and both caches of EL2 off;
//! it then sets EL2 up for an EL1 without stage 2 and drops to EL1h with
//! every exception masked: `HCR_EL2` with only RW, `VTTBR_EL2` 0,
//! `MDCR_EL2` with HPMN the number of event counters of `PMCR_EL0` and
//! TPM, TPMCR and the debug traps clear, `VPIDR_EL2` and `VMPIDR_EL2` the
//! identity of the CPU, `CPTR_EL2` without the trap of FP/SIMD, `HSTR_EL2`
//! 0, `CNTHCTL_EL2` with EL1PCTEN and EL1PCEN, `CNTVOFF_EL2` 0 and the
//! EL2 physical timer off, `SCTLR_EL1` at its RES1 bits and SPAN with the
//! MMU, the caches, the alignment checks and big-endian data off, `CPACR_EL1`,
//! `TPIDR_EL1`, `MDSCR_EL1`, `CNTKCTL_EL1` and both EL1 timers 0, and the
//! TLB entries of the EL1&0 regime of VMID 0 of the CPU invalidated. A CPU
//! at another level parks. At EL1, `_start` makes FP/SIMD instructions trap
//! at EL0 and EL1 through `CPACR_EL1.FPEN`, clears `TPIDR_EL1`, selects
//! `SP_EL1`, sets the stack pointer to `__stack_top`, clears
//! `[__bss_start, __bss_end)`, installs the exception vectors
//! `__exception_vectors` of [`crate::exception`] in `VBAR_EL1`, clears the
//! stack from `__stack_bottom` up to the stack pointer, clears the frame
//! pointer and the link register and calls `kernel_main`, which never
//! returns. Every exception stays masked. The link script provides the
//! four symbols of the stack and BSS, all 8-byte aligned, and the image
//! provides `kernel_main` as an `extern "C"` function that never returns.
//!
//! No instruction of `_start` writes `x0`, so `kernel_main` receives in its
//! first argument the value that the machine gave the entry, such as the
//! address of the device tree that the Raspberry Pi 5 firmware passes; it
//! receives in its second the exception level of the entry, 1 or 2, in its
//! third the value of `SCTLR_EL1` or `SCTLR_EL2` at the entry, and in its
//! fourth the address at which `_start` runs. A `kernel_main` that takes
//! no argument, as `extern "C" fn() -> !`, ignores them.

core::arch::global_asm!(include_str!("boot.S"));
