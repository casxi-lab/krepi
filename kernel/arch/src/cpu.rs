//! The processor registers that EL1 code reads, the identity of the
//! Cortex-A76, the wait for an interrupt and the halt of the executing CPU.
//!
//! Feature: krepi.platform.qemu-virt-boot
//! Feature: krepi.platform.pi5-boot
//! Feature: krepi.platform.pi5-pcie
//!
//! Each function acts on the CPU that executes it, and only on its system
//! registers: none reads or writes memory, so none needs a lock or a barrier
//! against another CPU. They are written for the state that the cold entry
//! `_start` establishes, AArch64 at EL1h, and are compiled only for the
//! bare-metal target.

use core::arch::asm;

/// The bits of `MIDR_EL1` that identify the CPU: the implementer and the part
/// number, without the variant and the revision.
pub const MIDR_PART_MASK: u64 = 0xff00_fff0;

/// The identifying bits of a Cortex-A76: implementer `0x41` (Arm) and part
/// number `0xd0b`.
pub const MIDR_CORTEX_A76: u64 = 0x4100_d0b0;

/// The bit of `ISR_EL1` that is set while an IRQ is pending.
const IRQ_PENDING: u64 = 1 << 7;

/// The bit of `ISR_EL1` of a pending SError.
const SERROR_PENDING: u64 = 1 << 8;

/// The exception level that the CPU executes at, from `CurrentEL`: 1 for the
/// kernel.
pub fn exception_level() -> u64 {
    let value: u64;
    // SAFETY: `CurrentEL` is readable at every exception level above EL0,
    // and the cold entry enters Rust only at EL1. The read has no side effect
    // and touches no memory, the stack or the condition flags.
    unsafe { asm!("mrs {}, CurrentEL", out(reg) value, options(nomem, nostack, preserves_flags)) };
    value >> 2
}

/// The main ID register `MIDR_EL1`: the implementer, variant, architecture,
/// part number and revision of the CPU. Where EL2 is implemented, EL1 reads
/// the value of `VPIDR_EL2`, which the cold entry sets to that of the CPU
/// when it drops from EL2.
pub fn main_id() -> u64 {
    let value: u64;
    // SAFETY: `MIDR_EL1` is readable at EL1, where the cold entry enters
    // Rust. The read has no side effect and touches no memory, the stack or
    // the condition flags.
    unsafe { asm!("mrs {}, midr_el1", out(reg) value, options(nomem, nostack, preserves_flags)) };
    value
}

/// The revision ID register `REVIDR_EL1`: implementation-defined bits
/// that, with the variant and revision in `MIDR_EL1`, tell which errata of
/// the CPU are fixed.
pub fn revision_id() -> u64 {
    let value: u64;
    // SAFETY: `REVIDR_EL1` is readable at EL1, where the cold entry enters
    // Rust; EL2 traps the read only with `HCR_EL2.TID1`, which no entry of
    // krepi sets. The read has no side effect and touches no memory, the
    // stack or the condition flags.
    unsafe { asm!("mrs {}, revidr_el1", out(reg) value, options(nomem, nostack, preserves_flags)) };
    value
}

/// The system control register `SCTLR_EL1`, which holds, among others, the
/// MMU enable (bit 0), the data cache enable (bit 2), the instruction cache
/// enable (bit 12) and the endianness of EL1 data accesses (bit 25).
pub fn system_control() -> u64 {
    let value: u64;
    // SAFETY: `SCTLR_EL1` is readable at EL1, where the cold entry enters
    // Rust. The read has no side effect and touches no memory, the stack or
    // the condition flags.
    unsafe { asm!("mrs {}, sctlr_el1", out(reg) value, options(nomem, nostack, preserves_flags)) };
    value
}

/// The frequency of the system counter in ticks per second, from
/// `CNTFRQ_EL0`, as the firmware or the machine set it.
pub fn counter_frequency() -> u64 {
    let value: u64;
    // SAFETY: `CNTFRQ_EL0` is readable at EL1 on every machine that krepi
    // runs on. The read has no side effect and touches no memory, the stack
    // or the condition flags.
    unsafe { asm!("mrs {}, cntfrq_el0", out(reg) value, options(nomem, nostack, preserves_flags)) };
    value
}

/// The virtual count `CNTVCT_EL0`, read after the instructions before it.
pub fn virtual_counter() -> u64 {
    let value: u64;
    // SAFETY: EL1 may read `CNTVCT_EL0` unless EL2 traps the read, which only
    // `CNTHCTL_EL2.EL1TVCT` of FEAT_ECV does and no krepi entry sets; the
    // Cortex-A76 lacks FEAT_ECV. The `ISB` keeps the read after the
    // instructions before it; it is not a barrier for data accesses. The asm
    // is not marked pure or `nomem`, so that the compiler neither merges two
    // reads nor moves one across a memory access; `CNTVCTSS_EL0`, which needs
    // no `ISB`, is not used, as the Cortex-A76 does not implement it.
    unsafe { asm!("isb", "mrs {}, cntvct_el0", out(reg) value, options(nostack, preserves_flags)) };
    value
}

/// The physical count `CNTPCT_EL0`, read after the instructions before it.
pub fn physical_counter() -> u64 {
    let value: u64;
    // SAFETY: EL1 may read `CNTPCT_EL0` when EL2 is absent or sets
    // `CNTHCTL_EL2.EL1PCTEN`, as the cold entry does for a CPU that enters
    // at EL2. The `ISB` keeps the read after the instructions before it; it
    // is not a barrier for data accesses. The asm is not marked pure or
    // `nomem`, so that the compiler neither merges two reads nor moves one
    // across a memory access.
    unsafe { asm!("isb", "mrs {}, cntpct_el0", out(reg) value, options(nostack, preserves_flags)) };
    value
}

/// The architectural feature access control register `CPACR_EL1`, whose
/// `FPEN` field (bits 20 and 21) is 0 while FP/SIMD instructions trap at EL0
/// and EL1.
pub fn cpacr() -> u64 {
    let value: u64;
    // SAFETY: `CPACR_EL1` is readable at EL1, where the cold entry enters
    // Rust. The read has no side effect and touches no memory, the stack or
    // the condition flags.
    unsafe { asm!("mrs {}, cpacr_el1", out(reg) value, options(nomem, nostack, preserves_flags)) };
    value
}

/// Whether an IRQ is pending for the executing CPU, masked or not: the bit `I`
/// of the interrupt status register `ISR_EL1`.
pub fn irq_pending() -> bool {
    interrupt_status() & IRQ_PENDING != 0
}

/// Whether an SError is pending for the executing CPU, masked or not: the
/// bit `A` of `ISR_EL1`. An SError that EL3 takes does not show.
pub fn system_error_pending() -> bool {
    interrupt_status() & SERROR_PENDING != 0
}

fn interrupt_status() -> u64 {
    let value: u64;
    // SAFETY: `ISR_EL1` is readable at EL1. The read acknowledges no
    // interrupt, has no side effect and touches no memory, the stack or the
    // condition flags. The asm is not marked pure or `nomem`, so that the
    // compiler neither merges two reads nor moves one before the device
    // accesses that precede it.
    unsafe { asm!("mrs {}, isr_el1", out(reg) value, options(nostack, preserves_flags)) };
    value
}

/// Waits with `WFI` until an interrupt is pending for the executing CPU, which
/// ends the wait also while it is masked, or another event of the CPU ends it.
/// It takes no interrupt itself.
pub fn wait_for_interrupt() {
    // SAFETY: `WFI` only suspends the CPU; EL2 traps it only with
    // `HCR_EL2.TWI`, which no entry of krepi sets. It touches no memory, the
    // stack or the condition flags. The asm is not `nomem`, so the compiler
    // keeps the memory accesses before it, such as the end of an interrupt,
    // before it.
    unsafe { asm!("wfi", options(nostack, preserves_flags)) };
}

/// Masks every exception of the executing CPU and waits forever: the end of
/// a fatal path. Other CPUs are not stopped.
pub fn halt() -> ! {
    // SAFETY: EL1 owns `DAIF` of the executing CPU. Masking debug, SError,
    // IRQ and FIQ exceptions keeps any handler from running while the CPU is
    // halted; the write touches no memory, the stack or the condition flags.
    unsafe {
        asm!(
            "msr daifset, #0xf",
            options(nomem, nostack, preserves_flags)
        )
    };
    loop {
        // SAFETY: `WFE` only waits for an event; it touches no memory or the
        // stack, and with every exception masked no handler runs after it.
        unsafe { asm!("wfe", options(nomem, nostack)) };
    }
}
