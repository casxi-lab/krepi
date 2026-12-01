//! The ARM generic timer of the executing CPU: its virtual timer, which
//! fires when the virtual count reaches a deadline, and its EL1 physical
//! timer, which fires when the physical count reaches one. QEMU virt uses
//! the virtual timer and the Raspberry Pi 5 the physical timer.
//!
//! Feature: krepi.platform.qemu-virt-boot
//! Feature: krepi.platform.pi5-boot
//!
//! The functions write the timer registers of the CPU that executes them at
//! EL1, where EL2 is absent or lets EL1 use them, as the cold entry sets
//! `CNTHCTL_EL2` for a CPU that enters at EL2. They touch no memory, but
//! their asm is not `nomem`, so that the compiler keeps the memory accesses
//! around them, such as those of the interrupt controller, on their side.
//! They are compiled only for the bare-metal target.

use core::arch::asm;

/// Stops the virtual timer: `CNTV_CTL_EL0` becomes 0, so that the timer
/// asserts no interrupt.
pub fn stop_virtual() {
    // SAFETY: EL1 owns the virtual timer of the executing CPU; the write and
    // the `ISB` that makes it take effect touch no memory, the stack or the
    // flags.
    unsafe {
        asm!(
            "msr cntv_ctl_el0, xzr",
            "isb",
            options(nostack, preserves_flags)
        )
    };
}

/// Arms the virtual timer to fire once the virtual count reaches
/// `deadline`: `CNTV_CVAL_EL0` becomes `deadline` and `CNTV_CTL_EL0` enables
/// the timer with its interrupt unmasked. The interrupt stays asserted
/// until the timer is armed again or stopped.
pub fn arm_virtual(deadline: u64) {
    // SAFETY: EL1 owns the virtual timer of the executing CPU; the writes and
    // the `ISB` touch no memory, the stack or the flags.
    unsafe {
        asm!(
            "msr cntv_cval_el0, {deadline}",
            "msr cntv_ctl_el0, {enable}",
            "isb",
            deadline = in(reg) deadline,
            enable = in(reg) 1u64,
            options(nostack, preserves_flags)
        )
    };
}

/// Stops the EL1 physical timer: `CNTP_CTL_EL0` becomes 0, so that the
/// timer asserts no interrupt.
pub fn stop_physical() {
    // SAFETY: EL1 owns the physical timer of the executing CPU when EL2 is
    // absent or sets `CNTHCTL_EL2.EL1PCEN`, as the cold entry does; the
    // write and the `ISB` that makes it take effect touch no memory, the
    // stack or the flags.
    unsafe {
        asm!(
            "msr cntp_ctl_el0, xzr",
            "isb",
            options(nostack, preserves_flags)
        )
    };
}

/// Arms the EL1 physical timer to fire once the physical count reaches
/// `deadline`: `CNTP_CVAL_EL0` becomes `deadline` and `CNTP_CTL_EL0`
/// enables the timer with its interrupt unmasked. The interrupt stays
/// asserted until the timer is armed again or stopped.
pub fn arm_physical(deadline: u64) {
    // SAFETY: EL1 owns the physical timer of the executing CPU, as for
    // `stop_physical`; the writes and the `ISB` touch no memory, the stack
    // or the flags.
    unsafe {
        asm!(
            "msr cntp_cval_el0, {deadline}",
            "msr cntp_ctl_el0, {enable}",
            "isb",
            deadline = in(reg) deadline,
            enable = in(reg) 1u64,
            options(nostack, preserves_flags)
        )
    };
}
