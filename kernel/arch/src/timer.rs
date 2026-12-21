//! The ARM generic timer of the executing CPU: its virtual timer, which
//! fires when the virtual count reaches a deadline, and its EL1 physical
//! timer, which fires when the physical count reaches one. QEMU virt uses
//! the virtual timer and the Raspberry Pi 5 the physical timer.
//!
//! Feature: krepi.platform.qemu-virt-boot
//! Feature: krepi.platform.pi5-boot
//! Feature: krepi.kernel.scheduling
//!
//! The functions write the timer registers of the CPU that executes them at
//! EL1, where EL2 is absent or lets EL1 use them, as the cold entry sets
//! `CNTHCTL_EL2` for a CPU that enters at EL2. They touch no memory, but
//! their asm is not `nomem`, so that the compiler keeps the memory accesses
//! around them, such as those of the interrupt controller, on their side.
//! They are compiled only for the bare-metal target; [`physical_compare`]
//! is plain code, which the host tests run.
//!
//! An image whose scheduler takes the timer over sets it to the timer
//! deadline of each dispatch or idle wait, which the scheduler gives in the
//! virtual count, with [`set_virtual_deadline`] on QEMU virt and
//! [`set_physical_deadline`] on the Raspberry Pi 5; the latter converts the
//! deadline into the compare value of the physical timer with
//! [`physical_compare`].

#[cfg(all(target_arch = "aarch64", target_os = "none"))]
use crate::cpu;
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
use core::arch::asm;

#[cfg(test)]
mod tests;

/// Stops the virtual timer: `CNTV_CTL_EL0` becomes 0, so that the timer
/// asserts no interrupt.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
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
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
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
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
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
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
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

/// The compare value of the physical timer for `deadline` in the virtual
/// count, from `virtual_count`, a read of the virtual count, and
/// `physical_count`, a read of the physical count made after it: the
/// deadline moved by the difference of the two counts, taken as a signed
/// 64-bit value. That difference is the offset of the virtual count,
/// `CNTVOFF_EL2`, plus the ticks between the two reads, so the timer fires
/// once the virtual count has reached the deadline, never before and at
/// most those ticks after. A compare value above $2^{64} - 1$ is
/// $2^{64} - 1$, and one below 0 is 0, which fires at once. The two counts
/// differ by less than $2^{63}$.
pub fn physical_compare(deadline: u64, virtual_count: u64, physical_count: u64) -> u64 {
    let difference = physical_count.wrapping_sub(virtual_count) as i64;
    if difference < 0 {
        deadline.saturating_sub(difference.unsigned_abs())
    } else {
        deadline.saturating_add(difference.unsigned_abs())
    }
}

/// Sets the virtual timer to the timer deadline `deadline` of the
/// scheduler, in the virtual count: armed at it, or stopped without one.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub fn set_virtual_deadline(deadline: Option<u64>) {
    match deadline {
        Some(deadline) => arm_virtual(deadline),
        None => stop_virtual(),
    }
}

/// Sets the EL1 physical timer to the timer deadline `deadline` of the
/// scheduler, in the virtual count: armed at the compare value that
/// [`physical_compare`] gives for it from a read of the virtual count and
/// then one of the physical count, or stopped without one.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub fn set_physical_deadline(deadline: Option<u64>) {
    match deadline {
        Some(deadline) => {
            let virtual_count = cpu::virtual_counter();
            let physical_count = cpu::physical_counter();
            arm_physical(physical_compare(deadline, virtual_count, physical_count));
        }
        None => stop_physical(),
    }
}
