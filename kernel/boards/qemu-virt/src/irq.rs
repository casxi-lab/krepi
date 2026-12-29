//! The interrupts of QEMU virt: the wiring of its GICv2 and of the virtual
//! timer of the CPU, which interrupts as the private peripheral interrupt
//! 27.
//!
//! Feature: krepi.platform.qemu-virt-boot
//!
//! The drivers are the GICv2 and the timer of `krepi-arch`; this module
//! gives them the addresses, the interrupt ID, the priority and the period
//! of QEMU virt. [`init`] runs with IRQs masked and leaves them masked.
//! [`handle`] runs with every exception masked: in the exception dispatch, for
//! an IRQ that was taken, and, where IRQs stay masked, for one that is pending
//! before a return to EL0 or after the wait of an idle CPU. One CPU uses the
//! module. It is compiled only for the bare-metal target.

use crate::{GIC_CPU, GIC_DISTRIBUTOR, TIMER_INTID, TIMER_PRIORITY, TIMER_RATE};
use krepi_arch::gic::{self, Gic};
use krepi_arch::{cpu, timer};

/// The GICv2 of QEMU virt.
// SAFETY: `GIC_DISTRIBUTOR` and `GIC_CPU` are the distributor and the CPU
// interface of the GICv2 of QEMU virt, which the MMU, while it is off,
// reaches as Device memory; a later MMU setup keeps them mapped with Device
// attributes. Only the boot CPU uses this module, `init` with IRQs masked and
// `handle` with every exception masked.
const GIC: Gic = unsafe { Gic::new(GIC_DISTRIBUTOR, GIC_CPU) };

/// The interrupt that [`handle`] took.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Interrupt {
    /// The timer interrupt, which the handler ended and re-armed.
    Timer,
    /// A special interrupt ID, 1020 to 1023: no interrupt could be taken,
    /// and none was ended.
    Spurious,
    /// Another interrupt ID, which the handler disabled and ended.
    Unexpected(u32),
}

/// The period of the timer interrupt in ticks of the counter: its frequency
/// divided by [`TIMER_RATE`], rounded up, and at least 1.
fn period() -> u64 {
    cpu::counter_frequency().div_ceil(TIMER_RATE).max(1)
}

/// Sets the interrupts up with IRQs left masked: stops the virtual timer,
/// sets the GIC up with the timer interrupt the only enabled interrupt,
/// level-sensitive at [`TIMER_PRIORITY`], and arms the timer for one period
/// from now.
///
/// # Panics
///
/// Panics with `interrupt active at GIC setup` when `Gic::init` finds an
/// active interrupt, which no reset of the machine leaves.
pub fn init() {
    timer::stop_virtual();
    if GIC.init().is_err() {
        panic!("interrupt active at GIC setup");
    }
    GIC.enable_ppi(TIMER_INTID, TIMER_PRIORITY);
    timer::arm_virtual(cpu::virtual_counter().wrapping_add(period()));
    gic::barrier();
}

/// Acknowledges the pending interrupt and ends it, with every exception masked.
/// The timer is re-armed one period after now before the end of interrupt, so
/// that its level drops first; another interrupt is disabled before its end, so
/// that it does not come back; a special ID is not ended.
pub fn handle() -> Interrupt {
    let acknowledged = GIC.acknowledge();
    let intid = gic::interrupt_id(acknowledged);
    if intid >= gic::SPECIAL {
        return Interrupt::Spurious;
    }
    let interrupt = if intid == TIMER_INTID {
        timer::arm_virtual(cpu::virtual_counter().wrapping_add(period()));
        Interrupt::Timer
    } else {
        GIC.disable(intid);
        Interrupt::Unexpected(intid)
    };
    gic::barrier();
    GIC.end(acknowledged);
    gic::barrier();
    interrupt
}
