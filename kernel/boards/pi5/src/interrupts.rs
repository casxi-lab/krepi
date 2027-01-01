//! The interrupts of the Raspberry Pi 5: the wiring of its GIC-400 and of
//! the EL1 physical timer of the CPU, which interrupts as the private
//! peripheral interrupt 30, and the one timer interrupt that the default
//! image takes; and the shared interrupt line of a device, which a test
//! build takes with [`handle_shared`].
//!
//! Feature: krepi.platform.pi5-boot
//! Feature: krepi.platform.pi5-pcie
//!
//! The drivers are the GICv2 and the timer of `krepi-arch`; this module
//! gives them the addresses, the interrupt ID, the priority and the period
//! of the board. EL1 runs Non-secure, so the GIC-400 shows it its
//! Non-secure view: the firmware has put the interrupt of the timer in
//! group 1, which that view cannot read or change, and an interrupt of
//! group 0 never arrives; the enable bit and the priority that [`init`]
//! reads back show which group the interrupt is in. [`init`] runs with IRQs
//! masked and leaves them masked; [`wait`] unmasks them until the interrupt
//! has come or a deadline has passed, and the exception dispatch of the
//! image calls [`handle`].
//! One CPU uses the module. It is compiled only for the bare-metal target.

use core::arch::asm;
use core::sync::atomic::{AtomicU32, Ordering};

use crate::{GIC_CPU, GIC_DISTRIBUTOR, TIMER_INTID, TIMER_PRIORITY, TIMER_RATE};
use krepi_arch::gic::{self, Active, Gic, PpiState, SpiError, View};
use krepi_arch::{cpu, timer};

/// The GIC-400 of the Raspberry Pi 5.
// SAFETY: `GIC_DISTRIBUTOR` and `GIC_CPU` are the distributor and the CPU
// interface of the GIC-400 of the BCM2712 at their CPU physical addresses,
// which the resources of the device tree confirm before the kernel tables
// map them with Device attributes at the same addresses, and which the MMU,
// while it is off, reaches as Device memory. Only the boot CPU uses it,
// with IRQs masked, as a test build that names it has to, and `handle` in
// the dispatch of an IRQ with every exception masked.
pub const GIC: Gic = unsafe { Gic::new(GIC_DISTRIBUTOR, GIC_CPU) };

/// The interrupt ID that [`handle`] took, or [`NONE`] before it took one.
static TAKEN: AtomicU32 = AtomicU32::new(NONE);

/// The interrupts that [`handle`] took.
static COUNT: AtomicU32 = AtomicU32::new(0);

/// The interrupts of the shared line that [`handle_shared`] took, which
/// [`COUNT`] does not count.
static SHARED: AtomicU32 = AtomicU32::new(0);

/// No interrupt taken yet.
const NONE: u32 = u32::MAX;

/// The interrupt that [`handle`] took.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Interrupt {
    /// The timer interrupt, which the handler ended after it stopped the
    /// timer.
    Timer,
    /// A special interrupt ID, 1020 to 1023: no interrupt could be taken,
    /// and none was ended.
    Spurious,
    /// The shared line, which the handler disabled, served, unless it did
    /// not read back disabled, and ended.
    Shared(Result<(), SpiError>),
    /// Another interrupt ID, which the handler disabled and ended.
    Unexpected(u32),
}

/// What [`wait`] saw: the first interrupt ID that the dispatch took, if
/// any, and how many it took.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Taken {
    /// The first interrupt ID taken, or none.
    pub intid: Option<u32>,
    /// The interrupts taken.
    pub count: u32,
}

/// The period of the timer interrupt in ticks of the counter: its frequency
/// divided by [`TIMER_RATE`], rounded up, and at least 1.
fn period() -> u64 {
    cpu::counter_frequency().div_ceil(TIMER_RATE).max(1)
}

/// Sets the interrupts up with IRQs left masked: stops the physical timer,
/// sets the GIC-400 up with the timer interrupt the only enabled interrupt,
/// level-sensitive at [`TIMER_PRIORITY`], and arms the physical timer for
/// one period from now. It returns the enable bit and the priority of the
/// timer interrupt as the distributor reads them back after the setup,
/// without checking them: enabled at [`TIMER_PRIORITY`] when the firmware
/// has put the interrupt in group 1, and as zero, disabled at priority 0,
/// when it is in group 0, which the Non-secure view hides.
///
/// # Errors
///
/// Returns `Active` when `Gic::init` finds an active interrupt, before it
/// writes a register.
///
/// # Panics
///
/// Panics with `GIC-400 not in its Non-secure view` when the GIC shows EL1
/// a view without the Security Extensions, which the GIC-400 of the board
/// never does.
pub fn init() -> Result<PpiState, Active> {
    timer::stop_physical();
    let view = GIC.init()?;
    assert!(
        view == View::NonSecure,
        "GIC-400 not in its Non-secure view"
    );
    GIC.enable_ppi(TIMER_INTID, TIMER_PRIORITY);
    let state = GIC.ppi_state(TIMER_INTID);
    timer::arm_physical(cpu::physical_counter().wrapping_add(period()));
    gic::barrier();
    Ok(state)
}

/// Unmasks IRQs until [`handle`] has taken an interrupt or the physical
/// count has reached `deadline`, then masks them again and stops the
/// timer, and returns what the dispatch took.
pub fn wait(deadline: u64) -> Taken {
    unmask_until(deadline, || {}, || TAKEN.load(Ordering::Relaxed) != NONE);
    timer::stop_physical();
    let intid = TAKEN.load(Ordering::Relaxed);
    Taken {
        intid: (intid != NONE).then_some(intid),
        count: COUNT.load(Ordering::Relaxed),
    }
}

/// Unmasks IRQs, calls `start`, waits until [`handle_shared`] has taken the
/// shared line or the physical count has reached `deadline`, then masks them
/// again, and returns how often it was taken since the boot.
pub fn wait_shared(deadline: u64, start: impl FnOnce()) -> u32 {
    unmask_until(deadline, start, || SHARED.load(Ordering::Relaxed) != 0);
    SHARED.load(Ordering::Relaxed)
}

/// Unmasks IRQs and calls `start`, until `done` or until the physical count
/// has reached `deadline`, then masks them again.
fn unmask_until(deadline: u64, start: impl FnOnce(), done: impl Fn() -> bool) {
    // SAFETY: clearing `DAIF.I` lets the IRQ that `init` or a test build set
    // up be taken by the vectors, whose dispatch calls `handle` or
    // `handle_shared`, also while `start` runs; it touches no memory, the
    // stack or the flags, and the asm is not `nomem`, so the compiler keeps
    // the setup before it.
    unsafe { asm!("msr daifclr, #2", options(nostack, preserves_flags)) };
    start();
    while !done() && cpu::physical_counter() < deadline {
        core::hint::spin_loop();
    }
    // SAFETY: setting `DAIF.I` masks IRQs again; as above.
    unsafe { asm!("msr daifset, #2", options(nostack, preserves_flags)) };
}

/// Acknowledges the pending interrupt and ends it, from the dispatch of an
/// IRQ with every exception masked, and records it for [`wait`]. The timer
/// is stopped before the end of interrupt, so that its level drops; another
/// interrupt is disabled before its end, so that it does not come back; a
/// special ID is not ended.
pub fn handle() -> Interrupt {
    handle_shared(NONE, || {})
}

/// As [`handle`], with the shared peripheral interrupt `shared` as one that
/// is expected: it is disabled first, since its level may stay up until its
/// source is served and it would come back at its end; `service` then finds
/// the sources and quiets them; and [`wait_shared`] counts it.
pub fn handle_shared(shared: u32, service: impl FnOnce()) -> Interrupt {
    let acknowledged = GIC.acknowledge();
    let intid = gic::interrupt_id(acknowledged);
    if intid >= gic::SPECIAL {
        return Interrupt::Spurious;
    }
    let interrupt = if intid == TIMER_INTID {
        timer::stop_physical();
        Interrupt::Timer
    } else if intid == shared {
        let disabled = GIC.disable_spi(intid);
        if disabled.is_ok() {
            service();
        }
        Interrupt::Shared(disabled)
    } else {
        GIC.disable(intid);
        Interrupt::Unexpected(intid)
    };
    gic::barrier();
    GIC.end(acknowledged);
    gic::barrier();
    // Only this handler writes the three words, with every exception masked,
    // so a load and a store, which need no exclusive access, suffice.
    if intid == shared {
        SHARED.store(SHARED.load(Ordering::Relaxed) + 1, Ordering::Relaxed);
        return interrupt;
    }
    COUNT.store(COUNT.load(Ordering::Relaxed) + 1, Ordering::Relaxed);
    if TAKEN.load(Ordering::Relaxed) == NONE {
        TAKEN.store(intid, Ordering::Relaxed);
    }
    interrupt
}
