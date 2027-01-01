//! The QEMU virt board support of the krepi kernel: the PL011 serial
//! console, the wiring of the interrupt controller and the timer, the boot
//! wiring of memory, which builds the boot memory map and the kernel tables
//! and turns the MMU on, the boot wiring of the object table, which carves
//! its storage, the boot of the root, which executes the plans of the module
//! `creation` of the core and gives the first return, the transitions of the
//! CPU, which execute what the module `dispatch` of the core gives,
//! and the platform parameters of the machine, with those of the
//! budget ledger and the scheduler, which the boot wiring passes to the
//! per-CPU record of `krepi-arch`, and the stop of the boot when they are
//! refused.
//!
//! Feature: krepi.platform.qemu-virt-boot
//!
//! The addresses and values here are those of the QEMU virt machine with one
//! Cortex-A76. They are not Raspberry Pi 5 values and are never used for it.
//!
//! The console logic and the exception record, which the boards share, are
//! the modules `console` and `fault` of `krepi-arch`; the PL011 driver,
//! [`uart`], writes through them with the bounds of QEMU virt. The parts of
//! the boot wiring in [`boot_memory`] that compute the boot memory map, the
//! layout and the counts of the plans are plain code that the host tests
//! run, and so are the default capacity record and the carving with a given
//! zeroing in [`object_table`]. The PL011 driver, the interrupt wiring,
//! `irq`, and the boot wirings themselves, `boot_memory::wire` and
//! `object_table::carve`, are compiled only for the bare-metal target; the
//! module `transition` is compiled for it and for the host tests, which run
//! the order of its steps.

#![cfg_attr(not(test), no_std)]

pub mod boot_memory;
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub mod irq;
pub mod object_table;
pub mod root;
#[cfg(any(test, all(target_arch = "aarch64", target_os = "none")))]
pub mod transition;
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub mod uart;

/// The decision of the test image `vm` about the user faults of its program, for its
/// host tests.
#[cfg(test)]
#[path = "../examples/el0/faults.rs"]
mod faults;
/// The record and the judgement of the schedule of the test image `budget-schedule`, too.
#[cfg(test)]
#[path = "../examples/el0/periods.rs"]
mod periods;
#[cfg(test)]
mod tests;

use krepi_arch::console::Bounds;
use krepi_arch::percpu::InstallError;
use krepi_kernel::ledger::{self, LedgerError};
use krepi_kernel::scheduler::{self, SchedulerError};

/// The base address of the 4 KiB register frame of the PL011 UART of QEMU
/// virt, whose input and output are QEMU's serial port.
pub const UART_BASE: usize = 0x0900_0000;

/// The bounds of console output on QEMU virt. At 115200 baud with 8 data
/// bits, no parity and 1 stop bit, a record of
/// [`krepi_arch::console::RECORD_BYTES`] bytes takes about 89 ms on the
/// wire; a record gets 250 ms in all, and a byte one million attempts,
/// which only a device that never accepts it uses up. The failure marker
/// gets one million attempts in all.
pub const CONSOLE_BOUNDS: Bounds = Bounds {
    attempts_per_byte: 1_000_000,
    failure_attempts: 1_000_000,
    window_ms: 250,
};

/// The CPU model that the image requires, as the CPU identity record names
/// it.
pub const CPU_MODEL: &str = "cortex-a76";

/// The base address of the distributor of the GICv2 of QEMU virt.
pub const GIC_DISTRIBUTOR: usize = 0x0800_0000;

/// The base address of the CPU interface of the GICv2 of QEMU virt.
pub const GIC_CPU: usize = 0x0801_0000;

/// The interrupt ID of the virtual timer of the CPU on QEMU virt, the
/// private peripheral interrupt 27.
pub const TIMER_INTID: u32 = 27;

/// The priority of the timer interrupt in the GIC, in the middle of the
/// range that the priority mask lets through.
pub const TIMER_PRIORITY: u8 = 0x80;

/// The ticks of the timer interrupt per second, a platform parameter of
/// QEMU virt: the period is the counter frequency divided by it, rounded
/// up, so 10 ms.
pub const TIMER_RATE: u64 = 100;

/// `REPLENISH_PERIOD` of QEMU virt in microseconds, a platform parameter of
/// the budget ledger and the scheduler: the period of replenishment, 100 ms.
pub const REPLENISH_PERIOD: u64 = 100_000;

/// `TIME_SLICE` of QEMU virt in microseconds, a platform parameter of the
/// scheduler: the time slice of a dispatch, a 128th of a second rounded
/// down to the microsecond.
pub const TIME_SLICE: u64 = 7_812;

/// `CONTROL_CAP` of QEMU virt in microseconds, a platform parameter of the
/// budget ledger: 20 % of the period for the class control.
pub const CONTROL_CAP: u64 = 20_000;

/// `INTERACTIVE_CAP` of QEMU virt in microseconds: 50 % of the period for
/// the class interactive.
pub const INTERACTIVE_CAP: u64 = 50_000;

/// `BACKGROUND_CAP` of QEMU virt in microseconds: 20 % of the period for
/// the class background.
pub const BACKGROUND_CAP: u64 = 20_000;

/// `KERNEL_MARGIN` of QEMU virt in microseconds: the 10 % of the period that
/// no class is admitted to, for the kernel and interrupts.
pub const KERNEL_MARGIN: u64 = 10_000;

/// The platform parameters of the budget ledger of QEMU virt, which the
/// boot wiring passes to `Ledger::new` with the counter frequency.
pub const BUDGETS: ledger::Parameters = ledger::Parameters {
    replenish_period: REPLENISH_PERIOD,
    control_cap: CONTROL_CAP,
    interactive_cap: INTERACTIVE_CAP,
    background_cap: BACKGROUND_CAP,
    kernel_margin: KERNEL_MARGIN,
};

/// The platform parameters of the scheduler of QEMU virt, which the boot
/// wiring passes to `scheduler::validate_parameters` with the counter
/// frequency.
pub const SCHEDULING: scheduler::Parameters = scheduler::Parameters {
    time_slice: TIME_SLICE,
    replenish_period: REPLENISH_PERIOD,
};

/// Stops the boot with `error` of the per-CPU record, the error of the
/// checks of the platform parameters: a panic whose static message is
/// `ledger: ` or `scheduler: ` and the name of the error.
pub fn stop_install(error: InstallError) -> ! {
    match error {
        InstallError::Ledger(error) => match error {
            LedgerError::InvalidConfiguration => panic!("ledger: InvalidConfiguration"),
            LedgerError::Overflow => panic!("ledger: Overflow"),
            LedgerError::WrongPool => panic!("ledger: WrongPool"),
            LedgerError::StaleReference => panic!("ledger: StaleReference"),
            LedgerError::OutstandingLoan => panic!("ledger: OutstandingLoan"),
            LedgerError::AdmissionRejected => panic!("ledger: AdmissionRejected"),
            LedgerError::LoanDepth => panic!("ledger: LoanDepth"),
        },
        InstallError::Scheduler(error) => match error {
            SchedulerError::InvalidConfiguration => panic!("scheduler: InvalidConfiguration"),
            SchedulerError::WrongPool => panic!("scheduler: WrongPool"),
            SchedulerError::StaleReference => panic!("scheduler: StaleReference"),
            SchedulerError::InvalidState => panic!("scheduler: InvalidState"),
            SchedulerError::AdmissionRejected => panic!("scheduler: AdmissionRejected"),
        },
    }
}
