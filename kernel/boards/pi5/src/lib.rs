//! The Raspberry Pi 5 board support of the krepi kernel: the UART10 serial
//! console, which keeps the settings of the firmware, the wiring of the
//! GIC-400 and of the EL1 physical timer, the resources of the device tree
//! that the firmware hands over, the PCIe link to RP1, the hand-over
//! itself, which builds the kernel tables and turns the MMU on with the
//! caches on, the checks of the default image, the boot wiring of the object table, which carves its
//! storage, and the platform parameters of the board, with those of the
//! budget ledger and the scheduler, which the boot wiring passes to the
//! per-CPU record of `krepi-arch`, and the stop of the boot when they are
//! refused.
//!
//! Feature: krepi.platform.pi5-boot
//!
//! The addresses and values here are those of the Raspberry Pi 5 with its
//! BCM2712 and its four Cortex-A76 cores, of which only CPU 0 runs. They are
//! not QEMU virt values and are never used for it.
//!
//! The firmware loads the image at `0x8_0000` and the device tree at the
//! address that `config.txt` gives, and enters `_start` of `krepi-arch` at
//! EL2 with the address of the tree in `x0`. The cold entry drops to EL1 and
//! passes `x0` on unchanged; the board takes the tree from it and never
//! from a constant. The resources of the tree in [`resources`], the parts of
//! the hand-over in [`handover`] that compute its bounds, the settings of
//! the UART in [`uart10`], the steps of the link in [`pcie`], the evaluation of the checks in [`self_check`]
//! and the default capacity record, the page ownership table and the
//! carving with a given zeroing in [`object_wiring`] are plain code that the
//! host tests run. The register accesses, those of the
//! link in `pcie::device` among them, the interrupt wiring,
//! [`interrupts`], the hand-over itself, `handover::wire`, and the boot
//! wiring of the object table, `object_wiring::carve`, are compiled only for
//! the bare-metal target.

#![cfg_attr(not(test), no_std)]

pub mod handover;
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub mod interrupts;
pub mod object_wiring;
pub mod pcie;
pub mod resources;
pub mod rp1_interrupts;
pub mod self_check;
pub mod uart10;

#[cfg(test)]
mod tests;

use krepi_arch::console::Bounds;
use krepi_arch::percpu::InstallError;
use krepi_kernel::ledger::{self, LedgerError};
use krepi_kernel::scheduler::{self, SchedulerError};

/// The name of the board in the boot record.
pub const BOARD: &str = "raspberry-pi-5";

/// The base address of the 4 KiB register frame of UART10, the PL011 of the
/// BCM2712 on the three-pin debug connector, as the CPU reaches it.
pub const UART_BASE: usize = 0x10_7d00_1000;

/// The bounds of console output on the Raspberry Pi 5. At 115200 baud with
/// 8 data bits, no parity and 1 stop bit, a record of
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

/// The base address of the distributor of the GIC-400.
pub const GIC_DISTRIBUTOR: usize = 0x10_7fff_9000;

/// The base address of the CPU interface of the GIC-400, whose register
/// frame is 8 KiB.
pub const GIC_CPU: usize = 0x10_7fff_a000;

/// The interrupt ID of the Non-secure EL1 physical timer of the CPU, the
/// private peripheral interrupt 30, which the firmware puts in group 1.
pub const TIMER_INTID: u32 = 30;

/// The priority of the timer interrupt in the GIC, in the middle of the
/// range that the priority mask lets through.
pub const TIMER_PRIORITY: u8 = 0x80;

/// The priority of the shared interrupt line of a device, that of the timer:
/// neither preempts the other, as the dispatch runs with IRQs masked.
pub const SHARED_PRIORITY: u8 = TIMER_PRIORITY;

/// The ticks of the timer interrupt per second, a platform parameter of the
/// Raspberry Pi 5: the period is the counter frequency divided by it,
/// rounded up, so 10 ms.
pub const TIMER_RATE: u64 = 100;

/// How long the default image waits for its timer interrupt, in
/// milliseconds on the counter, a platform parameter of the Raspberry Pi 5:
/// the interrupt comes after one period of 10 ms.
pub const INTERRUPT_WAIT_MS: u64 = 1000;

/// The reads of the counter that a wait of the PCIe link makes at the most,
/// a platform parameter of the Raspberry Pi 5: a fixed part and a part for
/// each microsecond. The link comes up with the caches off, where a read
/// with its loop takes well over 20 ns and at most about 1 µs, so a counter
/// that runs ends every wait first, and one that stands still ends the
/// longest wait, 100 ms, within about 5 s.
pub const LINK_POLLS: [u32; 2] = [1_000, 50];

/// As [`LINK_POLLS`], for the accesses after the caches are on, where a read
/// with its loop takes at least 1 ns; the longest wait is then 100 µs.
pub const LINK_POLLS_CACHED: [u32; 2] = [1_000, 1_000];

/// `REPLENISH_PERIOD` of the Raspberry Pi 5 in microseconds, a platform
/// parameter of the budget ledger and the scheduler: the period of
/// replenishment, 100 ms.
pub const REPLENISH_PERIOD: u64 = 100_000;

/// `TIME_SLICE` of the Raspberry Pi 5 in microseconds, a platform parameter
/// of the scheduler: the time slice of a dispatch, a 128th of a second
/// rounded down to the microsecond.
pub const TIME_SLICE: u64 = 7_812;

/// `CONTROL_CAP` of the Raspberry Pi 5 in microseconds, a platform parameter
/// of the budget ledger: 20 % of the period for the class control.
pub const CONTROL_CAP: u64 = 20_000;

/// `INTERACTIVE_CAP` of the Raspberry Pi 5 in microseconds: 50 % of the
/// period for the class interactive.
pub const INTERACTIVE_CAP: u64 = 50_000;

/// `BACKGROUND_CAP` of the Raspberry Pi 5 in microseconds: 20 % of the
/// period for the class background.
pub const BACKGROUND_CAP: u64 = 20_000;

/// `KERNEL_MARGIN` of the Raspberry Pi 5 in microseconds: the 10 % of the
/// period that no class is admitted to, for the kernel and interrupts.
pub const KERNEL_MARGIN: u64 = 10_000;

/// The platform parameters of the budget ledger of the Raspberry Pi 5,
/// which the boot wiring passes to `Ledger::new` with the counter
/// frequency.
pub const BUDGETS: ledger::Parameters = ledger::Parameters {
    replenish_period: REPLENISH_PERIOD,
    control_cap: CONTROL_CAP,
    interactive_cap: INTERACTIVE_CAP,
    background_cap: BACKGROUND_CAP,
    kernel_margin: KERNEL_MARGIN,
};

/// The platform parameters of the scheduler of the Raspberry Pi 5, which
/// the boot wiring passes to `scheduler::validate_parameters` with the
/// counter frequency.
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
