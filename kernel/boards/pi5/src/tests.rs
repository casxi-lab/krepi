//! The host tests of the platform parameters of the budget ledger and the
//! scheduler of the Raspberry Pi 5: the values pass the checks that the
//! per-CPU record makes at boot, at the counter frequencies of both boards
//! and at 1 MHz, and a frequency of 1 Hz refuses them, with the stop of the
//! boot that names the error.
//!
//! Feature: krepi.kernel.scheduling

extern crate std;

use super::*;
use krepi_arch::percpu::{Cpu, Storage};
use std::boxed::Box;

/// The counter frequencies of the checks: that of QEMU virt, that of the
/// Raspberry Pi 5 and 1 MHz, at which a microsecond is a tick.
const FREQUENCIES: [u64; 3] = [62_500_000, 54_000_000, 1_000_000];

/// The caps and the margin share the period, and the time slice is a 128th
/// of a second rounded down to the microsecond.
#[test]
fn the_caps_and_the_margin_fill_the_period() {
    let shares = CONTROL_CAP + INTERACTIVE_CAP + BACKGROUND_CAP + KERNEL_MARGIN;
    assert_eq!(shares, REPLENISH_PERIOD);
    assert_eq!(TIME_SLICE, 1_000_000 / 128);
}

/// At each frequency the values pass `Ledger::new` and
/// `validate_parameters`, as the per-CPU record writes them, and the time
/// slice is $\lfloor u f / 10^6 \rfloor$ ticks; at 1 Hz the period and
/// the time slice are 0 ticks, which `Ledger::new` refuses first.
#[test]
fn the_values_pass_the_checks_at_the_frequencies_of_the_boards() {
    for frequency in FREQUENCIES {
        let storage = Box::leak(Box::new(Storage::EMPTY));
        let cpu = Cpu::new(storage, BUDGETS, frequency, 0, SCHEDULING);
        assert!(cpu.is_ok(), "{frequency} Hz");
        let slice = scheduler::validate_parameters(SCHEDULING, frequency);
        assert_eq!(slice, Ok(TIME_SLICE * frequency / 1_000_000));
    }
    let storage = Box::leak(Box::new(Storage::EMPTY));
    let refused = Cpu::new(storage, BUDGETS, 1, 0, SCHEDULING).map(|_| ());
    let ledger = InstallError::Ledger(LedgerError::InvalidConfiguration);
    assert_eq!(refused, Err(ledger));
    let slice = scheduler::validate_parameters(SCHEDULING, 1);
    assert_eq!(slice, Err(SchedulerError::InvalidConfiguration));
}

/// A refused value stops the boot with the component and the name of its
/// error.
#[test]
#[should_panic(expected = "ledger: InvalidConfiguration")]
fn a_refused_value_stops_the_boot_with_its_error() {
    stop_install(InstallError::Ledger(LedgerError::InvalidConfiguration))
}
