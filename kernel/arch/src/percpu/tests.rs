//! The host tests of the per-CPU record: `Cpu::new` writes the ledger and
//! the scheduler record into the storage that it is given and lends them
//! from there, and gives the error of the first check that refuses.
//!
//! Feature: krepi.kernel.scheduling

extern crate std;

use super::*;
use std::boxed::Box;

/// The budget fixture of the scheduler contract: the period 100, the caps
/// 20/50/20 and the margin 10, in microseconds.
const BUDGETS: Budgets = Budgets {
    replenish_period: 100,
    control_cap: 20,
    interactive_cap: 50,
    background_cap: 20,
    kernel_margin: 10,
};

/// The time slice `slice` with the period of [`BUDGETS`].
fn parameters(slice: u64) -> Parameters {
    Parameters {
        time_slice: slice,
        replenish_period: BUDGETS.replenish_period,
    }
}

/// Storage of a record of its own, which lives until the test ends.
fn storage() -> &'static mut Storage {
    Box::leak(Box::new(Storage::EMPTY))
}

/// The record lends the ledger and the scheduler record from the storage
/// that it was given, so that neither was moved after it was written.
#[test]
fn the_record_lends_what_it_wrote_in_its_storage() {
    let storage = storage();
    let ledger = storage.ledger.as_ptr() as usize;
    let run_queues = storage.run_queues.as_ptr() as usize;
    let mut cpu = Cpu::new(storage, BUDGETS, 1_000_000, 0, parameters(10)).expect("a record");
    assert_eq!(cpu.ledger_mut() as *mut Ledger as usize, ledger);
    assert_eq!(cpu.run_queues_mut() as *mut RunQueues as usize, run_queues);
    let (lent_ledger, lent_queues) = cpu.parts_mut();
    let lent = (
        lent_ledger as *mut Ledger as usize,
        lent_queues as *mut RunQueues as usize,
    );
    assert_eq!(lent, (ledger, run_queues));
}

/// A counter frequency of 0 is the error of `Ledger::new`, which comes
/// first, and a time slice of 0 that of `validate_parameters`.
#[test]
fn the_checks_of_the_ledger_come_first() {
    let refused = Cpu::new(storage(), BUDGETS, 0, 0, parameters(0)).map(|_| ());
    let ledger = InstallError::Ledger(LedgerError::InvalidConfiguration);
    assert_eq!(refused, Err(ledger));
    let refused = Cpu::new(storage(), BUDGETS, 1_000_000, 0, parameters(0)).map(|_| ());
    let scheduler = InstallError::Scheduler(SchedulerError::InvalidConfiguration);
    assert_eq!(refused, Err(scheduler));
}
