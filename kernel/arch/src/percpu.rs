//! The per-CPU record of the CPU, [`Cpu`]: the budget ledger and the
//! scheduler record of the provable core, which the core's entries take by
//! `&mut` and which this adapter keeps, writes once at boot and lends.
//!
//! Feature: krepi.kernel.scheduling
//!
//! The kernel runs on one CPU, so there is one record. Its storage is a
//! static of the image in `.bss`, never a frame of the boot stack: the
//! ledger alone takes 34,008 bytes, more than half of the stack of a board.
//! [`Cpu::new`] writes into that storage the values that `Ledger::new` and
//! `RunQueues::new` return, each in a function of its own that is never
//! inlined, so that its temporaries leave the stack before the next step.
//! The compiler still builds each value in a temporary of that function's
//! frame and copies it, in an optimized build too, and `Ledger::new` takes
//! more stack of its own: the stack on which the boot wiring calls
//! `install` has to hold both, which the boot wiring has yet to measure.
//! The record holds the two by `&'static mut`, and [`Cpu::ledger_mut`] and
//! [`Cpu::run_queues_mut`] reborrow them for as long as the record is lent.
//!
//! `install`, which the boot wiring of the board calls once before any
//! entry from EL0, writes the record into the static, and `enter_masked`
//! masks the interrupts of the CPU and lends the record to one caller at a
//! time, which refuses a second lend while the first lasts, as a fault
//! inside the first could ask for one. The write-set buffer of the CPU and
//! its audit counters, which the core keeps to itself, are not part of the
//! record: the composer of the first write entry that a system call makes
//! lends them, and publishes the audit counters by the Release store that
//! the objects contract describes. The statics, the masking and the lend
//! are compiled only for the bare-metal target; the host tests run
//! [`Cpu::new`] on storage of their own.

#[cfg(all(target_arch = "aarch64", target_os = "none"))]
use core::arch::asm;
use core::mem::MaybeUninit;
use krepi_kernel::ledger::{Ledger, LedgerError, Parameters as Budgets};
use krepi_kernel::scheduler::{self, Parameters, RunQueues, SchedulerError};

#[cfg(test)]
mod tests;

/// The storage of the record of a CPU: the result of `Ledger::new` and the
/// scheduler record, which [`Cpu::new`] writes once.
pub struct Storage {
    /// The result of `Ledger::new`.
    ledger: MaybeUninit<Result<Ledger, LedgerError>>,
    /// The scheduler record.
    run_queues: MaybeUninit<RunQueues>,
}

impl Storage {
    /// Storage that holds nothing yet, all of it uninitialized.
    pub const EMPTY: Storage = Storage {
        ledger: MaybeUninit::uninit(),
        run_queues: MaybeUninit::uninit(),
    };
}

/// Why the record of a CPU was not written: an error of the checks of the
/// platform parameters, that of `Ledger::new` first.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InstallError {
    /// The error of `Ledger::new`.
    Ledger(LedgerError),
    /// The error of `scheduler::validate_parameters`.
    Scheduler(SchedulerError),
}

/// The per-CPU record of a CPU: its budget ledger and its scheduler record,
/// held by exclusive reference into their storage.
pub struct Cpu {
    /// The budget ledger.
    ledger: &'static mut Ledger,
    /// The scheduler record.
    run_queues: &'static mut RunQueues,
}

impl Cpu {
    /// The record of a CPU in `storage`: the ledger of `budgets` at the
    /// counter frequency `frequency` from the time `now`, then, once
    /// `Ledger::new` has accepted the period and the frequency, the
    /// scheduler record with the time slice that
    /// `scheduler::validate_parameters` gives for `parameters`, each written
    /// in place. On an error, the storage may hold the result of
    /// `Ledger::new` and is not used again.
    pub fn new(
        storage: &'static mut Storage,
        budgets: Budgets,
        frequency: u64,
        now: u64,
        parameters: Parameters,
    ) -> Result<Cpu, InstallError> {
        let ledger = match store_ledger(&mut storage.ledger, budgets, frequency, now) {
            Ok(ledger) => ledger,
            Err(error) => return Err(InstallError::Ledger(*error)),
        };
        let slice = scheduler::validate_parameters(parameters, frequency);
        let slice = slice.map_err(InstallError::Scheduler)?;
        let run_queues = store_run_queues(&mut storage.run_queues, slice);
        Ok(Cpu { ledger, run_queues })
    }

    /// The budget ledger of the CPU, lent by `&mut` for as long as the
    /// record is.
    pub fn ledger_mut(&mut self) -> &mut Ledger {
        self.ledger
    }

    /// The scheduler record of the CPU, lent by `&mut` for as long as the
    /// record is.
    pub fn run_queues_mut(&mut self) -> &mut RunQueues {
        self.run_queues
    }
}

/// Writes the result of `Ledger::new` into `slot` and returns it.
#[inline(never)]
fn store_ledger(
    slot: &'static mut MaybeUninit<Result<Ledger, LedgerError>>,
    budgets: Budgets,
    frequency: u64,
    now: u64,
) -> &'static mut Result<Ledger, LedgerError> {
    slot.write(Ledger::new(budgets, frequency, now))
}

/// Writes the scheduler record of `RunQueues::new` into `slot` and returns
/// it.
#[inline(never)]
fn store_run_queues(
    slot: &'static mut MaybeUninit<RunQueues>,
    slice: u64,
) -> &'static mut RunQueues {
    slot.write(RunQueues::new(slice))
}

/// The storage of the record of the CPU.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
static mut STORAGE: Storage = Storage::EMPTY;

/// The record of the CPU, none before `install`.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
static mut CPU: Option<Cpu> = None;

/// Whether the record is lent.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
static mut LENT: bool = false;

/// Writes the record of the CPU into its static with [`Cpu::new`], or gives
/// the error of the checks, which stops the boot.
///
/// # Safety
///
/// The boot wiring calls it once, on the one CPU, with its interrupts
/// masked, before any call of `enter_masked`: no other reference to the
/// statics of the record exists or has existed.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub unsafe fn install(
    budgets: Budgets,
    frequency: u64,
    now: u64,
    parameters: Parameters,
) -> Result<(), InstallError> {
    let storage = &raw mut STORAGE;
    let record = &raw mut CPU;
    // SAFETY: by the contract of `install`, this is the only reference to
    // `STORAGE` that ever exists; the record keeps the two that `Cpu::new`
    // splits it into, and nothing else forms one.
    let cpu = Cpu::new(
        unsafe { &mut *storage },
        budgets,
        frequency,
        now,
        parameters,
    )?;
    // SAFETY: by the contract of `install`, no reference to `CPU` exists
    // while it is written.
    unsafe { record.write(Some(cpu)) };
    Ok(())
}

/// Finds the record of the executing CPU, masks its IRQs and FIQs, lends
/// the record by `&mut` to `lend` and restores the interrupt masks that the
/// CPU had, and gives what `lend` returns. It gives none, without calling
/// `lend`, before `install` or while the record is lent.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub fn enter_masked<R>(lend: impl FnOnce(&mut Cpu) -> R) -> Option<R> {
    let daif: u64;
    // SAFETY: EL1 owns `DAIF` of the executing CPU; the read and the masking
    // touch no memory, the stack or the flags. The asm is not `nomem`, so
    // the compiler keeps the accesses to the record after it.
    unsafe {
        asm!(
            "mrs {daif}, daif",
            "msr daifset, #3",
            daif = out(reg) daif,
            options(nostack, preserves_flags)
        )
    };
    let (record, lent) = (&raw mut CPU, &raw mut LENT);
    // SAFETY: there is one CPU, its IRQs and FIQs are masked, and `LENT` is
    // set while the one reference to the record lives, so a nested call, by
    // a fault while `lend` runs, reads `LENT` first and forms no second one.
    let given = unsafe {
        if *lent {
            None
        } else if let Some(cpu) = &mut *record {
            lent.write(true);
            let given = lend(cpu);
            lent.write(false);
            Some(given)
        } else {
            None
        }
    };
    // SAFETY: restores the interrupt masks read above; the asm is not
    // `nomem`, so the accesses to the record stay before it.
    unsafe { asm!("msr daif, {daif}", daif = in(reg) daif, options(nostack, preserves_flags)) };
    given
}
