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
//! more stack of its own: with the pinned toolchain the writes take about
//! 99 KiB of stack in an optimized build and 208 KiB in a debug one, more
//! than the boot stack of a board holds. `install` therefore runs them on a
//! stack of their own, a static of 256 KiB in `.bss`, to which a few
//! instructions switch the stack pointer and back, and then checks the
//! canary at its low end. Once `Ledger::new` and `RunQueues::new` write
//! their records in place, the boot stack suffices and the init stack can
//! go.
//! The record holds the two by `&'static mut`, and [`Cpu::ledger_mut`],
//! [`Cpu::run_queues_mut`] and, for both together, [`Cpu::parts_mut`]
//! reborrow them for as long as the record is lent.
//!
//! `install`, which the boot wiring of the board calls once before any
//! entry from EL0, writes the record into the static, and `enter_masked`
//! masks the interrupts of the CPU and lends the record to one caller at a
//! time, which refuses a second lend while the first lasts, as a fault
//! inside the first could ask for one. The write-set buffer of the CPU and
//! its audit counters, which the core keeps to itself, are not part of the
//! record: the composer of an entry lends them. While one CPU runs, no other
//! CPU reads the audit counters; their publication by the Release store that
//! the objects contract describes comes with the secondary CPUs. The statics,
//! the masking and the lend are compiled only for the bare-metal target; the
//! host tests run [`Cpu::new`] on storage of their own.

#[cfg(all(target_arch = "aarch64", target_os = "none"))]
use core::arch::asm;
use core::mem::MaybeUninit;
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
use core::sync::atomic::{AtomicBool, Ordering, compiler_fence};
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

    /// The budget ledger and the scheduler record of the CPU together, for
    /// the entries that take both, lent by `&mut` for as long as the record
    /// is.
    pub fn parts_mut(&mut self) -> (&mut Ledger, &mut RunQueues) {
        (self.ledger, self.run_queues)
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
static LENT: AtomicBool = AtomicBool::new(false);

/// The bytes of the stack on which `install` writes the record.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
const INIT_STACK_BYTES: usize = 256 * 1024;

/// The word at the low end of the init stack, which `install` checks.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
const CANARY: u64 = 0x6b72_6570_6963_7075;

/// A stack, aligned to the 16 bytes that the stack pointer requires.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
#[repr(C, align(16))]
struct InitStack([u64; INIT_STACK_BYTES / 8]);

/// The stack of the writes of `install`.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
static mut INIT_STACK: InitStack = InitStack([0; INIT_STACK_BYTES / 8]);

/// The arguments of [`Cpu::new`] that `install` passes to `initialize`, and
/// the result that `initialize` gives back.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
struct Request {
    /// The platform parameters, the frequency and the time.
    arguments: (Budgets, u64, u64, Parameters),
    /// The result of `install`.
    result: Result<(), InstallError>,
}

/// Writes the record of the CPU into its static with [`Cpu::new`], on the
/// init stack, or gives the error of the checks, which stops the boot. It
/// panics when the canary of the init stack is overwritten.
///
/// # Safety
///
/// The boot wiring calls it once, on the one CPU, early in the boot and
/// before any call of `enter_masked`: no other reference to the statics of
/// the record exists or has existed, and nothing else uses the init stack.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub unsafe fn install(
    budgets: Budgets,
    frequency: u64,
    now: u64,
    parameters: Parameters,
) -> Result<(), InstallError> {
    let (arguments, result) = ((budgets, frequency, now, parameters), Ok(()));
    let mut request = Request { arguments, result };
    let low = (&raw mut INIT_STACK).cast::<u64>();
    // SAFETY: by the contract of `install`, nothing else uses the init
    // stack, whose lowest word `low` is, and `initialize` returns.
    unsafe {
        low.write_volatile(CANARY);
        on_init_stack(initialize, &raw mut request);
        assert!(low.read_volatile() == CANARY, "the init stack overflowed");
    }
    request.result
}

/// Writes the record of the CPU into its statics with [`Cpu::new`] for the
/// arguments of `request`, and gives back the result in it.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
extern "C" fn initialize(request: *mut Request) {
    let (storage, record) = (&raw mut STORAGE, &raw mut CPU);
    // SAFETY: `install` passes its request and, by its contract, this is the
    // only reference to `STORAGE` that ever exists, and no reference to
    // `CPU` exists while it is written; the record keeps the two references
    // that `Cpu::new` splits the storage into, and nothing else forms one.
    unsafe {
        let (budgets, frequency, now, parameters) = (*request).arguments;
        let cpu = Cpu::new(&mut *storage, budgets, frequency, now, parameters);
        (*request).result = cpu.map(|cpu| record.write(Some(cpu)));
    }
}

/// Calls `entry` with `argument` on the init stack, with the IRQs and FIQs
/// of the CPU masked, then switches back to the stack of its caller and
/// restores the masks.
///
/// # Safety
///
/// The CPU runs at EL1 with `SP_EL1` selected, nothing else uses the init
/// stack while `entry` runs, and `entry` returns.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
unsafe fn on_init_stack(entry: extern "C" fn(*mut Request), argument: *mut Request) {
    let top = (&raw mut INIT_STACK).wrapping_add(1).cast::<u8>();
    // SAFETY: by the contract of this function, `entry` gets the init stack
    // to itself, and `top`, its end, is aligned to 16 bytes. `x20` and `x21`,
    // which the C ABI has `entry` preserve, keep the stack pointer and `DAIF`
    // of the caller across the call; the clobbers name every other register
    // that `entry` may change. EL1 owns `DAIF` of the executing CPU.
    unsafe {
        asm!(
            "mrs x21, daif",
            "msr daifset, #3",
            "mov x20, sp",
            "mov sp, {top}",
            "blr {entry}",
            "mov sp, x20",
            "msr daif, x21",
            top = in(reg) top,
            entry = in(reg) entry,
            in("x0") argument,
            out("x20") _,
            out("x21") _,
            clobber_abi("C"),
        )
    };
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
    // `LENT` is set before the reference to the record is formed and
    // cleared after it ends; the fences keep the accesses of `lend` between
    // the two, so a nested call, by a fault while `lend` runs, reads it set.
    let given = if LENT.load(Ordering::Relaxed) {
        None
    } else {
        LENT.store(true, Ordering::Relaxed);
        compiler_fence(Ordering::SeqCst);
        let record = &raw mut CPU;
        // SAFETY: there is one CPU, its IRQs and FIQs are masked and `LENT`
        // is set, so this is the one reference to the record.
        let given = unsafe { (*record).as_mut() }.map(lend);
        compiler_fence(Ordering::SeqCst);
        LENT.store(false, Ordering::Relaxed);
        given
    };
    // SAFETY: restores the interrupt masks read above; the asm is not
    // `nomem`, so the accesses to the record stay before it.
    unsafe { asm!("msr daif, {daif}", daif = in(reg) daif, options(nostack, preserves_flags)) };
    given
}
