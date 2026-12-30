//! The transitions of the CPU on QEMU virt: what an image does with an
//! exception taken from EL0, with an interrupt that is pending before a return
//! and with the wake of an idle CPU. The module enters `dispatch::entry` of
//! the core with each and executes the result, the return to EL0, the wait or
//! the halt; it makes the first return of the root in the same way.
//!
//! Feature: krepi.kernel.dispatch
//!
//! The rules are those of the section "Composition of a transition" of
//! `docs/domains/runtime-sdk/dispatch/contract.md`. The core reads no
//! register, and this module decides no thread, no deadline and no status.
//! [`Machine`] names the operations that it orders, so that the host tests run
//! the order; the operations themselves, the statics and the entries of an
//! image are compiled only for the bare-metal target.
//!
//! - **Interrupts.** An interrupt is acknowledged and ended before the core is
//!   entered with it. `irq::handle` arms the timer for one of its own periods,
//!   so the deadline that the core then gives is armed after it. A thread
//!   returns only while no interrupt is pending: one that is pending once its
//!   deadline is armed enters the core first, for the thread of that return.
//!   The results are executed in a loop, so the stack does not grow with them.
//! - **Time.** The time of a transition is one read of the virtual count,
//!   after its interrupt was acknowledged and right before the core is
//!   entered. It never decreases, since the system counter only counts up, the
//!   CPU makes the reads in program order and nothing writes the virtual
//!   offset after the cold entry; and it stays below $2^{63}$, since the count
//!   starts at 0 with the machine and takes thousands of years at its 62.5 MHz
//!   to get there.
//! - **The timer.** The virtual timer asserts its interrupt while the count is
//!   at or above its compare value, both as unsigned 64-bit values, and a
//!   deadline goes into the compare value unchanged. So the timer never wakes
//!   the CPU for a deadline that the time read after the wake has not reached,
//!   and a deadline near $2^{64}$, which a program may give to `sleep`, does
//!   not wrap around: the count never reaches it. A wait without a deadline
//!   stops the timer.
//! - **References.** The kernel root, the write-set buffers and the working
//!   copies of the dispatch are in statics, since no frame of the kernel
//!   outlives a return to EL0. Only `lend` forms references to them, for one
//!   entry of the core at a time, or for the image before the core is entered.
//!   With them it lends the directory of the boot bundle and the lower kernel
//!   set, which nothing writes, and the segments of the table pool.
//!   The statics belong to the boot CPU, the one CPU that runs, so nothing
//!   orders them against another CPU.

use core::fmt;
use krepi_kernel::address_space::{Exception, classify};
use krepi_kernel::context::Context;
use krepi_kernel::dispatch::{Event, Transition};
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
use {
    crate::boot_memory::Wired,
    crate::irq::{self, Interrupt},
    crate::{TIMER_INTID, root, uart},
    core::ptr,
    core::sync::atomic::{AtomicPtr, AtomicU8, AtomicU64, Ordering},
    krepi_arch::el0::{__el0_return, load_kernel_tables},
    krepi_arch::{cpu, percpu, timer},
    krepi_kernel::KernelRoot,
    krepi_kernel::address_space::Directory,
    krepi_kernel::creation::{Buffers, Images, Process, Segments},
    krepi_kernel::dispatch::{self, Cpu, Lent, Working},
    krepi_kernel::page_tables::{KERNEL_TABLES, PhysRange, Tables},
};

#[cfg(test)]
mod tests;

/// A return to EL0, without the borrow of the kernel root that the core gives
/// it with.
struct Return {
    /// The saved context of the thread.
    context: *mut Context,
    /// The value of `TTBR0_EL1` for the address space of its process.
    ttbr0: u64,
    /// The deadline of its dispatch.
    deadline: u64,
}

/// The result of a transition, without a borrow.
enum Given {
    /// The return of a thread.
    Return(Return),
    /// The wait of the CPU, with the time at which it wakes at the latest, or
    /// none.
    Wait(Option<u64>),
    /// The halt.
    Halt,
}

impl From<Transition<'_, '_>> for Given {
    /// # Panics
    ///
    /// Panics with `a plan of a commit`: no program of an image commits a child,
    /// and the module executes no plan yet (planned).
    fn from(transition: Transition<'_, '_>) -> Given {
        match transition {
            Transition::Return(plan) => Given::Return(Return {
                context: plan.context,
                ttbr0: plan.ttbr0,
                deadline: plan.deadline,
            }),
            Transition::Wait { deadline } => Given::Wait(deadline),
            Transition::Write(..) | Transition::Frame(..) => panic!("a plan of a commit"),
            Transition::Halt => Given::Halt,
        }
    }
}

/// The operations that the module orders.
trait Machine {
    /// Acknowledges the pending interrupt and ends it: its ID, or none for a
    /// special ID, which is not ended.
    fn handle(&mut self) -> Option<u32>;
    /// The virtual count.
    fn now(&mut self) -> u64;
    /// `dispatch::entry` with `event` at the time `now`.
    fn enter(&mut self, event: Event, now: u64) -> Given;
    /// Sets the timer to `deadline`, or stops it without one.
    fn arm(&mut self, deadline: Option<u64>);
    /// Whether an interrupt is pending.
    fn pending(&mut self) -> bool;
    /// Loads the lower kernel set in place of the tables of a process.
    fn unload(&mut self);
    /// Waits for an interrupt.
    fn wait(&mut self);
    /// Writes a record to the console.
    fn print(&mut self, record: fmt::Arguments<'_>);
}

/// The event of the exception from EL0 at `vector` with `esr` and `far`: for an
/// IRQ with its interrupt, which it acknowledges. For a call that the image has
/// `served` it is an interrupt pending at a return, without an interrupt, with
/// which the core composes the return of the thread again.
fn event(machine: &mut impl Machine, vector: u64, esr: u64, far: u64, served: bool) -> Event {
    if served {
        return Event::Pending { interrupt: None };
    }
    let interrupt = match classify(vector, esr) {
        Some((Exception::Irq, _)) => machine.handle(),
        _ => None,
    };
    Event::Exception {
        vector,
        esr,
        far,
        interrupt,
    }
}

/// One transition: it reads the time, once, and enters the core with `event`.
fn transition(machine: &mut impl Machine, event: Event) -> Given {
    let now = machine.now();
    machine.enter(event, now)
}

/// Executes `given` and the results of the transitions that follow from it,
/// until a thread returns to EL0: its return, or none once the records of a
/// halt are written.
fn execute(machine: &mut impl Machine, mut given: Given) -> Option<Return> {
    loop {
        let event = match given {
            Given::Return(plan) => {
                // After each `handle`, which may arm the timer itself.
                machine.arm(Some(plan.deadline));
                let interrupt = if machine.pending() {
                    machine.handle()
                } else {
                    None
                };
                // A special ID is as no interrupt pending.
                if interrupt.is_none() {
                    return Some(plan);
                }
                Event::Pending { interrupt }
            }
            Given::Wait(deadline) => {
                machine.unload();
                machine.arm(deadline);
                machine.wait();
                let interrupt = machine.handle();
                Event::Wake { interrupt }
            }
            Given::Halt => {
                machine.print(format_args!("\nCASXI_DISPATCH_HALT\n"));
                machine.print(format_args!("CASXI_HALTED\n"));
                return None;
            }
        };
        given = transition(machine, event);
    }
}

/// The number of the boot CPU, the one CPU of the images.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
const BOOT_CPU: u32 = 0;

/// The kernel root, none before [`first_return`].
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
static ROOT: AtomicPtr<KernelRoot<'static>> = AtomicPtr::new(ptr::null_mut());

/// The write-set buffer and the audit counters of the CPU, none before
/// [`first_return`].
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
static BUFFERS: AtomicPtr<Buffers> = AtomicPtr::new(ptr::null_mut());

/// The working copies of the CPU, which are empty between two entries of the
/// core.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
static mut WORKING: Working = Working::empty();

/// The physical address of the root of the lower kernel set.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
static LOWER: AtomicU64 = AtomicU64::new(0);

/// The directory of the boot bundle, none before [`first_return`], and the
/// physical address of the bundle.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
static DIRECTORY: AtomicPtr<Directory<'static>> = AtomicPtr::new(ptr::null_mut());
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
static BUNDLE: AtomicU64 = AtomicU64::new(0);

/// The lower kernel set, none before [`first_return`], and the physical width.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
static KERNEL: AtomicPtr<Tables<KERNEL_TABLES, false>> = AtomicPtr::new(ptr::null_mut());
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
static BITS: AtomicU8 = AtomicU8::new(0);

/// The start and the size of the range of the table pool.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
static POOL: [AtomicU64; 2] = [AtomicU64::new(0), AtomicU64::new(0)];

/// Lends the kernel root, the state of the CPU, the boot bundle and the storage of
/// the lower tables to `compose`, for one entry of the core or for `serve` of
/// [`exception`], with the interrupts of the CPU masked, and gives what it returns,
/// which holds no borrow of them by the signature.
///
/// # Panics
///
/// Panics with `kernel state missing` before [`first_return`] or
/// `percpu::install`, and in a call from `compose`.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
fn lend<R>(compose: impl FnOnce(&mut KernelRoot<'static>, &mut Cpu<'_>, Lent<'_>) -> R) -> R {
    let lent = percpu::enter_masked(|record| {
        let root = ROOT.load(Ordering::Relaxed);
        let buffers = BUFFERS.load(Ordering::Relaxed);
        let working = &raw mut WORKING;
        let directory = DIRECTORY.load(Ordering::Relaxed);
        let kernel = KERNEL.load(Ordering::Relaxed);
        let [start, size] = POOL.each_ref().map(|word| word.load(Ordering::Relaxed));
        let pool = PhysRange::new(start, size).ok()?;
        // SAFETY: `first_return` stored the pointers to the root and to the
        // buffers from exclusive references for the rest of the run, which it
        // took by value, and nothing else names `WORKING`, so only this closure
        // forms references to the three. `enter_masked` runs it for one caller
        // at a time and gives a call from inside it none, and there is one CPU.
        // The references end with the closure, since `compose` takes them for
        // any lifetime, so its result cannot hold one. The pointer to a saved
        // context that an earlier result held is not used any more. The
        // directory and the lower kernel set were stored from shared references
        // for the rest of the run, so nothing writes them.
        let (root, buffers, working, directory, kernel) = unsafe {
            (
                root.as_mut()?,
                buffers.as_mut()?,
                &mut *working,
                directory.as_ref()?,
                kernel.as_ref()?,
            )
        };
        // SAFETY: the caller of `first_return` vouched for the direct map, which
        // stays as it is, for the table pool on `pool`, and that no reference to a
        // segment from before is used again. This closure alone forms the slice
        // since then, for one caller at a time, and that of an earlier call is
        // used no more: `compose` takes it for any lifetime, so its result holds
        // no borrow of it.
        let segments = unsafe { crate::root::segments(pool) };
        let (ledger, queues) = record.parts_mut();
        let cpu = &mut Cpu {
            number: BOOT_CPU,
            ledger,
            queues,
            buffers,
            working,
        };
        let (base, bits) = (LOWER.load(Ordering::Relaxed), BITS.load(Ordering::Relaxed));
        let segments = Segments::new(segments, kernel, base, bits);
        let images = Images::new(directory, BUNDLE.load(Ordering::Relaxed));
        Some(compose(root, cpu, Lent { segments, images }))
    });
    lent.flatten()
        .unwrap_or_else(|| panic!("kernel state missing"))
}

/// The CPU itself. Only the `unsafe` functions of the module make one, whose
/// callers vouch that every exception is masked, and nothing below them clears
/// a mask.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
struct Board;

#[cfg(all(target_arch = "aarch64", target_os = "none"))]
impl Machine for Board {
    fn handle(&mut self) -> Option<u32> {
        match irq::handle() {
            Interrupt::Timer => Some(TIMER_INTID),
            Interrupt::Unexpected(intid) => Some(intid),
            Interrupt::Spurious => None,
        }
    }

    fn now(&mut self) -> u64 {
        cpu::virtual_counter()
    }

    fn enter(&mut self, event: Event, now: u64) -> Given {
        lend(|root, cpu, lent| dispatch::entry(root, cpu, lent, event, now).into())
    }

    fn arm(&mut self, deadline: Option<u64>) {
        timer::set_virtual_deadline(deadline)
    }

    fn pending(&mut self) -> bool {
        cpu::irq_pending()
    }

    fn unload(&mut self) {
        // SAFETY: every exception is masked while a `Board` exists. The caller
        // of `first_return` vouched for the root that `LOWER` holds: that of
        // the lower kernel set, whose plans the boot executed and which maps
        // the code, the data and the stack of the CPU at the addresses that it
        // uses.
        unsafe { load_kernel_tables(LOWER.load(Ordering::Relaxed)) }
    }

    fn wait(&mut self) {
        cpu::wait_for_interrupt()
    }

    fn print(&mut self, record: fmt::Arguments<'_>) {
        uart::print(record)
    }
}

/// The top of the kernel stack of the boot CPU, the link symbol `__stack_top`.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
fn stack_top() -> u64 {
    unsafe extern "C" {
        static __stack_top: u8;
    }
    (&raw const __stack_top).addr() as u64
}

/// Executes `given`, and then makes the return that comes of it or halts.
///
/// # Safety
///
/// Every exception is masked, on the boot CPU, and `given` is the last result
/// of the core. The call abandons the frames of the kernel stack.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
unsafe fn leave(given: Given) -> ! {
    let Some(plan) = execute(&mut Board, given) else {
        cpu::halt()
    };
    // SAFETY: every exception is masked, as the caller vouches. The plan is
    // the last that the core gave: `Context::validate` passed for its context
    // with the bounds of the EL0 window, nothing has written it or formed a
    // reference to it since, and `ttbr0` is the value of `Space::ttbr0` for
    // the address space of its process, whose CPU record holds this CPU and
    // whose tables copy the lower kernel set. The context lies in the slot
    // tables of the kernel root, which the caller of `first_return` placed in
    // a static: aligned as its type, mapped for reads and writes at EL1 by the
    // lower kernel set and outside the kernel stack. `stack_top` is the top of
    // the stack of the boot CPU, which the link script aligns to a page.
    unsafe { __el0_return(plan.context, plan.ttbr0, stack_top()) }
}

/// The first return of the root `process`: `root::first_return`, which starts
/// its scheduler dispatch, on the kernel root `root` with the write-set
/// buffers `buffers`, which the module keeps for every later transition, as it
/// does the directory `directory` of the boot bundle, the bundle and the lower
/// kernel set of `wired` and the range `pool` of the table pool, and the
/// execution of its result. The timer is armed for the deadline of
/// the dispatch, and an interrupt that is pending enters the core first, as
/// before every return.
///
/// # Panics
///
/// Panics as `root::first_return` does, and with `kernel state missing` before
/// `percpu::install`.
///
/// # Safety
///
/// The image calls it once, on the boot CPU, the only CPU that runs, with
/// every exception masked, after the boot of the root on `root` gave its end
/// and after `irq::init` and `krepi_arch::el0::write_controls`. No thread but
/// that of the root `process` has been admitted, so the scheduler dispatch is
/// of the thread whose context is returned to. The slot tables of `root` are
/// in a static of the image, and `directory` is that of the bundle of `wired`.
/// The plans of the lower kernel set of `wired` have been executed, and it maps
/// the code, the data and the stack of the CPU at the addresses that it uses.
/// The MMU is on with the direct map, which maps `pool` `ReadWrite`. `pool` is
/// the table pool from which `root` was built, carved and zeroed at boot; only
/// the plans of its segments have written it, and no reference to a segment is
/// used again. The call abandons the frames of the kernel stack.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub unsafe fn first_return(
    root: &'static mut KernelRoot<'static>,
    buffers: &'static mut Buffers,
    directory: &'static Directory<'static>,
    wired: &Wired,
    pool: PhysRange,
    process: Process,
) -> ! {
    ROOT.store(root, Ordering::Relaxed);
    BUFFERS.store(buffers, Ordering::Relaxed);
    DIRECTORY.store(ptr::from_ref(directory).cast_mut(), Ordering::Relaxed);
    BUNDLE.store(wired.bundle.start, Ordering::Relaxed);
    let kernel = ptr::from_ref(wired.kernel_tables).cast_mut();
    KERNEL.store(kernel, Ordering::Relaxed);
    LOWER.store(wired.kernel_base, Ordering::Relaxed);
    BITS.store(wired.bits, Ordering::Relaxed);
    POOL[0].store(pool.start(), Ordering::Relaxed);
    POOL[1].store(pool.size(), Ordering::Relaxed);
    let now = cpu::virtual_counter();
    let given = lend(|root, cpu, _| root::first_return(root, cpu, process, now).into());
    // SAFETY: as the caller vouches; `given` is the first result of the core.
    unsafe { leave(given) }
}

/// The transition of an exception from EL0, for `el0_dispatch` of an image
/// that made its first return with [`first_return`]. `serve` gets the kernel
/// root and the state of the CPU first, with which `dispatch::running` names the
/// thread that entered and its saved context, and tells whether it has served the
/// entry itself, as a test image serves a diagnostic call, for which the core has
/// no operation; the core then settles the waits that have expired and composes
/// the return again, with a new check of the context. It gets every other entry.
///
/// # Panics
///
/// Panics with `kernel state missing` before [`first_return`].
///
/// # Safety
///
/// `el0_dispatch` calls it with its own arguments, with every exception masked.
/// The call abandons the frames of the kernel stack.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub unsafe fn exception(
    vector: u64,
    esr: u64,
    far: u64,
    serve: impl FnOnce(&mut KernelRoot<'static>, &Cpu<'_>) -> bool,
) -> ! {
    let served = lend(|root, cpu, _| serve(root, cpu));
    let event = event(&mut Board, vector, esr, far, served);
    let given = transition(&mut Board, event);
    // SAFETY: as the caller vouches; `given` is the last result of the core.
    unsafe { leave(given) }
}
