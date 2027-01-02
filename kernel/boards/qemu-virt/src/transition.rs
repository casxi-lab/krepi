//! The transitions of the CPU on QEMU virt: what an image does with an
//! exception taken from EL0, with an interrupt that is pending before a return
//! and with the wake of an idle CPU. The module enters `dispatch::entry` of
//! the core with each and executes the result, the return to EL0, the wait, the
//! halt or a plan, after which it enters `dispatch::resume`; it makes the first
//! return of the root in the same way.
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
//! - **Plans.** A plan of the commit of a child, of an operation on private
//!   memory or of the destruction of a process is executed whole, outside the loan
//!   to the core, which then goes on with its pending value: from the first plan to
//!   the end of the operation, or of its step, the module reads no time, sets no
//!   timer, looks for no interrupt and returns to no thread. One plan is in flight
//!   at a time. A destruction has three kinds of plans: the invalidation of an ASID,
//!   the reset of the lower tables and the zeroing of a frame. The core gives those
//!   of a process in this order, and a frame returns to the pool after its zeroing.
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
//!   With them `enter_core` lends the core the directory of the boot bundle and the
//!   lower kernel set, which nothing writes, and the segments of the table pool.
//!   The statics belong to the boot CPU, the one CPU that runs, so nothing
//!   orders them against another CPU.

use core::fmt;
use krepi_kernel::address_space::{Exception, ReleasePlan, classify};
use krepi_kernel::context::Context;
use krepi_kernel::dispatch::{Event, Pending, TablePlan, Transition};
use krepi_kernel::vm::FramePlan;
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
use {
    crate::boot_memory::Wired,
    crate::irq::{self, Interrupt},
    crate::{TIMER_INTID, root, uart},
    core::ptr,
    core::sync::atomic::{AtomicPtr, AtomicU64, Ordering},
    krepi_arch::el0::{__el0_return, invalidate_asid, load_kernel_tables},
    krepi_arch::{cpu, frames, percpu, timer},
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
pub(crate) struct Return {
    /// The saved context of the thread.
    context: *mut Context,
    /// The value of `TTBR0_EL1` for the address space of its process.
    ttbr0: u64,
    /// The deadline of its dispatch.
    deadline: u64,
}

/// The result of a transition, without a borrow, with a plan of the type `P`.
pub(crate) enum Given<P> {
    /// The return of a thread.
    Return(Return),
    /// The wait of the CPU, with the time at which it wakes at the latest, or
    /// none.
    Wait(Option<u64>),
    /// A plan, after which the core goes on.
    Plan(P),
    /// The halt.
    Halt,
}

/// A plan of the core, with the value for `dispatch::resume` after it.
// One plan is in flight at a time, and the kernel has no allocator for a box.
#[allow(clippy::large_enum_variant)]
pub(crate) enum Plan<'s> {
    /// A plan of the lower tables in the segment of the process slot, which for a
    /// reset is that of the process that is destroyed.
    Table(TablePlan<'s>, u32, Pending),
    /// A plan of a frame of the page pool.
    Frame(FramePlan, Pending),
    /// The release plan of an ASID, whose translations are invalidated before the
    /// core goes on.
    Release(ReleasePlan, Pending),
}

impl<'s> From<Transition<'_, 's>> for Given<Plan<'s>> {
    fn from(transition: Transition<'_, 's>) -> Given<Plan<'s>> {
        match transition {
            Transition::Return(plan) => Given::Return(Return {
                context: plan.context,
                ttbr0: plan.ttbr0,
                deadline: plan.deadline,
            }),
            Transition::Wait { deadline } => Given::Wait(deadline),
            Transition::Write(plan, slot, pending) => Given::Plan(Plan::Table(plan, slot, pending)),
            Transition::Frame(plan, pending) => Given::Plan(Plan::Frame(plan, pending)),
            Transition::Release(plan, pending) => Given::Plan(Plan::Release(plan, pending)),
            Transition::Halt => Given::Halt,
        }
    }
}

/// The operations that the module orders.
trait Machine {
    /// A plan of the core.
    type Plan;
    /// What the core goes on with once a plan has been executed.
    type Pending;

    /// Acknowledges the pending interrupt and ends it: its ID, or none for a
    /// special ID, which is not ended.
    fn handle(&mut self) -> Option<u32>;
    /// The virtual count.
    fn now(&mut self) -> u64;
    /// `dispatch::entry` with `event` at the time `now`.
    fn enter(&mut self, event: Event, now: u64) -> Given<Self::Plan>;
    /// Executes a plan, whole.
    fn perform(&mut self, plan: Self::Plan) -> Self::Pending;
    /// `dispatch::resume` after that plan.
    fn resume(&mut self, pending: Self::Pending) -> Given<Self::Plan>;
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
fn transition<M: Machine>(machine: &mut M, event: Event) -> Given<M::Plan> {
    let now = machine.now();
    machine.enter(event, now)
}

/// Executes `given` and the results of the transitions that follow from it,
/// until a thread returns to EL0: its return, or none once the records of a
/// halt are written. A halt after a plan returns to no thread either, so none
/// sees a child whose commit has not ended.
fn execute<M: Machine>(machine: &mut M, mut given: Given<M::Plan>) -> Option<Return> {
    loop {
        let event = match given {
            Given::Plan(plan) => {
                let pending = machine.perform(plan);
                given = machine.resume(pending);
                continue;
            }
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
const BOOT_CPU: u32 = 0;

/// The ASID of a release plan that the boot CPU executes alone, since no other CPU is
/// in the set of the plan. The set of a process that never ran is empty, and its ASID
/// is invalidated as well.
///
/// # Panics
///
/// Panics with `address space of another CPU` when the set has another CPU: that one
/// would have to invalidate the ASID too.
pub(crate) fn local_asid(plan: ReleasePlan) -> u16 {
    let others = plan.cpus() & !(1 << BOOT_CPU);
    assert!(others == 0, "address space of another CPU");
    plan.asid()
}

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

/// The number of the interrupts that the CPU has taken, which only grows.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
static INTERRUPTS: AtomicU64 = AtomicU64::new(0);

/// The number of the interrupts with which the module has entered the core or is
/// about to, a special ID not among them. Each is one of the timer, the only
/// interrupt that `irq::init` enables. A test image reads it around a call.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub fn interrupts() -> u64 {
    INTERRUPTS.load(Ordering::Relaxed)
}

/// What [`first_return`] keeps from the boot, which it writes once.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
static mut KEPT: Option<Kept> = None;

/// The parts of the boot that nothing writes any more, with two ranges.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
struct Kept {
    /// The boot bundle, at its physical address.
    bundle: &'static [u8],
    /// The directory of these very bytes.
    directory: Directory<'static>,
    /// The lower kernel set.
    kernel: &'static Tables<KERNEL_TABLES, false>,
    /// The physical address of its root, and the physical width.
    lower: u64,
    bits: u8,
    /// The table pool and the page pool.
    tables: PhysRange,
    frames: PhysRange,
}

/// What [`first_return`] kept. Panics with `kernel state missing` before it.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
fn kept() -> &'static Kept {
    let kept = &raw const KEPT;
    // SAFETY: `first_return`, which runs once, writes the static before it calls
    // anything that reads it, nothing writes it afterwards, and there is one CPU.
    let kept = unsafe { &*kept };
    (kept.as_ref()).unwrap_or_else(|| panic!("kernel state missing"))
}

/// Lends the kernel root and the state of the CPU to `compose`, for one entry of
/// the core or for `serve` of [`exception`], with the interrupts of the CPU masked,
/// and gives what it returns, which holds no borrow of them by the signature.
///
/// # Panics
///
/// Panics with `kernel state missing` before [`first_return`] or
/// `percpu::install`, and in a call from `compose`.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
fn lend<R>(compose: impl FnOnce(&mut KernelRoot<'static>, &mut Cpu<'_>) -> R) -> R {
    let lent = percpu::enter_masked(|record| {
        let root = ROOT.load(Ordering::Relaxed);
        let buffers = BUFFERS.load(Ordering::Relaxed);
        let working = &raw mut WORKING;
        // SAFETY: `first_return` stored the pointers to the root and to the
        // buffers from exclusive references for the rest of the run, which it
        // took by value, and nothing else names `WORKING`, so only this closure
        // forms references to the three. `enter_masked` runs it for one caller
        // at a time and gives a call from inside it none, and there is one CPU.
        // The references end with the closure, since `compose` takes them for
        // any lifetime, so its result cannot hold one. The pointer to a saved
        // context that an earlier result held is not used any more.
        let (root, buffers, working) =
            unsafe { (root.as_mut()?, buffers.as_mut()?, &mut *working) };
        let (ledger, queues) = record.parts_mut();
        let cpu = &mut Cpu {
            number: BOOT_CPU,
            ledger,
            queues,
            buffers,
            working,
        };
        Some(compose(root, cpu))
    });
    lent.flatten()
        .unwrap_or_else(|| panic!("kernel state missing"))
}

/// Enters the core by `compose` with what [`lend`] lends, the storage of the lower
/// tables and the boot bundle, and gives its result, in which a plan holds no
/// reference to a segment. Panics as `lend` does.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
fn enter_core(
    compose: impl FnOnce(&mut KernelRoot<'static>, &mut Cpu<'_>, Lent<'static>) -> Next,
) -> Next {
    let kept = kept();
    lend(|root, cpu| {
        // SAFETY: the caller of `first_return` vouched for the direct map, which
        // stays as it is, for the table pool on `tables`, and that no reference to a
        // segment from before is used again. Since then this closure alone forms the
        // slice, for one caller at a time, by `lend`, and only the plans and the core
        // have written the segments, as `segments` asks. The slice of an earlier call
        // went whole into the core. `dispatch::entry` and `resume` take it for a
        // lifetime of its own, which their signatures tie to neither the root nor the
        // CPU, so only a plan in the result could hold a part of it. The plans of a page,
        // of a reset, of a frame and of an ASID hold no reference, and that of the copy
        // one to its source alone, the lower kernel set. So no reference to a segment is
        // left.
        let segments = unsafe { root::segments(kept.tables) };
        let segments = Segments::new(segments, kept.kernel, kept.lower, kept.bits);
        let images = Images::new(&kept.directory, kept.bundle.as_ptr().addr() as u64);
        compose(root, cpu, Lent { segments, images })
    })
}

/// A result of the core on the CPU.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
type Next = Given<Plan<'static>>;

/// The CPU itself. Only the `unsafe` functions of the module make one, whose
/// callers vouch that every exception is masked, and nothing below them clears
/// a mask.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
struct Board;

#[cfg(all(target_arch = "aarch64", target_os = "none"))]
impl Machine for Board {
    type Plan = Plan<'static>;
    type Pending = Pending;

    fn handle(&mut self) -> Option<u32> {
        let taken = match irq::handle() {
            Interrupt::Timer => Some(TIMER_INTID),
            Interrupt::Unexpected(intid) => Some(intid),
            Interrupt::Spurious => None,
        };
        INTERRUPTS.fetch_add(u64::from(taken.is_some()), Ordering::Relaxed);
        taken
    }

    fn now(&mut self) -> u64 {
        cpu::virtual_counter()
    }

    fn enter(&mut self, event: Event, now: u64) -> Next {
        enter_core(|root, cpu, lent| dispatch::entry(root, cpu, lent, event, now).into())
    }

    /// Panics with `frame outside the page pool`, before it writes the frame, and as
    /// `root::execute`, `frames::apply` and, before it invalidates the ASID,
    /// [`local_asid`] do.
    fn perform(&mut self, plan: Plan<'static>) -> Pending {
        let kept = kept();
        match plan {
            Plan::Table(plan, slot, pending) => {
                // SAFETY: the direct map and the table pool are those of `enter_core`,
                // whose last call has ended, so no reference to a segment is left. The
                // plan is the last that the core gave: it came by value, and the core
                // gives the next for `pending`, which leaves this function after it. It
                // is one of three:
                // - The plan of a child whose commit has not ended, so no thread of it has
                //   returned to EL0. The slot had no process before, or one that has been
                //   reaped, which the core does only after the reset of its tables, the
                //   third case. So no `TTBR0_EL1` holds the set of the segment, and a TLB
                //   holds of it at most what that case leaves, the global leaves of the
                //   kernel, which the copy writes again with the same bits.
                // - The plan of an operation on private memory, for the process of the
                //   thread that made the call. `TTBR0_EL1` has held the set of its segment
                //   since that thread returned to EL0, and a TLB may hold translations made
                //   from it. The core gives a plan of one page of the VM window, which
                //   `map_page` or `unmap_page` made: a map of a page that has no mapping,
                //   which ends with `DSB ISH` and `ISB`, or an unmap, which invalidates its
                //   translation before it ends. The change of an access is an unmap and
                //   then a map, two plans. The kernel reaches no memory through a mapping
                //   of EL0, and no other CPU runs.
                // - The reset of the tables of a process that is destroyed, in the segment
                //   of its own slot. The core gives it only once the release plan of the
                //   ASID of that process has been executed, by the arm below. No
                //   `TTBR0_EL1` held the set then, as stated there, and none has since: only
                //   the return to the thread of the process loads it, and that thread has
                //   left scheduling for good. So no walk starts from the set. The
                //   invalidation, on each CPU that had joined it, has left no TLB an entry
                //   of it but the global leaves. Those are the leaves of the lower kernel
                //   set, since every leaf in the EL0 window is non-global. Nothing changes
                //   that set after the boot, and the tables of every process have its leaves
                //   with the same bits, so a translation by one stays right.
                unsafe { root::execute(plan, kept.tables, slot) };
                pending
            }
            Plan::Frame(plan, pending) => {
                let frame = match plan {
                    FramePlan::Copy { frame, .. } | FramePlan::Zero { frame } => frame,
                };
                let held = root::holds(kept.frames, frame);
                assert!(held, "frame outside the page pool");
                // SAFETY: the 4096 bytes from `frame` lie in the page pool, by the check
                // above, and `apply` checks before it writes that they are a page. The boot
                // carved the pool from the page ownership table for `OWNER_PAGE_POOL`, and
                // the direct map maps it `ReadWrite`, as the caller of `first_return`
                // vouched. Nothing forms a reference to its bytes: the core holds numbers of
                // frames alone. No mapping of EL0 names the frame. For a copy, the core took
                // it from the pool for a child. A frame has at most one mapping of EL0,
                // of the process that holds it, and before it returns to the pool that
                // mapping is gone, its translation is invalidated and the frame is zeroed.
                // The core gives the plan that maps the frame only for `pending`, which
                // leaves this function after the copy. For a zeroing, the core gives the
                // plan only for the `pending` of the plan that unmaps the page and
                // invalidates its translation, which `execute` passes on once this function
                // has executed that plan, or, for a process that is destroyed, after the
                // invalidation of its ASID, which every translation of its pages carries,
                // and the reset of its tables, which held the mapping; and it returns the
                // frame to the pool only for the `pending` of the zeroing.
                unsafe { frames::apply(plan, kept.bundle) };
                pending
            }
            Plan::Release(plan, pending) => {
                let asid = local_asid(plan);
                // SAFETY: every exception is masked while a `Board` exists. A CPU joins the
                // set of an address space before it first loads its root, and leaves it only
                // with the release of the ASID, which comes after this plan. So a CPU that
                // held the root in its `TTBR0_EL1` would be in the set, and by the check above
                // no other than this one is. This one holds the root of another process, that
                // of the thread that called `kill`: the core gives the plan only in a
                // transition that starts with that call from EL0, the register keeps its value
                // from there to the next return, and the process that is destroyed is never
                // that of the caller. No CPU joins the set after the plan, since the thread of
                // the process has left scheduling for good. The set of a process that never
                // ran is empty, and then the instruction has no entry to remove.
                unsafe { invalidate_asid(asid) };
                pending
            }
        }
    }

    fn resume(&mut self, pending: Pending) -> Next {
        enter_core(|root, cpu, lent| dispatch::resume(root, cpu, lent, pending).into())
    }

    fn arm(&mut self, deadline: Option<u64>) {
        timer::set_virtual_deadline(deadline)
    }

    fn pending(&mut self) -> bool {
        cpu::irq_pending()
    }

    fn unload(&mut self) {
        // SAFETY: every exception is masked while a `Board` exists. The caller
        // of `first_return` vouched for the root that `lower` holds: that of
        // the lower kernel set, whose plans the boot executed and which maps
        // the code, the data and the stack of the CPU at the addresses that it
        // uses.
        unsafe { load_kernel_tables(kept().lower) }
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
unsafe fn leave(given: Next) -> ! {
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
/// does the boot bundle `bundle` with its directory, the lower kernel set of
/// `wired` and the ranges `pools` of the table pool and of the page pool, and the
/// execution of its result. The timer is armed for the deadline of
/// the dispatch, and an interrupt that is pending enters the core first, as
/// before every return.
///
/// # Panics
///
/// Panics as `root::first_return` does, as `root::stop` does with an error of the
/// directory, and with `kernel state missing` before `percpu::install`.
///
/// # Safety
///
/// The image calls it once, on the boot CPU, the only CPU that runs, with
/// every exception masked, after the boot of the root on `root` gave its end
/// and after `irq::init` and `krepi_arch::el0::write_controls`. No thread but
/// that of the root `process` has been admitted, so the scheduler dispatch is
/// of the thread whose context is returned to. The slot tables of `root` are
/// in a static of the image, and `bundle` is its boot bundle, which nothing writes.
/// The plans of the lower kernel set of `wired` have been executed, and it maps
/// the code, the data, the stack of the CPU and the bundle at their physical
/// addresses, which it uses. The MMU is on with the direct map, which maps both
/// `pools` `ReadWrite`. They are the table pool and the page pool from which `root`
/// was built, carved and zeroed at boot. Only the plans of its segments and the core,
/// as `root::segments` asks, have written the first, and no reference to a segment is
/// used again; nothing has a reference to the second. The call abandons the frames of
/// the kernel stack.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub unsafe fn first_return(
    root: &'static mut KernelRoot<'static>,
    buffers: &'static mut Buffers,
    bundle: &'static [u8],
    wired: &Wired,
    pools: [PhysRange; 2],
    process: Process,
) -> ! {
    let directory = Directory::parse(bundle, bundle.as_ptr().addr() as u64);
    let kept = Kept {
        bundle,
        directory: directory.unwrap_or_else(|error| root::stop(error)),
        kernel: wired.kernel_tables,
        lower: wired.kernel_base,
        bits: wired.bits,
        tables: pools[0],
        frames: pools[1],
    };
    // SAFETY: the image calls the function once, on the one CPU, so nothing has
    // read the static yet and no reference to it exists.
    unsafe { KEPT = Some(kept) };
    ROOT.store(root, Ordering::Relaxed);
    BUFFERS.store(buffers, Ordering::Relaxed);
    let now = cpu::virtual_counter();
    let given = lend(|root, cpu| root::first_return(root, cpu, process, now).into());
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
    let served = lend(|root, cpu| serve(root, cpu));
    let event = event(&mut Board, vector, esr, far, served);
    let given = transition(&mut Board, event);
    // SAFETY: as the caller vouches; `given` is the last result of the core.
    unsafe { leave(given) }
}
