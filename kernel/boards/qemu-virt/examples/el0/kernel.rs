//! The kernel of the test images whose root the core dispatches, `root-boot`,
//! whose header describes it, and each other image that declares this module, from
//! this file. Each boots the root program that has its name, on its capacity record
//! `CAPACITIES`.
//!
//! Feature: krepi.kernel.root

use core::arch::{asm, global_asm};
use core::mem::MaybeUninit;
use core::{ptr, slice};

use crate::el0::{self, Aligned, Boot, Call};
use crate::stack::stack_depth;
use crate::{CAPACITIES, common};
use faults::Faults;
use krepi_arch::exception::Frame;
use krepi_arch::{cpu, percpu};
use krepi_kernel::address_space::{Asids, Exception, ROOT_STACK_TOP, classify};
use krepi_kernel::capabilities::Tables;
use krepi_kernel::context::Context;
use krepi_kernel::creation::{Buffers, Process};
use krepi_kernel::dispatch::{self, Cpu};
use krepi_kernel::objects::{
    CapabilityEntry, ObjectError, ObjectSlot, ObjectTable, ProcessSlot, Storage,
};
use krepi_kernel::page_tables::{Direction, PhysRange, Placement, direct_address};
use krepi_kernel::vm::Pool;
use krepi_kernel::{CallTables, KernelRoot, SlotTables};
use krepi_qemu_virt::object_table::{self, Carved, FIRST_POOL};
use krepi_qemu_virt::{BACKGROUND_CAP, CONTROL_CAP, INTERACTIVE_CAP, REPLENISH_PERIOD, TIME_SLICE};
use krepi_qemu_virt::{BUDGETS, SCHEDULING, irq, root, stop_install, transition, uart};
use periods::Periods;

mod entries;
mod faults;
mod periods;

/// The deepest use of the stack that the self-check admits: 48 KiB of its
/// 64 KiB.
const STACK_LIMIT: u64 = 48 * 1024;

/// The diagnostic operation that gives in `x0` 0 if [`state`] holds, and else 1,
/// and in `x1` the number of the entries of the calling thread by an `SVC` so far.
const STATE: u64 = 0x800e;

/// The diagnostic operation that gives in `x1` the numbers of the allocated slots
/// of the pools of processes, threads, endpoints and notifications, each in 16
/// bits, from bit 0 on, and 0 in `x0`; and in `x2` those of the pages in use in 32 bits
/// and of the capabilities and the ASIDs in 16 bits each.
const COUNTS: u64 = 0x800f;

/// The diagnostic operation of the image `vm` that lets it take the next user fault
/// of one of the four kinds of [`Faults`].
const ARM: u64 = 0x8010;

/// The diagnostic operation of the image `vm` that gives in `x0` the number of the
/// cause of the fault that it took since [`ARM`] and in `x1` its address, and 0 in
/// both for none.
const FAULT: u64 = 0x8011;

/// The diagnostic operation of the image `vm` that has it hold up the next `release`
/// at its first entry. For `process-end` see [`Kill`].
const HOLD: u64 = 0x8012;

/// The diagnostic operation of the image `vm` that gives in `x0` the number of the
/// interrupts from the first entry of the release that [`HOLD`] chose to its last
/// entry, and in `x1` those from the first entry to this call.
const HELD: u64 = 0x8013;

/// The diagnostic operation of the image `budget-schedule` that gives in `x0` and `x1`
/// the entry before its own, as [`Periods::enter`] does, and for the number of a child
/// in `x0` that of its entries by an `SVC`.
const LAST: u64 = 0x8014;

/// The diagnostic operation of the image `budget-schedule` that gives in `x0` and `x1`
/// what [`Periods::watch`] gives for the calling thread, begun anew unless `x0` is 0.
const WATCH: u64 = 0x8015;

/// The diagnostic operations of the image `process-faults`: a software step after the next
/// `SVC`; a misaligned stack pointer of the caller; the kernel sentinel; and two self-checks.
const STEP: u64 = 0x8016;
const SPOIL: u64 = 0x8017;
const WORD: u64 = 0x8018;
const DEPTH: u64 = 0x8019;

/// The diagnostic operations of the image `process-end`, beside [`HOLD`] and [`HELD`]: the
/// address of a word of the caller, for [`Kill`], and a record of its own.
const MARK: u64 = 0x801a;
const SETTLED: u64 = 0x801b;

/// The numbers of the operations `release`, `exit`, `kill` and `query` of the ABI.
const RELEASE: u64 = 0x54;
const EXIT: u64 = 0x60;
const KILL: u64 = 0x61;
const QUERY: u64 = 0x62;

/// The pattern in every byte of the page pool of the image `vm` before it is carved.
const PATTERN: u8 = 0xa5;

/// The immediate of the `BRK` with which the root of the image `dispatch` ends.
const LAST_FAULT: u64 = 2;

/// The boot bundle that the build gives the image, that of the program of its
/// name.
const BUNDLE_BYTES: &[u8] = include_bytes!(concat!(
    env!("OUT_DIR"),
    "/",
    env!("CARGO_BIN_NAME"),
    ".bundle"
));

/// The boot bundle, in the section `.boot_bundle`, which the link script puts
/// after the end of the image.
#[unsafe(link_section = ".boot_bundle")]
#[used]
static BUNDLE: Aligned<[u8; BUNDLE_BYTES.len()]> = Aligned(*include_bytes!(concat!(
    env!("OUT_DIR"),
    "/",
    env!("CARGO_BIN_NAME"),
    ".bundle"
)));

/// The records of the slots of the kernel root, zero in every byte.
static mut SLOTS: SlotTables = SlotTables::empty();

/// The records of the waits and calls of the kernel root.
static mut CALLS: CallTables = CallTables::empty();

/// The kernel root, as the result of `KernelRoot::new`, which [`kernel_root`]
/// writes once.
static mut ROOT: MaybeUninit<Result<KernelRoot<'static>, ObjectError>> = MaybeUninit::uninit();

/// The write-set buffer and the audit counters of the CPU, zeroed: an empty
/// buffer and counters of 0, as the module `creation` states.
static mut BUFFERS: MaybeUninit<Buffers> = MaybeUninit::zeroed();

/// The process of the root and the value of `TTBR0_EL1` of its first return,
/// which [`boot_root`] writes before that return.
static mut STARTED: Option<(Process, u64)> = None;

/// The start of the first period, which [`boot_root`] writes before the first entry.
static mut EPOCH: u64 = 0;

/// The process of the last thread in each slot, with the numbers of its entries from EL0 by an
/// `SVC`, of all of them, and of all at the end that `process-faults` or `process-end` has
/// seen, 0 before it.
static mut SEEN: [Option<(Process, [u64; 3])>; CAPACITIES.threads as usize] =
    [None; CAPACITIES.threads as usize];

/// For `process-faults` the software step that [`STEP`] has asked for, once it is armed with
/// `MDSCR_EL1` as it was; and the bits of the slots whose thread entered after its end.
static mut FAULTING: (Option<Option<u64>>, u64) = (None, 0);

/// What `process-end` has seen of a kill.
static mut KILLED: Kill = Kill::NONE;

/// The faults that the image `vm` takes for its program.
static mut FAULTS: Faults = Faults::NONE;

/// The release that the image `vm` holds up.
static mut HELD_UP: Release = Release {
    chosen: false,
    interrupts: [0; 2],
};

/// The record of the entries of the image `budget-schedule`, none in the others.
static mut PERIODS: Option<Periods> = None;

/// A release of a region that the image `vm` holds up at its first entry, with the
/// number of the interrupts so far at the first and at the last of its entries. It
/// enters the core once for each of its steps, by the same `SVC` again.
struct Release {
    /// Whether the next entry is the first.
    chosen: bool,
    /// The two numbers.
    interrupts: [u64; 2],
}

impl Release {
    /// Notes an entry. The first holds the CPU for twice the budget of the thread of
    /// the root in a period, with every exception masked, so that the thread cannot
    /// make the second within its budget: the header of the image `vm` says why the
    /// timer interrupts the release then.
    fn enter(&mut self) {
        self.interrupts[1] = transition::interrupts();
        if core::mem::take(&mut self.chosen) {
            self.interrupts[0] = self.interrupts[1];
            let (start, held) = (cpu::virtual_counter(), 2 * CONTROL_CAP);
            let ticks = held * cpu::counter_frequency() / 1_000_000;
            while cpu::virtual_counter() - start < ticks {}
        }
    }
}

/// The entries of a `kill` that a child of the image `process-end` makes, and the words that
/// its targets have marked. The same `SVC` comes again for each step, so the image reads each
/// word before the core makes the next one.
///
/// At the second entry the threads of a higher class are to have their turn before the next
/// step: the image gives the core no step, and the thread makes the `SVC` again, until a timer
/// interrupt of another thread and a new period have come. With `each` it does so before every
/// step but the first, until the root has read both the state and the fault of a process. It
/// holds the CPU up to the deadline of the dispatch each time, so that the return chooses a
/// thread anew.
struct Kill {
    /// The words, each with its thread slot, its address in the direct map and its value at the
    /// first step, or for `busy` at the second entry, 0 before that.
    marks: [Option<(usize, *const u64, u64)>; 3],
    busy: bool,
    each: bool,
    /// The bits of the words that have changed since then, and of those that are 0 by now.
    changed: u64,
    zero: u64,
    /// The steps, the period of the second entry, and the thread slot that kills.
    steps: u64,
    period: Option<u64>,
    killer: usize,
    /// Whether since the last step another thread has entered by an interrupt, and the bits of
    /// the selectors with which the root has made a `query`.
    turned: bool,
    queries: u64,
    /// The time of the last interrupt and the deadline for which the timer was set.
    interrupt: [u64; 2],
}

impl Kill {
    const NONE: Kill = Kill {
        marks: [None; 3],
        busy: false,
        each: false,
        changed: 0,
        zero: 0,
        steps: 0,
        period: None,
        killer: usize::MAX,
        turned: false,
        queries: 0,
        interrupt: [0; 2],
    };

    /// Notes an entry of the kill in the period `period`, and tells whether the core gets it.
    fn enter(&mut self, period: u64) -> bool {
        for (at, mark) in self.marks.iter_mut().enumerate() {
            let (Some((_, word, value)), bit) = (mark, 1 << at) else {
                continue;
            };
            if self.zero & bit != 0 {
                continue;
            }
            // SAFETY: [`mark`] gave the address, of an aligned word of a page of the target in
            // the direct map. Only the plans of the core and the target write it, and neither
            // runs now. The page is the target's until the core has written 0 there, in a
            // step after which this kill enters again, and the word is not read after that.
            let now = unsafe { word.read_volatile() };
            match (*value, now) {
                (0, _) if self.busy && self.steps == 0 => {}
                (0, _) => *value = now,
                (_, 0) => self.zero |= bit,
                (value, _) => self.changed |= u64::from(value != now) << at,
            }
        }
        let open = match self.steps {
            0 => true,
            _ if self.each => self.queries == 3,
            1 => *self.period.get_or_insert(period) != period && self.turned,
            _ => true,
        };
        if open {
            (self.steps, self.turned, self.queries) = (self.steps + 1, false, 0);
        }
        open
    }
}

/// The address in the direct map of the word at `address` of the process whose tables the CPU
/// has loaded, or none for an address at which EL0 may not read one.
fn mark(address: u64) -> Option<*const u64> {
    let found: u64;
    // SAFETY: the instruction translates as a read at EL0 would, and writes `PAR_EL1`, which
    // nothing else uses, without an abort. `ISB` makes the result visible. The asm touches
    // no memory, the stack or the flags.
    unsafe {
        asm!("at s1e0r, {}", "isb", "mrs {}, par_el1", in(reg) address, out(reg) found,
            options(nomem, nostack, preserves_flags))
    };
    let page = PhysRange::new(found & 0xffff_ffff_f000, 0x1000).ok();
    let page = page.filter(|_| found & 1 == 0 && address.is_multiple_of(8));
    let start = direct_address(page?)? + address % 0x1000;
    Some(ptr::with_exposed_provenance(start as usize))
}

// The entry of the image, the cold entry.
global_asm!(
    r#"
    .section .text.krepi_test, "ax"
    .global krepi_test_entry
    .type krepi_test_entry, %function
krepi_test_entry:
    b _start
    .size krepi_test_entry, . - krepi_test_entry
    "#
);

/// The slice of `count` items of `T` at the start of the zeroed pages `range`,
/// formed through the direct map, as the default image forms the pools of the
/// table.
///
/// # Panics
///
/// Panics with `object storage rejected` when the items do not fit the range
/// or the range has no address in the direct map.
fn slots<T>(range: PhysRange, count: u32) -> &'static mut [T] {
    let count = count as usize;
    let fits = (count * size_of::<T>()) as u64 <= range.size();
    let Some(address) = direct_address(range).filter(|_| fits) else {
        panic!("object storage rejected")
    };
    // SAFETY: the pages of `range` are those of one allocation that the boot
    // wiring carved, held by the page ownership table, zeroed and mapped
    // `ReadWrite` by the direct map at `address`, which is aligned to 4 KiB;
    // the items fit them, nothing else references them and the image forms
    // this slice once. Zero bytes are a valid slot, free at generation 0, and a
    // valid entry of a capability table, both of the C layout. The pages belong
    // to no allocation of the Rust program, so the pointer needs the provenance
    // of none.
    unsafe { slice::from_raw_parts_mut(ptr::with_exposed_provenance_mut(address as usize), count) }
}

/// The kernel root, in its static, of the object table, the capability tables and
/// the region tables on the storage `carved`, the ASIDs `asids`, the table pool on
/// `table_pool`, the limits of loading of `carved` and the most committed pages of a
/// process by its configuration, the page pool `pages` and the statics of the tables
/// that it borrows. Not inlined, so that none of these values is in the frame of
/// [`kernel_main`].
///
/// # Panics
///
/// Panics as [`slots`], `root::region_rows` and `object_table::stop` do.
#[inline(never)]
fn kernel_root(
    asids: Asids,
    carved: &Carved,
    table_pool: PhysRange,
    pages: Pool<'static>,
) -> &'static mut KernelRoot<'static> {
    let (record, capacities) = (CAPACITIES, carved.capacities);
    let [
        processes,
        threads,
        endpoints,
        notifications,
        grants,
        tables,
        rows,
        ..,
    ] = carved.ranges;
    let entries = record.processes * record.capability_slots;
    let entries = slots::<CapabilityEntry>(tables, entries);
    let count = record.processes * record.vm_regions;
    // SAFETY: `el0::boot_with` turned the MMU on with the direct map and carved the
    // object storage, zeroed. Nothing else uses the pages of the region tables, and
    // the image calls this function once.
    let rows = unsafe { root::region_rows(rows, count) };
    let Ok(tables) = Tables::new(capacities, entries) else {
        panic!("object storage rejected")
    };
    let storage = Storage {
        processes: slots::<ProcessSlot>(processes, record.processes),
        threads: slots::<ObjectSlot>(threads, record.threads),
        endpoints: slots::<ObjectSlot>(endpoints, record.endpoints),
        notifications: slots::<ObjectSlot>(notifications, record.notifications),
        device_grants: slots::<ObjectSlot>(grants, record.device_grants),
        capability_tables: entries,
    };
    let objects = ObjectTable::new(capacities, FIRST_POOL, storage)
        .unwrap_or_else(|error| object_table::stop(error));
    let (root, slots, calls) = (&raw mut ROOT, &raw mut SLOTS, &raw mut CALLS);
    // SAFETY: only the boot CPU runs and the image calls this function once, so
    // these are the only references to the three statics; the kernel root keeps
    // the two of its tables.
    let (root, slots, calls) = unsafe { (&mut *root, &mut *slots, &mut *calls) };
    let (pool, limits) = (root::table_pool(table_pool), carved.limits);
    let (regions, cap) = (record.vm_regions, carved.config.vm_page_cap());
    match root.write(KernelRoot::new(
        objects, capacities, FIRST_POOL, tables, asids, pool, limits, pages, rows, regions, cap,
        slots, calls,
    )) {
        Ok(root) => root,
        Err(error) => object_table::stop(*error),
    }
}

/// The Rust entry of the image, which `_start` calls once on CPU 0.
#[unsafe(no_mangle)]
extern "C" fn kernel_main() -> ! {
    let image = env!("CARGO_BIN_NAME");
    boot_root(el0::boot_with::<1>(image, &BUNDLE.0, &CAPACITIES))
}

/// Whether the image is `vm`, which alone fills the page pool with [`PATTERN`] and has
/// the operations, the faults and the release of [`serve_memory`].
fn is_vm() -> bool {
    env!("CARGO_BIN_NAME") == "vm"
}

/// Fills the free pages that `root::page_pool` is about to carve for the frames of the
/// page pool with [`PATTERN`]: those that the page ownership table of `boot` would give
/// for the first allocation of the VM part. Their range.
///
/// # Panics
///
/// Panics as `root::stop_ownership` does with the error of the table, and with
/// `page pool unmapped` when the direct map lacks the pages.
fn fill_pool(boot: &Boot<1>) -> PhysRange {
    let [frames, _] = boot.carved.config.allocations();
    let low = Placement {
        direction: Direction::Low,
        window: None,
    };
    let choice = (boot.wired.ownership).choose(frames.owner, frames.pages, 1, low);
    let choice = choice.unwrap_or_else(|error| root::stop_ownership(error));
    let range = choice.range();
    let Some(address) = direct_address(range) else {
        panic!("page pool unmapped")
    };
    let start = ptr::with_exposed_provenance_mut::<u8>(address as usize);
    // SAFETY: the pages are free in the page ownership table, so nobody holds them and
    // nothing refers to them; the direct map maps them `ReadWrite` at `address`. They
    // belong to no allocation of the Rust program, so the pointer needs the provenance
    // of none.
    unsafe { ptr::write_bytes(start, PATTERN, range.size() as usize) };
    range
}

/// Builds the per-CPU record, carves the page pool, builds the kernel root,
/// boots the root and enters it. The image `vm` fills the frames of the pool with a
/// pattern first, so there the kernel has written each 0 that the program reads in
/// its memory; the other images do not.
///
/// Not inlined, so that its frame is not that of [`kernel_main`], from which
/// the deepest path of the boot stack goes through the boot wiring of memory.
#[inline(never)]
fn boot_root(mut boot: Boot<1>) -> ! {
    let (frequency, epoch) = (cpu::counter_frequency(), cpu::virtual_counter());
    // SAFETY: only the boot CPU runs, and nothing has read the static yet.
    unsafe { EPOCH = epoch };
    // SAFETY: the image calls it once, on CPU 0, the only CPU that runs, before
    // any call of `enter_masked` and with every exception masked; nothing else
    // uses the statics of the record or its init stack.
    if let Err(error) = unsafe { percpu::install(BUDGETS, frequency, epoch, SCHEDULING) } {
        stop_install(error)
    }
    if env!("CARGO_BIN_NAME") == "budget-schedule" {
        let ticks = |microseconds| microseconds * frequency / 1_000_000;
        let [period, slice] = [REPLENISH_PERIOD, TIME_SLICE].map(ticks);
        let caps = [CONTROL_CAP, INTERACTIVE_CAP, BACKGROUND_CAP].map(ticks);
        // SAFETY: only the boot CPU runs, and nothing has read the static yet.
        unsafe { PERIODS = Some(Periods::new([epoch, period, slice], caps)) };
    }
    let filled = is_vm().then(|| fill_pool(&boot));
    let (config, processes) = (&boot.carved.config, CAPACITIES.processes);
    // SAFETY: the image calls it once, on CPU 0, after `el0::boot_with` turned
    // the MMU on with the direct map and carved the table pool and the private
    // allocation; nothing else uses the free pages of the table.
    let (pages, frames) = unsafe { root::page_pool(&mut boot.wired, config, processes) };
    assert!(
        filled.is_none_or(|filled| filled == frames),
        "page pool not filled"
    );
    let kernel = kernel_root(boot.asids, &boot.carved, boot.table_pool, pages);
    // SAFETY: the zeroed static is an empty buffer and audit counters of 0, as
    // the module `creation` states for the layout of `Buffers`; the image calls
    // this function once, and it forms the only reference.
    let buffers = unsafe { &mut *(&raw mut BUFFERS).cast::<Buffers>() };
    let parts = root::Parts {
        wired: &boot.wired,
        directory: &boot.directory,
        plan: &boot.plan,
        config: &boot.carved.config,
        bundle: boot.bundle,
        storage: [boot.table_pool, boot.private[0]],
    };
    let published = |start, pages| {
        uart::print(format_args!(
            "CASXI_PUBLISH start={start:#018x} pages={pages}\n"
        ))
    };
    // SAFETY: the image calls it once, on CPU 0, after `el0::boot_with` turned the
    // MMU on with the direct map, with every exception masked since the cold
    // entry; `parts` is what that boot gave, of its one bundle, whose table pool
    // and private allocation nothing else uses, and the kernel root has the
    // table pool of the same range.
    let process = unsafe { root::boot(kernel, buffers, &parts, published) };
    let Some(first) = kernel.first_return(process, el0::CPU) else {
        panic!("no first return of the root")
    };
    let ttbr0 = first.ttbr0;
    uart::print(format_args!(
        "CASXI_EL0 entry={:#018x} stack={ROOT_STACK_TOP:#018x} asid={}\n",
        boot.plan.entry(),
        ttbr0 >> 48
    ));
    // SAFETY: only the boot CPU runs, and nothing has read the static yet.
    unsafe { STARTED = Some((process, ttbr0)) };
    irq::init();
    // SAFETY: the image calls it once, on CPU 0, the only CPU that runs, with
    // every exception masked since the cold entry; `root::boot` gave the process
    // its end and admitted its thread, and nothing has admitted another;
    // `irq::init` ran above and `el0::boot_with` wrote the EL0 controls. The
    // bundle is the static `BUNDLE`, whose section nothing writes. The slot tables
    // of the kernel root are the static `SLOTS`. The boot wiring of memory turned
    // the MMU on with the lower kernel set of `boot.wired`, which maps the image
    // with the bundle at its physical addresses, and with the direct map, which maps
    // both pools `ReadWrite`. The kernel root was built from `boot.table_pool` and from
    // the pool of `root::page_pool` on `frames`; both ranges were zeroed when they were
    // carved. Only the plans of `root::boot` and the core, by the segments that it
    // lent, have written the table pool, whose references to its segments ended with
    // it, and nothing has formed a reference to `frames`. Nothing uses the frames of
    // this stack after the call.
    unsafe {
        let pools = [boot.table_pool, frames];
        transition::first_return(kernel, buffers, boot.bundle, &boot.wired, pools, process)
    }
}

/// The check of the kernel root between two transitions: that a first
/// return would still get the value `ttbr0` of `TTBR0_EL1`, which the core gives
/// only for a live process without a creation in progress.
fn state(kernel: &mut KernelRoot<'static>, process: Process, ttbr0: u64) -> bool {
    let first = kernel.first_return(process, el0::CPU);
    first.is_some_and(|first| first.ttbr0 == ttbr0)
}

/// Writes the self-check of the depth of the boot stack, the last of a program.
fn check_stack() {
    let depth = stack_depth();
    common::check("stack-depth", &[depth != 0, depth <= STACK_LIMIT]);
}

/// The Rust entry of an exception from EL0, which `__el0_entry` calls after it
/// saved the registers of the current thread: the board crate executes it,
/// but for a call of the harness, which [`serve`] takes.
#[unsafe(no_mangle)]
extern "C" fn el0_dispatch(vector: u64, esr: u64, far: u64) -> ! {
    // SAFETY: `__el0_entry` calls this function with the three arguments of the
    // entry and with every exception masked.
    unsafe {
        transition::exception(vector, esr, far, |kernel, cpu| {
            serve(kernel, cpu, vector, esr, far)
        })
    }
}

/// Serves the entry from EL0 at `vector` with `esr` and `far` when it is a call of the
/// harness, whose registers are in the saved context of the current thread in
/// `kernel`, or one of [`serve_memory`], [`serve_faults`] or [`serve_kills`] for its image,
/// and tells whether it was one: then the image has handled the entry, and the core gets every
/// other. For [`STATE`] it checks `kernel` as the last transition left it, and for
/// [`COUNTS`] it gives the use of the pools. The fault that ends the program `dispatch`
/// gets the last self-check here and its halt from the core. Any other fault of a root and
/// a panic of any program, `BRK #0`, fail the case, by a self-check with the bit of the slot.
///
/// At each entry it first checks that a nested lend of the record of the CPU gives none
/// and that `TTBR0_EL1` is that of the process of the current thread, and panics
/// otherwise. The image `budget-schedule` also records each entry, interrupts too.
///
/// The context is that of the thread that entered, the current thread of the CPU
/// `cpu`, which `dispatch::running` gives.
fn serve(kernel: &mut KernelRoot<'static>, cpu: &Cpu<'_>, vector: u64, esr: u64, far: u64) -> bool {
    // SAFETY: only the boot CPU runs, and `boot_root` wrote the static before
    // the first entry from EL0.
    let Some((process, ttbr0)) = (unsafe { STARTED }) else {
        return false;
    };
    let now = cpu::virtual_counter();
    let (exception, cause) = classify(vector, esr).unzip();
    let svc = u64::from(exception == Some(Exception::Svc));
    let Some(current) = dispatch::running(kernel, cpu) else {
        return false;
    };
    let (running, thread) = (current.process, current.thread as usize);
    let root = running == process;
    let asked = current.context.x[8];
    let nested = percpu::enter_masked(|_| ());
    assert!(nested.is_none(), "nested lend of the CPU record");
    let (loaded, deadline): (u64, u64);
    // SAFETY: EL1 reads two registers of its own; the reads touch no memory, the stack or
    // the flags. The second holds the deadline of the dispatch, which the board set.
    unsafe {
        asm!("mrs {}, ttbr0_el1", "mrs {}, cntv_cval_el0", out(reg) loaded, out(reg) deadline,
            options(nomem, nostack, preserves_flags))
    };
    let own = state(kernel, running, loaded);
    assert!(own, "TTBR0_EL1 of another process");
    let periods = &raw mut PERIODS;
    // SAFETY: only the boot CPU runs, with every exception masked in the kernel, and
    // after the boot only this function, which none of its callees calls, uses it.
    let mut periods = unsafe { &mut *periods }.as_mut();
    // The thread of the root has the last slot, the control reserve, and those of its
    // children have the first ones.
    let number = (thread + 1) % CAPACITIES.threads as usize;
    let interrupt = exception == Some(Exception::Irq);
    let last = periods.as_mut().map_or([0; 2], |periods| {
        periods.enter(number, interrupt, now, deadline)
    });
    let seen = &raw mut SEEN;
    // SAFETY: as for `PERIODS`.
    let seen = unsafe { &mut *seen };
    let own = seen[thread].filter(|own| own.0 == running);
    let own = seen[thread].insert(own.unwrap_or((running, [0; 3])));
    let [calls, all, last_one] = &mut own.1;
    (*calls, *all) = (*calls + svc, *all + 1);
    let calls = *calls;
    // At an entry of a child this `state` adds the CPU to the root's address space, so it
    // runs only when asked.
    let failed = u64::from(svc == 1 && asked == STATE && !state(kernel, process, ttbr0));
    let breakpoint = (exception == Some(Exception::Breakpoint)).then_some(esr & 0xffff);
    let ends = root && breakpoint == Some(LAST_FAULT);
    if ends {
        check_stack();
    }
    // The counts walk every capability, so they are taken only when asked too.
    let counts = (svc == 1 && asked == COUNTS).then(|| dispatch::counts(kernel));
    let Some(current) = dispatch::running(kernel, cpu) else {
        return false;
    };
    if is_vm() && serve_memory(current.context, vector, esr, far) {
        return true;
    }
    let (own, bit) = ((*all, last_one), 1 << (thread % 64));
    let is_end = env!("CARGO_BIN_NAME") == "process-end";
    let faults = is_end || env!("CARGO_BIN_NAME") == "process-faults";
    if faults && serve_faults(current.context, own, (bit, root), vector, esr, far) {
        return true;
    }
    let entry = (svc == 1, interrupt, [now, deadline]);
    if is_end && serve_kills(current.context, seen, (thread, root), entry) {
        return true;
    }
    if breakpoint == Some(0) || root && !ends && cause.flatten().is_some() {
        el0::report("program-fault", bit);
    }
    let x = &mut current.context.x;
    let mut bytes = [0; 16];
    match el0::call(vector, esr, x, &mut bytes) {
        Some(Call::Check(name, mask)) => el0::report(name, mask),
        Some(Call::Finish) => {
            if let Some(periods) = periods {
                let (exhausted, reserve) = periods.checks();
                common::check("exhausted", &exhausted);
                common::check("control-reserve", &reserve);
            }
            check_stack();
            common::finish()
        }
        Some(Call::Other) => {
            let results = match (x[8], periods) {
                (STATE, _) => [failed, calls],
                (COUNTS, _) => {
                    // At most 16384 capabilities and 256 objects of a kind fit their bits.
                    let [a, b, c, d, pages, capabilities, asids] = counts.unwrap_or_default();
                    x[2] = pages | capabilities << 32 | asids << 48;
                    [0, a | b << 16 | c << 32 | d << 48]
                }
                (LAST, Some(_)) if x[0] == 0 => last,
                (LAST, Some(_)) => [seen[x[0] as usize - 1].map_or(0, |of| of.1[0]), 0],
                (WATCH, Some(periods)) => periods.watch(x[0] != 0, number),
                _ => return false,
            };
            [x[0], x[1]] = results;
        }
        None => return false,
    }
    true
}

/// Serves what the image `vm` has beside the others, for the entry at `vector` with
/// `esr` and `far` of the thread with the saved context `context`, and tells whether
/// it was that.
///
/// It takes one user fault for each [`ARM`], only of the four kinds of [`Faults`]: the
/// thread goes on after the access, or for a fetch at the return address in `x30`, and
/// [`FAULT`] gives the cause and the address. Every other fault, and one that is not
/// armed, goes to the core, which halts. An entry of `release` goes to the core as
/// well, and the release that [`HOLD`] chose is noted first by [`Release::enter`].
fn serve_memory(context: &mut Context, vector: u64, esr: u64, far: u64) -> bool {
    let (faults, release) = (&raw mut FAULTS, &raw mut HELD_UP);
    // SAFETY: only the boot CPU runs, with every exception masked in the kernel, and
    // only this function, which none of its callees calls, uses the two statics.
    let (faults, release) = unsafe { (&mut *faults, &mut *release) };
    if let Some(next) = faults.take(vector, esr, far, context.elr, context.x[30]) {
        context.elr = next;
        return true;
    }
    let x = &mut context.x;
    let Some(Call::Other) = el0::call(vector, esr, x, &mut [0; 16]) else {
        return false;
    };
    let results = match x[8] {
        ARM => {
            faults.arm();
            [0; 2]
        }
        FAULT => faults.read(),
        HOLD => {
            release.chosen = true;
            [0; 2]
        }
        HELD => {
            let [first, last] = release.interrupts;
            [last - first, transition::interrupts() - first]
        }
        RELEASE => {
            release.enter();
            return false;
        }
        _ => return false,
    };
    [x[0], x[1]] = results;
    true
}

/// Serves what the image `process-faults` has beside the others, of which `process-end` uses
/// [`DEPTH`] alone, and writes the record of each user fault, which the core then gets. Of the
/// thread it takes the numbers of its entries so far and at the end of its process, the bit of
/// its slot and whether it is the root's.
fn serve_faults(
    context: &mut Context,
    (all, last): (u64, &mut u64),
    (bit, root): (u64, bool),
    vector: u64,
    esr: u64,
    far: u64,
) -> bool {
    let faulting = &raw mut FAULTING;
    // SAFETY: as in `serve_memory`.
    let (step, late) = unsafe { &mut *faulting };
    if *last != 0 {
        *late |= bit;
    }
    let (exception, cause) = classify(vector, esr).unzip();
    // The image does not see which thread a return is for, so the program asks before a call
    // that blocks, when one other thread is ready. An interrupt comes before the step.
    match *step {
        Some(None) if exception == Some(Exception::Svc) => *step = Some(Some(entries::arm_step())),
        Some(Some(controls)) if exception != Some(Exception::Irq) => {
            entries::disarm_step(controls);
            *step = None;
            // The call of the root has not blocked, and it takes the step itself.
            if root && esr >> 26 & 0x3f == 0x32 {
                return true;
            }
        }
        _ => {}
    }
    if cause.flatten().is_some() {
        entries::record(vector, esr, context.elr, far);
        *last = all;
    }
    let x = &mut context.x;
    let Some(Call::Other) = el0::call(vector, esr, x, &mut [0; 16]) else {
        return false;
    };
    match x[8] {
        STEP => *step = Some(None),
        SPOIL => (*last, context.sp) = (all, context.sp | 8),
        WORD => [x[0], x[1]] = entries::sentinel(),
        DEPTH => {
            el0::report("ended-threads", *late);
            check_stack();
        }
        // The exit that the core refuses does not end the process.
        EXIT if x[0] >> 32 == 0 => {
            *last = all;
            return false;
        }
        _ => return false,
    }
    true
}

/// Serves what the image `process-end` has beside [`serve_faults`], and notes each entry, a call
/// or an interrupt at a time with the deadline of the timer, for the record of a [`Kill`]. An
/// entry of that kill which gets no step goes back to its `SVC`. From its second entry on, by when
/// the first target has ended, an entry of that one counts for `ended-threads`.
///
/// [`SETTLED`] writes the record `CASXI_SETTLE` with `x0` to `x2`.
fn serve_kills(
    context: &mut Context,
    seen: &mut [Option<(Process, [u64; 3])>; CAPACITIES.threads as usize],
    (thread, root): (usize, bool),
    (call, interrupt, [now, deadline]): (bool, bool, [u64; 2]),
) -> bool {
    let (kill, epoch) = (&raw mut KILLED, &raw const EPOCH);
    // SAFETY: as in `serve_memory`; the boot has written the second static.
    let (kill, epoch) = unsafe { (&mut *kill, *epoch) };
    let x = &mut context.x;
    if interrupt {
        kill.interrupt = [now, deadline];
    }
    if call && !root && x[8] == KILL {
        kill.killer = thread;
        let period = REPLENISH_PERIOD * cpu::counter_frequency() / 1_000_000;
        let open = kill.enter((now - epoch) / period);
        let first = kill.marks[0].and_then(|(of, ..)| seen[of].as_mut());
        if let (Some((_, [_, all, last])), true) = (first, kill.period.is_some()) {
            *last = *all;
        }
        // The core makes the second step past the deadline too, so that its own return has to
        // choose a thread anew.
        if !open || kill.steps == 2 {
            while cpu::virtual_counter() < deadline {}
        }
        if !open {
            context.elr -= 4;
        }
        return !open;
    }
    kill.turned |= interrupt && thread != kill.killer;
    if !call {
        return false;
    }
    if root && x[8] == QUERY {
        kill.queries |= 1 << (x[1] & 1);
    }
    match x[8] {
        HOLD => {
            let interrupt = kill.interrupt;
            *kill = Kill {
                each: x[0] != 0,
                busy: x[1] != 0,
                interrupt,
                ..Kill::NONE
            };
        }
        MARK => {
            let free = kill.marks.iter_mut().find(|mark| mark.is_none());
            let found = free.zip(mark(x[0]));
            x[0] = u64::from(found.is_none());
            if let Some((free, word)) = found {
                *free = Some((thread, word, 0));
            }
        }
        HELD => {
            let of = |(thread, ..): (usize, *const u64, u64)| Some((thread, seen[thread]?));
            let marks = kill.marks.iter().flatten();
            let entries = marks
                .clone()
                .filter_map(|mark| of(*mark))
                .map(|of| of.1.1[1]);
            let all = (1 << marks.count()) - 1;
            let [time, set] = kill.interrupt;
            let (calls, slots) = match kill.marks[0].and_then(of) {
                Some((thread, (process, [calls, ..]))) => {
                    (calls, thread as u64 | (process.parts().1 as u64) << 32)
                }
                None => (0, 0),
            };
            let flags = u64::from(kill.changed != 0) | u64::from(kill.zero != all) << 1;
            let time = if set == x[0] { time } else { 0 };
            x[..6].copy_from_slice(&[flags, kill.steps, entries.sum(), calls, slots, time]);
        }
        SETTLED => uart::print(format_args!(
            "CASXI_SETTLE waits={} alone={} together={}\n",
            x[0], x[1], x[2]
        )),
        _ => return false,
    }
    true
}

/// The exception dispatch of the image: every exception at EL1 is reported and
/// halts, as in the default image, and fails the case.
#[unsafe(no_mangle)]
extern "C" fn exception_dispatch(frame: &mut Frame) {
    uart::report_fatal(frame)
}
