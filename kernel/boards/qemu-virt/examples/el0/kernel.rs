//! The kernel of the test images whose root the core dispatches, `root-boot`,
//! whose header describes it, `dispatch` and `creation`: only they declare this
//! module, from this file. Each boots the root program that has its name, on its
//! capacity record `CAPACITIES`.
//!
//! Feature: krepi.kernel.root

use core::arch::global_asm;
use core::mem::MaybeUninit;
use core::sync::atomic::{AtomicU64, Ordering};
use core::{ptr, slice};

use crate::el0::{self, Aligned, Boot, Call};
use crate::stack::stack_depth;
use crate::{CAPACITIES, common};
use krepi_arch::exception::Frame;
use krepi_arch::{cpu, percpu};
use krepi_kernel::address_space::{Asids, Directory, Exception, ROOT_STACK_TOP, classify};
use krepi_kernel::capabilities::Tables;
use krepi_kernel::creation::{Buffers, Process};
use krepi_kernel::dispatch::{self, Cpu};
use krepi_kernel::objects::{
    CapabilityEntry, ObjectError, ObjectSlot, ObjectTable, ProcessSlot, Storage,
};
use krepi_kernel::page_tables::{PhysRange, direct_address};
use krepi_kernel::vm::Pool;
use krepi_kernel::{CallTables, KernelRoot, SlotTables};
use krepi_qemu_virt::object_table::{self, Carved, FIRST_POOL};
use krepi_qemu_virt::{BUDGETS, SCHEDULING, irq, root, stop_install, transition, uart};

/// The deepest use of the stack that the self-check admits: 48 KiB of its
/// 64 KiB.
const STACK_LIMIT: u64 = 48 * 1024;

/// The diagnostic operation that gives in `x0` 0 if [`state`] holds, and else 1,
/// and in `x1` the number of the entries by an `SVC` so far.
const STATE: u64 = 0x800e;

/// The diagnostic operation that gives in `x1` the numbers of the allocated slots
/// of the pools of processes, threads, endpoints and notifications, each in 16
/// bits, from bit 0 on, and 0 in `x0`.
const COUNTS: u64 = 0x800f;

/// The immediate of the `BRK` with which the program `dispatch` ends.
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

/// The directory of the boot bundle, which [`boot_root`] writes before that
/// return and every later transition reads.
static mut DIRECTORY: Option<Directory<'static>> = None;

/// The number of the entries from EL0 by an `SVC`.
static ENTRIES: AtomicU64 = AtomicU64::new(0);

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

/// The kernel root, in its static, of the object table and the capability
/// tables on the storage `carved`, the ASIDs `asids`, the table pool on
/// `table_pool`, the limits of loading of `carved`, the page pool `pages` and
/// the statics of the tables that it borrows. Not inlined, so that none of these
/// values is in the frame of [`kernel_main`].
///
/// # Panics
///
/// Panics as [`slots`] and `object_table::stop` do.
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
        ..,
    ] = carved.ranges;
    let entries = record.processes * record.capability_slots;
    let entries = slots::<CapabilityEntry>(tables, entries);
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
    match root.write(KernelRoot::new(
        objects, capacities, FIRST_POOL, tables, asids, pool, limits, pages, slots, calls,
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

/// Builds the per-CPU record, carves the page pool, builds the kernel root,
/// boots the root and enters it.
/// Not inlined, so that its frame is not that of [`kernel_main`], from which
/// the deepest path of the boot stack goes through the boot wiring of memory.
#[inline(never)]
fn boot_root(mut boot: Boot<1>) -> ! {
    let (frequency, epoch) = (cpu::counter_frequency(), cpu::virtual_counter());
    // SAFETY: the image calls it once, on CPU 0, the only CPU that runs, before
    // any call of `enter_masked` and with every exception masked; nothing else
    // uses the statics of the record or its init stack.
    if let Err(error) = unsafe { percpu::install(BUDGETS, frequency, epoch, SCHEDULING) } {
        stop_install(error)
    }
    let (config, processes) = (&boot.carved.config, CAPACITIES.processes);
    // SAFETY: the image calls it once, on CPU 0, after `el0::boot_with` turned
    // the MMU on with the direct map and carved the table pool and the private
    // allocation; nothing else uses the free pages of the table.
    let pages = unsafe { root::page_pool(&mut boot.wired, config, processes) };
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
    let directory = &raw mut DIRECTORY;
    // SAFETY: only the boot CPU runs, and nothing has read either static yet;
    // no other code names the directory, so every later reference to it derives
    // from this one, through which it is written once, before any of them.
    let directory = unsafe {
        STARTED = Some((process, ttbr0));
        &mut *directory
    };
    let directory = directory.insert(boot.directory);
    irq::init();
    // SAFETY: the image calls it once, on CPU 0, the only CPU that runs, with
    // every exception masked since the cold entry; `root::boot` gave the process
    // its end and admitted its thread, and nothing has admitted another;
    // `irq::init` ran above and `el0::boot_with` wrote the EL0 controls. The
    // directory is that of the bundle of `boot.wired`. The slot tables of the
    // kernel root are the static `SLOTS`. The boot wiring of memory turned the
    // MMU on with the lower kernel set of `boot.wired` and with the direct map,
    // in which `root::boot` wrote the table pool, the range of the last argument
    // but one. Only the plans of that boot have written it, whose references to
    // its segments ended with it.
    unsafe {
        transition::first_return(
            kernel,
            buffers,
            directory,
            &boot.wired,
            boot.table_pool,
            process,
        )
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
            serve(kernel, cpu, vector, esr)
        })
    }
}

/// Serves the entry from EL0 at `vector` with `esr` when it is a call of the
/// harness, whose registers are in the saved context of the current thread in
/// `kernel`, and tells whether it was one. For [`STATE`] it checks `kernel` as the
/// last transition left it, and for [`COUNTS`] it gives the use of the
/// pools. The fault that ends the program `dispatch` gets the last self-check here
/// and its halt from the core.
///
/// The context is that of the thread that entered, the current thread of the CPU
/// `cpu`, which `dispatch::running` gives.
fn serve(kernel: &mut KernelRoot<'static>, cpu: &Cpu<'_>, vector: u64, esr: u64) -> bool {
    // SAFETY: only the boot CPU runs, and `boot_root` wrote the static before
    // the first entry from EL0.
    let Some((process, ttbr0)) = (unsafe { STARTED }) else {
        return false;
    };
    let exception = classify(vector, esr).map(|(exception, _)| exception);
    let svc = u64::from(exception == Some(Exception::Svc));
    let entries = ENTRIES.fetch_add(svc, Ordering::Relaxed) + svc;
    // `state` adds the CPU to the root's address space, so it runs only when asked.
    let asks = dispatch::running(kernel, cpu).is_some_and(|current| current.context.x[8] == STATE);
    let failed = u64::from(svc == 1 && asks && !state(kernel, process, ttbr0));
    if exception == Some(Exception::Breakpoint) && esr & 0xffff == LAST_FAULT {
        check_stack();
    }
    // No pool has more than 256 slots, so each number fits its 16 bits.
    let counts = (dispatch::counts(kernel).into_iter().rev()).fold(0, |all, n| all << 16 | n);
    let Some(current) = dispatch::running(kernel, cpu) else {
        return false;
    };
    let x = &mut current.context.x;
    let mut bytes = [0; 16];
    match el0::call(vector, esr, x, &mut bytes) {
        Some(Call::Check(name, mask)) => el0::report(name, mask),
        Some(Call::Finish) => {
            check_stack();
            common::finish()
        }
        Some(Call::Other) if x[8] == STATE => [x[0], x[1]] = [failed, entries],
        Some(Call::Other) if x[8] == COUNTS => [x[0], x[1]] = [0, counts],
        Some(Call::Other) | None => return false,
    }
    true
}

/// The exception dispatch of the image: every exception at EL1 is reported and
/// halts, as in the default image, and fails the case.
#[unsafe(no_mangle)]
extern "C" fn exception_dispatch(frame: &mut Frame) {
    uart::report_fatal(frame)
}
