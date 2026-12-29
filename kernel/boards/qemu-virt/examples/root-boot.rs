//! The test image of the boot of the root on QEMU virt: it boots the root
//! program of the EL0 test harness from the read-only boot bundle of the
//! image and its boot information, and reports the self-checks that the
//! root makes at EL0.
//!
//! Feature: krepi.kernel.user-execution
//! Feature: krepi.kernel.root
//!
//! After its start record, written with the MMU off, the image boots as the
//! module `el0` states, with one private allocation. It installs the per-CPU
//! record and builds the object table and the capability tables on the carved
//! storage and the kernel root, which is a static of the image, as are the
//! tables that the root borrows and the write-set buffer. It boots the root
//! with the module `root` of the board crate: `creation::boot_root` and
//! `creation::acknowledge` of the core give the plans, and the board crate
//! executes them; the root has ASID 1 and `x0` 0. Before the last plan is
//! acknowledged the code of each RX segment is published, and the image
//! writes `CASXI_PUBLISH start=0x<16> pages=<n>` with the start of its
//! pages in the bundle and their number. The image then looks up the two
//! handles that the boot of the root installs, with the test composition
//! `capabilities_rig` of the core, and takes the context and the value of
//! `TTBR0_EL1` of the first return. It writes
//! `CASXI_EL0 entry=0x<16> stack=0x<16> asid=<n>` and its self-check
//! `root-capabilities`, that the handles name the root's process (bit 0) and
//! its thread (bit 1), and enters EL0 as the module `el0` composes a return,
//! through `Context::validate` and `__el0_return`. It starts no dispatch of
//! the scheduler.
//!
//! The root reports through the calls of the harness, which `el0_dispatch`
//! of the image takes: a self-check is written as `CASXI_CHECK`, and the
//! image returns to the root after the `SVC`; at the end the image writes its
//! self-check `stack-depth`, that the boot stack held at most 48 KiB, and then
//! `CASXI_RESUMED` and halts. Every other entry from EL0 is reported as an
//! exception record from the saved context, with `CASXI_HALTED`. On the
//! host the image is an empty program.

#![cfg_attr(all(target_arch = "aarch64", target_os = "none"), no_std, no_main)]

#[cfg(all(target_arch = "aarch64", target_os = "none"))]
mod common;
// The core creates the process of this image, so the functions of the module
// for a process that an image creates have no caller here.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
#[allow(dead_code)]
mod el0;
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
mod memory;
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
#[path = "common/stack.rs"]
mod stack;

#[cfg(all(target_arch = "aarch64", target_os = "none"))]
mod image {
    use core::arch::global_asm;
    use core::mem::MaybeUninit;
    use core::sync::atomic::{AtomicPtr, AtomicU64, Ordering};
    use core::{ptr, slice};

    use crate::common;
    use crate::el0::{self, Aligned, Boot, Call};
    use crate::stack::stack_depth;
    use krepi_arch::exception::Frame;
    use krepi_arch::{cpu, percpu};
    use krepi_kernel::address_space::{Asids, ROOT_STACK_TOP};
    use krepi_kernel::capabilities::Tables;
    use krepi_kernel::capabilities_rig::{self, Process};
    use krepi_kernel::context::Context;
    use krepi_kernel::creation::Buffers;
    use krepi_kernel::objects::{
        CapabilityEntry, ObjectError, ObjectSlot, ObjectTable, ProcessSlot, Storage,
    };
    use krepi_kernel::page_tables::{PhysRange, direct_address};
    use krepi_kernel::{CallTables, KernelRoot, SlotTables};
    use krepi_qemu_virt::object_table::{self, Carved, DEFAULT_CAPACITIES, FIRST_POOL};
    use krepi_qemu_virt::{BUDGETS, SCHEDULING, root, stop_install, uart};

    /// The deepest use of the stack that the self-check admits: 48 KiB of
    /// its 64 KiB.
    const STACK_LIMIT: u64 = 48 * 1024;

    /// The boot bundle that the build gives the image, that of the program
    /// `root-boot` of the harness.
    const BUNDLE_BYTES: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/root-boot.bundle"));

    /// The boot bundle, in the section `.boot_bundle`, which the link script
    /// puts after the end of the image.
    #[unsafe(link_section = ".boot_bundle")]
    #[used]
    static BUNDLE: Aligned<[u8; BUNDLE_BYTES.len()]> = Aligned(*include_bytes!(concat!(
        env!("OUT_DIR"),
        "/root-boot.bundle"
    )));

    /// The records of the slots of the kernel root, zero in every byte.
    static mut SLOTS: SlotTables = SlotTables::empty();

    /// The records of the waits and calls of the kernel root.
    static mut CALLS: CallTables = CallTables::empty();

    /// The kernel root, as the result of `KernelRoot::new`, which
    /// [`kernel_root`] writes once.
    static mut ROOT: MaybeUninit<Result<KernelRoot<'static>, ObjectError>> = MaybeUninit::uninit();

    /// The write-set buffer and the audit counters of the CPU, zeroed: an
    /// empty buffer and counters of 0, as the module `creation` states.
    static mut BUFFERS: MaybeUninit<Buffers> = MaybeUninit::zeroed();

    /// The saved context of the root's thread, in [`SLOTS`], once the first
    /// return has been composed.
    static ROOT_CONTEXT: AtomicPtr<Context> = AtomicPtr::new(ptr::null_mut());

    /// The value of `TTBR0_EL1` of the root's address space.
    static ROOT_TTBR0: AtomicU64 = AtomicU64::new(0);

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

    /// The slice of `count` items of `T` at the start of the zeroed pages
    /// `range`, formed through the direct map, as the default image forms
    /// the pools of the table.
    ///
    /// # Panics
    ///
    /// Panics with `object storage rejected` when the items do not fit the
    /// range or the range has no address in the direct map.
    fn slots<T>(range: PhysRange, count: u32) -> &'static mut [T] {
        let count = count as usize;
        let fits = (count * size_of::<T>()) as u64 <= range.size();
        let Some(address) = direct_address(range).filter(|_| fits) else {
            panic!("object storage rejected")
        };
        // SAFETY: the pages of `range` are those of one allocation that the
        // boot wiring carved, held by the page ownership table, zeroed and
        // mapped `ReadWrite` by the direct map at `address`, which is aligned
        // to 4 KiB; the items fit them, nothing else references them and the
        // image forms this slice once. Zero bytes are a valid slot, free at
        // generation 0, and a valid entry of a capability table, both of the C
        // layout. The pages belong to no allocation of the Rust program, so
        // the pointer needs the provenance of none.
        unsafe {
            slice::from_raw_parts_mut(ptr::with_exposed_provenance_mut(address as usize), count)
        }
    }

    /// The kernel root, in its static, of the object table and the capability
    /// tables on the storage `carved`, the ASIDs `asids`, the table pool on
    /// `table_pool`, the limits of loading of `carved` and the statics of the
    /// tables that it borrows. Not inlined, so that none of these values is in
    /// the frame of [`kernel_main`].
    ///
    /// # Panics
    ///
    /// Panics as [`slots`] and `object_table::stop` do.
    #[inline(never)]
    fn kernel_root(
        asids: Asids,
        carved: &Carved,
        table_pool: PhysRange,
    ) -> &'static mut KernelRoot<'static> {
        let (record, capacities) = (DEFAULT_CAPACITIES, carved.capacities);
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
        // SAFETY: only the boot CPU runs and the image calls this function
        // once, so these are the only references to the three statics; the
        // kernel root keeps the two of its tables.
        let (root, slots, calls) = unsafe { (&mut *root, &mut *slots, &mut *calls) };
        let (pool, limits) = (root::table_pool(table_pool), carved.limits);
        match root.write(KernelRoot::new(
            objects, capacities, FIRST_POOL, tables, asids, pool, limits, slots, calls,
        )) {
            Ok(root) => root,
            Err(error) => object_table::stop(*error),
        }
    }

    /// The Rust entry of the image, which `_start` calls once on CPU 0.
    #[unsafe(no_mangle)]
    extern "C" fn kernel_main() -> ! {
        boot_root(el0::boot::<1>("root-boot", &BUNDLE.0))
    }

    /// Builds the per-CPU record and the kernel root, boots the root and
    /// enters it. Not inlined, so that its frame is not that of
    /// [`kernel_main`], from which the deepest path of the boot stack goes
    /// through the boot wiring of memory.
    #[inline(never)]
    fn boot_root(boot: Boot<1>) -> ! {
        let (frequency, epoch) = (cpu::counter_frequency(), cpu::virtual_counter());
        // SAFETY: the image calls it once, on CPU 0, the only CPU that runs,
        // before any call of `enter_masked` and with every exception masked;
        // nothing else uses the statics of the record or its init stack.
        if let Err(error) = unsafe { percpu::install(BUDGETS, frequency, epoch, SCHEDULING) } {
            stop_install(error)
        }
        let kernel = kernel_root(boot.asids, &boot.carved, boot.table_pool);
        // SAFETY: the zeroed static is an empty buffer and audit counters of 0,
        // as the module `creation` states for the layout of `Buffers`; the
        // image calls this function once, and it forms the only reference.
        let buffers = unsafe { &mut *(&raw mut BUFFERS).cast::<Buffers>() };
        let parts = root::Parts {
            wired: &boot.wired,
            directory: &boot.directory,
            plan: &boot.plan,
            bundle: boot.bundle,
            storage: [boot.table_pool, boot.private[0]],
        };
        let published = |start, pages| {
            uart::print(format_args!(
                "CASXI_PUBLISH start={start:#018x} pages={pages}\n"
            ))
        };
        // SAFETY: the image calls it once, on CPU 0, after `el0::boot` turned
        // the MMU on with the direct map, with every exception masked since the
        // cold entry; `parts` is what that boot gave, of its one bundle, whose
        // table pool and private allocation nothing else uses, and the kernel
        // root has the table pool of the same range.
        let process = unsafe { root::boot(kernel, buffers, &parts, published) };
        let (pool, slot, generation) = process.parts();
        let caller = Process {
            pool,
            slot,
            generation,
        };
        let capabilities = capabilities_rig::lookup_root(kernel, caller);
        let (context, ttbr0) = root::first_return(kernel, process);
        ROOT_CONTEXT.store(context, Ordering::Relaxed);
        ROOT_TTBR0.store(ttbr0, Ordering::Relaxed);
        uart::print(format_args!(
            "CASXI_EL0 entry={:#018x} stack={ROOT_STACK_TOP:#018x} asid={}\n",
            boot.plan.entry(),
            ttbr0 >> 48
        ));
        common::check("root-capabilities", &capabilities);
        // SAFETY: every exception is masked since the cold entry; the context
        // is in a static of the image, aligned to 16 bytes, which the lower
        // kernel set and so the root's tables map for reads and writes at EL1,
        // and nothing uses it or the kernel root, through which its pointer was
        // formed, after the call; `ttbr0` is the value of the root's address
        // space, whose tables copy the lower kernel set and which the boot CPU
        // joined.
        el0::refused(unsafe { el0::enter(context, ttbr0) })
    }

    /// The Rust entry of an exception from EL0, which `__el0_entry` calls
    /// after it saved the root's registers into its context: a diagnostic
    /// call of the root is served, and every other entry reported, with
    /// `CASXI_HALTED`. It returns with the context and the value of
    /// `TTBR0_EL1` of the first return and does not use the kernel root.
    #[unsafe(no_mangle)]
    extern "C" fn el0_dispatch(vector: u64, esr: u64, far: u64) -> ! {
        let context = ROOT_CONTEXT.load(Ordering::Relaxed);
        // SAFETY: the first return stored the pointer before the CPU first
        // entered EL0, and the entry wrote the context; no reference to it
        // exists while the CPU runs at EL1.
        let x = unsafe { (*context).x };
        let mut bytes = [0; 16];
        match el0::call(vector, esr, &x, &mut bytes) {
            Some(Call::Check(name, mask)) => {
                el0::report(name, mask);
                // SAFETY: every exception is masked since the entry; the
                // context is the root's, as the boot left it with the
                // registers of the entry, and `ROOT_TTBR0` holds the value of
                // its address space, which the boot CPU joined.
                el0::refused(unsafe { el0::enter(context, ROOT_TTBR0.load(Ordering::Relaxed)) })
            }
            Some(Call::Finish) => {
                let depth = stack_depth();
                common::check("stack-depth", &[depth != 0, depth <= STACK_LIMIT]);
                common::finish()
            }
            // SAFETY: the entry wrote the context, and no reference to it
            // exists.
            _ => unsafe { el0::fatal(context, vector, esr, far) },
        }
    }

    /// The exception dispatch of the image: every exception at EL1 is
    /// reported and halts, as in the default image, and fails the case.
    #[unsafe(no_mangle)]
    extern "C" fn exception_dispatch(frame: &mut Frame) {
        uart::report_fatal(frame)
    }
}

#[cfg(not(all(target_arch = "aarch64", target_os = "none")))]
fn main() {}
