//! The test image of the boot of the root on QEMU virt: it boots the root
//! program of the EL0 test harness from the read-only boot bundle of the
//! image and its boot information, and reports the self-checks that the
//! root makes at EL0.
//!
//! Feature: krepi.kernel.user-execution
//!
//! After its start record, written with the MMU off, the image runs the
//! boot wiring of memory, which turns the MMU on, checks the directory of
//! the bundle with `Directory::parse` and gives the root plan with
//! `root_plan`, the tables of the lower kernel set being $K$. It checks the
//! default capacity record of the board, as the bundle holds none, and
//! carves the storage of the object table, with the root's private
//! allocation as the pages for other holders; then it carves the table pool
//! and the private allocation, takes ASID 1, builds the record of the
//! root's address space and copies the RW segments and the boot
//! information into the private pages. The image takes the steps of the
//! module `creation`, which is planned, for the address space and the
//! initial context: the lower tables of the root, a static of the image,
//! copy the lower kernel set and map the pages of the root plan. It
//! publishes the code of each RX segment, writing
//! `CASXI_PUBLISH start=0x<16> pages=<n>` with the start of its pages in
//! the bundle and their number, writes the
//! initial context of the contract of the context component, x0 to x30 0,
//! the stack top, the root entry and `PSTATE` `0x340`, writes the EL0
//! controls and `CASXI_EL0 entry=0x<16> stack=0x<16> asid=<n>`, and enters
//! EL0 with `__el0_return`.
//!
//! The root reports through `SVC #0` with the version 1 in `x7` and a
//! diagnostic operation of the test images in `x8`, which `el0_dispatch` of
//! the image takes: `0x8001` writes the self-check whose name `x1` and `x2`
//! hold, 16 ASCII bytes little-endian padded with zeros, with the mask of
//! its failed checks in `x0`, as `CASXI_CHECK`, and returns to the root
//! after the `SVC`; `0x8002` writes `CASXI_RESUMED` and halts. Every other
//! entry from EL0 is reported as an exception record from the saved
//! context, with `CASXI_HALTED`. On the host the image is an empty program.

#![cfg_attr(all(target_arch = "aarch64", target_os = "none"), no_std, no_main)]

#[cfg(all(target_arch = "aarch64", target_os = "none"))]
mod common;
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
mod memory;

#[cfg(all(target_arch = "aarch64", target_os = "none"))]
mod image {
    use core::arch::global_asm;
    use core::sync::atomic::{AtomicU64, Ordering};

    use crate::{common, memory};
    use krepi_arch::el0::{self, __el0_return};
    use krepi_arch::exception::Frame;
    use krepi_arch::mmu::{self, Pool, WriteSteps};
    use krepi_kernel::address_space::{
        Asids, BootInfo, Directory, Exception, ROOT_STACK_TOP, RootPlan, Space, TABLES_PER_SPACE,
        asid_capacity, classify,
    };
    use krepi_kernel::context::Context;
    use krepi_kernel::page_tables::{ENTRIES, KERNEL_TABLES, Tables};
    use krepi_qemu_virt::boot_memory::Wired;
    use krepi_qemu_virt::object_table::{self, DEFAULT_CAPACITIES};
    use krepi_qemu_virt::{root, uart};

    /// The `PSTATE` of the initial context, `USER_PSTATE` of the context
    /// contract: EL0 with `SP_EL0` in AArch64, D, A and F set, I clear.
    const USER_PSTATE: u64 = 0x340;
    /// The version of the ABI that `x7` holds at a call.
    const VERSION: u64 = 1;
    /// The diagnostic operation of the test images that writes a self-check.
    const CHECK: u64 = 0x8001;
    /// The diagnostic operation of the test images that ends the case.
    const FINISH: u64 = 0x8002;
    /// The CPU of the image, the boot CPU.
    const CPU: u32 = 0;

    const _: () = assert!(KERNEL_TABLES as u64 == TABLES_PER_SPACE);

    /// A value at the alignment of a page.
    #[repr(C, align(4096))]
    struct Aligned<T>(T);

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

    /// The lower tables of the root, a set of the size of a segment of the
    /// table pool. The value holds its record of tables in use after its 32
    /// tables, so it does not fit a segment of 32 pages, and the image holds
    /// it in a static instead.
    static mut ROOT_TABLES: Aligned<Tables<KERNEL_TABLES, false>> =
        Aligned(Tables::new([[0; ENTRIES]; KERNEL_TABLES]));

    /// The saved context of the root's thread.
    static mut ROOT_CONTEXT: Context = Context {
        x: [0; 31],
        sp: ROOT_STACK_TOP,
        elr: 0,
        spsr: USER_PSTATE,
    };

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

    /// The top of the kernel stack of the boot CPU, `__stack_top`.
    fn stack_top() -> u64 {
        unsafe extern "C" {
            static __stack_top: u8;
        }
        (&raw const __stack_top).addr() as u64
    }

    /// The Rust entry of the image, which `_start` calls once on CPU 0.
    #[unsafe(no_mangle)]
    extern "C" fn kernel_main() -> ! {
        common::start("root-boot");
        let tree = memory::device_tree();
        let mut wired = memory::wire();
        let bundle: &'static [u8] = &BUNDLE.0;
        assert!(
            bundle.as_ptr().addr() as u64 == wired.bundle.start
                && bundle.len() as u64 == wired.bundle.size,
            "boot bundle not at its link symbols"
        );
        let directory =
            Directory::parse(bundle, wired.bundle.start).unwrap_or_else(|error| root::stop(error));
        let plan = (directory.root_plan(wired.lower.tables as u64))
            .unwrap_or_else(|error| root::stop(error));
        let record = DEFAULT_CAPACITIES;
        let bytes = match directory.capacity_record() {
            Some(_) => panic!("capacity record of the bundle unused"),
            None => record.encode(),
        };
        // SAFETY: the image calls the wiring once, on CPU 0, right after the
        // boot wiring of memory turned the MMU on with the direct map of the
        // usable ranges; the free pages of the page ownership table are used
        // by nothing else, and `tree` is the tree of that wiring.
        let _carved =
            unsafe { object_table::carve(tree, &mut wired, &bytes, plan.private_pages()) };
        // SAFETY: as for the object table, after it.
        let [_, private] = unsafe { root::carve_storage(&mut wired, record.processes, &plan) };
        let (asid_bits, asid_size) = el0::asid_fields();
        let mut asids = Asids::new(record.processes, asid_capacity(asid_bits, asid_size))
            .unwrap_or_else(|error| root::stop(error));
        let choice = asids.choose().unwrap_or_else(|error| root::stop(error));
        let mut space = Space::new(asids.take(choice));
        let info = BootInfo::new(&directory, &[]);
        // SAFETY: the private allocation of the plan was carved and zeroed
        // above and nothing else uses it; the bundle is that of the
        // directory.
        unsafe { root::fill_private(&directory, &plan, bundle, private, &info) };
        let root_base = map_root(&wired, &plan, private.start());
        root::publish_code(&plan, wired.bundle.start, |start, pages| {
            uart::print(format_args!(
                "CASXI_PUBLISH start={start:#018x} pages={pages}\n"
            ))
        });
        let context = &raw mut ROOT_CONTEXT;
        // SAFETY: no reference to the context exists yet, and only the boot
        // CPU runs.
        unsafe { (*context).elr = plan.entry() };
        // SAFETY: the boot CPU has not entered EL0 yet.
        unsafe { el0::write_controls() };
        space.join(CPU);
        let ttbr0 = space.ttbr0(root_base);
        ROOT_TTBR0.store(ttbr0, Ordering::Relaxed);
        uart::print(format_args!(
            "CASXI_EL0 entry={:#018x} stack={ROOT_STACK_TOP:#018x} asid={}\n",
            plan.entry(),
            ttbr0 >> 48
        ));
        // SAFETY: every exception is masked since the cold entry; the context
        // is a static of the image, aligned to 16 bytes, which the lower
        // kernel set and so the root's tables map for reads and writes at
        // EL1, and no reference to it is used after the call; `ttbr0` is the
        // value of the root's address space, whose tables copy the lower
        // kernel set and which the boot CPU joined; the stack top is that of
        // the boot CPU, whose frames the call abandons.
        unsafe { __el0_return(context, ttbr0, stack_top()) }
    }

    /// The steps of the module `creation` for the lower tables of the root:
    /// the copy of the lower kernel set and the pages of each mapping of
    /// `plan`, the private pages from `private`. The address of the tables.
    ///
    /// # Panics
    ///
    /// Panics with `root tables rejected` when the core refuses a plan.
    fn map_root(wired: &Wired, plan: &RootPlan, private: u64) -> u64 {
        let slot = &raw mut ROOT_TABLES;
        let base = slot.expose_provenance() as u64;
        // SAFETY: this function runs once, and no CPU holds the root's
        // tables. Their pool is the first field of the static at offset 0,
        // aligned to 4 KiB, whose provenance the line above exposed, in the
        // data of the image, which the lower kernel set maps `ReadWrite` at
        // its physical address; only the plans below write it, through the
        // pool. Each reference to the tables below is formed anew from the
        // static for one plan and is not used after `apply` executes that
        // plan, as `Pool::new` asks: the copy holds its reference until it is
        // executed, as the plans of `wire` do, and the steps of `map_page`
        // borrow nothing.
        let mut pool = unsafe { Pool::<KERNEL_TABLES>::new(base) };
        // SAFETY: as above.
        let tables = unsafe { &mut (*slot).0 };
        let Ok(copy) =
            tables.clone_kernel_from(wired.kernel_tables, wired.kernel_base, base, wired.bits)
        else {
            panic!("root tables rejected")
        };
        mmu::apply(&mut pool, copy);
        for mapping in plan.mappings() {
            for page in 0..mapping.pages {
                let physical = root::physical_page(mapping, page, wired.bundle.start, private);
                let address = mapping.address + page * 0x1000;
                let kind = root::kind(mapping.access);
                // SAFETY: as above.
                let tables = unsafe { &mut (*slot).0 };
                let Ok(steps) = tables.map_page(address, physical, kind, base, wired.bits) else {
                    panic!("root tables rejected")
                };
                mmu::apply(&mut pool, WriteSteps::new(steps));
            }
        }
        base
    }

    /// The name of a self-check from the 16 bytes of `low` and `high`, up
    /// to the first zero byte: lowercase letters, digits and hyphens, or
    /// none.
    fn name(low: u64, high: u64, bytes: &mut [u8; 16]) -> Option<&str> {
        bytes[..8].copy_from_slice(&low.to_le_bytes());
        bytes[8..].copy_from_slice(&high.to_le_bytes());
        let length = bytes.iter().position(|&byte| byte == 0).unwrap_or(16);
        let text = &bytes[..length];
        let valid = |byte: &u8| byte.is_ascii_lowercase() || byte.is_ascii_digit() || *byte == b'-';
        (length > 0 && text.iter().all(valid)).then(|| core::str::from_utf8(text).ok())?
    }

    /// The Rust entry of an exception from EL0, which `__el0_entry` calls
    /// after it saved the root's registers into its context: a diagnostic
    /// call of the root is served, and every other entry reported, with
    /// `CASXI_HALTED`.
    #[unsafe(no_mangle)]
    extern "C" fn el0_dispatch(vector: u64, esr: u64, far: u64) -> ! {
        let context = &raw mut ROOT_CONTEXT;
        // SAFETY: the entry wrote the context, and no other reference to it
        // exists while the CPU runs at EL1; this one is not used after the
        // return below.
        let saved = unsafe { &*context };
        let call =
            matches!(classify(vector, esr), Some((Exception::Svc, None))) && saved.x[7] == VERSION;
        if call && saved.x[8] == CHECK {
            let mut bytes = [0; 16];
            let name = name(saved.x[1], saved.x[2], &mut bytes).unwrap_or("invalid-name");
            let mask = saved.x[0];
            let held: [bool; 64] = core::array::from_fn(|bit| mask & (1 << bit) == 0);
            common::check(name, &held);
            // SAFETY: every exception is masked since the entry; the context
            // is the root's, as the boot left it with the registers of the
            // entry, and `ROOT_TTBR0` holds the value of its address space,
            // which the boot CPU joined; the call abandons the frames of the
            // stack.
            unsafe { __el0_return(context, ROOT_TTBR0.load(Ordering::Relaxed), stack_top()) }
        }
        if call && saved.x[8] == FINISH {
            common::finish()
        }
        let mut frame = Frame::ZERO;
        frame.x = saved.x;
        frame.sp = saved.sp;
        frame.elr = saved.elr;
        frame.spsr = saved.spsr;
        frame.esr = esr;
        frame.far = far;
        frame.vector = vector;
        uart::report_fatal(&frame)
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
