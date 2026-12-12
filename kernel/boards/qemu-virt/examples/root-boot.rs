//! The test image of the boot of the root on QEMU virt: it boots the root
//! program of the EL0 test harness from the read-only boot bundle of the
//! image and its boot information, and reports the self-checks that the
//! root makes at EL0.
//!
//! Feature: krepi.kernel.user-execution
//!
//! After its start record, written with the MMU off, the image boots with
//! one private allocation and creates the root as the module `el0` states,
//! with ASID 1 and `x0` 0. It publishes the code of each RX segment,
//! writing `CASXI_PUBLISH start=0x<16> pages=<n>` with the start of its
//! pages in the bundle and their number, writes
//! `CASXI_EL0 entry=0x<16> stack=0x<16> asid=<n>`, and enters EL0 with
//! `__el0_return`.
//!
//! The root reports through the calls of the harness, which `el0_dispatch`
//! of the image takes: a self-check is written as `CASXI_CHECK`, and the
//! image returns to the root after the `SVC`; the end writes
//! `CASXI_RESUMED` and halts. Every other entry from EL0 is reported as an
//! exception record from the saved context, with `CASXI_HALTED`. On the
//! host the image is an empty program.

#![cfg_attr(all(target_arch = "aarch64", target_os = "none"), no_std, no_main)]

#[cfg(all(target_arch = "aarch64", target_os = "none"))]
mod common;
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
mod el0;
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
mod memory;

#[cfg(all(target_arch = "aarch64", target_os = "none"))]
mod image {
    use core::arch::global_asm;
    use core::sync::atomic::{AtomicU64, Ordering};

    use crate::common;
    use crate::el0::{self, Aligned, Call, EMPTY, Lower};
    use krepi_arch::el0::__el0_return;
    use krepi_arch::exception::Frame;
    use krepi_kernel::address_space::ROOT_STACK_TOP;
    use krepi_kernel::context::Context;
    use krepi_qemu_virt::{root, uart};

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

    /// The lower tables of the root.
    static mut ROOT_TABLES: Lower = el0::lower();

    /// The saved context of the root's thread.
    static mut ROOT_CONTEXT: Context = EMPTY;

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

    /// The Rust entry of the image, which `_start` calls once on CPU 0.
    #[unsafe(no_mangle)]
    extern "C" fn kernel_main() -> ! {
        let mut boot = el0::boot::<1>("root-boot", &BUNDLE.0);
        let context = &raw mut ROOT_CONTEXT;
        let (_space, ttbr0) = el0::create(&mut boot, &raw mut ROOT_TABLES, 0, context, 0);
        root::publish_code(&boot.plan, boot.wired.bundle.start, |start, pages| {
            uart::print(format_args!(
                "CASXI_PUBLISH start={start:#018x} pages={pages}\n"
            ))
        });
        ROOT_TTBR0.store(ttbr0, Ordering::Relaxed);
        uart::print(format_args!(
            "CASXI_EL0 entry={:#018x} stack={ROOT_STACK_TOP:#018x} asid={}\n",
            boot.plan.entry(),
            ttbr0 >> 48
        ));
        // SAFETY: every exception is masked since the cold entry; the context
        // is a static of the image, aligned to 16 bytes, which the lower
        // kernel set and so the root's tables map for reads and writes at
        // EL1, and no reference to it is used after the call; `ttbr0` is the
        // value of the root's address space, whose tables copy the lower
        // kernel set and which the boot CPU joined; the stack top is that of
        // the boot CPU, whose frames the call abandons.
        unsafe { __el0_return(context, ttbr0, el0::stack_top()) }
    }

    /// The Rust entry of an exception from EL0, which `__el0_entry` calls
    /// after it saved the root's registers into its context: a diagnostic
    /// call of the root is served, and every other entry reported, with
    /// `CASXI_HALTED`.
    #[unsafe(no_mangle)]
    extern "C" fn el0_dispatch(vector: u64, esr: u64, far: u64) -> ! {
        let context = &raw mut ROOT_CONTEXT;
        // SAFETY: the entry wrote the context, and no reference to it exists
        // while the CPU runs at EL1.
        let x = unsafe { (*context).x };
        let mut bytes = [0; 16];
        match el0::call(vector, esr, &x, &mut bytes) {
            Some(Call::Check(name, mask)) => {
                el0::report(name, mask);
                // SAFETY: every exception is masked since the entry; the
                // context is the root's, as the boot left it with the
                // registers of the entry, and `ROOT_TTBR0` holds the value of
                // its address space, which the boot CPU joined; the call
                // abandons the frames of the stack.
                unsafe {
                    __el0_return(
                        context,
                        ROOT_TTBR0.load(Ordering::Relaxed),
                        el0::stack_top(),
                    )
                }
            }
            Some(Call::Finish) => common::finish(),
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
