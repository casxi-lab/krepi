//! The test image of a capacity record that does not fit on QEMU virt: it
//! runs the boot wiring of the board with a record whose storage, with the
//! table pools of its processes, needs more pages than the page ownership
//! table has free, and the boot stops before it carves anything.
//!
//! Feature: krepi.kernel.object-table
//!
//! The record is `DEFAULT_CAPACITIES` with 65,536 capability slots, the most
//! that check 2 allows: the capability tables of its 64 processes take
//! 32,768 pages, the whole 128 MiB that the runner gives the machine. After
//! its start record the image runs the boot wiring of memory and then the
//! boot wiring of the object table on that record, whose check 5 fails, so
//! the image writes the panic record `objects: InsufficientMemory`, its
//! location and `CASXI_HALTED`, and halts; a wiring that accepted the record
//! would return, and the image would write a failed self-check. On the host
//! the image is an empty program.

#![cfg_attr(all(target_arch = "aarch64", target_os = "none"), no_std, no_main)]

#[cfg(all(target_arch = "aarch64", target_os = "none"))]
mod common;
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
mod memory;

#[cfg(all(target_arch = "aarch64", target_os = "none"))]
mod image {
    use core::arch::global_asm;

    use crate::{common, memory};
    use krepi_arch::exception::Frame;
    use krepi_qemu_virt::object_table::{self, DEFAULT_CAPACITIES, OTHER_PAGES, Record};
    use krepi_qemu_virt::uart;

    /// The record of the image: the default record with 65,536 capability
    /// slots for each process.
    const RECORD: Record = Record {
        capability_slots: 65_536,
        ..DEFAULT_CAPACITIES
    };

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
        common::start("object-table-too-large");
        let tree = memory::device_tree();
        let mut wired = memory::wire();
        // SAFETY: the image calls the wiring once, on CPU 0, right after the
        // boot wiring of memory turned the MMU on with the direct map of the
        // usable ranges; the free pages of the page ownership table are used
        // by nothing else, and `tree` is the tree of that wiring.
        let _carved =
            unsafe { object_table::carve(tree, &mut wired, &RECORD.encode(), OTHER_PAGES, None) };
        // Reached only when the wiring accepted the record: the case fails.
        common::check("object-table-too-large", &[false]);
        common::finish()
    }

    /// The exception dispatch of the image: every exception is reported and
    /// halts, as in the default image, and fails the case.
    #[unsafe(no_mangle)]
    extern "C" fn exception_dispatch(frame: &mut Frame) {
        uart::report_fatal(frame)
    }
}

#[cfg(not(all(target_arch = "aarch64", target_os = "none")))]
fn main() {}
