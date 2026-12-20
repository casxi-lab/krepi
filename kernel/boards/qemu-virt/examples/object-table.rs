//! The test image of the object table on QEMU virt: it runs the boot wiring
//! of the board with the default capacity record and writes where the
//! storage of the table was carved, as records that are the same at every
//! cold boot of the image.
//!
//! Feature: krepi.kernel.object-table
//!
//! After its start record, written with the MMU off, the image runs the
//! boot wiring of memory, which turns the MMU on, and the boot wiring of the
//! object table on `DEFAULT_CAPACITIES`, as the default image does: the
//! record is checked, and its eight allocations are carved from the page
//! ownership table and zeroed. The image then writes one record for each
//! allocation, in their order: `CASXI_ALLOCATION name=<allocation>
//! pages=<n> start=0x<16> end=0x<16>`, its name, its pages in decimal and
//! the start and the end of its physical range in 16 lowercase hexadecimal
//! digits. It forms the slices of the five pools through the direct map, as
//! the default image does, and builds the table with `ObjectTable::new`; the
//! self-check `object-table` holds that the table was built. Then
//! `CASXI_RESUMED`. On the host the image is an empty program.

#![cfg_attr(all(target_arch = "aarch64", target_os = "none"), no_std, no_main)]

#[cfg(all(target_arch = "aarch64", target_os = "none"))]
mod common;
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
mod memory;

#[cfg(all(target_arch = "aarch64", target_os = "none"))]
mod image {
    use core::arch::global_asm;
    use core::mem::size_of;
    use core::{ptr, slice};

    use crate::{common, memory};
    use krepi_arch::exception::Frame;
    use krepi_kernel::objects::{ObjectSlot, ObjectTable, ProcessSlot, Storage};
    use krepi_kernel::page_tables::{PhysRange, direct_address};
    use krepi_qemu_virt::object_table::{self, DEFAULT_CAPACITIES, FIRST_POOL, OTHER_PAGES};
    use krepi_qemu_virt::uart;

    /// The names of the eight allocations in their order.
    const NAMES: [&str; 8] = [
        "processes",
        "threads",
        "endpoints",
        "notifications",
        "device-grants",
        "capability-tables",
        "region-tables",
        "write-sets",
    ];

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
    /// `range`, formed through the direct map, or none when they do not fit.
    fn slots<T>(range: PhysRange, count: u32) -> Option<&'static mut [T]> {
        let count = count as usize;
        let address = direct_address(range)?;
        if (count * size_of::<T>()) as u64 > range.size() {
            return None;
        }
        // SAFETY: the pages of `range` are those of one allocation that the
        // boot wiring carved, held by the page ownership table, zeroed and
        // mapped `ReadWrite` by the direct map at `address`, which is aligned
        // to 4 KiB; the items fit them, nothing else references them and the
        // image forms this slice once. Zero bytes are a valid slot, free at
        // generation 0, of the C layout. The pages belong to no allocation of
        // the Rust program, so the pointer needs the provenance of none.
        Some(unsafe {
            slice::from_raw_parts_mut(ptr::with_exposed_provenance_mut(address as usize), count)
        })
    }

    /// The Rust entry of the image, which `_start` calls once on CPU 0.
    #[unsafe(no_mangle)]
    extern "C" fn kernel_main() -> ! {
        common::start("object-table");
        let tree = memory::device_tree();
        let mut wired = memory::wire();
        let record = DEFAULT_CAPACITIES;
        // SAFETY: the image calls the wiring once, on CPU 0, right after the
        // boot wiring of memory turned the MMU on with the direct map of the
        // usable ranges; the free pages of the page ownership table are used
        // by nothing else, and `tree` is the tree of that wiring.
        let carved =
            unsafe { object_table::carve(tree, &mut wired, &record.encode(), OTHER_PAGES) };
        for (name, range) in NAMES.iter().zip(carved.ranges) {
            uart::print(format_args!(
                "CASXI_ALLOCATION name={name} pages={} start={:#018x} end={:#018x}\n",
                range.size() / 0x1000,
                range.start(),
                range.start() + range.size(),
            ));
        }
        let [processes, threads, endpoints, notifications, grants, ..] = carved.ranges;
        let storage = (|| {
            Some(Storage {
                processes: slots::<ProcessSlot>(processes, record.processes)?,
                threads: slots::<ObjectSlot>(threads, record.threads)?,
                endpoints: slots::<ObjectSlot>(endpoints, record.endpoints)?,
                notifications: slots::<ObjectSlot>(notifications, record.notifications)?,
                device_grants: slots::<ObjectSlot>(grants, record.device_grants)?,
                // The capability tables join with their component.
                capability_tables: &mut [],
            })
        })();
        let built = storage.map(|storage| ObjectTable::new(carved.capacities, FIRST_POOL, storage));
        common::check("object-table", &[matches!(built, Some(Ok(_)))]);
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
