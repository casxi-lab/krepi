//! The test image of the object table and of the capability tables on QEMU
//! virt: it runs the boot wiring of the board with the default capacity
//! record, writes where the storage of the tables was carved, as records that
//! are the same at every cold boot of the image, and uses the capabilities of
//! one process at EL1.
//!
//! Feature: krepi.kernel.object-table
//! Feature: krepi.kernel.capabilities
//!
//! After its start record, written with the MMU off, the image runs the
//! boot wiring of memory, which turns the MMU on, and the boot wiring of the
//! object table on `DEFAULT_CAPACITIES`, as the default image does: the
//! record is checked, and its eight allocations are carved from the page
//! ownership table and zeroed. The image then writes one record for each
//! allocation, in their order: `CASXI_ALLOCATION name=<allocation>
//! pages=<n> start=0x<16> end=0x<16>`, its name, its pages in decimal and
//! the start and the end of its physical range in 16 lowercase hexadecimal
//! digits. It forms the slices of the five pools and of the entries of the
//! capability tables through the direct map, as the default image does, and
//! builds the capability tables with `Tables::new` and then the object table
//! with `ObjectTable::new`.
//!
//! The image has no process at EL0, so it calls the test composition
//! `capabilities_rig` of the core, at EL1; the test image `dispatch` makes the
//! operations on capabilities from EL0. It lends the composition the write-set
//! buffer and the audit counters from a zeroed static, so no buffer lies on the
//! boot stack. Its self-checks, each with the bits of its failed parts:
//!
//! - `capability-tables`: the slice holds the 16,384 entries of 64 processes
//!   with 256 slots each (bit 0), and `Tables::new` takes it (bit 1);
//! - `object-table`: `ObjectTable::new` built the table;
//! - `first-capability`: the first process takes slot 0 of the pool at
//!   generation 1, and its capability to itself slot 0 of its table at
//!   generation 1 (bit 0), which a lookup finds (bit 1);
//! - `forged-handle`: a handle of the empty slot 1 (bit 0) and one of the
//!   last slot (bit 1) give `NoCapability`, and the value 0, a generation
//!   that no slot has, `StaleHandle` (bit 2);
//! - `out-of-range-handle`: the first slot number beyond the table (bit 0) and
//!   the largest one (bit 1) give `InvalidHandle`;
//! - `stale-handle`: once the capability in slot 20 is closed (bit 0), its
//!   handle gives `NoCapability` (bit 1), and while the slot holds the next
//!   one, whose handle differs and which closes as well (bit 2),
//!   `StaleHandle` (bit 3);
//! - `revocation-steps`: below the first capability a chain of ten
//!   derivations fills the slots 1 to 10 (bit 0), and the fourth call of its
//!   revocation reports completion (bit 1) after three that do not (bit 2);
//! - `revocation-order`: the four calls leave 10, 6, 2 and 0 capabilities of
//!   the chain, the last derived going first; those left and, until the end,
//!   the first capability give `RevocationPending`, those removed
//!   `NoCapability`;
//! - `revocation-end`: the first capability is usable again (bit 0), and slot
//!   1 takes a new derivation at the next generation (bit 1);
//! - `stack-depth`: the boot stack gave a reading, not 0 (bit 0), of at most
//!   48 KiB (bit 1), as the module `stack` measures it, on the path through the
//!   boot wiring or on those through the composition.
//!
//! Then `CASXI_RESUMED`. On the host the image is an empty program.

#![cfg_attr(all(target_arch = "aarch64", target_os = "none"), no_std, no_main)]

#[cfg(all(target_arch = "aarch64", target_os = "none"))]
mod common;
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
mod memory;
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
#[path = "common/stack.rs"]
mod stack;

#[cfg(all(target_arch = "aarch64", target_os = "none"))]
mod image {
    use core::arch::global_asm;
    use core::mem::{MaybeUninit, size_of};
    use core::{ptr, slice};

    use crate::stack::stack_depth;
    use crate::{common, memory};
    use krepi_arch::exception::Frame;
    use krepi_kernel::capabilities::{CapabilityError, Tables};
    use krepi_kernel::capabilities_rig::{self as rig, Buffers};
    use krepi_kernel::objects::{CapabilityEntry, ObjectSlot, ObjectTable, ProcessSlot, Storage};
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

    /// The capabilities of the chain below the first one.
    const DEPTH: u64 = 10;

    /// The deepest use of the stack that the self-check admits: 48 KiB of
    /// its 64 KiB.
    const STACK_LIMIT: u64 = 48 * 1024;

    /// The write-set buffer and the audit counters of the CPU, zeroed: an
    /// empty buffer and counters of 0, as the module `capabilities_rig`
    /// states.
    static mut BUFFERS: MaybeUninit<Buffers> = MaybeUninit::zeroed();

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
        // generation 0, of the C layout, and any words form an entry of a
        // capability table. The pages belong to no allocation of the Rust
        // program, so the pointer needs the provenance of none.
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
            unsafe { object_table::carve(tree, &mut wired, &record.encode(), OTHER_PAGES, None) };
        for (name, range) in NAMES.iter().zip(carved.ranges) {
            uart::print(format_args!(
                "CASXI_ALLOCATION name={name} pages={} start={:#018x} end={:#018x}\n",
                range.size() / 0x1000,
                range.start(),
                range.start() + range.size(),
            ));
        }
        let [
            processes,
            threads,
            endpoints,
            notifications,
            grants,
            tables,
            _,
            _,
        ] = carved.ranges;
        let entries = record.processes * record.capability_slots;
        let storage = (|| {
            Some(Storage {
                processes: slots::<ProcessSlot>(processes, record.processes)?,
                threads: slots::<ObjectSlot>(threads, record.threads)?,
                endpoints: slots::<ObjectSlot>(endpoints, record.endpoints)?,
                notifications: slots::<ObjectSlot>(notifications, record.notifications)?,
                device_grants: slots::<ObjectSlot>(grants, record.device_grants)?,
                capability_tables: slots::<CapabilityEntry>(tables, entries)?,
            })
        })();
        let Some(storage) = storage else {
            panic!("object storage rejected")
        };
        let entries = &mut *storage.capability_tables;
        let full = entries.len() == 16_384;
        let tables = Tables::new(carved.capacities, entries);
        common::check("capability-tables", &[full, tables.is_ok()]);
        let table = ObjectTable::new(carved.capacities, FIRST_POOL, storage);
        common::check("object-table", &[table.is_ok()]);
        if let (Ok(mut tables), Ok(mut table)) = (tables, table) {
            // SAFETY: the zeroed static is an empty buffer and audit counters
            // of 0, as the module `capabilities_rig` states for the layout of
            // `Buffers`; `kernel_main` runs once and forms the only reference
            // to it.
            let buffers = unsafe { &mut *(&raw mut BUFFERS).cast::<Buffers>() };
            use_capabilities(&mut tables, &mut table, buffers);
        }
        let depth = stack_depth();
        common::check("stack-depth", &[depth != 0, depth <= STACK_LIMIT]);
        common::finish()
    }

    /// The handle of slot `slot` at generation `generation`, as the
    /// capabilities contract gives its format.
    fn handle(slot: u64, generation: u64) -> u64 {
        (generation << 16) | slot
    }

    /// Makes the first process with the capability to itself and runs the
    /// self-checks of its table from `first-capability` to `revocation-end`,
    /// as the module states.
    #[inline(never)]
    fn use_capabilities(tables: &mut Tables, table: &mut ObjectTable<'_>, buffers: &mut Buffers) {
        let made = rig::root(tables, table, buffers, FIRST_POOL);
        let Ok((process, first)) = made else {
            return common::check("first-capability", &[false]);
        };
        let place = (process.pool, process.slot, process.generation, first);
        let empty = Err(CapabilityError::NoCapability);
        let stale = Err(CapabilityError::StaleHandle);
        let beyond = Err(CapabilityError::InvalidHandle);
        let look = |handle| rig::lookup(tables, table, process, handle);
        common::check(
            "first-capability",
            &[
                place == (FIRST_POOL, 0, 1, handle(0, 1)),
                look(first).is_ok(),
            ],
        );
        let forged = [look(handle(1, 1)), look(handle(255, 1)), look(0)];
        common::check(
            "forged-handle",
            &[forged[0] == empty, forged[1] == empty, forged[2] == stale],
        );
        let outside = [look(handle(256, 1)), look(handle(65_535, 1))];
        common::check("out-of-range-handle", &outside.map(|found| found == beyond));

        let old = handle(20, 1);
        let derived = rig::derive(tables, table, buffers, process, first, 20);
        let closed = rig::close(tables, table, buffers, process, old);
        let gone = rig::lookup(tables, table, process, old);
        let next = rig::derive(tables, table, buffers, process, first, 20);
        let used = rig::lookup(tables, table, process, old);
        let last = rig::close(tables, table, buffers, process, handle(20, 2));
        common::check(
            "stale-handle",
            &[
                derived == Ok(old) && closed.is_ok(),
                gone == empty,
                next == Ok(handle(20, 2)) && last.is_ok(),
                used == stale,
            ],
        );

        let mut chained = true;
        for slot in 1..=DEPTH {
            let source = handle(slot - 1, 1);
            let child = rig::derive(tables, table, buffers, process, source, slot);
            chained &= child == Ok(handle(slot, 1));
        }
        let (mut again, mut complete, mut ordered) = (0, false, true);
        // The capabilities of the chain that each call leaves: the pending
        // transition removes none, and a step at most four, from the end.
        for left in [DEPTH, 6, 2, 0] {
            match rig::revoke(tables, table, buffers, process, first) {
                Ok(done) => {
                    again += u64::from(!done);
                    complete = done && left == 0;
                }
                Err(_) => ordered = false,
            }
            for slot in 0..=DEPTH {
                let expected = match slot {
                    0 if left == 0 => Ok(()),
                    _ if slot <= left => Err(CapabilityError::RevocationPending),
                    _ => empty,
                };
                let found = rig::lookup(tables, table, process, handle(slot, 1));
                ordered &= found == expected;
            }
        }
        common::check("revocation-steps", &[chained, complete, again == 3]);
        common::check("revocation-order", &[ordered]);
        let usable = rig::lookup(tables, table, process, first).is_ok();
        let renewed = rig::derive(tables, table, buffers, process, first, 1);
        common::check("revocation-end", &[usable, renewed == Ok(handle(1, 2))]);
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
