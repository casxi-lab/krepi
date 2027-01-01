//! The Raspberry Pi 5 test build of the object table: it takes over from the
//! firmware as the default image does, runs the boot wiring of the object
//! table with the default capacity record of the board and writes the boot
//! memory map that the page ownership table is built from and where the
//! storage of the table was carved, as records that are the same at every
//! cold boot of the build.
//!
//! Feature: krepi.kernel.object-table
//!
//! It boots as the default image does, with the same `config.txt` and cold
//! entry. It takes UART10 over, checks EL1, little-endian data and the MMU
//! and the caches off, and writes the boot record of the default image with
//! its own build-id and `CASXI_TEST image=pi5-object-table`. It runs the
//! hand-over of the board on the tree at `x0`, which turns the MMU on with
//! the caches on, and writes `CASXI_DTB address=0x<16> bytes=<n> banks=<n>
//! ram=<n>`, as the default image does, then the boot memory map of the
//! hand-over: `CASXI_RAM start=0x<16> end=0x<16>` for each RAM bank and
//! `CASXI_RESERVED start=0x<16> end=0x<16>` for the pages of each firmware
//! reservation, in the order of the map, and what the hand-over mapped of
//! it: `CASXI_TABLES direct=<tables>,<blocks>,<pages>`, in decimal, the
//! tables in use of the direct map and the block and page descriptors that
//! its plan wrote. It runs the boot wiring of the
//! object table on `DEFAULT_CAPACITIES`, as the default image does: the
//! page ownership table is built from that map, the record is checked, and
//! its eight allocations are carved and zeroed. It then writes one record
//! for each allocation, in their order: `CASXI_ALLOCATION name=<allocation>
//! pages=<n> start=0x<16> end=0x<16>`, its name, its pages in decimal and
//! the start and the end of its physical range in 16 lowercase hexadecimal
//! digits. It forms the slices of the five pools through the direct map, as
//! the default image does, and builds the table with `ObjectTable::new`;
//! the self-check `CASXI_CHECK name=object-table failures=0x<16>` holds, in
//! bit 0, that the table was built. Then `CASXI_RESUMED`, and it halts. An
//! exception writes the exception record and `CASXI_HALTED` and halts, and
//! a panic writes the panic record and halts. On the host the build is an
//! empty program.

#![cfg_attr(all(target_arch = "aarch64", target_os = "none"), no_std, no_main)]

#[cfg(all(target_arch = "aarch64", target_os = "none"))]
mod image {
    use core::mem::size_of;
    use core::panic::PanicInfo;
    use core::{ptr, slice};

    use krepi_arch::console::{self, PanicLocation};
    use krepi_arch::exception::Frame;
    use krepi_arch::{cpu, fault};
    use krepi_kernel::fdt::Span;
    use krepi_kernel::objects::{ObjectSlot, ObjectTable, ProcessSlot, Storage};
    use krepi_kernel::page_tables::{PhysRange, direct_address};
    use krepi_pi5::handover::{self, Wired};
    use krepi_pi5::object_wiring::{self, DEFAULT_CAPACITIES, FIRST_POOL};
    use krepi_pi5::self_check::BuildId;
    use krepi_pi5::{BOARD, CONSOLE_BOUNDS, uart10};

    /// The bits of `SCTLR_EL1` of the MMU (M, bit 0), the data cache (C,
    /// bit 2) and the instruction cache (I, bit 12).
    const MMU_AND_CACHES: u64 = (1 << 0) | (1 << 2) | (1 << 12);

    /// The bit of `SCTLR_EL1` that makes EL1 data accesses big-endian (EE,
    /// bit 25).
    const BIG_ENDIAN: u64 = 1 << 25;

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

    /// The Rust entry of the build, which `_start` calls once on CPU 0 with
    /// the `x0` of the firmware in `dtb`.
    #[unsafe(no_mangle)]
    extern "C" fn kernel_main(dtb: u64, _level: u64, _control: u64, _start: u64) -> ! {
        uart10::init();
        let control = cpu::system_control();
        assert!(cpu::exception_level() == 1, "kernel requires EL1");
        assert!(control & MMU_AND_CACHES == 0, "MMU/cache must be off");
        assert!(control & BIG_ENDIAN == 0, "EL1 data must be little-endian");
        uart10::print(format_args!(
            "CASXI_BOOT kernel=krepi board={BOARD} el=1 build={}\n",
            build_id()
        ));
        uart10::print(format_args!("CASXI_TEST image=pi5-object-table\n"));
        // SAFETY: `kernel_main` runs once, on CPU 0 at EL1, with every
        // exception masked and the MMU and the caches off, as checked above,
        // after the cold entry cleared BSS and the stack. `dtb` is the `x0`
        // of the firmware, which its boot protocol sets to the address of the
        // tree that it loaded into RAM, and the firmware wrote the image and
        // the tree to the point of coherency and left no dirty line of them.
        // The firmware writes only the regions that the tree reserves for it,
        // never the image, and the image brings up no device before the MMU
        // is on.
        let wired = unsafe { handover::wire(dtb, |_, _| []) };
        write_map(&wired);
        let record = DEFAULT_CAPACITIES;
        // SAFETY: the build calls the wiring once, on CPU 0, right after the
        // hand-over turned the MMU on with the lower kernel set, which maps
        // the tree `ReadOnly` at its physical address, and the direct map of
        // the usable ranges; the usable ranges are used by nothing else, and
        // nothing writes the tree.
        let carved = unsafe { object_wiring::carve(&wired, &record) };
        for (name, range) in NAMES.iter().zip(carved.ranges) {
            uart10::print(format_args!(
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
                // This build builds no capability tables, so it passes no
                // entries.
                capability_tables: &mut [],
            })
        })();
        let built = storage.map(|storage| ObjectTable::new(carved.capacities, FIRST_POOL, storage));
        let failures = u64::from(!matches!(built, Some(Ok(_))));
        uart10::print(format_args!(
            "CASXI_CHECK name=object-table failures={failures:#018x}\n"
        ));
        uart10::print(format_args!("CASXI_RESUMED\n"));
        cpu::halt()
    }

    /// Writes the records of the tree and of the boot memory map of the
    /// hand-over `wired`: the tree with its address, its `totalsize`, the
    /// number of RAM banks and their bytes, then each RAM bank and the pages
    /// of each firmware reservation, and the counts of the direct map.
    fn write_map(wired: &Wired) {
        let memory = &wired.resources.memory;
        uart10::print(format_args!(
            "CASXI_DTB address={:#018x} bytes={} banks={} ram={}\n",
            wired.tree.start,
            wired.tree.size,
            memory.ram().len(),
            memory.described_bytes()
        ));
        let records = [
            ("RAM", memory.ram()),
            ("RESERVED", memory.firmware_ranges()),
        ];
        for (kind, spans) in records {
            for Span { start, size } in spans {
                uart10::print(format_args!(
                    "CASXI_{kind} start={start:#018x} end={:#018x}\n",
                    start + size
                ));
            }
        }
        let direct = wired.direct;
        uart10::print(format_args!(
            "CASXI_TABLES direct={},{},{}\n",
            direct.tables, direct.blocks, direct.pages
        ));
    }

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
        // build forms this slice once. Zero bytes are a valid slot, free at
        // generation 0, of the C layout. The pages belong to no allocation of
        // the Rust program, so the pointer needs the provenance of none.
        Some(unsafe {
            slice::from_raw_parts_mut(ptr::with_exposed_provenance_mut(address as usize), count)
        })
    }

    /// The GNU build-id of the build, from the note at `__build_id_start`.
    ///
    /// # Panics
    ///
    /// Panics with `build-id note malformed` when the note is not a SHA-1
    /// GNU build-id, which the link script and the build script exclude.
    fn build_id() -> BuildId {
        // The link script defines the symbol; only its address is read.
        unsafe extern "C" {
            static __build_id_start: u8;
        }
        // SAFETY: the link script places the 36 bytes of the build-id note at
        // `__build_id_start` in the read-only data of the build, which
        // nothing writes; a byte slice needs no alignment.
        let note = unsafe { slice::from_raw_parts(&raw const __build_id_start, 36) };
        let Some(id) = BuildId::from_note(note) else {
            panic!("build-id note malformed")
        };
        id
    }

    /// The exception dispatch, which the vectors call with every exception
    /// masked: it writes the exception record and `CASXI_HALTED` and halts.
    /// A write that fails writes the failure marker and halts.
    #[unsafe(no_mangle)]
    extern "C" fn exception_dispatch(frame: &mut Frame) {
        let frequency = cpu::counter_frequency();
        let counter = cpu::physical_counter;
        let result = fault::report(frame, &CONSOLE_BOUNDS, frequency, counter, uart10::try_put);
        if let Err(error) = result {
            let _ = console::report_failure(error, &CONSOLE_BOUNDS, uart10::try_put);
            cpu::halt()
        }
        uart10::print(format_args!("CASXI_HALTED\n"));
        cpu::halt()
    }

    /// Writes the panic record and halts. Only a static message is written:
    /// the formatting of a dynamic message could run arbitrary code on a
    /// fatal path.
    #[panic_handler]
    fn panic(info: &PanicInfo<'_>) -> ! {
        let location = info.location().map(|location| PanicLocation {
            file: location.file(),
            line: location.line(),
            column: location.column(),
        });
        uart10::report_panic(info.message().as_str(), location);
        cpu::halt()
    }
}

#[cfg(not(all(target_arch = "aarch64", target_os = "none")))]
fn main() {}
