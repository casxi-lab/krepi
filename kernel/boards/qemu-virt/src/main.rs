//! The QEMU virt default image of krepi.
//!
//! Feature: krepi.platform.qemu-virt-boot
//! Feature: krepi.platform.device-tree
//! Feature: krepi.kernel.kernel-memory
//! Feature: krepi.kernel.object-table
//!
//! The cold entry `_start` of `krepi-arch` calls `kernel_main` at EL1 on
//! CPU 0, with every exception masked, the exception vectors installed, the
//! MMU and the caches off, BSS and the stack cleared and FP/SIMD
//! instructions trapping. The image checks that state and writes its boot
//! record to the PL011 console. It then reads the device tree that QEMU's
//! loader placed at the start of RAM, builds the boot memory map, the page
//! ownership table and the kernel tables and turns the MMU on with the
//! caches off, carves the storage of the object table for the default
//! capacity record of the board, builds the capability tables and then the
//! object table on it, writes the per-CPU record of the CPU with the
//! platform parameters of the board, writes its ready record and echoes
//! every byte that it receives. Its exception dispatch reports every
//! exception that the vectors take and halts. It holds no diagnostic
//! operation, fault probe or command that a received byte triggers.
//!
//! The image runs only on the bare-metal target. On the host, where the
//! repository checks build and lint the crate, the binary is an empty
//! program.

#![cfg_attr(all(target_arch = "aarch64", target_os = "none"), no_std, no_main)]

#[cfg(all(target_arch = "aarch64", target_os = "none"))]
mod image {
    use core::mem::size_of;
    use core::panic::PanicInfo;
    use core::{ptr, slice};

    use krepi_arch::console::PanicLocation;
    use krepi_arch::cpu::{self, MIDR_CORTEX_A76, MIDR_PART_MASK};
    use krepi_arch::exception::Frame;
    use krepi_arch::percpu;
    use krepi_kernel::capabilities::Tables;
    use krepi_kernel::fdt::MAX_BLOB_SIZE;
    use krepi_kernel::objects::{
        CapabilityEntry, Capacities, ObjectSlot, ObjectTable, ProcessSlot, Storage,
    };
    use krepi_kernel::page_tables::{PhysRange, direct_address};
    use krepi_qemu_virt::boot_memory::{TREE_BASE, Wired, wire};
    use krepi_qemu_virt::object_table::{self, DEFAULT_CAPACITIES, FIRST_POOL, OTHER_PAGES};
    use krepi_qemu_virt::{BUDGETS, CPU_MODEL, SCHEDULING, stop_install, uart};

    /// The size of the header of a device tree, which holds its
    /// `totalsize` at offset 4.
    const HEADER_SIZE: usize = 40;

    /// The value of [`DATA_PROBE`] in the image.
    const DATA_PATTERN: u64 = 0x4341_5358_4900_0001;

    /// The bits of `SCTLR_EL1` that must be clear at entry: the MMU (M, bit
    /// 0), the data cache (C, bit 2) and the instruction cache (I, bit 12).
    const MMU_AND_CACHES: u64 = (1 << 0) | (1 << 2) | (1 << 12);

    /// The bit of `SCTLR_EL1` that makes EL1 data accesses big-endian (EE,
    /// bit 25), which must be clear at entry.
    const BIG_ENDIAN: u64 = 1 << 25;

    /// The `FPEN` field of `CPACR_EL1`, which must be 0 so that FP/SIMD
    /// instructions trap.
    const FP_ENABLE: u64 = 3 << 20;

    /// A word in BSS, which the cold entry clears.
    static mut BSS_PROBE: u64 = 0;
    /// A word in the data section, which QEMU loads with the image.
    static mut DATA_PROBE: u64 = DATA_PATTERN;

    /// The Rust entry of the image, which `_start` calls once on CPU 0.
    #[unsafe(no_mangle)]
    extern "C" fn kernel_main() -> ! {
        initialize();
        uart::print(format_args!(
            "CASXI_BOOT kernel=krepi board=qemu-virt el={}\n",
            cpu::exception_level()
        ));
        let tree = device_tree();
        let mut memory = boot_memory(tree);
        let storage = object_storage(tree, &mut memory);
        // The VM region tables and the write-set buffers are for a kernel root,
        // which this image does not build.
        let _others = storage.others;
        let entries = &mut *storage.pools.capability_tables;
        let Ok(_tables) = Tables::new(storage.capacities, entries) else {
            panic!("capabilities: InvalidConfiguration")
        };
        let _table = match ObjectTable::new(storage.capacities, FIRST_POOL, storage.pools) {
            Ok(table) => table,
            Err(error) => object_table::stop(error),
        };
        install_cpu();
        uart::print(format_args!("CASXI_READY\n"));
        loop {
            match uart::get() {
                Some(byte) => uart::write_echo(byte),
                None => core::hint::spin_loop(),
            }
        }
    }

    /// Sets the console up and checks the state that the cold entry left;
    /// a check that fails panics. Its temporaries leave the stack before the
    /// echo loop runs.
    #[inline(never)]
    fn initialize() {
        uart::init();
        // SAFETY: the cold entry cleared BSS before it called Rust, and only
        // CPU 0 runs. The volatile read of the raw pointer keeps the probe in
        // the linked BSS and reads the word as memory holds it.
        let bss = unsafe { ptr::read_volatile(&raw const BSS_PROBE) };
        // SAFETY: `DATA_PROBE` lies in the image's data section, which QEMU
        // loaded, and nothing writes it. The volatile read of the raw pointer
        // reads the word as memory holds it.
        let data = unsafe { ptr::read_volatile(&raw const DATA_PROBE) };
        assert!(bss == 0, "BSS not initialized");
        assert!(data == DATA_PATTERN, "data not initialized");
        assert!(cpu::exception_level() == 1, "kernel requires EL1");
        let control = cpu::system_control();
        assert!(control & MMU_AND_CACHES == 0, "MMU/cache must be off");
        verify_cpu();
        assert!(control & BIG_ENDIAN == 0, "EL1 data must be little-endian");
        assert!(cpu::cpacr() & FP_ENABLE == 0, "FP/SIMD must trap");
    }

    /// Checks the CPU identity independently of the QEMU command line and
    /// the device tree, and writes the CPU identity record: the CPU must be
    /// a Cortex-A76 of any variant and revision.
    ///
    /// # Panics
    ///
    /// Panics with `QEMU Cortex-A76 required` on any other CPU.
    fn verify_cpu() {
        let midr = cpu::main_id();
        assert!(
            midr & MIDR_PART_MASK == MIDR_CORTEX_A76,
            "QEMU Cortex-A76 required"
        );
        uart::print(format_args!(
            "CASXI_CPU model={CPU_MODEL} midr={midr:#018x}\n"
        ));
    }

    /// The device tree that QEMU's loader placed at the start of RAM: the
    /// slice of its 40-byte header, then of its `totalsize` bytes once that
    /// is at least 40 and at most `MAX_BLOB_SIZE`, 2 MiB, so that the tree
    /// ends at or below the start of the image, which the link script puts
    /// 2 MiB above the start of RAM.
    ///
    /// # Panics
    ///
    /// Panics with `device tree size out of bounds` on another `totalsize`.
    fn device_tree() -> &'static [u8] {
        // SAFETY: the 40 bytes at `TREE_BASE` are RAM below the image, where
        // QEMU's loader places the tree, which the CPU reads with the MMU off
        // and which nothing writes while the kernel runs; a byte slice needs
        // no alignment.
        let header = unsafe { slice::from_raw_parts(TREE_BASE as *const u8, HEADER_SIZE) };
        let size = u32::from_be_bytes([header[4], header[5], header[6], header[7]]);
        let size = u64::from(size);
        assert!(
            (HEADER_SIZE as u64..=MAX_BLOB_SIZE).contains(&size),
            "device tree size out of bounds"
        );
        // SAFETY: the `size` bytes from `TREE_BASE` are RAM below the start
        // of the image, which the bound above keeps them in, and hold the
        // tree, which nothing writes while the kernel runs.
        unsafe { slice::from_raw_parts(TREE_BASE as *const u8, size as usize) }
    }

    /// Builds the boot memory, the kernel tables and the page ownership
    /// table from the device tree `tree` and turns the MMU on, through the
    /// boot wiring of the board.
    fn boot_memory(tree: &'static [u8]) -> Wired {
        // SAFETY: `kernel_main` calls this function once, on CPU 0 at EL1,
        // with every exception masked and the MMU off, which `initialize`
        // checked, and `tree` is the tree at the start of RAM that
        // `device_tree` formed, which nothing writes.
        unsafe { wire(tree) }
    }

    /// The storage of the object table that the boot carves for the default
    /// record of the board: the capacities of the record, the slots of the
    /// five pools with the entries of the capability tables, and the bytes of
    /// the VM region tables and the write-set buffers, which this image does not
    /// use.
    struct ObjectStorage {
        capacities: Capacities,
        pools: Storage<'static>,
        others: [&'static mut [u8]; 2],
    }

    /// The direct-map address of the zeroed pages `range` as a pointer to
    /// `count` items of `T`, with `count`.
    ///
    /// # Panics
    ///
    /// Panics with `object storage rejected` when the items do not fit the
    /// range or the range has no address in the direct map; neither happens
    /// while the item sizes of the core hold the slots and the direct map
    /// maps every usable range.
    fn place<T>(range: PhysRange, count: u64) -> (*mut T, usize) {
        let bytes = count.checked_mul(size_of::<T>() as u64);
        let address = direct_address(range);
        let (Some(bytes), Some(address)) = (bytes, address) else {
            panic!("object storage rejected")
        };
        assert!(bytes <= range.size(), "object storage rejected");
        (
            ptr::with_exposed_provenance_mut(address as usize),
            count as usize,
        )
    }

    /// The storage of the object table for [`DEFAULT_CAPACITIES`]: the boot
    /// wiring of the object table checks the record and carves the eight
    /// allocations from the page ownership table of `memory`, zeroed, and
    /// this function forms the slices of their ranges through the direct
    /// map, the five pools as slots and the capability tables as entries of
    /// the capacities of the record, and the other two as bytes.
    ///
    /// # Panics
    ///
    /// Panics as `object_table::carve` and [`place`] do.
    fn object_storage(tree: &[u8], memory: &mut Wired) -> ObjectStorage {
        let record = DEFAULT_CAPACITIES;
        let bytes = record.encode();
        // SAFETY: `kernel_main` calls this function once, on CPU 0, right
        // after `boot_memory` returned `memory` with the MMU on and the
        // direct map, which maps every usable range `ReadWrite`; the free
        // pages of the page ownership table are used by nothing else, and
        // `tree` is the tree of the wiring.
        let carved = unsafe { object_table::carve(tree, memory, &bytes, OTHER_PAGES, None) };
        let [
            processes,
            threads,
            endpoints,
            notifications,
            grants,
            tables,
            regions,
            buffers,
        ] = carved.ranges;
        let processes = place::<ProcessSlot>(processes, record.processes.into());
        let threads = place::<ObjectSlot>(threads, record.threads.into());
        let endpoints = place::<ObjectSlot>(endpoints, record.endpoints.into());
        let notifications = place::<ObjectSlot>(notifications, record.notifications.into());
        let grants = place::<ObjectSlot>(grants, record.device_grants.into());
        let entries = u64::from(record.processes) * u64::from(record.capability_slots);
        let tables = place::<CapabilityEntry>(tables, entries);
        let regions = place::<u8>(regions, regions.size());
        let buffers = place::<u8>(buffers, buffers.size());
        // SAFETY: each pointer is the address in the direct map of the
        // pages of one of the eight allocations, which the page ownership
        // table holds for its owner identity, which `carve` zeroed and
        // which the direct map maps `ReadWrite`; the pages are aligned to
        // 4 KiB, which every item allows, and `place` checked that its
        // items fit them. The eight ranges are distinct, nothing else
        // references their bytes, and the boot forms these slices once. Zero
        // bytes are a valid value of every item: the slots are of the C
        // layout, whose zero is a free slot of generation 0, and any words
        // form an entry. Held pages belong to no allocation of the Rust
        // program, so the pointers need the provenance of none.
        unsafe {
            ObjectStorage {
                capacities: carved.capacities,
                pools: Storage {
                    processes: slice::from_raw_parts_mut(processes.0, processes.1),
                    threads: slice::from_raw_parts_mut(threads.0, threads.1),
                    endpoints: slice::from_raw_parts_mut(endpoints.0, endpoints.1),
                    notifications: slice::from_raw_parts_mut(notifications.0, notifications.1),
                    device_grants: slice::from_raw_parts_mut(grants.0, grants.1),
                    capability_tables: slice::from_raw_parts_mut(tables.0, tables.1),
                },
                others: [
                    slice::from_raw_parts_mut(regions.0, regions.1),
                    slice::from_raw_parts_mut(buffers.0, buffers.1),
                ],
            }
        }
    }

    /// Writes the per-CPU record of the CPU with the platform parameters of
    /// the board, the counter frequency and the virtual count, once, before
    /// any entry from EL0.
    ///
    /// # Panics
    ///
    /// Panics as `stop_install` does when the checks of the platform
    /// parameters refuse them.
    fn install_cpu() {
        let (frequency, now) = (cpu::counter_frequency(), cpu::virtual_counter());
        // SAFETY: `kernel_main` calls this function once, on CPU 0, the only
        // CPU that runs, before any call of `enter_masked` and with every
        // exception masked; nothing else uses the statics of the per-CPU
        // record or its init stack.
        let installed = unsafe { percpu::install(BUDGETS, frequency, now, SCHEDULING) };
        if let Err(error) = installed {
            stop_install(error)
        }
    }

    /// The exception dispatch of the image, which the vectors of
    /// `krepi-arch` call with every exception masked: it writes the
    /// exception record of `frame` and `CASXI_HALTED` and halts. The image
    /// never unmasks an exception, so only a synchronous exception of its
    /// own code reaches it.
    #[unsafe(no_mangle)]
    extern "C" fn exception_dispatch(frame: &mut Frame) {
        uart::report_fatal(frame)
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
        uart::report_panic(info.message().as_str(), location);
        cpu::halt()
    }
}

#[cfg(not(all(target_arch = "aarch64", target_os = "none")))]
fn main() {}
