//! The Raspberry Pi 5 default image of krepi.
//!
//! Feature: krepi.platform.pi5-boot
//! Feature: krepi.kernel.object-table
//! Feature: krepi.platform.pi5-pcie
//!
//! The firmware loads the flat image at `0x8_0000` and the device tree at
//! the address that `config.txt` gives, and enters `_start` of `krepi-arch`
//! at EL2 on CPU 0 with the address of the tree in `x0`. The cold entry
//! checks that EL2 data is little-endian and that the MMU and both caches
//! of EL2 are off, drops to EL1 and calls `kernel_main` with every
//! exception masked, the exception vectors installed, the MMU and the
//! caches off, BSS and the stack cleared and FP/SIMD instructions trapping,
//! passing it `x0` unchanged, the exception level of the entry, the
//! `SCTLR_EL2` that it read and the address at which `_start` runs.
//!
//! The image takes UART10 over with the settings of the firmware and checks
//! the state that the cold entry left and the CPU, then writes, in this
//! order: its boot record with its build-id; the entry record of the cold
//! entry; in the hand-over, the records of the PCIe link to RP1, which comes
//! up before the MMU is on; after the hand-over, which builds the kernel tables from the tree
//! at `x0`, invalidates the image in the caches and turns the MMU on with
//! the caches on, the record of the tree; the CPU identity record; the
//! three check records of the memory attributes of the control registers,
//! of the translations and of the image with the caches on; the record of
//! the one interrupt of the physical timer that it takes through the
//! GIC-400; the record of the settings of UART10; and its ready record.
//! Then it echoes every byte that it receives. Its exception dispatch
//! handles the IRQ of the timer while it waits for it, and reports every
//! other exception and halts. It holds no diagnostic operation, fault probe
//! or command that a received byte triggers. A failed check before the
//! hand-over panics at once, and a failed step of the hand-over after its
//! failure record; when the link fails and RP1 is held in reset, the image
//! writes the records of the failure and goes on. The three checks with
//! the caches on and the interrupt write their records and let the image go
//! on; when one of them failed, the image panics after the record of
//! UART10, in place of its ready record, so that one board run shows the
//! readings of every step. When every check and the interrupt passed, the
//! image carves the storage of the object table for the default capacity
//! record of the board, builds the capability tables and then the object
//! table on it and writes the per-CPU record of the CPU with the platform
//! parameters of the board
//! before its ready record; this writes no record, and a step that fails
//! panics with its static message: `invalid device tree` or `CPU nodes
//! rejected` for the CPU nodes of the tree, `page ownership table
//! rejected`, `objects: <error>` with the error of the objects component for
//! a check of the record, an allocation or the table, `ledger:
//! RecordCapacity` for the check of the budget ledger on the record,
//! `object storage rejected`, `capabilities: InvalidConfiguration` for the
//! capability tables, and `ledger: <error>` or `scheduler: <error>` for the
//! platform parameters.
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

    use krepi_arch::console::{PanicLocation, window_ticks};
    use krepi_arch::cpu;
    use krepi_arch::exception::{Frame, IRQ};
    use krepi_arch::percpu;
    use krepi_kernel::capabilities::Tables;
    use krepi_kernel::fdt::Span;
    use krepi_kernel::objects::{
        CapabilityEntry, Capacities, ObjectSlot, ObjectTable, ProcessSlot, Storage,
    };
    use krepi_kernel::page_tables::{PhysRange, direct_address};
    use krepi_pi5::handover::{IMAGE_START, Wired, wire};
    use krepi_pi5::object_wiring::{self, DEFAULT_CAPACITIES, FIRST_POOL};
    use krepi_pi5::self_check::{self, BuildId, ImageReads};
    use krepi_pi5::{
        BOARD, BUDGETS, CPU_MODEL, GIC_DISTRIBUTOR, INTERRUPT_WAIT_MS, SCHEDULING, TIMER_INTID,
        UART_BASE, interrupts, pcie, stop_install, uart10,
    };

    /// The value of [`DATA_PROBE`] in the image.
    const DATA_PATTERN: u64 = 0x4341_5358_4900_0001;

    /// The value that [`initialize`] writes into [`WRITTEN_PROBE`] with the
    /// caches off.
    const WRITTEN_PATTERN: u64 = 0x4341_5358_4900_0002;

    /// The bits of `SCTLR_EL1` that must be clear at entry: the MMU (M, bit
    /// 0), the data cache (C, bit 2) and the instruction cache (I, bit 12).
    const MMU_AND_CACHES: u64 = (1 << 0) | (1 << 2) | (1 << 12);

    /// The bit of `SCTLR_EL1` that makes EL1 data accesses big-endian (EE,
    /// bit 25), which must be clear at entry.
    const BIG_ENDIAN: u64 = 1 << 25;

    /// The `FPEN` field of `CPACR_EL1`, which must be 0 so that FP/SIMD
    /// instructions trap.
    const FP_ENABLE: u64 = 3 << 20;

    /// The words of [`PATTERN`], 4 KiB.
    const PATTERN_WORDS: usize = 512;

    /// A word in BSS, which the cold entry clears.
    static mut BSS_PROBE: u64 = 0;
    /// A word in the data section, which the firmware loads with the image.
    static mut DATA_PROBE: u64 = DATA_PATTERN;
    /// A word in BSS that the image writes with the caches off.
    static mut WRITTEN_PROBE: u64 = 0;
    /// A page of read-only data with the words of `self_check::pattern`.
    static PATTERN: [u64; PATTERN_WORDS] = {
        let mut words = [0; PATTERN_WORDS];
        let mut index = 0;
        while index < PATTERN_WORDS {
            words[index] = self_check::pattern(index);
            index += 1;
        }
        words
    };

    /// The Rust entry of the image, which `_start` calls once on CPU 0 with
    /// the `x0` of the firmware in `dtb`, the exception level of the entry,
    /// the `SCTLR` of that level at entry and the address of `_start`.
    #[unsafe(no_mangle)]
    extern "C" fn kernel_main(dtb: u64, entry_level: u64, entry_control: u64, start: u64) -> ! {
        let settings = uart10::init();
        let (midr, revidr) = initialize();
        uart10::print(format_args!(
            "CASXI_BOOT kernel=krepi board={BOARD} el={} build={}\n",
            cpu::exception_level(),
            build_id()
        ));
        let [ee, m, c, i] = self_check::entry_bits(entry_control);
        uart10::print(format_args!(
            "CASXI_ENTRY el={entry_level} sctlr={entry_control:#018x} ee={ee} m={m} c={c} i={i} \
             start={start:#018x}\n"
        ));
        let wired = hand_over(dtb);
        uart10::print(format_args!(
            "CASXI_DTB address={:#018x} bytes={} banks={} ram={}\n",
            wired.tree.start,
            wired.tree.size,
            wired.resources.memory.ram().len(),
            wired.resources.memory.described_bytes()
        ));
        uart10::print(format_args!(
            "CASXI_CPU model={CPU_MODEL} midr={midr:#018x} revidr={revidr:#018x}\n"
        ));
        let control = check_control();
        let translations = check_translations(&wired);
        let image = check_image(&wired);
        let interrupt = take_interrupt();
        uart10::print(format_args!(
            "CASXI_UART ibrd={} fbrd={} lcrh={:#04x} cr={:#06x}\n",
            settings.integer_divisor,
            settings.fractional_divisor,
            settings.line_control,
            settings.control
        ));
        assert!(control, "control registers check failed");
        assert!(translations, "translations check failed");
        assert!(image, "image maintenance check failed");
        assert!(interrupt, "timer interrupt not taken once");
        let storage = object_storage(&wired);
        // The VM region tables and the write-set buffers are for a kernel root,
        // which this image does not build.
        let _others = storage.others;
        let entries = &mut *storage.pools.capability_tables;
        let Ok(_tables) = Tables::new(storage.capacities, entries) else {
            panic!("capabilities: InvalidConfiguration")
        };
        let _table = match ObjectTable::new(storage.capacities, FIRST_POOL, storage.pools) {
            Ok(table) => table,
            Err(error) => object_wiring::stop(error),
        };
        install_cpu();
        uart10::print(format_args!("CASXI_READY\n"));
        loop {
            match uart10::get() {
                Some(Ok(byte)) => uart10::write_echo(byte),
                Some(Err(_)) => panic!("UART receive error"),
                None => core::hint::spin_loop(),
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
        // CPU that runs, before any call of `enter_masked`, after its one
        // timer interrupt, whose dispatch does not use the per-CPU record;
        // nothing else uses the statics of the record or its init stack,
        // and `install` masks IRQs and FIQs while it runs on that stack.
        let installed = unsafe { percpu::install(BUDGETS, frequency, now, SCHEDULING) };
        if let Err(error) = installed {
            stop_install(error)
        }
    }

    /// Checks the state that the cold entry left and the CPU, a check that
    /// fails panics, and writes [`WRITTEN_PROBE`] with the caches off; the
    /// identity of the CPU, `MIDR_EL1` and `REVIDR_EL1`. Its temporaries
    /// leave the stack before the hand-over runs.
    #[inline(never)]
    fn initialize() -> (u64, u64) {
        // SAFETY: the cold entry cleared BSS before it called Rust, and only
        // CPU 0 runs. The volatile read of the raw pointer keeps the probe in
        // the linked BSS and reads the word as memory holds it.
        let bss = unsafe { ptr::read_volatile(&raw const BSS_PROBE) };
        // SAFETY: `DATA_PROBE` lies in the image's data section, which the
        // firmware loaded, and nothing writes it. The volatile read of the raw
        // pointer reads the word as memory holds it.
        let data = unsafe { ptr::read_volatile(&raw const DATA_PROBE) };
        assert!(bss == 0, "BSS not initialized");
        assert!(data == DATA_PATTERN, "data not initialized");
        assert!(cpu::exception_level() == 1, "kernel requires EL1");
        let control = cpu::system_control();
        assert!(control & MMU_AND_CACHES == 0, "MMU/cache must be off");
        let identity = self_check::cpu_identity();
        assert!(control & BIG_ENDIAN == 0, "EL1 data must be little-endian");
        assert!(cpu::cpacr() & FP_ENABLE == 0, "FP/SIMD must trap");
        // SAFETY: `WRITTEN_PROBE` lies in the image's BSS, which only CPU 0
        // accesses, and no reference to it exists; the volatile write of the
        // raw pointer reaches memory with the MMU and the caches off.
        unsafe { ptr::write_volatile(&raw mut WRITTEN_PROBE, WRITTEN_PATTERN) };
        identity
    }

    /// The GNU build-id of the image, from the note that the link script
    /// places at `__build_id_start`.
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
        // `__build_id_start` in the read-only data of the image, which
        // nothing writes; a byte slice needs no alignment.
        let note = unsafe { slice::from_raw_parts(&raw const __build_id_start, 36) };
        let Some(id) = BuildId::from_note(note) else {
            panic!("build-id note malformed")
        };
        id
    }

    /// Takes over from the firmware with the tree at `dtb`, through the
    /// hand-over of the board.
    fn hand_over(dtb: u64) -> Wired {
        // SAFETY: `kernel_main` calls this function once, on CPU 0 at EL1,
        // with every exception masked and the MMU and the caches off, which
        // `initialize` checked, after the cold entry cleared BSS and the
        // stack. `dtb` is the `x0` of the firmware, which its boot protocol
        // sets to the address of the tree that it loaded into RAM, and the
        // firmware wrote the image and the tree to the point of coherency and
        // left no dirty line of them; it writes only the regions that the
        // tree reserves for it, never the image. `pcie::device::start` runs
        // once, with the MMU off and the tree of the firmware, and gives RP1,
        // the only device that it brings up, no way to memory at any time.
        unsafe {
            wire(dtb, |resources, tree| {
                // The image uses no device of RP1, so it goes on without the
                // link and maps none of its windows.
                pcie::device::start(resources, tree);
                []
            })
        }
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
    /// allocations from the page ownership table that it builds from the
    /// boot memory map of `wired`, zeroed, and this function forms the slices
    /// of their ranges through the direct map, the five pools as slots and
    /// the capability tables as entries of the capacities of the record, and
    /// the other two as bytes.
    ///
    /// # Panics
    ///
    /// Panics as `object_wiring::carve` and [`place`] do.
    fn object_storage(wired: &Wired) -> ObjectStorage {
        let record = DEFAULT_CAPACITIES;
        // SAFETY: `kernel_main` calls this function once, on CPU 0, after
        // `hand_over` returned `wired` with the MMU on, the lower kernel set,
        // which maps the tree `ReadOnly` at its physical address, and the
        // direct map, which maps every usable range `ReadWrite`; the usable
        // ranges are used by nothing else, and nothing writes the tree.
        let carved = unsafe { object_wiring::carve(wired, &record) };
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

    /// Reads `SCTLR_EL1`, `MAIR_EL1` and `TCR_EL1` with the MMU and the
    /// caches on and writes their check record; whether every condition
    /// held.
    fn check_control() -> bool {
        let sctlr = cpu::system_control();
        let mair = self_check::memory_attributes();
        let tcr = self_check::translation_control();
        let failures = self_check::control_failures(sctlr, mair, tcr);
        uart10::print(format_args!(
            "CASXI_CHECK name=control-registers failures={failures:#018x} sctlr={sctlr:#018x} \
             mair={mair:#018x} tcr={tcr:#018x}\n"
        ));
        failures == 0
    }

    /// Translates a page of the text, of the data and of the stack of the
    /// image, of UART10 and of the distributor of the GIC-400 with the
    /// current tables and writes their check record, with the value of
    /// `PAR_EL1` of each; whether every condition held.
    fn check_translations(wired: &Wired) -> bool {
        let local = 0u64;
        let pages = [
            (wired.image.text_start, false),
            ((&raw const DATA_PROBE).addr() as u64, false),
            ((&raw const local).addr() as u64, false),
            (UART_BASE as u64, true),
            (GIC_DISTRIBUTOR as u64, true),
        ];
        let mut results = [0u64; 5];
        let mut failures = 0;
        for (index, (address, device)) in pages.into_iter().enumerate() {
            let par = self_check::translate(address);
            results[index] = par;
            failures |= self_check::translation_failures(par, address, device) << (2 * index);
        }
        let [text, data, stack, uart, gic] = results;
        uart10::print(format_args!(
            "CASXI_CHECK name=translations failures={failures:#018x} text={text:#018x} \
             data={data:#018x} stack={stack:#018x} uart={uart:#018x} gic={gic:#018x}\n"
        ));
        failures == 0
    }

    /// Reads the data word, the BSS word, the word written with the caches
    /// off and the read-only pattern with the caches on, compares the range
    /// that the hand-over invalidated with the link symbols of the image and
    /// writes the check record with that range; whether every condition
    /// held.
    fn check_image(wired: &Wired) -> bool {
        // SAFETY: the three words lie in the image, which only CPU 0 accesses
        // and the kernel tables map `ReadWrite`, and no reference to them
        // exists; the volatile reads read them through the caches.
        let (data, bss, written) = unsafe {
            (
                ptr::read_volatile(&raw const DATA_PROBE),
                ptr::read_volatile(&raw const BSS_PROBE),
                ptr::read_volatile(&raw const WRITTEN_PROBE),
            )
        };
        let mut pattern = true;
        for (index, word) in PATTERN.iter().enumerate() {
            // SAFETY: `word` is a reference to a word of `PATTERN`, aligned
            // and in the read-only data of the image; the volatile read keeps
            // the compiler from taking the value from the initializer.
            pattern &= unsafe { ptr::read_volatile(word) } == self_check::pattern(index);
        }
        let reads = ImageReads {
            invalidated: wired.invalidated,
            linked: wired.image.span(),
            data,
            bss,
            written,
            pattern,
        };
        let failures =
            self_check::image_failures(&reads, IMAGE_START, DATA_PATTERN, WRITTEN_PATTERN);
        let Span { start, size } = wired.invalidated;
        uart10::print(format_args!(
            "CASXI_CHECK name=image-maintenance failures={failures:#018x} start={start:#018x} \
             end={:#018x}\n",
            start.wrapping_add(size)
        ));
        failures == 0
    }

    /// Sets the GIC-400 and the physical timer up, waits for one timer
    /// interrupt for at most `INTERRUPT_WAIT_MS` and writes its record, with
    /// the enable bit and the priority of the timer interrupt that the setup
    /// read back; whether the dispatch took exactly one interrupt, the timer
    /// interrupt.
    ///
    /// # Panics
    ///
    /// Panics with `interrupt active at GIC setup` when the GIC finds an
    /// active interrupt, after a record of it.
    fn take_interrupt() -> bool {
        let state = match interrupts::init() {
            Ok(state) => state,
            Err(active) => {
                uart10::print(format_args!("CASXI_GIC_ACTIVE intid={}\n", active.intid));
                panic!("interrupt active at GIC setup");
            }
        };
        let wait = window_ticks(cpu::counter_frequency(), INTERRUPT_WAIT_MS);
        let taken = interrupts::wait(cpu::physical_counter().wrapping_add(wait));
        let (count, enabled, priority) = (taken.count, u8::from(state.enabled), state.priority);
        match taken.intid {
            Some(intid) => uart10::print(format_args!(
                "CASXI_IRQ intid={intid} count={count} view=non-secure enabled={enabled} \
                 priority={priority:#04x}\n"
            )),
            None => uart10::print(format_args!(
                "CASXI_IRQ intid=none count={count} view=non-secure enabled={enabled} \
                 priority={priority:#04x}\n"
            )),
        }
        taken.intid == Some(TIMER_INTID) && taken.count == 1
    }

    /// The exception dispatch of the image, which the vectors of
    /// `krepi-arch` call with every exception masked: an IRQ, which reaches
    /// it only while `interrupts::wait` has IRQs unmasked, is acknowledged
    /// and ended by `interrupts::handle`, and the dispatch returns; any
    /// other exception is reported with its record and `CASXI_HALTED`, and
    /// the CPU halts.
    #[unsafe(no_mangle)]
    extern "C" fn exception_dispatch(frame: &mut Frame) {
        if frame.vector == IRQ {
            interrupts::handle();
            return;
        }
        uart10::report_fatal(frame)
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
