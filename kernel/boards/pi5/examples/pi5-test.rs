//! The Raspberry Pi 5 test build of krepi: with translation tables of its
//! own and the MMU and the caches on, it checks code publication through
//! two aliases, a page change by break-before-make and the invalidation to
//! the point of coherency between a cacheable and a Non-cacheable alias;
//! then it takes a breakpoint at EL1, which its dispatch returns past, and a
//! Data Abort at EL1, after which the dispatch halts.
//!
//! Feature: krepi.platform.pi5-boot
//!
//! It boots as the default image does, with the same `config.txt` and cold
//! entry, and ignores the arguments of `kernel_main`. It takes UART10 over,
//! checks EL1, little-endian data, the MMU and the caches off and 40-bit
//! physical addresses, and writes the boot record of the default image with
//! its own build-id and `CASXI_TEST image=pi5-test`. Each check writes
//! `CASXI_CHECK name=<check> failures=0x<16>` and what it read, and the
//! build goes on after a failure. For each exception the dispatch writes
//! the exception record of `krepi-arch` and `CASXI_TRACE class=<class>
//! pc=0x<16> lr=0x<16> fp=0x<16> frames=<n> stop=<stop> returns=<list>`:
//! `ELR_EL1`, `x30` and `x29`, the number of return addresses that the walk
//! of the frame records from that `x29` wrote, and those addresses,
//! separated by commas, or `-`. After the Data Abort, or any exception but
//! the first breakpoint, it writes `CASXI_HALTED` and halts.
//!
//! The images keep frame pointers, and the cold entry calls `kernel_main`
//! with `x29` 0, the root. The walk reads at most [`MAX_FRAMES`] records of
//! `x29` and `x30` and writes the return address of each but the outermost,
//! whose saved `x29` is the root and whose return address lies in the
//! assembly of the cold entry. It ends with `end` at the root, or before a
//! read with `depth` after [`MAX_FRAMES`] records, `alignment` at a frame
//! pointer that is not a multiple of 16, `bounds` at a record outside the
//! stack and `order` at a frame pointer not above the one before. It never
//! follows a return address. On the host the build is an empty program.

#![cfg_attr(all(target_arch = "aarch64", target_os = "none"), no_std, no_main)]

#[cfg(all(target_arch = "aarch64", target_os = "none"))]
mod aliases;

/// The most frame records that the walk reads, and so the most return
/// addresses that it writes.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
const MAX_FRAMES: usize = 16;

#[cfg(all(target_arch = "aarch64", target_os = "none"))]
mod image {
    use core::arch::asm;
    use core::panic::PanicInfo;
    use core::{fmt, ptr, slice};

    use super::MAX_FRAMES;
    use crate::aliases::{self, PAGE_BYTES, pattern};
    use krepi_arch::console::{self, PanicLocation};
    use krepi_arch::exception::{Class, Frame};
    use krepi_arch::mmu::{self, ImageSpans};
    use krepi_arch::{cache, cpu, fault};
    use krepi_pi5::self_check::{BuildId, translate};
    use krepi_pi5::{BOARD, CONSOLE_BOUNDS, uart10};

    /// The bits of `SCTLR_EL1` of the MMU (M, bit 0), the data cache (C,
    /// bit 2) and the instruction cache (I, bit 12).
    const MMU_AND_CACHES: u64 = (1 << 0) | (1 << 2) | (1 << 12);
    /// `MOVZ W0, #0` without its immediate, which bits 5 to 20 hold.
    const MOVZ_W0: u32 = 0x5280_0000;
    /// `RET`, a return through `x30`.
    const RET: u32 = 0xd65f_03c0;
    /// The values that the two published codes return.
    const RESULTS: [u32; 2] = [0x2a, 0x55];
    /// The offset of the invalidated range in `aliases::DATA`, 101 bytes
    /// below its middle, and its length.
    const RANGE: (u64, u64) = (1947, 200);
    /// The syndrome of `BRK #0xc5`: EC `0x3c`, IL 1, the immediate.
    const BRK_ESR: u64 = 0xf200_00c5;
    /// The fewest return addresses of the walk under the breakpoint: those
    /// of the records of `pi5_test_breakpoint` and `take_breakpoint`, which
    /// return into `take_breakpoint` and `kernel_main`.
    const BREAKPOINT_FRAMES: usize = 2;

    // The link script defines these symbols; only their addresses are read.
    unsafe extern "C" {
        static __text_start: u8;
        static __text_end: u8;
        static __build_id_start: u8;
        static __rodata_start: u8;
        static __rodata_end: u8;
        static __stack_guard: u8;
        static __stack_bottom: u8;
        static __stack_top: u8;
        static __image_end: u8;
    }

    /// The return addresses that a walk of the frame records wrote, from the
    /// innermost record out, their number and why it ended.
    #[derive(Clone, Copy, Default)]
    struct Trace {
        returns: [u64; MAX_FRAMES],
        count: usize,
        stop: &'static str,
    }

    /// The exceptions that the dispatch has taken.
    static mut EXCEPTIONS: u64 = 0;
    /// `ELR_EL1`, `ESR_EL1`, `x30` and the walk of the breakpoint, when it
    /// was the first exception.
    static mut BREAKPOINT: Option<(u64, u64, u64, Trace)> = None;
    /// What the read of the unmapped page returned, which it never does.
    static mut UNMAPPED_VALUE: u64 = 0;

    /// Reads a static of the image.
    fn load<T: Copy>(source: *const T) -> T {
        // SAFETY: `source` is an aligned, initialized static of this image;
        // only CPU 0 runs, and the dispatch, the only other code that
        // accesses it, does not run during the read.
        unsafe { ptr::read_volatile(source) }
    }

    /// Writes a static of the image.
    fn store<T>(destination: *mut T, value: T) {
        // SAFETY: as in `load`.
        unsafe { ptr::write_volatile(destination, value) }
    }

    /// The address of a link symbol.
    fn symbol(symbol: *const u8) -> u64 {
        symbol.addr() as u64
    }

    /// The Rust entry of the build, which `_start` calls once on CPU 0.
    #[unsafe(no_mangle)]
    extern "C" fn kernel_main(_dtb: u64, _level: u64, _control: u64, _start: u64) -> ! {
        uart10::init();
        let control = cpu::system_control();
        assert!(cpu::exception_level() == 1, "kernel requires EL1");
        assert!(control & MMU_AND_CACHES == 0, "MMU/cache must be off");
        assert!(control & (1 << 25) == 0, "EL1 data must be little-endian");
        let bits = mmu::physical_width();
        assert!(bits == Some(40), "unsupported physical address size");
        uart10::print(format_args!(
            "CASXI_BOOT kernel=krepi board={BOARD} el=1 build={}\n",
            build_id()
        ));
        uart10::print(format_args!("CASXI_TEST image=pi5-test\n"));
        let image = ImageSpans {
            text_start: symbol(&raw const __text_start),
            text_end: symbol(&raw const __text_end),
            rodata_start: symbol(&raw const __rodata_start),
            rodata_end: symbol(&raw const __rodata_end),
            stack_guard: symbol(&raw const __stack_guard),
            stack_bottom: symbol(&raw const __stack_bottom),
            image_end: symbol(&raw const __image_end),
        };
        aliases::build(&image);
        // SAFETY: as checked above, with every exception masked by the cold
        // entry and only CPU 0 running; `build` has written the tables for
        // the link symbols of this image, which the firmware wrote to the
        // point of coherency and this CPU only with the caches off.
        unsafe { aliases::enable(&image) };
        check_code_publication();
        check_page_change();
        check_invalidate_to_poc();
        take_breakpoint();
        take_data_abort()
    }

    /// The GNU build-id of the build, from the note at `__build_id_start`.
    ///
    /// # Panics
    ///
    /// Panics with `build-id note malformed` when the note is not a SHA-1
    /// GNU build-id, which the link script and the build script exclude.
    fn build_id() -> BuildId {
        // SAFETY: the link script places the 36 bytes of the build-id note at
        // `__build_id_start` in the read-only data of the image, which
        // nothing writes; a byte slice needs no alignment.
        let note = unsafe { slice::from_raw_parts(&raw const __build_id_start, 36) };
        let Some(id) = BuildId::from_note(note) else {
            panic!("build-id note malformed")
        };
        id
    }

    /// The failure mask of `checks`: bit `n` is set when check `n` is false.
    /// Check 0 of each mask is that the MMU and both caches are on.
    fn failures(checks: &[bool]) -> u64 {
        let on = cpu::system_control() & MMU_AND_CACHES == MMU_AND_CACHES;
        (core::iter::once(&on).chain(checks).enumerate())
            .filter(|(_, held)| !**held)
            .fold(0, |mask, (bit, _)| mask | 1 << bit)
    }

    /// The cache type register `CTR_EL0`.
    fn cache_type() -> u64 {
        let value: u64;
        // SAFETY: EL1 reads `CTR_EL0` unless `HCR_EL2.TID2` traps it, which
        // the cold entry leaves clear. The read has no side effect and
        // touches no memory, the stack or the flags.
        unsafe {
            asm!("mrs {}, ctr_el0", out(reg) value, options(nomem, nostack, preserves_flags))
        };
        value
    }

    /// Writes `MOVZ W0, #value` and `RET` at `written`, cleans them there and
    /// invalidates them at `executed`, the executable alias, and calls them:
    /// the value that they return.
    fn publish_and_call(written: *mut u32, executed: u64, value: u32) -> u32 {
        // SAFETY: `written` and the word after it lie in `aliases::CODE`, a
        // frame of this image that only this code accesses, on CPU 0 alone,
        // and that the image mapping keeps writable.
        unsafe {
            ptr::write_volatile(written, MOVZ_W0 | (value << 5));
            ptr::write_volatile(written.add(1), RET);
        }
        cache::clean_code_to_pou(written as u64, 8);
        cache::invalidate_code_to_pou(executed, 8);
        let code = ptr::with_exposed_provenance::<()>(executed as usize);
        // SAFETY: the clean and the invalidation have published the two words
        // at `executed`, in the executable alias of the frame, on this CPU,
        // the only one, and the `ISB` of the invalidation has synchronized it.
        // The code writes only `w0` and returns through `x30`.
        let function = unsafe { core::mem::transmute::<*const (), extern "C" fn() -> u32>(code) };
        function()
    }

    /// The check `code-publication`, with `line=<bytes> code=0x<16>
    /// first=0x<8> second=0x<8> ctr=0x<16> par=0x<16>,0x<16>`: the smallest
    /// instruction cache line, the executable address of the code, which
    /// straddles two lines (bit 1), what the two calls returned (bits 2 and
    /// 3), and, as readings, `CTR_EL0` and the `PAR_EL1` of the written and
    /// the executable address.
    fn check_code_publication() {
        let ctr = cache_type();
        let line = 4_u64 << (ctr & 15);
        let offset = (line.min(2048) / 4 - 1) as usize;
        let written = (&raw mut aliases::CODE).cast::<u32>().wrapping_add(offset);
        let executed = aliases::CODE_ALIAS + 4 * offset as u64;
        let first = publish_and_call(written, executed, RESULTS[0]);
        let second = publish_and_call(written, executed, RESULTS[1]);
        let failures = failures(&[
            (executed + 4).is_multiple_of(line),
            first == RESULTS[0],
            second == RESULTS[1],
        ]);
        let par = [written.addr() as u64, executed].map(translate);
        uart10::print(format_args!(
            "CASXI_CHECK name=code-publication failures={failures:#018x} line={line} \
             code={executed:#018x} first={first:#010x} second={second:#010x} ctr={ctr:#018x} \
             par={:#018x},{:#018x}\n",
            par[0], par[1]
        ));
    }

    /// Reads the first word of `aliases::REMAPPED`.
    fn read_remapped() -> u64 {
        let word = ptr::with_exposed_provenance::<u64>(aliases::REMAPPED as usize);
        // SAFETY: `REMAPPED` maps `FRAME_A` or `FRAME_B` readable, frames of
        // this image that only this code accesses.
        unsafe { ptr::read_volatile(word) }
    }

    /// The check `tlb-page-change`, with `page=0x<16> first=0x<16>
    /// second=0x<16>`: the page and the words that it read (bits 1 and 2)
    /// through `FRAME_A`, which fills the TLB, and, after an invalid entry,
    /// `cache::invalidate_tlb_page` and the entry of `FRAME_B` with `DSB ISH`
    /// and `ISB`, through `FRAME_B`; bit 3 when a frame lost its word.
    fn check_page_change() {
        let first = read_remapped();
        aliases::remap(None);
        cache::invalidate_tlb_page(aliases::REMAPPED);
        aliases::remap(Some(&raw const aliases::FRAME_B));
        // SAFETY: `DSB ISH` completes the write of the new entry for the
        // table walks and `ISB` makes the next access translate after it;
        // neither changes memory, the stack or the flags, and the asm is not
        // `nomem`, so that the write of the entry stays before it.
        unsafe { asm!("dsb ish", "isb", options(nostack, preserves_flags)) };
        let second = read_remapped();
        let frames = [&raw const aliases::FRAME_A, &raw const aliases::FRAME_B];
        let failures = failures(&[
            first == aliases::WORDS[0],
            second == aliases::WORDS[1],
            frames.map(|frame| aliases::load(frame, 0)) == aliases::WORDS,
        ]);
        uart10::print(format_args!(
            "CASXI_CHECK name=tlb-page-change failures={failures:#018x} page={:#018x} \
             first={first:#018x} second={second:#018x}\n",
            aliases::REMAPPED
        ));
    }

    /// Byte `index` of `aliases::DATA` read through its alias at `base`.
    fn read_byte(base: u64, index: usize) -> u8 {
        let byte = ptr::with_exposed_provenance::<u8>(base as usize + index);
        // SAFETY: `base` is a readable alias of `aliases::DATA`, a frame of
        // this image that only this code accesses, and `index` lies in it.
        unsafe { ptr::read_volatile(byte) }
    }

    /// The check `invalidate-to-poc`, with `line=<bytes> start=0x<16>
    /// end=0x<16> stale=<n> par=0x<16>,0x<16>`: the smallest data cache line,
    /// the range, and, as readings, the bytes outside its lines that the
    /// cacheable alias still reads in the first pattern at the end, which the
    /// caches kept, and the `PAR_EL1` of the cacheable and the Non-cacheable
    /// alias. The build reads `aliases::DATA` through its image mapping,
    /// which fills the caches with clean lines of the first pattern (bit 1),
    /// writes the second pattern through `aliases::UNCACHED`, invalidates
    /// [`RANGE`], whose ends lie inside lines (bits 2 and 3) and which spans
    /// two lines (bit 4), with `cache::invalidate_to_poc`, and reads the
    /// second pattern in every byte of those lines through both aliases (bits
    /// 5 and 6).
    fn check_invalidate_to_poc() {
        let (cached, uncached) = (
            aliases::address(&raw const aliases::DATA),
            aliases::UNCACHED,
        );
        let old = (0..PAGE_BYTES).all(|index| read_byte(cached, index) == pattern(index, true));
        // SAFETY: `DMB SY` orders the reads through the cacheable alias before
        // the writes through the Non-cacheable one, as accesses with mismatched
        // attributes require; it changes no memory, the stack or the flags, and
        // it is not `nomem`, so that the accesses stay on their sides of it.
        unsafe { asm!("dmb sy", options(nostack, preserves_flags)) };
        let target = ptr::with_exposed_provenance_mut::<u8>(uncached as usize);
        for index in 0..PAGE_BYTES {
            // SAFETY: as for `read_byte`, in the writable alias `UNCACHED`.
            unsafe { ptr::write_volatile(target.add(index), pattern(index, false)) };
        }
        let line = 4_u64 << ((cache_type() >> 16) & 15);
        let (start, end) = (cached + RANGE.0, cached + RANGE.0 + RANGE.1);
        // SAFETY: the range lies in `aliases::DATA`, a page-aligned frame that
        // only this code uses, so the image owns the blocks of 2 KiB that it
        // touches; the frame was written only with the caches off or through
        // `UNCACHED`, so its cached lines are clean. Its mapping is writable.
        unsafe { cache::invalidate_to_poc(start, RANGE.1) };
        let lines =
            (RANGE.0 / line * line) as usize..(RANGE.0 + RANGE.1).next_multiple_of(line) as usize;
        let second = |base| {
            lines
                .clone()
                .all(|index| read_byte(base, index) == pattern(index, false))
        };
        let stale = (0..PAGE_BYTES)
            .filter(|&index| {
                !lines.contains(&index) && read_byte(cached, index) == pattern(index, true)
            })
            .count();
        let failures = failures(&[
            old,
            !start.is_multiple_of(line),
            !end.is_multiple_of(line),
            (end - 1) / line > start / line,
            second(cached),
            second(uncached),
        ]);
        let par = [cached, uncached].map(translate);
        uart10::print(format_args!(
            "CASXI_CHECK name=invalidate-to-poc failures={failures:#018x} line={line} \
             start={start:#018x} end={end:#018x} stale={stale} par={:#018x},{:#018x}\n",
            par[0], par[1]
        ));
    }

    /// The breakpoint, `BRK #0xc5` after the frame record of the function:
    /// the address of the `BRK`, once the dispatch has returned past it.
    #[unsafe(no_mangle)]
    #[inline(never)]
    extern "C" fn pi5_test_breakpoint() -> u64 {
        let site: u64;
        // SAFETY: `ADR` writes only the output register; the dispatch takes
        // the breakpoint on the stack and returns past it with every register
        // as it was. The asm is not `nomem`: the dispatch writes statics.
        unsafe { asm!("adr {site}, 2f", "2:", "brk #0xc5", site = out(reg) site) };
        site
    }

    /// Takes the breakpoint and writes the check `breakpoint`: the dispatch
    /// took it alone (bit 1), with `ELR_EL1` at the `BRK` (bit 2) and its
    /// syndrome (bit 3), and the walk ended at the root (bit 4) with at
    /// least [`BREAKPOINT_FRAMES`] return addresses (bit 5), the first equal
    /// to `x30` (bit 6).
    #[inline(never)]
    fn take_breakpoint() {
        let site = pi5_test_breakpoint();
        let checks = match load(&raw const BREAKPOINT) {
            Some((elr, esr, lr, trace)) => [
                load(&raw const EXCEPTIONS) == 1,
                elr == site,
                esr == BRK_ESR,
                trace.stop == "end",
                trace.count >= BREAKPOINT_FRAMES,
                trace.returns[0] == lr,
            ],
            None => [false; 6],
        };
        let failures = failures(&checks);
        uart10::print(format_args!(
            "CASXI_CHECK name=breakpoint failures={failures:#018x}\n"
        ));
    }

    /// Reads the word at `address` with one `LDR` of this file, so that the
    /// line of the faulting instruction is a line of the build.
    #[unsafe(no_mangle)]
    #[inline(never)]
    extern "C" fn pi5_test_unmapped_read(address: u64) -> u64 {
        let value: u64;
        // SAFETY: `address` is `aliases::UNMAPPED`, which no entry maps, so
        // the `LDR` faults without reading memory and the dispatch halts.
        unsafe {
            asm!("ldr {}, [{}]", out(reg) value, in(reg) address, options(readonly, nostack))
        };
        value
    }

    /// Takes the Data Abort on `aliases::UNMAPPED`, after which the dispatch
    /// halts.
    ///
    /// # Panics
    ///
    /// Panics with `unmapped page read` should the read return.
    #[inline(never)]
    fn take_data_abort() -> ! {
        let value = pi5_test_unmapped_read(aliases::UNMAPPED);
        store(&raw mut UNMAPPED_VALUE, value);
        panic!("unmapped page read")
    }

    /// The walk of the frame records from the frame pointer `fp`, as the
    /// module documentation describes it: the return address of a record
    /// whose saved frame pointer is the root is not written.
    fn walk(mut fp: u64) -> Trace {
        let stack = symbol(&raw const __stack_bottom)..symbol(&raw const __stack_top);
        let (mut trace, mut floor) = (Trace::default(), stack.start);
        loop {
            let stops = [
                (fp == 0, "end"),
                (trace.count == MAX_FRAMES, "depth"),
                (!fp.is_multiple_of(16), "alignment"),
                (fp < stack.start || fp > stack.end - 16, "bounds"),
                (fp < floor, "order"),
            ];
            if let Some((_, stop)) = stops.into_iter().find(|(ended, _)| *ended) {
                return Trace { stop, ..trace };
            }
            let record = ptr::with_exposed_provenance::<[u64; 2]>(fp as usize);
            // SAFETY: the 16 bytes at `fp`, a multiple of 16, lie in the stack
            // of the image, which the tables map and only this CPU uses.
            let [next, address] = unsafe { ptr::read_volatile(record) };
            if next != 0 {
                trace.returns[trace.count] = address;
                trace.count += 1;
            }
            (floor, fp) = (fp + 16, next);
        }
    }

    /// The return addresses of a walk as the trace record lists them.
    struct Returns<'a>(&'a [u64]);

    impl fmt::Display for Returns<'_> {
        fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
            if self.0.is_empty() {
                return formatter.write_str("-");
            }
            for (index, address) in self.0.iter().enumerate() {
                let comma = if index > 0 { "," } else { "" };
                write!(formatter, "{comma}{address:#018x}")?;
            }
            Ok(())
        }
    }

    /// Writes the exception record of `frame`, after which the code may go
    /// on; a write that fails writes the failure marker and halts.
    fn report_exception(frame: &Frame) {
        let frequency = cpu::counter_frequency();
        let counter = cpu::physical_counter;
        let result = fault::report(frame, &CONSOLE_BOUNDS, frequency, counter, uart10::try_put);
        if let Err(error) = result {
            let _ = console::report_failure(error, &CONSOLE_BOUNDS, uart10::try_put);
            cpu::halt()
        }
    }

    /// The exception dispatch, which the vectors call with every exception
    /// masked, as the module documentation describes it.
    #[unsafe(no_mangle)]
    extern "C" fn exception_dispatch(frame: &mut Frame) {
        let taken = load(&raw const EXCEPTIONS) + 1;
        store(&raw mut EXCEPTIONS, taken);
        report_exception(frame);
        let class = Class::of(frame.vector, frame.esr);
        let (fp, lr) = (frame.x[29], frame.x[30]);
        let trace = walk(fp);
        let returns = Returns(&trace.returns[..trace.count]);
        uart10::print(format_args!(
            "CASXI_TRACE class={} pc={:#018x} lr={lr:#018x} fp={fp:#018x} frames={} stop={} \
             returns={returns}\n",
            class.name(),
            frame.elr,
            trace.count,
            trace.stop
        ));
        if taken == 1 && class == Class::Brk {
            let seen = (frame.elr, frame.esr, lr, trace);
            store(&raw mut BREAKPOINT, Some(seen));
            frame.elr += 4;
            return;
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
