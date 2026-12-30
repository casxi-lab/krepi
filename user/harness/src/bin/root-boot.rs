//! The root program of the test image `root-boot`: it checks at
//! EL0 what the kernel gave it and reports the self-checks `root-handles`,
//! `first-registers`, `boot-information`, `bundle-directory`,
//! `root-segments` and `virtual-counter` in that order, then ends the case.
//!
//! Feature: krepi.kernel.user-execution
//!
//! It makes every other check before `root-handles`, so that its segments
//! still hold the bytes of the bundle when it compares them: the RX, RO and
//! RW segments of the directory each with the bytes of its file, and zeros
//! after them; its code in an RX segment; a constant in the RO segment; a
//! value with bytes in the file and zeroed values in the RW segment, each
//! readable and then writable; and the bottom and the frame of its stack
//! writable. On the host it is an empty program.

#![cfg_attr(target_os = "none", no_std, no_main)]

#[cfg(target_os = "none")]
mod root {
    use core::ptr::{read_volatile, write_volatile};
    use krepi_harness::{
        BOOT_INFO, BUNDLE_WINDOW, HEADER_BYTES, PAGE, RO, ROOT_STACK_PAGES, ROOT_STACK_TOP, RW, RX,
        boot_information, bundle_directory, check, check_root_handles, counter, finish,
        first_registers, le64, loaded, mapped, segments,
    };

    unsafe extern "C" {
        /// The root entry of the harness.
        fn _start() -> !;
    }

    /// The value of the constant of the RO segment.
    const CONSTANT_VALUE: [u64; 2] = [0x5245_4144_2d4f_4e4c, 0x0123_4567_89ab_cdef];
    /// The first value of the RW segment with bytes in the file.
    const DATA_VALUE: u64 = 0x5752_4954_4142_4c45;
    /// A constant of the RO segment.
    static CONSTANT: [u64; 2] = CONSTANT_VALUE;
    /// A value of the RW segment with bytes in the file.
    static mut DATA: [u64; 2] = [DATA_VALUE, 0xfedc_ba98_7654_3210];
    /// Zeroed values of the RW segment, with no bytes in the file.
    static mut ZEROS: [u64; 4] = [0; 4];
    /// The value that the checks write.
    const WRITTEN: u64 = 0x5752_4954_5445_4e21;

    /// Whether the value at `pointer` is `value`, and [`WRITTEN`] after the
    /// function writes it there.
    ///
    /// # Safety
    ///
    /// `pointer` is valid for reads and writes and nothing else uses it.
    unsafe fn round_trip(pointer: *mut u64, value: u64) -> bool {
        // SAFETY: as the caller states.
        unsafe {
            let read = read_volatile(pointer);
            write_volatile(pointer, WRITTEN);
            read == value && read_volatile(pointer) == WRITTEN
        }
    }

    /// The checks of `root-segments` for the bundle `bundle`.
    fn root_segments(bundle: &[u8]) -> [bool; 6] {
        let (mut all, mut accesses) = (true, 0);
        for segment in segments(bundle) {
            // SAFETY: the kernel maps each root's segment of the directory
            // for reads at EL0, at a nonzero address, and the program writes
            // none of them before the slice is dropped at the end of this
            // iteration. A segment can hold several statics of the program;
            // reading them as one range of bytes holds on the bare-metal
            // target, whose memory is the plain bytes that the kernel maps.
            let memory = unsafe { mapped(segment.address, segment.memory_bytes) };
            all &= loaded(bundle, &segment, memory);
            accesses |= 1 << segment.access;
        }
        let find = |access| segments(bundle).find(|segment| segment.access == access);
        let (code, constant) = (find(RX), find(RO));
        let main = (root_segments as *const ()).addr() as u64;
        let constant_at = (&raw const CONSTANT).addr() as u64;
        let data = &raw mut DATA;
        let zeros = &raw mut ZEROS;
        let (data_at, zeros_at) = (data.addr() as u64, zeros.addr() as u64);
        let (start, end) = find(RW).map_or((0, 0), |segment| {
            (segment.address, segment.address + segment.file_bytes)
        });
        let bottom = core::ptr::with_exposed_provenance_mut::<u64>(
            (ROOT_STACK_TOP - ROOT_STACK_PAGES * PAGE) as usize,
        );
        let mut frame = 0;
        let frame_at = (&raw const frame).addr() as u64;
        // SAFETY: the statics are the program's own, and only this function,
        // which runs once, uses them; the stack pages below its top are the
        // program's, and the frames above its bottom page do not reach it.
        unsafe {
            [
                all && accesses == (1 << RX) | (1 << RO) | (1 << RW),
                code.is_some_and(|segment| segment.holds(main)),
                constant.is_some_and(|segment| segment.holds(constant_at))
                    && read_volatile(&raw const CONSTANT) == CONSTANT_VALUE,
                data_at >= start && data_at + 16 <= end && round_trip(data.cast(), DATA_VALUE),
                zeros_at >= end
                    && find(RW).is_some_and(|segment| segment.holds(zeros_at + 31))
                    && round_trip(zeros.cast(), 0),
                round_trip(bottom, 0)
                    && round_trip(&raw mut frame, 0)
                    && (ROOT_STACK_TOP - ROOT_STACK_PAGES * PAGE..ROOT_STACK_TOP)
                        .contains(&frame_at),
            ]
        }
    }

    /// The program's entry, which `_start` calls with the OR of `x0` to
    /// `x30`, the stack pointer and `NZCV` that it found.
    #[unsafe(no_mangle)]
    extern "C" fn root_main(registers: u64, stack: u64, flags: u64) -> ! {
        // SAFETY: the kernel maps the boot information and the bundle, from
        // its directory, for reads at EL0, and nothing writes them.
        let (info, header) = unsafe {
            (
                mapped(BOOT_INFO, HEADER_BYTES),
                mapped(BUNDLE_WINDOW, HEADER_BYTES),
            )
        };
        // SAFETY: as above, for the bytes of the bundle that its header
        // gives.
        let bundle = unsafe { mapped(BUNDLE_WINDOW, le64(header, 24)) };
        let entry = (_start as *const ()).addr() as u64;
        let first = first_registers(registers, stack, flags);
        let information = boot_information(info, bundle);
        let directory = bundle_directory(bundle, entry);
        let segments = root_segments(bundle);
        let (before, after, frequency) = counter();
        check_root_handles();
        check("first-registers", &first);
        check("boot-information", &information);
        check("bundle-directory", &directory);
        check("root-segments", &segments);
        check("virtual-counter", &[after >= before, frequency != 0]);
        finish()
    }
}

#[cfg(not(target_os = "none"))]
fn main() {}
