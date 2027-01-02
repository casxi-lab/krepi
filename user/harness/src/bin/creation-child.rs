//! The program of the two children that the program `creation` creates, whose boot
//! bundle holds its ELF file. It has a segment of each access that an image may have.
//!
//! Feature: krepi.kernel.creation
//!
//! The child reports three self-checks, two of them about what it starts with. Bits
//! 0 to 2 of `child-image` are its first registers, all 0, the top of its stack and clear
//! flags; bits 3 to 5 the constant of its R segment, the zeros after the bytes of
//! the file in its RW segment and the zeros of its stack; and bits 6 to 8 the value
//! with bytes in the file, the last of those zeros and the first of the stack, each
//! read, written and read back. Bit 0 of `child-handles` is about its first call,
//! by which the kernel has counted one entry of its thread; bits 1 and 2 about a
//! derivation with every right from its process at `0@1` and from its thread at
//! `1@1`; bit 3 about its grant in slot 2, which it may not copy; and bit 4 about
//! slot 3, which is empty.
//!
//! The third, `child-memory`, is about private memory of its own, of which its share
//! allows one page. Bit 0 is the first region, of two pages, at the start of the
//! window, as in every process; bit 1 the commit of both, refused; bit 2 that of the
//! first; bit 3 its zeros; bit 4 a value in each word, written and read back; and
//! bit 5 the release.
//!
//! Then the child calls the endpoint of its grant, as the runtime of a program does before
//! its main function, and the root replies with its start information, two words, which are
//! those of the call in the other order. The child closes its grant; the root closes its own
//! capability to the same endpoint after the reply, so the endpoint goes with the later of
//! the two, which the root finds in the counts of the pools. At last the child exits with the
//! mask of its failed checks of the reply, in bit 0, and of the close, in bit 1. The root
//! reads this code, 0, by a query, kills the child to its end and reaps it.

#![cfg_attr(target_os = "none", no_std, no_main)]

#[cfg(target_os = "none")]
mod child {
    use core::ptr::{read_volatile, with_exposed_provenance_mut};
    use krepi_abi::IMAGE_BASE;
    use krepi_abi::operation::{CLOSE, COPY, EXIT};
    use krepi_abi::status::{INVALID_HANDLE, OK, OVERFLOW, PERMISSION_DENIED};
    use krepi_harness::{PAGE, STATE, VM_START, WORDS as MESSAGE, call, check, commit, failures};
    use krepi_harness::{first_handles, handle, holds, ipc_call, operate, release, reserve};
    use krepi_harness::{reserved, round_trip, write};

    /// The top of the initial stack, the end of an image window of 512 pages, and
    /// its pages, those of the capacity record of the image.
    const STACK_TOP: u64 = IMAGE_BASE + 512 * PAGE;
    const STACK_PAGES: u64 = 4;
    /// The words of a page.
    const WORDS: usize = 512;
    /// A constant of the R segment.
    const CONSTANT_VALUE: u64 = 0x5245_4144_2d4f_4e4c;
    static CONSTANT: u64 = CONSTANT_VALUE;
    /// A value of the RW segment with bytes in the file.
    const DATA_VALUE: u64 = 0x5752_4954_4142_4c45;
    static mut DATA: u64 = DATA_VALUE;
    /// Zeros of the RW segment, from the page of that value to one without a byte
    /// in the file.
    static mut ZEROS: [u64; 2 * WORDS] = [0; 2 * WORDS];

    /// Whether the `count` words from `start` on are 0.
    ///
    /// # Safety
    ///
    /// They are valid for reads and nothing else uses them.
    unsafe fn zero(start: *const u64, count: usize) -> bool {
        // SAFETY: as the caller states.
        (0..count).all(|at| unsafe { read_volatile(start.add(at)) } == 0)
    }

    /// The checks of `child-image`, for the OR of `x0` to `x30`, the stack pointer
    /// and `NZCV` at the first instruction.
    fn image(registers: u64, stack: u64, flags: u64) -> [bool; 9] {
        let bottom = with_exposed_provenance_mut((STACK_TOP - STACK_PAGES * PAGE) as usize);
        let zeros = (&raw mut ZEROS).cast::<u64>();
        // SAFETY: the statics are the program's own, and only this function, which
        // runs once, uses them. The kernel maps the four pages below the top of the
        // stack for reads and writes at EL0, and the frames of the program so far lie
        // in the highest of them, above the three that the function uses.
        unsafe {
            [
                registers == 0,
                stack == STACK_TOP,
                flags == 0,
                read_volatile(&raw const CONSTANT) == CONSTANT_VALUE,
                zero(zeros, 2 * WORDS),
                zero(bottom, 3 * WORDS),
                round_trip(&raw mut DATA, DATA_VALUE),
                round_trip(zeros.add(2 * WORDS - 1), 0),
                round_trip(bottom, 0),
            ]
        }
    }

    /// The checks of `child-memory`.
    fn memory() -> [bool; 6] {
        [
            reserve(0, 2) == reserved(VM_START),
            commit(VM_START, 2) == [OVERFLOW, 0, 0, 0, 0, 0],
            commit(VM_START, 1) == [0; 6],
            holds(VM_START, 1, |_| 0),
            write(VM_START, 1, |address| address),
            release(VM_START) == [0; 6],
        ]
    }

    /// The status of a copy of the capability `source` into the empty slot 254.
    fn copy(source: u64) -> u64 {
        operate(COPY, [source, 254, 0, 0, 0])[0]
    }

    /// The program's entry, which `_start` calls with the OR of `x0` to `x30`, the
    /// stack pointer and `NZCV` that it found.
    #[unsafe(no_mangle)]
    extern "C" fn root_main(registers: u64, stack: u64, flags: u64) -> ! {
        let first = call(STATE, 0, 0) == (0, 1);
        check("child-image", &image(registers, stack, flags));
        // The handles of a new process are those of the root: its process at `0@1`
        // and its thread at `1@1`.
        let [process, thread] = first_handles();
        let grant = handle(2, 1);
        let given = copy(grant) == PERMISSION_DENIED;
        let empty = copy(handle(3, 1)) == INVALID_HANDLE;
        check("child-handles", &[first, process, thread, given, empty]);
        check("child-memory", &memory());
        let start = ipc_call(grant, MESSAGE, 0, [0; 2]);
        let told = start == [OK, MESSAGE[1], MESSAGE[0], 0, 0, 0];
        let closed = operate(CLOSE, [grant, 0, 0, 0, 0]) == [0; 6];
        operate(EXIT, [failures(&[told, closed]), 0, 0, 0, 0]);
        panic!("the child runs on")
    }
}

#[cfg(not(target_os = "none"))]
fn main() {}
