//! The program of the processes of the test image of the reuse of ASIDs:
//! each reads the value of the file at `VALUE`, writes a value of its own
//! from the token that it finds in `x0` and reads it back, reports the
//! self-check `round` and ends.
//!
//! Feature: krepi.kernel.user-execution
//!
//! On the host it is an empty program.

#![cfg_attr(target_os = "none", no_std, no_main)]

#[cfg(target_os = "none")]
mod round {
    use core::ptr::{read_volatile, write_volatile};
    use krepi_harness::{EXIT, call, check};

    /// The value of `VALUE` in the file.
    const INITIAL: u64 = 0x494e_4954_4941_4c21;

    /// A value of the RW segment with bytes in the file.
    static mut VALUE: u64 = INITIAL;

    /// The program's entry, which `_start` calls with the OR of `x0` to
    /// `x30`, the token of the process, the stack pointer and `NZCV`.
    #[unsafe(no_mangle)]
    extern "C" fn root_main(token: u64, _: u64, _: u64) -> ! {
        let value = &raw mut VALUE;
        // SAFETY: `VALUE` is the process's own, and only this function,
        // which runs once, uses it.
        let (before, after) = unsafe {
            let before = read_volatile(value);
            write_volatile(value, !token);
            (before, read_volatile(value))
        };
        check("round", &[before == INITIAL, after == !token]);
        call(EXIT, 0, 0);
        panic!("ended process ran")
    }
}

#[cfg(not(target_os = "none"))]
fn main() {}
