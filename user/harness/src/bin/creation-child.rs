//! The program of the child that the program `creation` stages, whose boot bundle
//! holds its ELF file. No operation commits a child yet (planned), so nothing
//! runs it. It has a segment of each access that an image may have, and sleeps.
//!
//! Feature: krepi.kernel.creation

#![cfg_attr(target_os = "none", no_std, no_main)]

#[cfg(target_os = "none")]
mod child {
    use core::ptr::{read_volatile, write_volatile};
    use krepi_abi::operation::SLEEP;
    use krepi_harness::operate;

    /// A constant of the R segment.
    static CONSTANT: u64 = 0x5245_4144_2d4f_4e4c;
    /// A value of the RW segment.
    static mut DATA: u64 = 0x5752_4954_4142_4c45;

    /// The program's entry, which `_start` calls.
    #[unsafe(no_mangle)]
    extern "C" fn root_main(_: u64, _: u64, _: u64) -> ! {
        // SAFETY: the statics are the program's own, and only this function,
        // which runs once, uses them.
        unsafe { write_volatile(&raw mut DATA, read_volatile(&raw const CONSTANT)) };
        loop {
            operate(SLEEP, [u64::MAX, 0, 0, 0, 0]);
        }
    }
}

#[cfg(not(target_os = "none"))]
fn main() {}
