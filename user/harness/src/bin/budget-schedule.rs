//! The root program of the test image of budgets and scheduling: each of
//! its processes, one thread of a class of the scheduler, spins at EL0 and
//! makes no call, so that it is ready whenever the scheduler passes over
//! it, and runs only when the image enters it.
//!
//! Feature: krepi.kernel.scheduling
//!
//! The image ends the case itself, after the periods that it observes. On
//! the host it is an empty program.

#![cfg_attr(target_os = "none", no_std, no_main)]

#[cfg(target_os = "none")]
mod spin {
    // The entry `_start` and the panic handler of the harness.
    use krepi_harness as _;

    /// The program's entry, which `_start` calls with the OR of `x0` to
    /// `x30`, the stack pointer and `NZCV`.
    #[unsafe(no_mangle)]
    extern "C" fn root_main(_: u64, _: u64, _: u64) -> ! {
        loop {
            core::hint::spin_loop()
        }
    }
}

#[cfg(not(target_os = "none"))]
fn main() {}
