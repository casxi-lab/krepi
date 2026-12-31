//! The AArch64 processor layer of the krepi kernel, with the ARM interrupt
//! controller and timer that the boards share.
//!
//! The crate holds the cold entry of an image, `_start`, which the link
//! script of each image places at the start of its RAM and which drops a
//! CPU that enters at EL2 to EL1, the exception vectors of EL1 with the
//! frame that they save, the functions that read the processor registers
//! of EL1, wait for an interrupt and halt the executing CPU, the cache and TLB
//! maintenance of the executing CPU by address with the cache-line walks of a
//! range, the adapter of the page tables, which executes the write plans of the
//! provable core `krepi-kernel`, turns the MMU on and zeroes frames through
//! the direct map, the adapter of frame plans, which copies bytes of the boot
//! bundle into a frame or zeroes one, the adapter of address spaces, with the
//! entry from EL0, the return to it and the EL0 controls, the adapter of saved contexts,
//! with the save and the restore of the FP/SIMD and TLS registers of EL0
//! and the switch of their access, the per-CPU record with the budget
//! ledger and the scheduler record of the core, which it lends with the
//! interrupts of the CPU masked, the GICv2 driver, the generic timer, the
//! bounded writes of the serial console and the exception record.
//! The board crates give the addresses of the controller, the interrupt IDs
//! and the timer that they use, the UART under the console and its bounds,
//! and the pools and the plans of their kernel tables, and build their
//! images on it.
//!
//! The assembly, the register accesses, the maintenance instructions and
//! the MMIO mean something only on the bare-metal AArch64 target, so their
//! modules, and the parts of the adapter that touch the hardware, are
//! compiled only for `target_arch = "aarch64"` with `target_os = "none"`.
//! On the host, where the repository checks build, lint and test the
//! workspace, the crate holds the exception frame, the classes of
//! exceptions, the cache-line walks of a range, the plan cursors of the
//! adapter, the checks of a frame plan, the per-CPU record without its
//! statics, the console logic and the exception record, which its tests run
//! with the register values of the adapter and with a device and a counter as
//! callbacks. The host side also holds the conversion of a timer deadline in
//! the virtual count into the compare value of the physical timer, without the
//! register writes of the timer.

#![cfg_attr(not(test), no_std)]

#[cfg(all(target_arch = "aarch64", target_os = "none"))]
mod boot;
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub mod cache;
pub mod cache_range;
pub mod console;
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub mod cpu;
pub mod el0;
pub mod exception;
pub mod fault;
pub mod fpsimd;
#[cfg(any(test, all(target_arch = "aarch64", target_os = "none")))]
pub mod frames;
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub mod gic;
pub mod mmu;
pub mod percpu;
pub mod timer;
