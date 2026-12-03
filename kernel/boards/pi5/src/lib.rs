//! The Raspberry Pi 5 board support of the krepi kernel: the UART10 serial
//! console, which keeps the settings of the firmware, the wiring of the
//! GIC-400 and of the EL1 physical timer, the resources of the device tree
//! that the firmware hands over, the hand-over itself, which builds the
//! kernel tables and turns the MMU on with the caches on, the checks of the
//! default image, the boot wiring of the object table, which carves its
//! storage, and the platform parameters of the board.
//!
//! Feature: krepi.platform.pi5-boot
//!
//! The addresses and values here are those of the Raspberry Pi 5 with its
//! BCM2712 and its four Cortex-A76 cores, of which only CPU 0 runs. They are
//! not QEMU virt values and are never used for it.
//!
//! The firmware loads the image at `0x8_0000` and the device tree at the
//! address that `config.txt` gives, and enters `_start` of `krepi-arch` at
//! EL2 with the address of the tree in `x0`. The cold entry drops to EL1 and
//! passes `x0` on unchanged; the board takes the tree from it and never
//! from a constant. The resources of the tree in [`resources`], the parts of
//! the hand-over in [`handover`] that compute its bounds, the settings of
//! the UART in [`uart10`], the evaluation of the checks in [`self_check`]
//! and the default capacity record, the page ownership table and the
//! carving with a given zeroing in [`object_wiring`] are plain code that the
//! host tests run. The register accesses, the interrupt wiring,
//! [`interrupts`], the hand-over itself, `handover::wire`, and the boot
//! wiring of the object table, `object_wiring::carve`, are compiled only for
//! the bare-metal target.

#![cfg_attr(not(test), no_std)]

pub mod handover;
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub mod interrupts;
pub mod object_wiring;
pub mod resources;
pub mod self_check;
pub mod uart10;

use krepi_arch::console::Bounds;

/// The name of the board in the boot record.
pub const BOARD: &str = "raspberry-pi-5";

/// The base address of the 4 KiB register frame of UART10, the PL011 of the
/// BCM2712 on the three-pin debug connector, as the CPU reaches it.
pub const UART_BASE: usize = 0x10_7d00_1000;

/// The bounds of console output on the Raspberry Pi 5. At 115200 baud with
/// 8 data bits, no parity and 1 stop bit, a record of
/// [`krepi_arch::console::RECORD_BYTES`] bytes takes about 89 ms on the
/// wire; a record gets 250 ms in all, and a byte one million attempts,
/// which only a device that never accepts it uses up. The failure marker
/// gets one million attempts in all.
pub const CONSOLE_BOUNDS: Bounds = Bounds {
    attempts_per_byte: 1_000_000,
    failure_attempts: 1_000_000,
    window_ms: 250,
};

/// The CPU model that the image requires, as the CPU identity record names
/// it.
pub const CPU_MODEL: &str = "cortex-a76";

/// The base address of the distributor of the GIC-400.
pub const GIC_DISTRIBUTOR: usize = 0x10_7fff_9000;

/// The base address of the CPU interface of the GIC-400, whose register
/// frame is 8 KiB.
pub const GIC_CPU: usize = 0x10_7fff_a000;

/// The interrupt ID of the Non-secure EL1 physical timer of the CPU, the
/// private peripheral interrupt 30, which the firmware puts in group 1.
pub const TIMER_INTID: u32 = 30;

/// The priority of the timer interrupt in the GIC, in the middle of the
/// range that the priority mask lets through.
pub const TIMER_PRIORITY: u8 = 0x80;

/// The ticks of the timer interrupt per second, a platform parameter of the
/// Raspberry Pi 5: the period is the counter frequency divided by it,
/// rounded up, so 10 ms.
pub const TIMER_RATE: u64 = 100;

/// How long the default image waits for its timer interrupt, in
/// milliseconds on the counter, a platform parameter of the Raspberry Pi 5:
/// the interrupt comes after one period of 10 ms.
pub const INTERRUPT_WAIT_MS: u64 = 1000;
