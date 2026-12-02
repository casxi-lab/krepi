//! UART10 of the BCM2712, the PL011 on the three-pin debug connector of the
//! Raspberry Pi 5, which the kernel polls: the settings that the firmware
//! leaves, single bytes in each direction, and the bounded console writes on
//! top of them, with the panic and exception records.
//!
//! Feature: krepi.platform.pi5-boot
//!
//! The firmware routes UART10 to the connector and sets it to 115200 baud,
//! 8 data bits, no parity and 1 stop bit, from a clock that the module does
//! not know. The module therefore keeps the baud rate divisors and the line
//! control of the firmware: it reads `UARTIBRD`, `UARTFBRD` and `UARTLCR_H`
//! and never writes them. It checks that the settings are those of a
//! transmitting 8N1 line, which says nothing of the baud rate itself, and
//! then only disables the UART, masks and clears its interrupts, turns DMA
//! off, clears the receive errors and enables the UART with its
//! transmitter and receiver, without flow control, and discards the bytes
//! that it received before the kernel took it over. It reaches the UART at
//! its CPU physical address, not through the PCIe bus, as Device memory
//! with the MMU off or through the `Device` mapping of the kernel tables.
//! One CPU owns the device. An exception dispatch writes the exception
//! record with every exception masked, while the code that the exception
//! interrupted is not in a write of its own. [`Settings`] and its check are
//! plain code; the register accesses are compiled only for the bare-metal
//! target.

#[cfg(all(target_arch = "aarch64", target_os = "none"))]
use core::{fmt, ptr};

#[cfg(all(target_arch = "aarch64", target_os = "none"))]
use crate::{CONSOLE_BOUNDS, UART_BASE};
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
use krepi_arch::console::{self, PanicLocation, PolledError};
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
use krepi_arch::exception::Frame;
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
use krepi_arch::{cpu, fault};

// The counter that bounds console output: the physical count, which EL1
// reads as the cold entry allows it, and which equals the virtual count
// with the virtual offset 0 that the cold entry sets.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
use krepi_arch::cpu::physical_counter as counter;

#[cfg(test)]
mod tests;

/// The data register.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
const DR: usize = 0x00;
/// The receive status and error clear register.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
const ECR: usize = 0x04;
/// The flag register.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
const FR: usize = 0x18;
/// The integer part of the baud rate divisor.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
const IBRD: usize = 0x24;
/// The fractional part of the baud rate divisor.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
const FBRD: usize = 0x28;
/// The line control register.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
const LCRH: usize = 0x2c;
/// The control register.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
const CR: usize = 0x30;
/// The interrupt mask set and clear register.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
const IMSC: usize = 0x38;
/// The interrupt clear register.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
const ICR: usize = 0x44;
/// The DMA control register.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
const DMACR: usize = 0x48;

/// The UART is busy transmitting (`FR.BUSY`).
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
const BUSY: u32 = 1 << 3;
/// The receive FIFO is empty (`FR.RXFE`).
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
const RX_EMPTY: u32 = 1 << 4;
/// The transmit FIFO is full (`FR.TXFF`).
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
const TX_FULL: u32 = 1 << 5;

/// The UART (`UARTEN`, bit 0), its transmitter (`TXE`, bit 8) and its
/// receiver (`RXE`, bit 9) enabled.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
const ENABLED: u32 = 1 | (1 << 8) | (1 << 9);

/// How often [`init`] reads the flag register while the UART is still
/// transmitting the output of the firmware, a platform parameter of the
/// Raspberry Pi 5 that the 32 bytes of a FIFO at 115200 baud never use up.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
const DRAIN_POLLS: usize = 1_000_000;

/// How many bytes [`init`] reads at most from the receive FIFO to discard
/// them, a platform parameter of the Raspberry Pi 5: twice the 32 entries
/// of the FIFO of UART10, so that bytes still arriving cannot hold it.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
const DISCARD_READS: usize = 64;

/// The settings that the firmware left in UART10.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Settings {
    /// `UARTIBRD`, the integer part of the baud rate divisor.
    pub integer_divisor: u32,
    /// `UARTFBRD`, the fractional part of the baud rate divisor.
    pub fractional_divisor: u32,
    /// `UARTLCR_H`, the line control.
    pub line_control: u32,
    /// `UARTCR`, the control register.
    pub control: u32,
}

impl Settings {
    /// Whether the settings are those of a transmitting 8N1 line: an
    /// integer divisor of 1 to `0xffff` and a fractional one of at most
    /// `0x3f`; the UART and its transmitter enabled (`UARTEN`, `TXE`); 8 data
    /// bits (`WLEN` `0b11`); and no parity, one stop bit and no break (`PEN`,
    /// `STP2` and `BRK` clear). A divisor says nothing of the clock it
    /// divides, so the check does not establish the baud rate.
    pub fn accepted(&self) -> bool {
        (1..=0xffff).contains(&self.integer_divisor)
            && self.fractional_divisor <= 0x3f
            && self.control & (1 | (1 << 8)) == 1 | (1 << 8)
            && self.line_control & (3 << 5) == 3 << 5
            && self.line_control & ((1 << 3) | (1 << 1) | 1) == 0
    }
}

#[cfg(all(target_arch = "aarch64", target_os = "none"))]
fn read(offset: usize) -> u32 {
    // SAFETY: `UART_BASE + offset` is a 4-byte aligned register of UART10,
    // the PL011 of the BCM2712 at its CPU physical address, which the MMU,
    // while it is off, reaches as Device memory; the kernel tables keep the
    // page mapped with Device attributes at the same address. One CPU owns
    // the device; an exception dispatch that writes it runs between two
    // accesses of the interrupted code with every exception masked, so no
    // two accesses overlap.
    unsafe { ptr::read_volatile((UART_BASE + offset) as *const u32) }
}

#[cfg(all(target_arch = "aarch64", target_os = "none"))]
fn write(offset: usize, value: u32) {
    // SAFETY: the same mapped, aligned and exclusively used register range as
    // in `read`.
    unsafe { ptr::write_volatile((UART_BASE + offset) as *mut u32, value) }
}

/// Takes UART10 over from the firmware and returns the settings that it
/// left: reads them, and halts the CPU, which cannot report anything on a
/// UART of unknown settings, unless they are [`Settings::accepted`] and
/// the UART finishes transmitting within [`DRAIN_POLLS`] reads. Then it
/// disables the UART, masks and clears its interrupts, turns DMA off,
/// clears the receive errors and enables the UART with its transmitter and
/// receiver, without flow control. It reads and discards the received bytes
/// until the receive FIFO is empty, at most [`DISCARD_READS`] of them, so
/// that the echo starts with no byte that came before the takeover, clears
/// the receive errors again and completes the writes with `DSB SY` and
/// `ISB`. It never writes the divisors or the line control.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub fn init() -> Settings {
    let settings = Settings {
        integer_divisor: read(IBRD),
        fractional_divisor: read(FBRD),
        line_control: read(LCRH),
        control: read(CR),
    };
    if !settings.accepted() {
        cpu::halt();
    }
    let mut polls = 0;
    while read(FR) & BUSY != 0 {
        if polls == DRAIN_POLLS {
            cpu::halt();
        }
        polls += 1;
        core::hint::spin_loop();
    }
    write(CR, 0);
    write(IMSC, 0);
    write(DMACR, 0);
    write(ICR, 0x7ff);
    write(ECR, 0);
    write(CR, ENABLED);
    let mut reads = 0;
    while reads < DISCARD_READS && read(FR) & RX_EMPTY == 0 {
        let _ = read(DR);
        reads += 1;
    }
    write(ECR, 0);
    // SAFETY: the barriers complete the writes to the UART before the first
    // byte is polled; they touch no memory, the stack or the flags, and the
    // asm is not `nomem`, so the compiler keeps the writes before it. The
    // accesses before them reach the one device in program order, as Device
    // memory keeps them.
    unsafe { core::arch::asm!("dsb sy", "isb", options(nostack, preserves_flags)) };
    settings
}

/// Writes `byte` unless the transmit FIFO is full; whether it was written.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub fn try_put(byte: u8) -> bool {
    if read(FR) & TX_FULL != 0 {
        return false;
    }
    write(DR, byte.into());
    true
}

/// The next received byte, or the error flags of a byte received with an
/// error, which it clears, or `None` while the receive FIFO is empty.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub fn get() -> Option<Result<u8, u8>> {
    if read(FR) & RX_EMPTY != 0 {
        return None;
    }
    // The low 8 bits of the data register are the byte; bits 8 to 11 are its
    // framing, parity, break and overrun errors.
    let data = read(DR);
    let errors = ((data >> 8) & 0xf) as u8;
    if errors != 0 {
        write(ECR, 0);
        Some(Err(errors))
    } else {
        Some(Ok(data as u8))
    }
}

/// Writes the record `args` within [`CONSOLE_BOUNDS`], with LF written as
/// CR LF. A write that fails writes the failure marker within its own bound
/// and halts the CPU.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub fn print(args: fmt::Arguments<'_>) {
    let result = console::print(
        args,
        &CONSOLE_BOUNDS,
        cpu::counter_frequency(),
        counter,
        try_put,
    );
    if let Err(error) = result {
        fail(error);
    }
}

/// Echoes the received `byte` within [`CONSOLE_BOUNDS`]: the byte itself,
/// and after a carriage return a line feed. A write that fails writes the
/// failure marker within its own bound and halts the CPU.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub fn write_echo(byte: u8) {
    let (bytes, count) = console::echo(byte);
    let result = console::write(
        &bytes[..count],
        &CONSOLE_BOUNDS,
        cpu::counter_frequency(),
        counter,
        try_put,
    );
    if let Err(error) = result {
        fail(error);
    }
}

/// Writes the panic record of `message`, the static message of the panic if
/// it has one, and `location` within [`CONSOLE_BOUNDS`], as
/// [`console::report_panic`] describes it. A write that fails writes the
/// failure marker within its own bound and halts the CPU.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub fn report_panic(message: Option<&str>, location: Option<PanicLocation<'_>>) {
    let result = console::report_panic(
        message,
        location,
        &CONSOLE_BOUNDS,
        cpu::counter_frequency(),
        counter,
        try_put,
    );
    if let Err(error) = result {
        fail(error);
    }
}

/// Writes the exception record of `frame` and `CASXI_HALTED` within
/// [`CONSOLE_BOUNDS`], as [`fault::report_fatal`] describes them, and halts
/// the CPU. A write that fails writes the failure marker within its own
/// bound before the halt.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub fn report_fatal(frame: &Frame) -> ! {
    let result = fault::report_fatal(
        frame,
        &CONSOLE_BOUNDS,
        cpu::counter_frequency(),
        counter,
        try_put,
    );
    if let Err(error) = result {
        fail(error);
    }
    cpu::halt()
}

/// Writes the marker of the failed write `error` and halts. The marker needs
/// neither formatting nor the counter; a broken UART may lose it, but cannot
/// keep the CPU from halting.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
fn fail(error: PolledError) -> ! {
    let _ = console::report_failure(error, &CONSOLE_BOUNDS, try_put);
    cpu::halt()
}
