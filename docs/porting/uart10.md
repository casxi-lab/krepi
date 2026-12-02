---
source: prototype@ec8305c618a8f4e84e0707fa56beac5673f4675e
paths:
  - src/board/pi5/uart.rs
  - src/board/pi5/kernel/uart.rs
destination:
  - kernel/boards/pi5/src/uart10.rs
  - kernel/boards/pi5/src/uart10/tests.rs
treatment: ported
features:
  - krepi.platform.pi5-boot
---

# Porting record: kernel/boards/pi5/src/uart10.rs

## Summary

The driver of UART10 of the BCM2712, the PL011 on the three-pin debug
connector of the Raspberry Pi 5, the module `uart10` of the board crate.
It takes from `src/board/pi5/uart.rs` the register accesses, the reading
and check of the settings that the firmware left, the takeover of the
UART that keeps the baud rate divisors, and `try_put` and `read_byte`; and
from `src/board/pi5/kernel/uart.rs`, the adapter of the legacy kernel, the
halt when the settings are refused and the print of records. The records
are written through the console and the exception record of `krepi-arch`
([console](console.md), [fault](fault.md)), within the console bounds of
the board, as the PL011 driver of QEMU virt writes them ([uart](uart.md)).
`Settings` and its check are plain code with host tests; the register
accesses are compiled only for the bare-metal target. The legacy area
`src/board` is ported, as
[porting](../conventions/porting.md#classification-of-the-legacy-areas)
classifies it.

## Changes

- **Settings.** `Settings` is the legacy `Handoff`, with the integer and
  fractional divisors, the line control and the control register, and
  `Settings::accepted` is its check, unchanged: an integer divisor of 1 to
  `0xffff`, a fractional one of at most `0x3f`, the UART and its
  transmitter enabled, 8 data bits, no parity, one stop bit and no break.
- **Takeover.** `init` reads the settings and halts the CPU when they are
  not accepted or when the UART does not finish transmitting within
  `DRAIN_POLLS`, one million reads of the flag register, the legacy
  `POLL_BUDGET`, as the kernel adapter halted when `init` of
  `src/board/pi5/uart.rs` gave none. It then writes the control register
  0, masks and clears the interrupts, turns DMA off, clears the receive
  errors, enables the UART with its transmitter and receiver without flow
  control, and completes the writes with `DSB SY` and `ISB`, as the legacy
  `init` did. Before the barriers it reads and discards the received bytes
  until the receive FIFO is empty, at most `DISCARD_READS`, 64, twice the
  32 entries of the FIFO, and clears the receive errors again, which the
  legacy `init` did not: a byte that arrived before the takeover would
  otherwise be echoed first. It does not write the line control: the
  legacy `init` wrote `UARTLCR_H` with 8N1 and the FIFOs on, here the line
  control of the firmware, whose 8N1 the check accepts, stays as it was,
  with its FIFOs on or off. `init` returns the settings, which the image
  writes in `CASXI_UART`, in place of the record `CASXI_PI5_UART` at the
  takeover.
- **Bytes.** `try_put` is unchanged but for the console lease of the
  kernel adapter, which is not ported. `get` is `read_byte`: the next
  byte, or the error flags of a byte received with an error, which it
  clears, or none while the receive FIFO is empty.
- **Records.** `print`, `write_echo`, `report_panic` and `report_fatal`
  write through `krepi_arch::console` and `krepi_arch::fault` within
  `CONSOLE_BOUNDS`, on `CNTPCT_EL0`, and write the failure marker and halt
  when a write fails, as on QEMU virt, in place of the legacy `Console`,
  which bounded a print by one million attempts and 1,024 bytes in all,
  and the console of the legacy kernel adapter.
- **Registers.** Each register offset and flag has a named constant; the
  base is `UART_BASE` of the crate root. The `SAFETY` comments are written
  again and name the Device mapping of the kernel tables, which keeps the
  page at its address once the MMU is on.
- **Annotations.** The module documentation, which states what the
  firmware must set and what the check does not establish, names the
  feature with `//! Feature: krepi.platform.pi5-boot`.

## Tests carried over

None: the legacy files held no host tests. The new tests of
`uart10::tests` hold the check of the settings: a transmitting 8N1 line
accepted with any divisors in range, with or without the FIFOs and with
the receiver off, and each other setting refused, with an example of the
feature document.

## Behaviour changes

| Change | Evidence |
| --- | --- |
| The line control of the firmware is kept: `UARTLCR_H` is not written | `uart10::tests::a_transmitting_8n1_line_is_accepted_whatever_its_divisors`, which accepts the line without the FIFOs; the record `CASXI_UART` of the entry `pi5-default`, with the line control read (planned) |
| The console writes are bounded by attempts per byte and by a window on the counter, with the failure marker | The host tests of `krepi_arch::console` ([console](console.md)) |
| The settings are written in `CASXI_UART` before `CASXI_READY`, not at the takeover | The order of the markers of the entry `pi5-default` (planned) |
| The bytes received before the takeover are discarded | The echo step of the entry `pi5-default`, whose response is the first line after the send (planned) |

## Hardware evidence to re-obtain

- The takeover of UART10 with the settings of the firmware, the records
  and the echo on a Raspberry Pi 5, with the firmware, EEPROM and BL31
  versions of a registry row: the entry `pi5-default` on the bench.

## Not carried over

- From `src/board/pi5/uart.rs`: the write of `UARTLCR_H`; the `Console`
  with `MESSAGE_LIMIT` and `print`, which returned whether the print
  succeeded; the branches of the feature profile `pi5-kernel`.
- From `src/board/pi5/kernel/uart.rs`: the console lease, which is not
  ported; `PollingSerial`, the serial input of the legacy runtime, which
  the echo loop of the image replaces; and the record `CASXI_PI5_UART`.
