---
source: prototype@ec8305c618a8f4e84e0707fa56beac5673f4675e
paths:
  - src/platform/rp1.rs
  - src/platform/rp1/tests.rs
  - src/platform/rp1/link/mod.rs
  - src/platform/rp1/link/host.rs
  - src/platform/rp1/link/phy.rs
  - src/platform/rp1/link/endpoint.rs
  - src/platform/rp1/link/registers.rs
  - src/platform/rp1/link/mmio/mod.rs
  - src/platform/rp1/link/mmio/bars.rs
  - src/platform/rp1/link/mmio/window.rs
  - src/platform/rp1/link/mmio/handoff.rs
  - src/platform/rp1/link/mmio/tests.rs
  - src/platform/rp1/link/test_io.rs
  - src/platform/rp1/link/tests.rs
  - src/platform/rp1/link/access_tests.rs
  - src/platform/rp1/link/admission_tests.rs
  - src/drivers/rp1/access.rs
  - src/drivers/rp1/admission.rs
  - src/board/pi5/kernel/rp1_link.rs
  - src/board/pi5/kernel/rp1_mmio.rs
  - src/board/pi5/kernel/rp1.rs
  - docs/rp1.md
destination:
  - kernel/boards/pi5/src/pcie.rs
  - kernel/boards/pi5/src/pcie/
  - kernel/boards/pi5/src/lib.rs
  - kernel/boards/pi5/src/main.rs
treatment: ported
features:
  - krepi.platform.pi5-pcie
---

# Porting record: kernel/boards/pi5/src/pcie.rs

## Summary

The bring-up of the PCIe link between the BCM2712 and RP1. The steps, the
registers with their values and waits, and the containment are those of
`initialize` in `src/platform/rp1/link/`; the reads of RP1 with the BAR
sizes and the window are `probe` of `link/mmio/`; the baseline is
`prepare_owner` of `link/mmio/handoff.rs` with the condition `ready` of
`src/drivers/rp1/access.rs`; the values of the firmware are the `Handoff` of
`src/platform/rp1.rs`; and the register accesses and waits are those of the
board files, their bounds in `lib.rs` and the call in `main.rs`. The
[contract](../domains/boot-platform/pcie-rp1/contract.md) takes the order,
the bounds and the sources of the registers from `docs/rp1.md`. The binding
of the device tree is in the
[resources](resources.md) record. The legacy areas `src/platform`,
`src/drivers` and `src/board` are ported, as
[porting](../conventions/porting.md#classification-of-the-legacy-areas)
classifies them.

## Changes

- **One run.** `bring_up` runs the link, the baseline and the reads of RP1
  as ten steps of one session, in place of `initialize`, `prepare_owner` and
  `probe`, each with a session of its own.
- **Before the MMU.** The steps run in the hand-over with the MMU and the
  caches off. The prototype ran them after it had mapped the windows; the
  attributes of the accesses are the same, Device-nGnRnE.
- **The bridge first.** The first check reads the bridge reset and then the
  root complex. `initialize` read the root complex first, which may not
  answer while its bridge is in reset; `src/drivers/rp1/admission.rs` had
  the order taken here.
- **The values of the firmware.** The snapshot adds the windows, the inbound
  windows and the MSI target to the ten registers of `Handoff`, and the
  reset lines. The BARs of RP1 are recorded and only their types judged: RP1
  is in reset at the hand-over, so they may hold what the reset left.
- **Zero BARs.** The legacy `probe` restored the BARs and the window
  addresses that it found. Here the baseline is set before and after the
  reads of RP1, so these are always 0.
- **The check of the baseline** is one function that names the register that
  breaks it, in place of a condition without a reason. It also requires the
  speed and width of the link and that no calibration runs.
- **Errors.** `Handoff` stands for each refusal of the state of the
  firmware, `Identity` also for the header type, and `Baseline`,
  `InheritedSystemError` and `SystemError` are new. `Block`, `Stage` and
  `Error` also hold those of [rp1_interrupts](rp1_interrupts.md); `Gpio`, of
  the polled loopback, is left out.
- **SErrors.** The pending bit is read before the first step and after each
  one. The prototype did not look at it.
- **Register accesses.** `DSB SY` with `ISB` follows each access, in place of
  a `DSB SY` before each read and after each write. An access is checked
  against the size of its window, and `SYSINFO` is only read; the prototype also
  named the offsets of the two resets that may be read or written, which the
  model of the host tests does here. The bound of a wait is
  1,000 reads of the counter and 50 for each microsecond, in place of
  100,000 and 1,000, since a read takes longer with the caches off; with them
  on, after `open`, it is 1,000 and 1,000. A wait
  is no longer checked to be 1 µs to 100 ms, as each is a constant, nor the
  difference of the counter cut to 56 bits, which it does not reach.
- **Records** are written as each step ends, in place of one report at the
  end, so that a failure does not lose the values before it. The type of the
  BARs is judged after their record, and the failure is recorded before the
  containment, whose result has a record of its own.
- **Annotations.** Each file names the feature with
  `//! Feature: krepi.platform.pi5-pcie`.

Where Linux does something else, the port keeps the choice of the prototype:
`PERST#` asserted again after the bridge reset, all inbound windows closed,
neither L0s nor L1 reported, no vendor-defined messages, the bus interface
configured before the PHY, and a reference clock that never stops. Linux
asserts `PERST#` there only on the BCM2711, opens the inbound windows of
`dma-ranges`, removes only L0s, may enable vendor-defined messages,
configures the PHY first and uses the L1 substates.

## Tests carried over

| Legacy tests | Here |
| --- | --- |
| `src/platform/rp1/tests.rs`, 2 tests: the registers that are read, and the polarity of each status bit | `ex1_…`, `ex3_…` and `the_records_have_their_forms` of `pcie::tests`, on the longer list |
| `link/test_io.rs`, the model of the registers | `pcie::tests::model`, with the interrupt registers and two pads but no other GPIO, with the rules of an access and of a way to memory as assertions on every access |
| `link/tests.rs`, 13 tests | `pcie::tests`: the sequence, the refused states, the waits, the counter, the lost link, the identities, the windows, the stepping, the bridge that stays in reset and the dropped writes; the sequence is held as one list of writes and waits |
| `link/mmio/tests.rs`, 10 tests | `pcie::tests`: the BAR sizes and types, the window, the chip, the lost link and the dropped writes; the unrelated command bits, in `ex1_…`; `untrusted_cpu_window_causes_no_io` is a rule of the binding, and that the assigned BARs are aligned and disjoint shows in their constants alone |
| `link/access_tests.rs`, 4 tests of the baseline: refused types, a failed clearing, inherited window addresses and a dropped write | `pcie::tests::ex2_…`, `a_dropped_write_never_passes_for_the_baseline` and `the_baseline_check_names_what_breaks_it` |
| `link/admission_tests.rs`, 2 of 5: closing keeps the addresses of a window, and no release of RP1 with an inbound path open | `the_writes_follow_the_sequence` with an address in every window, and the assertions of the model |

New tests: the SErrors, a containment that fails, another role of the root
complex after its reset, a register that changes after its write was read
back, and the forms of the records.

## Behaviour changes

| Change | Evidence |
| --- | --- |
| The BARs and window addresses are 0 after the bring-up, not those of the firmware | `pcie::tests::ex1_the_link_comes_up_and_leaves_the_baseline` |
| The root complex is not read while its bridge is in reset | `pcie::tests::ex3_another_state_of_the_firmware_is_refused_without_a_write` |
| A pending SError ends the bring-up and the boot | `pcie::tests::a_pending_system_error_stops_the_steps` |
| A refused state of the firmware, or a counter that does not run at 54 MHz, ends the boot, where the prototype went on without RP1 | No test takes the panics of `pcie::device::start` |
| The failure is written before the containment, and its result after it | `pcie::tests::a_failed_containment_is_reported_and_tries_every_part` |
| The link comes up with the MMU and the caches off | The entry `pi5-default` on the bench |

## Hardware evidence to re-obtain

- On a Raspberry Pi 5, with the versions of a registry row: the link with
  four lanes at 5 GT/s, the identity of RP1, the values of the firmware and
  the baseline, in the records of the entry `pi5-default` on the bench.

## Not carried over

- The polled GPIO loopback of `link/mmio/gpio.rs` and
  `src/platform/rp1/gpio/`; the one with an interrupt is in
  [rp1_interrupts](rp1_interrupts.md).
- The access rules of a driver at EL0 and its admission,
  `src/drivers/rp1/` but the baseline, the order of the first check and what
  [rp1_interrupts](rp1_interrupts.md) takes: device authority belongs to the
  devices and DMA domain.
- The report protocol of the board files, the Python checks of their output
  and what `docs/rp1.md` says of both and of the builds: the records and the
  regression list take their place.
