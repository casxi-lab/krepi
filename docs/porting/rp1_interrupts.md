---
source: prototype@ec8305c618a8f4e84e0707fa56beac5673f4675e
paths:
  - src/drivers/rp1/interrupt.rs
  - src/drivers/rp1/interrupt/tests.rs
  - src/platform/rp1/gpio/registers.rs
  - src/platform/rp1/gpio/configure.rs
  - src/platform/rp1/gpio/mod.rs
  - src/root/rp1/interrupt.rs
destination:
  - kernel/boards/pi5/src/rp1_interrupts.rs
  - kernel/boards/pi5/src/rp1_interrupts/tests.rs
  - kernel/boards/pi5/src/pcie/opened.rs
  - kernel/boards/pi5/examples/pi5-rp1.rs
  - kernel/boards/pi5/examples/loopback/mod.rs
treatment: ported
features:
  - krepi.platform.pi5-pcie
---

# Porting record: kernel/boards/pi5/src/rp1_interrupts.rs

## Summary

The use of an interrupt of RP1 on the shared line INTA. The module
`rp1_interrupts` takes the admission, the enabling and the stopping of a
source from `src/drivers/rp1/interrupt.rs`; the test build `pi5-rp1` with
its module `loopback` takes the two pins from `src/platform/rp1/gpio/` and
the order of a delivery from `src/root/rp1/interrupt.rs`. The registers are
reached through `pcie::Opened`, the window of the link on RP1.

## Changes

- **Demultiplexing.** `demultiplex` is new: the prototype required all 61
  enable bits clear and then looked at source 0 alone. The copy of the enable
  bits and its comparison with the registers are new with it.
- **Owner.** The lease of a driver in EL0 and the permission table of its
  requests are left out: one kernel owner holds `Opened` and `Interrupts`.
- **Window.** `open` starts from the baseline and `close` goes back to it,
  where the prototype kept the window of its bring-up. It is 2 MiB, as there.
- **Pins.** The first check and the order are those of the polled loopback,
  which writes the low level before it changes the function of the pins; that
  nothing in the bank is routed to PCIe is a check of `begin_irq`. The
  one edge and the restoring are those of the interrupt test; its four round
  trips and its injected faults are left out.
- **Failure.** The outputs of both pins go off and RP1 is held in reset; the
  source and its route are not disabled before, where `stop_irq` did so.
- **Drive.** GPIO17 goes high with IRQs unmasked, as in the prototype, by one
  write past `Opened`, which the dispatch uses then. The prototype read the
  level back; here the dispatch reads the levels of both pins.

## Tests carried over

| Legacy test | Test |
| --- | --- |
| `masked_foreign_raw_inputs_do_not_block_gpio_admission_or_drain` and `fault_acknowledgement_preserves_unowned_raw_interrupts` | `rp1_interrupts::tests::raw_inputs_of_others_neither_block_nor_are_acknowledged` |
| `unknown_routes_other_producers_and_msi_modes_are_read_only_rejections` | `message_interrupts_that_are_on_are_refused` and `a_source_that_is_not_at_rest_is_refused` |
| `lost_link_forbids_interrupt_mmio_and_cannot_claim_a_drained_source` | `a_lost_link_ends_the_accesses_to_the_interrupts` |

New tests: the two examples of the feature document,
`another_state_than_the_baseline_is_refused`,
`a_system_error_at_the_window_is_reported`, `a_dropped_write_is_reported`,
`a_failure_is_recorded_before_the_pins_go_off` and
`a_source_that_does_not_stop_is_reported`.

## Behaviour changes

| Change | Evidence |
| --- | --- |
| A raised source that is not enabled does not interrupt, and more than one source may be enabled | `demultiplex` in the tests `ex6_a_source_that_krepi_does_not_own_is_not_delivered` and `ex7_a_source_that_is_not_enabled_is_not_delivered` |
| The use of the interrupts starts from the baseline and goes back to it | `another_state_than_the_baseline_is_refused`; the third `pcie-baseline` of the entry `pi5-rp1` on the bench |
| One edge is taken, in place of four round trips | The count 1 in the record `CASXI_RP1_IRQ` of the same entry |
| The registers of the pins are read back one by one after the use, where the prototype compared all of them once more | The end of the same entry, `CASXI_RESUMED` |

## Hardware evidence to re-obtain

- One edge of a pin as interrupt 261 with source 0, in each of the three cold
  boots of the entry `pi5-rp1` on the bench. The manual of RP1 describes its
  sources as messages only, so the prototype is the only source for the
  shared line.

## Not carried over

- The other tests of `src/drivers/rp1/interrupt/tests.rs`, on leases and on
  the permissions of EL0, and the polled loopback with its tests.
