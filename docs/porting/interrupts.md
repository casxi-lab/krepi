---
source: prototype@ec8305c618a8f4e84e0707fa56beac5673f4675e
paths:
  - src/board/physical_irq.rs
destination:
  - kernel/boards/pi5/src/interrupts.rs
treatment: ported
features:
  - krepi.platform.pi5-boot
  - krepi.platform.pi5-pcie
---

# Porting record: kernel/boards/pi5/src/interrupts.rs

## Summary

The interrupt wiring of the Raspberry Pi 5, the module `interrupts` of the
board crate, taken from `src/board/physical_irq.rs`, the wiring of the
GIC-400 and of the EL1 physical timer of the prototype's Pi 5 kernel: from
its `init`, the setup of the controller and of the timer for the timer
interrupt 30, and from its `handle_local`, the acknowledgement and end of
an interrupt. The module gives the drivers of `krepi-arch`, [gic](gic.md)
in its Non-secure view and the physical timer of [timer](timer.md), the
addresses, the interrupt ID, the priority and the period of the board, and
adds `wait`, which takes one interrupt for the default image. It is
compiled only for the bare-metal target. The legacy area `src/board` is
ported, as
[porting](../conventions/porting.md#classification-of-the-legacy-areas)
classifies it.

## Changes

- **Setup.** `init` stops the physical timer, sets the GIC-400 up with
  `Gic::init`, requires its Non-secure view, enables interrupt 30 with
  `Gic::enable_ppi` at priority `0x80`, where the legacy driver gave it
  `0x40` under a priority mask of `0x80`, reads back the enable bit and
  the priority of interrupt 30 with `Gic::ppi_state`, arms the timer one
  period from now and completes the writes with the barrier. It returns
  the read-back without a check, in place of the checks of the legacy
  driver ([gic](gic.md)): it shows whether the firmware put the interrupt
  in group 1, and the image writes it in `CASXI_IRQ`. It returns
  `Active` when the GIC finds an active interrupt, which the image reports
  with `CASXI_GIC_ACTIVE` and a panic, in place of the record
  `CASXI_PHYSICAL_IRQ_FAIL` and the panic of the legacy `init`; it writes
  no record of the setup, in place of `CASXI_PHYSICAL_IRQ`. It leaves IRQs
  masked, where the legacy `init` unmasked them.
- **Addresses and period.** The distributor and the CPU interface are the
  constants `GIC_DISTRIBUTOR` and `GIC_CPU` of the crate root, which the
  binding of the tree confirms ([resources](resources.md)), in place of the
  device windows of the legacy boot information, and the module names the
  GIC-400 with the `unsafe` function `Gic::new` in a constant with its
  `SAFETY` comment. The period is the counter frequency divided by
  `TIMER_RATE`, 100, rounded up and at least 1, the 10 ms of the legacy
  `PhysicalTimer::new(frequency, 10_000)`.
- **Wait.** `wait` is new: it unmasks IRQs until the handler has taken an
  interrupt or the physical count has reached a deadline, masks them again,
  stops the timer and returns the first interrupt ID taken and the number
  of interrupts.
- **Handling.** `handle` acknowledges the interrupt; a special ID returns
  without an end of interrupt, as before. The timer interrupt stops the
  timer, where the legacy handler re-armed it for the next period, so that
  the default image takes exactly one; any other interrupt is disabled.
  Then the barrier, the end of interrupt with the whole acknowledged value
  and the barrier again. The handler records the count and the first ID in
  two atomics with a plain load and store, as only it writes them, with
  every exception masked, in place of the legacy statistics; it returns
  which of the three it was, `Interrupt`.
- **Shared line.** `handle_shared` takes the order of the INTA interrupt of
  RP1 in the legacy `handle_local`, disabled at the distributor before its
  end, and `wait_shared` waits for it; its count is apart from that of the
  other interrupts. The device is served between the two steps, where the
  legacy handler only noted the interrupt for its route.
- **Annotations.** The lines `//! Feature:` with `krepi.platform.pi5-boot`
  and `krepi.platform.pi5-pcie` take the place of the legacy annotation
  `system.platform.physical-entry`.

## Tests carried over

None: the legacy module had no host tests, as its functions run only on the
bare-metal target.

## Behaviour changes

| Change | Evidence |
| --- | --- |
| The default image takes one timer interrupt, after which the timer is stopped | The record `CASXI_IRQ intid=30 count=1 view=non-secure enabled=1 priority=0x80` of the entry `pi5-default` on the bench |
| IRQs stay masked after the setup and are unmasked only while `wait` waits | The same record, which follows the check records |
| An interrupt that is active at the setup is reported and the image panics | No test: the firmware leaves no interrupt active at the hand-over; the entry `pi5-default` forbids `CASXI_GIC_ACTIVE` |
| The shared line stays disabled after the one interrupt that is served, where the prototype enabled it again for the next | The count 1 in the record `CASXI_RP1_IRQ` of the entry `pi5-rp1` on the bench |

## Hardware evidence to re-obtain

- The timer interrupt 30 of the EL1 physical timer through the Non-secure
  view of the GIC-400, which relies on the firmware to have put it in
  group 1, on a Raspberry Pi 5 with the firmware, EEPROM and BL31 versions
  of a registry row: the entry `pi5-default` on the bench.
- Interrupt 261, the shared line of RP1, through the same view: the entry
  `pi5-rp1` on the bench.

## Not carried over

- The CPU-local owner of the controller and the timer, with its
  initialization once and its access with IRQs masked, which comes with
  CPU-local state.
- The statistics with `snapshot`, which served the serial diagnostics.
- `rp1_configure`, `rp1_enable`, `rp1_mask` and `rp1_drain`, for which the
  functions of [gic](gic.md) on a shared peripheral interrupt stand, and the
  route of the interrupt and `device_idle` with `Idle`, which come with the
  routing of interrupts to EL0 drivers.
- `set_deadline`, `set_syscall_probe_deadline` and `restore_periodic`,
  which served the scheduler and a diagnostic probe.
- The multicore parts, `init_secondary`, `shutdown_local`,
  `configure_notification`, `notify` and the handling of the SGI of a
  mailbox, which come with secondary CPUs.
- The stop of the timer, the shutdown of the GIC and the halt when the
  timer could not be re-armed or another interrupt could not be disabled,
  since the timer is not re-armed and `Gic::disable` does not fail.
