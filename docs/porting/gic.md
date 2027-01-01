---
source: prototype@ec8305c618a8f4e84e0707fa56beac5673f4675e
paths:
  - src/board/qemu/irq.rs
  - src/arch/aarch64/gic.rs
  - src/arch/aarch64/gic/local/routing.rs
  - src/devices/spi.rs
destination:
  - kernel/arch/src/gic.rs
treatment: ported
features:
  - krepi.platform.qemu-virt-boot
  - krepi.platform.pi5-boot
  - krepi.platform.pi5-pcie
---

# Porting record: kernel/arch/src/gic.rs

## Summary

The GICv2 driver of the kernel, taken from the QEMU virt interrupt code of
`src/board/qemu/irq.rs`: the register accesses `read` and `write`, the
barrier, and the steps of its `init` and `handle` that touch the
controller, as `Gic::init`, `Gic::enable_ppi`, `Gic::acknowledge`,
`Gic::end` and `Gic::disable` on a controller whose base addresses the
board gives. The module `gic` of `krepi-arch` holds them, so that the boards
that have a GICv2 share them; the wiring of QEMU virt, its addresses, the
timer interrupt and the period, is in [irq](irq.md), and the virtual timer
in [timer](timer.md). The module is compiled only for the bare-metal
target. From the GICv2 driver of the Raspberry Pi 5 path,
`src/arch/aarch64/gic.rs`, `Gic::init` takes the choice of the view of the
registers by the Security Extensions, the Non-secure view, in which it
writes no group register, the disabling of every implemented interrupt and
the failure on an interrupt that is active at the setup, so that the
GIC-400 of the Pi 5 and the GICv2 of QEMU virt share the driver. The
legacy areas `src/board` and `src/arch` are ported, as
[porting](../conventions/porting.md#classification-of-the-legacy-areas)
classifies them.

## Changes

- The base addresses are the private fields of `Gic`, in place of the
  constants `DIST` and `CPU` of the legacy board module, and each register
  has a named offset. A board names its GICv2 with the `unsafe` function
  `Gic::new`, whose `# Safety` section states what the `SAFETY` comments of
  the register accesses rely on: the addresses are the register frames of a
  GICv2 reached as Device memory, and one CPU uses the controller with IRQs
  masked. With safe fields, safe code could have named any address.
- `Gic::init` takes the steps of the legacy `init` that set the controller
  up without an interrupt: the distributor and the CPU interface off, the
  PPIs of the CPU, and its SGIs where the GIC lets them be disabled,
  disabled, and in group 0 in the `Single` view, the priority mask `0xff`,
  the binary point 0, and the distributor and the CPU interface on again.
  The legacy `init` enabled the timer interrupt before it turned them on;
  here `Gic::enable_ppi` enables it after, with IRQs masked at the CPU all
  the while, so no interrupt is taken in between. The documentation states,
  as the legacy comments did, that writes to clear the enable of an SGI may
  be ignored, that group 0 is signalled as IRQs only on a GIC without the
  Security Extensions, as QEMU virt with `secure=off` has, and that the
  binary point 0 leaves the nesting of interrupts to the masking of the
  dispatch.
- `Gic::init` reads `GICD_TYPER`, as `Gic::initialize` of the Pi 5 driver
  did: its `SecurityExtn` bit gives the `View`, `Single` without the
  Security Extensions and `NonSecure` with them, and its `ITLinesNumber`
  the words of the implemented interrupts. Before any write it reads
  `GICD_ISACTIVERn` of each word and fails with `Active` and the lowest
  active ID, where the Pi 5 driver failed with `StaleActive` and the number
  of the word; it does not end the interrupt. It then writes every bit of
  `GICD_ICENABLERn` of each word, without the mask of the implemented bits
  of the Pi 5 driver, as the bits of interrupts that are not implemented
  or not in the view ignore writes. In the `Single` view it writes
  `GICD_IGROUPR0` 0 as the QEMU code did; in the `NonSecure` view it
  writes no group register, where the Pi 5 driver checked that the timer
  interrupt read back in group 1. It returns the view, and the QEMU virt
  wiring [irq](irq.md) panics on the failure.
- `Gic::enable_ppi` takes the steps for the timer interrupt, clearing its
  pending state, setting its priority, making it level-sensitive and
  enabling it, for any PPI: the byte of the priority and the bits of the
  configuration follow from the interrupt ID, where the legacy code shifted
  by fixed amounts that held for interrupt 27 only. It panics before any
  access for an ID that is not a PPI, and `Gic::disable` for a special ID,
  so that no ID reaches a register outside the distributor's frame.
- `Gic::ppi_state` reads back the enable bit and the priority byte of a
  PPI, as the Pi 5 driver read back those of the timer interrupt after its
  writes, but checks neither and writes nothing: in the `NonSecure` view
  both read as zero for an interrupt of group 0, so the reading shows the
  group that the firmware gave the interrupt, which the Raspberry Pi 5
  wiring [interrupts](interrupts.md) records. It panics before any access
  for an ID that is not a PPI.
- `Gic::acknowledge`, `Gic::end` and `Gic::disable` are the accesses of the
  legacy `handle_local` to `GICC_IAR`, `GICC_EOIR` and `GICD_ICENABLER`;
  `interrupt_id` and `SPECIAL` name the interrupt ID field and the first
  special ID, 1020. The choice of what to do with an interrupt is in
  [irq](irq.md).
- `Gic::configure_spi`, `enable_spi`, `disable_spi` and `drain_spi` are the
  steps of `src/devices/spi.rs` for one shared peripheral interrupt, with
  its checks and read-backs, that `gic/local/routing.rs` called. They always
  configure a level, as the one interrupt that uses them needs, name one
  error, `Readback`, for each write that does not hold, and take the CPU
  from all eight target registers of the private interrupts, as those of
  group 0 read as zero in the `NonSecure` view. The routes with their
  generations and owners are left out. The board gives the priority, `0x80` in
  place of `0x60`, and an ID that is no SPI panics, in place of `Range`.
- `barrier` keeps `DSB SY` and `ISB` and their options.
- The `SAFETY` comments are written again for a controller whose addresses
  the board gives, and name the Device memory of the MMU while it is off;
  the lines `//! Feature:` name `krepi.platform.qemu-virt-boot`,
  `krepi.platform.pi5-boot` and `krepi.platform.pi5-pcie`.

## Tests carried over

None: the legacy module had no host tests, as its functions run only on the
bare-metal target. The four tests of `src/devices/spi/tests.rs` need a model
of the registers, which this module has not: the read-backs on the bench
take their place.

## Behaviour changes

| Change | Evidence |
| --- | --- |
| The timer interrupt is enabled after the distributor and the CPU interface are on, with IRQs masked, where the legacy code enabled it before | The case `timer-irq` of `cargo xtask qemu-boot`, whose interrupts arrive and end |
| The priority byte and the configuration bits of a PPI follow from its ID | The same case, for interrupt 27 |
| `Gic::init` disables every implemented interrupt, the SPIs too, where the QEMU code left them as the reset left them | The cases `timer-irq`, `irq-preserves-registers` and `unexpected-irq`, whose interrupts arrive and end as before |
| `Gic::init` fails on an interrupt that is active at the setup, as the Pi 5 driver did, and returns the view | No QEMU case: the reset of QEMU virt leaves no interrupt active; the view of the Raspberry Pi 5 is reached by its timer interrupt, the entry `pi5-default` on the bench |

## Hardware evidence to re-obtain

- The configuration, acknowledgement and end of the timer interrupt on the
  GICv2 of QEMU virt, and the disabling of another interrupt: the cases
  `timer-irq`, `irq-preserves-registers` and `unexpected-irq` of
  `cargo xtask qemu-boot`, in CI.
- The Non-secure view on the GIC-400 of the Raspberry Pi 5, which
  implements GICv2 with the Security Extensions, with the timer interrupt
  30 that its firmware puts in group 1: the timer interrupt of its default
  image, the entry `pi5-default` on the bench.
- A shared peripheral interrupt on the same GIC-400, interrupt 261, which
  its firmware must have put in group 1: the entry `pi5-rp1` on the bench.

## Not carried over

- The CPU-local state of the legacy module, its period cell and its
  statistics with `snapshot`, which served the serial diagnostics, and the
  routing slot of a device interrupt: the wiring of [irq](irq.md) computes
  the period when it needs it.
- The device interrupt of the PL031, `device_configure`, `device_disable`,
  `device_enable`, `device_idle` and `Idle`, and the wait for an interrupt
  that they used: device interrupts come with the routing of interrupts to
  EL0 drivers.
- `set_deadline`, `set_syscall_probe_deadline` and `restore_periodic`,
  which served the scheduler and a diagnostic probe.
- The legacy feature annotation `system.kernel.interrupts`.
- From `src/arch/aarch64/gic.rs`: the checks of the architecture version
  in `GICD_PIDR2` and `GICC_IIDR`, of the spans of the register frames, of
  the state of the CPU and of the translations of the frames with `AT`,
  which the `# Safety` section of `Gic::new` and the boot wiring of a board
  stand for; the read-backs of the control registers, of the configuration
  and pending state of the timer interrupt and of the priority mask after
  the writes, and the checks of all the read-backs, those of the enable and
  the priority that `Gic::ppi_state` reads among them; the lowest priority
  and the cleared pending state of the SGIs and the bypass-disable bits of
  `GICC_CTLR`; the timer interrupt and its priority inside the driver,
  which a board gives `Gic::enable_ppi`; `has_pending`, `shutdown`,
  `snapshot` with `GicReport`; and the per-CPU
  ownership of `gic/local.rs` with its SPI routing, which comes with
  secondary CPUs.
