---
source: prototype@ec8305c618a8f4e84e0707fa56beac5673f4675e
paths:
  - src/board/qemu/irq.rs
  - src/arch/aarch64/physical_timer.rs
destination:
  - kernel/arch/src/timer.rs
treatment: ported
features:
  - krepi.platform.qemu-virt-boot
  - krepi.platform.pi5-boot
  - krepi.kernel.scheduling
---

# Porting record: kernel/arch/src/timer.rs

## Summary

The virtual timer of the ARM generic timer, taken from the QEMU virt
interrupt code of `src/board/qemu/irq.rs`: `arm`, which set the compare
value of the virtual timer and enabled it, and the stop of the timer in its
`init`, as `arm_virtual` and `stop_virtual`. The module `timer` of
`krepi-arch` holds them, so that the boards share the generic timer; QEMU
virt uses the virtual timer and the Raspberry Pi 5 the physical timer.
From the physical timer of the Pi 5 path,
`src/arch/aarch64/physical_timer.rs`, it takes `disable` and the writes of
`arm_at` as `stop_physical` and `arm_physical`, beside the virtual timer.
The period and the interrupt of QEMU virt are in [irq](irq.md). The module
adds the setting of each timer to a deadline of the scheduler, which is in
the virtual count, with the conversion of that deadline into the compare
value of the physical timer. The register writes are compiled only for the
bare-metal target, and the conversion is plain code. The legacy areas
`src/board` and `src/arch` are ported, as
[porting](../conventions/porting.md#classification-of-the-legacy-areas)
classifies them.

## Changes

- `arm_virtual` keeps the writes of `arm`, `CNTV_CVAL_EL0` and then
  `CNTV_CTL_EL0` with ENABLE set and IMASK clear, and the `ISB` after them;
  the enable value is an input operand in place of a write of `x9`, which
  the legacy asm clobbered.
- `stop_virtual` is the write of 0 to `CNTV_CTL_EL0` with its `ISB` from the
  legacy `init`, as a function of its own.
- `stop_physical` is `disable` of the Pi 5 `PhysicalTimer`, the write of 0
  to `CNTP_CTL_EL0` and the `ISB`. `arm_physical` keeps the writes of its
  `arm_at` with delivery enabled, `CNTP_CVAL_EL0` and then `CNTP_CTL_EL0`
  with ENABLE set and IMASK clear, and the `ISB`, for a deadline that the
  caller gives on the physical count, which `krepi_arch::cpu` reads
  ([cpu](cpu.md)).
- `set_virtual_deadline` and `set_physical_deadline` are new: they arm
  the timer at a timer deadline of the scheduler, or stop it without one.
  The legacy Pi 5 path armed the physical timer at a deadline on the
  physical count; the scheduler gives its deadlines in the virtual count,
  so `set_physical_deadline` reads the virtual count and then the physical
  count and arms the timer at the deadline that `physical_compare` moves by
  their difference, which saturates at both ends of 64 bits.
- The asm keeps its options and is not `nomem`, so that the compiler keeps
  the accesses to the interrupt controller around it on their side.
- The `SAFETY` comments are written again; the module and each function
  have documentation, and the lines `//! Feature:` name the features of
  the boards and of scheduling.

## Tests carried over

None: the legacy module had no host tests. The conversion of the deadline
has host tests of its own.

## Behaviour changes

The instructions of the virtual timer are those of the legacy QEMU code.

| Change | Evidence |
| --- | --- |
| `stop_physical` and `arm_physical` do not read `CNTP_CTL_EL0` back, where the Pi 5 driver disabled the timer and failed when the value read back differed | The timer interrupt of the Raspberry Pi 5 default image, the entry `pi5-default` on the bench, which comes once and stops |

## Hardware evidence to re-obtain

- The timer interrupts of QEMU virt, armed, re-armed and stopped: the cases
  `timer-irq`, whose image checks that the second interrupt came at least a
  period after the first, and `irq-preserves-registers` of
  `cargo xtask qemu-boot`, in CI.
- The virtual timer of QEMU virt set to the deadlines of the scheduler:
  the case `budget-schedule` of `cargo xtask qemu-boot`, in CI.
- The physical timer of the Raspberry Pi 5, which interrupts as interrupt
  30, with its board support: the entry `pi5-default` on the bench. No
  bench entry runs the physical timer at a deadline of the scheduler yet.

## Not carried over

- The masked deadline of `set_syscall_probe_deadline`, which served a
  diagnostic probe.
- The legacy feature annotation `system.kernel.interrupts`.
- From `src/arch/aarch64/physical_timer.rs`: `PhysicalTimer` with its
  frequency, period and the checks of the CPU state, of the frequency and
  of the period, and `TimerError`, as a board computes the period from
  `CNTFRQ_EL0`, as the QEMU virt wiring does; `arm_next` with its error on
  an overflowing count; the masked deadline of `arm_at`, which served a
  diagnostic probe; and `control` with the read-backs.
