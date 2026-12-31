---
source: prototype@ec8305c618a8f4e84e0707fa56beac5673f4675e
paths:
  - src/arch/aarch64/cpu.rs
  - src/board/pi5/cpu.rs
destination:
  - kernel/arch/src/cpu.rs
treatment: ported
features:
  - krepi.platform.qemu-virt-boot
  - krepi.platform.pi5-boot
  - krepi.platform.pi5-pcie
---

# Porting record: kernel/arch/src/cpu.rs

## Summary

The processor operations of EL1 that the boot of the QEMU virt image uses:
`exception_level`, `main_id`, `system_control`, `counter_frequency`,
`virtual_counter` and `cpacr`, which read `CurrentEL`, `MIDR_EL1`,
`SCTLR_EL1`, `CNTFRQ_EL0`, `CNTVCT_EL0` and `CPACR_EL1`, and `halt`, which
masks every exception and waits in a `WFE` loop. The module is compiled only
for the bare-metal target, as in the legacy tree, and part of it is ported:
the diagnostic triggers stay behind, and the operations that no code of this
change calls come with their first caller.

The Raspberry Pi 5 reads the same registers after its drop from EL2 to EL1:
`src/board/pi5/cpu.rs`, the register reads of the Pi 5 path, has
`main_id`, `exception_level`, `system_control`, `counter_frequency` and
`halt` as here, and `physical_counter`, the read of `CNTPCT_EL0`, which the
module takes, as the Pi 5 counts on the physical count. `revision_id`,
which reads `REVIDR_EL1`, is new code: the prototype did not read it, and
the CPU identity of the Pi 5 names it beside `MIDR_EL1`. The constants
`MIDR_PART_MASK` and `MIDR_CORTEX_A76`, the identity of a Cortex-A76 in
`MIDR_EL1`, which the QEMU virt board crate held first, are here, as both
boards check it. The legacy areas `src/arch` and `src/board` are ported,
as [porting](../conventions/porting.md#classification-of-the-legacy-areas)
classifies them.

## Changes

- Each function keeps its instructions and its `asm!` options. The `SAFETY`
  comments are written again to state the exception level, the absence of
  memory accesses and, for `virtual_counter`, why the `ISB` precedes the read
  and why the asm is not `nomem`; each function has documentation.
- The module documentation states that each function acts only on the
  system registers of the executing CPU and touches no memory.
- The re-export of `ExceptionFrame` is left out; see
  [Not carried over](#not-carried-over).
- `physical_counter` keeps the instructions of the legacy function, `ISB`
  and the read of `CNTPCT_EL0`, and its options; its `SAFETY` comment names
  `CNTHCTL_EL2.EL1PCTEN`, which the cold entry sets for a CPU that enters at
  EL2.
- `revision_id` reads `REVIDR_EL1` with the options of the other reads.
  The documentation of `main_id` states that EL1 reads `VPIDR_EL2`, which
  the cold entry sets to the value of the CPU, as the comments of the Pi 5
  reads did.
- `system_error_pending` is new: it reads the bit `A` of `ISR_EL1`, with
  the read that `irq_pending` uses for the bit `I`.
- The lines `//! Feature: krepi.platform.qemu-virt-boot`,
  `//! Feature: krepi.platform.pi5-boot` and
  `//! Feature: krepi.platform.pi5-pcie` name the features.

## Tests carried over

None: the legacy module had no host tests, as its functions run only on the
bare-metal target.

## Behaviour changes

None: the instructions and their options are those of the legacy functions,
and `revision_id`, `system_error_pending` and the two constants are new.

## Hardware evidence to re-obtain

- The reads at EL1 on QEMU virt with one Cortex-A76, which the initialization
  checks and the CPU identity record of the case `cold-boot-echo` of
  `cargo xtask qemu-boot` obtain.
- The same reads on the Pi 5, after its EL2 to EL1 entry, with
  `REVIDR_EL1` and `CNTPCT_EL0`: the initialization checks and the CPU
  identity record of the Raspberry Pi 5 default image, the entry
  `pi5-default` on the bench.

## Not carried over

- The diagnostic triggers `diagnostic_breakpoint`, `fp_probe`,
  `register_probe` with `irq_probe_check`, and `bad_frame_probe`: the
  default image holds no fault probe. The test images of the QEMU boot
  suite trigger a breakpoint and an FP/SIMD trap with sequences of their
  own.
- `stack_registers`, which the backtraces of the fault records use; it comes
  with the frame trace of the fault record of the kernel, which has none yet
  ([fault](fault.md#not-carried-over)).
- `irq_mask`, `irq_restore` and `irq_enable`: no code of the kernel masks or
  unmasks IRQs in Rust. The cold entry masks every exception, the exception
  entry keeps them masked during the dispatch, and the default image never
  unmasks one. They come with the first kernel code that calls them.
- The re-export of `ExceptionFrame`: the frame is `Frame` of the module
  `exception`, which the [exception](exception.md) record covers.
- From `src/board/pi5/cpu.rs`: `affinity` and `control_state` with
  `ControlState`, the register report of the probe, whose checks the Rust
  entry of the Pi 5 makes from its own reads; the other functions, which
  repeat those of this module.
