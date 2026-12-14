---
source: prototype@ec8305c618a8f4e84e0707fa56beac5673f4675e
paths:
  - src/arch/aarch64/context/entry.S
destination:
  - kernel/arch/src/fpsimd.rs
  - kernel/arch/src/fpsimd.S
treatment: redesigned
features:
  - krepi.kernel.context
---

# Porting record: kernel/arch/src/fpsimd.rs

## Summary

The adapter `fpsimd` of `krepi-arch`: the save and the restore of the
FP/SIMD and TLS registers of EL0 that the
[context contract](../domains/boot-platform/context/contract.md#fpsimd-and-tls-state)
states, with the switch of `CPACR_EL1.FPEN` that they need. It is written
from the contract. From the prototype's `src/arch/aarch64/context/entry.S`
it takes only the sequences that store and load `q0` to `q31` in pairs,
FPCR and FPSR, and the read-modify-write of FPEN followed by `ISB`; the
routines around them, their per-CPU continuation and the choice of FP/SIMD
for each domain are not taken, as the
[porting record of the context module](context.md#not-carried-over)
states for the rest of that file.

| Legacy path | krepi path |
| --- | --- |
| `src/arch/aarch64/context/entry.S`: the stores of `casxi_context_capture`, lines 159 to 182 | `kernel/arch/src/fpsimd.S`: the routine `__fpsimd_save` |
| `src/arch/aarch64/context/entry.S`: the write of FPEN and the loads of `casxi_context_enter`, lines 29 to 61 | `kernel/arch/src/fpsimd.S`: the macro `__fpsimd_restore` |

## Changes

- **Eager, for every thread.** The prototype stored and loaded the vector
  registers, FPCR and FPSR only for a domain with FP/SIMD, by a flag that
  its routines took, and kept FPEN `0b00` for the others. Here every entry
  from EL0 saves and every return to EL0 restores them, and every thread
  at EL0 has FP/SIMD access.
- **The FP window.** The prototype set FPEN to `0b11` before the loads of
  a domain with FP/SIMD and left it there at EL1 after the next exception,
  until the return to its EL1 caller wrote that caller's `CPACR_EL1` back.
  Here the save sets FPEN to `0b00`, by a read-modify-write that keeps the
  other fields, and executes `ISB` before any Rust code runs, and the
  restore sets it to `0b11` in the same way just before its loads, so FPEN
  is `0b11` at EL1 only in the FP window.
- **TLS.** The prototype stored `TPIDR_EL0` and `TPIDRRO_EL0` with one
  store pair. Here the save stores `TPIDR_EL0` alone, since EL0 cannot
  write `TPIDRRO_EL0`, which still holds what the restore loaded; the
  restore loads both.
- **A macro for the restore.** The prototype's `casxi_context_enter` was
  one routine that loaded the whole context and executed `ERET`. Here the
  restore is a macro that `__el0_return` of `el0.S` expands in place,
  between its write of `TTBR0_EL1` and its loads of the general registers,
  so that the return has no call or branch, as the disassembly check of the
  QEMU boot suite requires; the save is a routine that `__el0_entry` calls
  with `BL` after it stored the general registers.
- **Offsets from constants.** The prototype wrote the offsets as numbers.
  Here `fpsimd.rs` passes the offset constants of `krepi_kernel::context`
  and the mask of FPEN as the operands of `global_asm!`, and assembles
  `fpsimd.S` with `el0.S`, whose return uses the macro.
- **No scrub.** The prototype's return to its EL1 caller cleared the vector
  registers, FPCR and FPSR before FP/SIMD trapped again. Here no code of the
  kernel reads them after a save, the next restore loads every one of them
  from the saved context of the thread that is to run, and a new context
  holds 0 in each, so no value of another thread reaches EL0.

## Tests carried over

None: the prototype had no host test of `entry.S`
([legacy test vectors](../domains/boot-platform/context/contract.md#legacy-test-vectors)).
The host tests of `kernel/arch/src/fpsimd.rs` hold the field FPEN and the
read-modify-writes, the layout that the paired vector stores and loads
rely on, and the immediate ranges of the offsets. The QEMU tests of the
contract's
[testing obligations](../domains/boot-platform/context/contract.md#testing-obligations)
are the case `context-switch` of `cargo xtask qemu-boot`, whose checks its
open obligations name.

## Behaviour changes

| Change | Evidence |
| --- | --- |
| An FP/SIMD instruction at EL0 no longer traps, and every entry saves and every return restores the FP/SIMD and TLS registers | The checks `round-compare` and `eager-fp` of the case `context-switch` of `cargo xtask qemu-boot`, two processes that interleave for 64 rounds each; the case `el0-processes`, whose role 11 took the trap of an FP instruction and now takes a software step |
| FPEN is `0b00` whenever Rust code of the kernel runs | The case `el1-fp-trap` of `cargo xtask qemu-boot` after the cold entry, and the trap at EL1 after an entry from EL0 that ends the case `context-switch`, with its check `eager-fp` of FPEN at each entry |
| A new thread finds its vector registers, FPCR, FPSR and TLS registers at the values of its initial context | The checks `first-clear` and `first-defaults` of the case `context-switch`, whose second process first runs after the first |

## Hardware evidence to re-obtain

- The save and the restore on QEMU virt with one Cortex-A76: the case
  `context-switch` of `cargo xtask qemu-boot`, in CI.
- The Raspberry Pi 5: no image enters EL0 there yet; the save and the
  restore need a board run with a configuration of the
  [firmware and lab registry](../../hil/registry.toml) (planned).

## Not carried over

- The rest of `casxi_context_enter`, `casxi_context_return` and
  `casxi_context_capture`: the entry from EL0 and the return to it are
  those of the `el0` adapter, and the saved registers of the EL1 caller,
  its `DAIF`, `SP_EL0` and `CPACR_EL1`, the per-CPU continuation through
  `TPIDR_EL1` and the scrub of the FP/SIMD registers have no counterpart.
- The flag that chose FP/SIMD for a domain, with its branches.
