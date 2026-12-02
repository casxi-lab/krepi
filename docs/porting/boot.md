---
source: prototype@ec8305c618a8f4e84e0707fa56beac5673f4675e
paths:
  - src/boot.S
  - src/entry.rs
  - src/board/pi5/boot.S
  - src/arch/aarch64/boot_el1.S
destination:
  - kernel/arch/src/boot.rs
  - kernel/arch/src/boot.S
treatment: ported
features:
  - krepi.platform.qemu-virt-boot
  - krepi.platform.pi5-boot
---

# Porting record: kernel/arch/src/boot.rs

## Summary

The cold entry `_start` of the QEMU virt image: the assembly of
`src/boot.S`, which the legacy kernel included with `global_asm!` in
`src/entry.rs`, and that include. `_start` masks every exception, parks
every CPU but CPU 0 and a CPU at another level than EL1 or EL2, drops a
CPU at EL2 to EL1 as the next paragraph and the changes below state, makes
FP/SIMD instructions trap, clears `TPIDR_EL1`, selects `SP_EL1`, sets the
stack pointer, clears BSS, installs the exception vectors in `VBAR_EL1`,
clears the whole stack, and calls `kernel_main`. The module
`boot` of `krepi-arch` holds the include, and its documentation states the
entry contract; the [boot contract](../domains/boot-platform/boot/contract.md#cold-entry)
states the rules. The file `src/boot.S` lies at the root of the legacy
`src/` tree, outside the areas that
[porting](../conventions/porting.md#classification-of-the-legacy-areas)
lists: it is the QEMU entry of the legacy architecture code, and it is
ported with it.

Each image has one ELF entry, so `_start` also takes the entry of the
Raspberry Pi 5, which its firmware enters at EL2: from
`src/board/pi5/boot.S`, the entry at EL2, the check of the `SCTLR` of the
level of the entry and the values that the entry keeps for Rust, the
firmware's `x0` among them; from `src/arch/aarch64/boot_el1.S`, the setup
of EL2 for EL1 of `casxi_enter_el1` and the initial state of EL1 of
`casxi_initialize_el1`, with the `ERET` to EL1h. Both files lie in the
areas `src/board` and `src/arch`, which are ported.

## Changes

- The install of the exception vectors is kept: `__exception_vectors` of
  [exception](exception.md) is written to `VBAR_EL1` with an `ISB` after BSS
  was cleared, as in the legacy entry, with a comment that names it.
- The comments are written again: the entry contract names the symbols that
  the link script and the image provide, and the line
  `//! Feature: krepi.platform.qemu-virt-boot`, an assembly comment, names
  the feature. The instructions are unchanged.
- The include is the only item of the module `boot`, compiled only for the
  bare-metal target, in place of the include in `src/entry.rs` under the
  absence of the Pi 5 and physical-entry features.
- A boot CPU at EL2 is no longer parked. As the Pi 5 entry did, `_start`
  reads `SCTLR_EL2` and parks unless bit 25, EE, and the bits of the mask
  `0x1005`, M, C and I, are clear; it then sets EL2 up and drops to EL1,
  where the QEMU entry continues. At EL1 it reads `SCTLR_EL1` for Rust and
  checks nothing in the assembly, as the QEMU entry did: the Rust entry of
  a board checks the state of EL1.
- `MDCR_EL2` takes HPMN from `PMCR_EL0.N` with TPM, TPMCR and the debug
  traps clear, where `casxi_enter_el1` wrote `0x60`, which set TPM and
  TPMCR, so that EL1 and EL0 accesses to the performance monitors trapped
  to EL2, and left HPMN 0, which is unpredictable on the Cortex-A76, as it
  lacks FEAT_HPMN0. The
  [address-space contract](../domains/memory/address-space/contract.md#el0-controls)
  needs TPM 0 for its EL0 controls. E2PB is 0 as well, so EL1 accesses to
  the profiling buffer of the Statistical Profiling Extension, which the
  Cortex-A76 implements, trap to EL2, which installs no vectors: krepi
  does not use that extension.
- The setup of EL2 is a sequence inside `_start` that writes no register
  but `x1` and the system registers, with an `ERET` to the EL1 part of
  `_start`, in place of the callable `casxi_enter_el1` with a continuation,
  a stack and vectors in `x0` to `x2`: the EL1 part sets the stack pointer
  and `VBAR_EL1`, as for an entry at EL1. The registers of EL2 and the
  initial state of EL1 keep the values of `casxi_enter_el1` and
  `casxi_initialize_el1`, among them `HCR_EL2` with only RW, `CPTR_EL2`
  `0x33ff`, `CNTHCTL_EL2` 3 and `SCTLR_EL1` `0x30d00800`; the
  `TLBI VMALLE1` of `casxi_initialize_el1` is left out, as the
  `TLBI VMALLS12E1` after it invalidates the stage 1 entries of EL1 of
  VMID 0 too.
- `x0` reaches `kernel_main` unchanged, as the Pi 5 entry kept it in `x19`
  for `pi5_probe_main`; `x1` holds the level of the entry and `x2` the value
  of the `SCTLR` of that level, as there, and `x3` the address at which
  `_start` runs, from `ADR`, in place of `MPIDR_EL1`. The QEMU virt
  `kernel_main` takes no argument and ignores them.

## Tests carried over

None: the legacy tree had no host test of the entry.

## Behaviour changes

At EL1 the instructions that act on the CPU are those of the legacy QEMU
entry. The QEMU boot suite, case `cold-boot-echo`, shows that the default
image reaches its records and echo, and the cases of the test images show
that the installed vectors take their exceptions.

| Change | Evidence |
| --- | --- |
| A boot CPU at EL2 whose EL2 is little-endian with its MMU and caches off drops to EL1 and enters Rust, where the QEMU entry parked it | The entry record of the Raspberry Pi 5 default image, the entry `pi5-default` on the bench, with the level of the entry and the bits of `SCTLR_EL2` |
| EL1 and EL0 reach the performance monitors without a trap to EL2, where the Pi 5 entry trapped them | None yet: the first run on the Raspberry Pi 5 of the EL0 controls of the address-space contract, whose read of `PMUSERENR_EL0` at EL0 traps to EL2 under TPM 1 (planned) |

## Hardware evidence to re-obtain

- The boot of the default image on QEMU virt `virt-8.2` with one Cortex-A76
  into EL1, which the case `cold-boot-echo` of `cargo xtask qemu-boot`
  obtains in CI.
- The prototype parked the CPUs of a multi-CPU QEMU virt machine in the
  entry; a run with more than one CPU is obtained again with secondary CPU
  startup.
- The drop from EL2 to EL1 on the Raspberry Pi 5, at the firmware of a row
  of the [firmware and lab registry](../../hil/registry.toml): the entry
  record of its default image, the entry `pi5-default` on the bench.

## Not carried over

- From `src/entry.rs`: the include of the vector assembly
  `src/arch/aarch64/kernel_vectors.S`, which is in the module `exception`
  that the [exception](exception.md) record covers; the includes of the Pi
  5 entry under the `pi5-kernel` and `physical-kernel-test` features, whose
  code `_start` takes, and the fixture entry `src/board/boot_test/entry.S`,
  feature-profile branches; `Info` and `pi5_probe_main`, the entry record
  of the Pi 5 path; and `kernel_main`, which the record
  [qemu-virt](qemu-virt.md) covers.
- From `src/board/pi5/boot.S`: the probe vectors `__pi5_probe_vectors`,
  which it installed in `VBAR_EL2` before the drop and in `VBAR_EL1`: an
  exception at EL2 is outside the rules of the boot contract, and the
  vectors of EL1 are those of the [exception](exception.md) record; the
  call of `casxi_initialize_el1` for an entry at EL1, whose state the Rust
  entry of a board checks; the check of affinity level 3, as the boot CPU
  is the one whose affinity levels 0 to 2 are 0; `MPIDR_EL1` in `x3`; and
  the probe's own RAM window and link script.
- From `src/arch/aarch64/boot_el1.S`: the callable form of
  `casxi_enter_el1` and `casxi_initialize_el1`, the writes of `SP_EL1` and
  `VBAR_EL1` at EL2 and the redundant `TLBI VMALLE1`.
- The legacy feature annotation `system.platform.qemu-boot` of
  `src/entry.rs`.
