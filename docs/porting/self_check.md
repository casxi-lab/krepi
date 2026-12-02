---
source: prototype@ec8305c618a8f4e84e0707fa56beac5673f4675e
paths:
  - src/board/pi5/kernel/mod.rs
destination:
  - kernel/boards/pi5/src/self_check.rs
  - kernel/boards/pi5/src/self_check/tests.rs
treatment: ported
features:
  - krepi.platform.pi5-boot
---

# Porting record: kernel/boards/pi5/src/self_check.rs

## Summary

The checks of the Raspberry Pi 5 default image, the module `self_check` of
the board crate. It takes from `src/board/pi5/kernel/mod.rs` the CPU
identity check `verify_cpu` of the prototype's Pi 5 kernel, which is
`cpu_identity`. The other checks are new, written from the Arm
Architecture Reference Manual and the configuration that the kernel tables
give: the bits of `SCTLR_EL2` that the cold entry checked, the memory
attributes of the control registers and of the translations once the MMU
and the caches are on, the invalidation of the image before the caches
came on, the read-only pattern of the image and the build-id of its note.
The prototype checked the state of its Pi 5 entry and its MMU in its probe
program and probe modules, which are not ported. The evaluation of the
values is plain code with host tests; the reads of the registers, the
address translation and the CPU identity check are compiled only for the
bare-metal target. The legacy area `src/board` is ported, as
[porting](../conventions/porting.md#classification-of-the-legacy-areas)
classifies it; the other parts of the file are in [pi5](pi5.md).

## Changes

- **CPU identity.** `cpu_identity` keeps the check of `verify_cpu`, the
  implementer and part number of `MIDR_EL1` against those of the
  Cortex-A76, with the constants `MIDR_PART_MASK` and `MIDR_CORTEX_A76` of
  [cpu](cpu.md), as an `assert!` with the static message `Cortex-A76
  required` in place of an `assert_eq!`, and returns `MIDR_EL1` and
  `REVIDR_EL1`. It writes no record: the image writes `CASXI_CPU` with both
  values after the hand-over, where `verify_cpu` wrote it with `MIDR_EL1`
  alone.
- **Entry.** `entry_bits` gives EE, M, C and I of the `SCTLR_EL2` that the
  cold entry read, the bits of its check.
- **Control registers.** `control_failures` gives a bit for each failed
  condition of `SCTLR_EL1`, `MAIR_EL1` and `TCR_EL1` with the caches on: M,
  C, I and WXN set; the Normal attribute `0xff` at index 1 and the Device
  attribute `0x00` at index 0; the walks of both tables Write-Back with
  read and write allocation; and both inner shareable. `memory_attributes`
  and `translation_control` read the two registers.
- **Translations.** `translate` executes `AT S1E1R` and reads `PAR_EL1`;
  `translation_failures` gives a bit for a failed or other translation
  than the identity of the kernel tables, and one for an attribute other
  than Device for a device page, or than Normal `0xff` and inner shareable
  for a page of RAM.
- **Image.** `image_failures` gives a bit for each failed condition of the
  image read with the caches on: the invalidated range other than the
  linked one or not at the address of the image, the data word, the BSS
  word, the word written with the caches off and the read-only pattern of
  `pattern`, 512 distinct words that are not 0.
- **Build-id.** `BuildId::from_note` reads the 20 bytes of a SHA-1 GNU
  build-id note and refuses any other note; the image writes it in its
  boot record.
- **Annotations.** The module documentation names the feature with
  `//! Feature: krepi.platform.pi5-boot`.

## Tests carried over

None: the legacy file held no host tests. The new tests of
`self_check::tests` hold the entry bits, each condition of the control
registers with its bit and a Non-cacheable configuration that fails, the
translations of RAM and device pages with their attributes, each reading
of the image, the words of the pattern and the build-id of a note and of
notes that differ in one byte, with values written from the Arm
Architecture Reference Manual, and an example of the feature document.

## Behaviour changes

| Change | Evidence |
| --- | --- |
| The CPU identity record names `REVIDR_EL1` and follows the record of the tree | The record `CASXI_CPU` of the entry `pi5-default` on the bench (planned) |
| The image checks the control registers, five translations and the image with the caches on, and writes each check with its readings | `self_check::tests`; the three check records of the entry `pi5-default`, each without a failure (planned) |

## Hardware evidence to re-obtain

- On a Raspberry Pi 5, with the firmware, EEPROM and BL31 versions of a
  registry row: `MIDR_EL1` and `REVIDR_EL1` of CPU 0, and the values of
  `SCTLR_EL1`, `MAIR_EL1`, `TCR_EL1` and `PAR_EL1` with the caches on, in
  the records of the entry `pi5-default` on the bench.

## Not carried over

- From `src/board/pi5/kernel/mod.rs`: everything but `verify_cpu`, which
  [pi5](pi5.md) lists.
