---
id: krepi.platform.pi5-boot
title: Raspberry Pi 5 boot
status: implemented
modules:
  - kernel/arch/src/boot.rs
  - kernel/arch/src/boot.S
  - kernel/arch/src/cache.rs
  - kernel/arch/src/cpu.rs
  - kernel/arch/src/gic.rs
  - kernel/arch/src/timer.rs
  - kernel/boards/pi5/build.rs
  - kernel/boards/pi5/link.ld
  - kernel/boards/pi5/src/lib.rs
  - kernel/boards/pi5/src/main.rs
  - kernel/boards/pi5/src/handover.rs
  - kernel/boards/pi5/src/interrupts.rs
  - kernel/boards/pi5/src/resources.rs
  - kernel/boards/pi5/src/resources/binding.rs
  - kernel/boards/pi5/src/resources/controller.rs
  - kernel/boards/pi5/src/resources/devices.rs
  - kernel/boards/pi5/src/self_check.rs
  - kernel/boards/pi5/src/uart10.rs
tests:
  - kernel/boards/pi5/src/handover/tests.rs
  - kernel/boards/pi5/src/resources/tests.rs
  - kernel/boards/pi5/src/resources/tests/binding.rs
  - kernel/boards/pi5/src/resources/tests/builder.rs
  - kernel/boards/pi5/src/resources/tests/controller.rs
  - kernel/boards/pi5/src/resources/tests/controller/adversarial.rs
  - kernel/boards/pi5/src/resources/tests/controller/firmware.rs
  - kernel/boards/pi5/src/resources/tests/devices.rs
  - kernel/boards/pi5/src/resources/tests/firmware.rs
  - kernel/boards/pi5/src/resources/tests/kernel.rs
  - kernel/boards/pi5/src/self_check/tests.rs
  - kernel/boards/pi5/src/uart10/tests.rs
suites:
  - pi5-default
  - pi5-test
theorems: none
related:
  - krepi.platform.qemu-virt-boot
  - krepi.platform.device-tree
  - krepi.platform.pi5-pcie
  - krepi.kernel.kernel-memory
---

# Raspberry Pi 5 boot

## Summary

The Raspberry Pi 5 default image of krepi starts from a cold boot on the
board. The firmware loads the flat image at `0x8_0000` and the device tree
at the address that `config.txt` gives, and enters the image at EL2 with
the address of the tree in `x0`. The cold entry checks the state of EL2,
drops to EL1 and passes `x0` on; the image takes UART10 over with the
settings that the firmware left, checks the state that it finds and the
CPU, reads the device tree, builds the kernel tables, invalidates its own
image in the caches and turns the MMU on with the caches on. It then checks
the memory attributes and the image with the caches on, takes one
interrupt of the physical timer through the GIC-400, writes a record of
each step to UART10, carves the storage of the object table and builds the
capability tables and the object table on it, through the features
[`krepi.kernel.capabilities`](../kernel/capabilities.md) and
[`krepi.kernel.object-table`](../kernel/object-table.md), and echoes the
bytes that it receives. A test build of
the board checks the cache and TLB maintenance with the caches on that the
default image cannot and takes two faults at EL1, whose addresses resolve
to lines of its source. The feature belongs to the kernel at EL1. The
device tree and the kernel tables are those of the features
[`krepi.platform.device-tree`](device-tree.md) and
[`krepi.kernel.kernel-memory`](../kernel/kernel-memory.md); the exception
vectors, the console and the exception record are shared with
[`krepi.platform.qemu-virt-boot`](qemu-virt-boot.md). The PCIe link to RP1,
which comes up in the hand-over, is the feature
[`krepi.platform.pi5-pcie`](pi5-pcie.md). The feature does not start the
secondary CPUs, take more than one interrupt, write the EEPROM or the SD
card, or run on QEMU.

## Interface

- **Image.** `krepi-pi5`, the binary of `kernel/boards/pi5`, built in
  `kernel/` for `aarch64-unknown-none-softfloat` in release:

  ```sh
  cd kernel
  cargo build --locked --release --target aarch64-unknown-none-softfloat -p krepi-pi5 --bin krepi-pi5
  ```

  `cargo xtask image` writes it as `krepi-pi5.img`, the flat image that the
  firmware loads, and as `krepi-pi5.elf`, its ELF, under the names
  `krepi-pi5` and `krepi-pi5-elf` of `images.json`
  ([testing](../../conventions/testing.md#entry-points)).
- **Test build.** `pi5-test`, one of the three examples of
  `kernel/boards/pi5`, built as the image with `--example pi5-test` in
  place of `--bin krepi-pi5`, which `cargo xtask image` writes as
  `pi5-test.img` and `pi5-test.elf`, the names `pi5-test` and
  `pi5-test-elf` of `images.json`. The firmware loads it in
  place of the default image, with the same `config.txt`. It writes
  `CASXI_BOOT` with its build-id, `CASXI_TEST image=pi5-test`, the check
  records `code-publication`, `tlb-page-change` and `invalidate-to-poc`,
  then for a breakpoint and for a Data Abort on the unmapped page
  `0x40_0000_3000` the exception record and `CASXI_TRACE` with the program
  counter, the link register, the frame pointer and the return addresses of
  the frame records, `CASXI_CHECK name=breakpoint` between them, and
  `CASXI_HALTED`. `cargo xtask symbolize` resolves those addresses with the
  ELF of the same build
  ([fault symbolization](../../domains/boot-platform/README.md#fault-symbolization)):
  the program counter as it is, and the link register and each return
  address with `--return-address`, as an address of its own, since
  `returns=` separates them with commas.
- **Boot configuration.** `kernel/boards/pi5/config.txt`: `kernel` names
  the flat image, `kernel_address=0x80000` the address of the image,
  `device_tree_address=0x10000000` and `device_tree_end=0x10200000` the
  window of the tree, `auto_initramfs=0` loads no initial RAM disk, and
  `uart_2ndstage=1` makes the firmware write its log to the UART.
- **Serial console.** UART10 of the BCM2712 at `0x10_7d00_1000`, the PL011
  on the three-pin debug connector, at the 115200 baud, 8 data bits, no
  parity and 1 stop bit that the firmware set. The image writes, in this
  order, the records `CASXI_BOOT`, `CASXI_ENTRY`, those of the
  [PCIe link](pi5-pcie.md#interface), `CASXI_DTB`, `CASXI_CPU`, three
  `CASXI_CHECK`, `CASXI_IRQ`, `CASXI_UART` and `CASXI_READY`, each
  ending in CR LF, and then echoes each received byte as the QEMU virt
  image does. A failure writes the panic, exception or console failure
  records of the
  [boot contract](../../domains/boot-platform/boot/contract.md#records)
  and `CASXI_HALTED`, a failed step of the hand-over first
  `CASXI_HANDOVER_FAIL step=<step> error=<error>`.
- **Kernel functions.** `krepi_pi5::uart10` takes UART10 over and writes
  the records; `krepi_pi5::handover::wire` takes over from the firmware
  with the tree at `x0` and calls the closure of the image for the devices
  that come up before the MMU is on, and `handover::find_available` searches the boot
  memory for free memory; `krepi_pi5::resources::Resources::discover`
  gives the resources of the tree, with the bindings of the GIC-400 and
  the timer in `resources::controller`, the device windows in
  `resources::devices` and the shared readings of the bindings in
  `resources::binding`; `krepi_pi5::interrupts` wires the GIC-400 and the
  physical timer; `krepi_pi5::self_check` evaluates the checks of the
  image. Of `krepi-arch`, the cold entry drops from EL2,
  `gic::Gic::init` gives the Non-secure view, `Gic::ppi_state` reads an
  enable bit and a priority back, `timer::stop_physical` and
  `arm_physical` drive the physical timer, `cpu::revision_id` and
  `physical_counter` read `REVIDR_EL1` and `CNTPCT_EL0`, and
  `cache::invalidate_handoff_image` invalidates the image. The
  [entry points of the boot contract](../../domains/boot-platform/boot/contract.md#entry-points)
  list them.
- **Board run.** The entry `pi5-default` of the HIL regression list,
  [`hil/regression.toml`](../../../hil/regression.toml), runs the image of
  a CI run with this `config.txt` on the bench of a row of the
  [firmware and lab registry](../../../hil/registry.toml)
  ([board runs](../../conventions/testing.md#board-runs)); the entry
  `pi5-test` runs the test build in the same way, and the entry
  `pi5-object-table` the test build of the object table that the feature
  [`krepi.kernel.object-table`](../kernel/object-table.md) describes, and
  `pi5-rp1` that of [`krepi.platform.pi5-pcie`](pi5-pcie.md).

## Semantics

- **Entry.** The firmware enters `_start` at EL2 in Non-secure state with
  the MMU off. The cold entry parks the CPU unless `SCTLR_EL2` has EE, M,
  C and I clear, sets EL2 up for EL1 and drops to EL1h, as the
  [boot contract](../../domains/boot-platform/boot/contract.md#cold-entry)
  states, and calls `kernel_main` with the firmware's `x0`, the exception
  level of the entry, the `SCTLR_EL2` that it read and the address of
  `_start`.
- **UART10.** `uart10::init` reads the divisors, the line control and the
  control register, and halts without a record when they are not those of
  a transmitting 8N1 line or when the UART does not finish transmitting
  the output of the firmware within one million reads. It never writes the
  divisors or the line control, and it discards at most 64 bytes that
  arrived before it took the UART over. The console bounds are those of
  QEMU virt: one million attempts per byte, 250 ms per record and one
  million attempts for the failure marker, on `CNTPCT_EL0`.
- **Checks.** The image requires a cleared BSS, an initialized data
  section, EL1, the MMU and the caches off, a Cortex-A76 of any variant and
  revision, little-endian data at EL1 and FP/SIMD trapping; a check that
  fails panics with its static message.
- **Hand-over.** The address in `x0` is taken as given: `wire` requires it
  to be a multiple of 8, at or above the end of the image and without
  overflow before it reads the tree, and compares it with no constant. The
  tree is at most 128 KiB and its root holds `raspberrypi,5-model-b` and
  `brcm,bcm2712`, the hand-over profile `HAND_OVER`. `Resources::discover`
  refuses an image that does not start at `0x8_0000`, is empty or ends
  above the tree with `Handoff`, a UART10 that is missing, disabled, of
  another `compatible` or at another window with `Uart`, and the errors of
  the boot memory, the boot memory map, the bindings and the device
  windows; `wire` writes `CASXI_HANDOVER_FAIL` with the step and its
  error and panics on each. After the resources are known the default image
  brings up the PCIe link to RP1, and so does the test build `pi5-rp1`; the
  others bring up no device. A search of the boot memory for free memory,
  `find_available`, starts at `0x1020_0000` at the lowest, above the
  window of the image, `[0x8_0000, 0x1000_0000)`, and that of the tree. The
  page ownership table that the boot wiring of the object table builds
  from the boot memory map holds the rest of the window of the image free,
  so the storage of the object table lies right after the image.
- **Kernel tables.** The lower kernel set maps the text `ReadExecute`, the
  read-only data `ReadOnly`, the data, BSS and stack `ReadWrite`, the tree
  `ReadOnly`, and UART10 and the distributor and CPU interface of the
  GIC-400 `Device`, at their physical addresses; the direct map maps the
  usable RAM of the boot memory map. Before the MMU is on, the image
  invalidates `[__text_start, __image_end)` in the data caches by address
  and the instruction cache of the CPU; then the MMU comes on with Normal
  memory Write-Back and inner shareable, and the caches on.
- **Checks with the caches on.** `control-registers` reads `SCTLR_EL1`,
  `MAIR_EL1` and `TCR_EL1`; `translations` translates a page of the text,
  of the data and of the stack, the page of UART10 and that of the
  distributor with `AT S1E1R`; `image-maintenance` compares the range that
  was invalidated with the link symbols and reads a data word, a BSS word,
  a word written with the caches off and a page of read-only pattern. Each
  writes the mask of its failed conditions and its readings; when a mask
  is not 0 the image goes on and panics after `CASXI_UART`, in place of
  `CASXI_READY`.
- **Interrupt.** `interrupts::init` stops the physical timer, sets the
  GIC-400 up, requires its Non-secure view, enables interrupt 30 at
  priority `0x80` and arms the timer one period from now, the counter
  frequency divided by 100. An interrupt that is active at the setup is
  reported with `CASXI_GIC_ACTIVE` and a panic. `interrupts::wait` unmasks
  IRQs for at most 1,000 ms; the dispatch acknowledges the interrupt,
  stops the timer, so that exactly one interrupt comes, and ends it.
  `CASXI_IRQ` also writes the enable bit and the priority of interrupt 30
  that `interrupts::init` read back after the setup: 1 and `0x80` when the
  firmware put it in group 1, 0 and `0x00` in group 0. The image requires
  exactly one interrupt, 30, and panics after `CASXI_UART` otherwise.
- **Exceptions.** The dispatch returns from an IRQ through
  `interrupts::handle`; any other exception writes the exception record and
  `CASXI_HALTED` and halts.
- **Test build.** With the MMU and the caches off, the test build maps the
  image by pages, UART10 and four pages at `0x40_0000_0000`: an executable
  alias of a code frame, a page whose frame changes, a Non-cacheable alias
  of a data frame and an unmapped page; it invalidates its own range and
  turns the MMU on with the caches on. `code-publication` writes two
  instructions across two lines of the instruction cache through the
  writable mapping, publishes them to the executable alias and calls them,
  twice; `tlb-page-change` reads the page, replaces the frame by
  break-before-make with `invalidate_tlb_page`, `DSB ISH` and `ISB`, and
  reads it again; `invalidate-to-poc` fills the cache with the data frame,
  writes it through the Non-cacheable alias and invalidates a range whose
  ends lie inside lines; the lines of that range then read the new bytes
  through both aliases, and `stale=` counts the bytes outside them that the
  cacheable alias still reads as before, so that a run where it is 0, with
  no old line left in the cache, shows nothing of the invalidation. As
  readings, `code-publication` also writes `CTR_EL0`, and it and
  `invalidate-to-poc` the `PAR_EL1` of the two addresses through which each
  reaches its frame, which show the cache type and the attributes and
  frames of the aliases. A failed check does not stop the build. The trace
  walks at most 16 frame records from `x29` and stops at the root, at that
  depth, at a misaligned frame pointer, at a record outside the stack or at
  a frame pointer not above the one before. It lists the return address of
  each record but the outermost, whose saved frame pointer is the root and
  whose return address lies in the assembly of the cold entry, which has
  no line table; `frames=` is the number of addresses that it lists.
- **Echo.** After `CASXI_READY` each received byte comes back unchanged,
  with a line feed after a carriage return; a byte received with an error
  panics with `UART receive error`.
- **Undefined.** A tree that the firmware did not write at the address in
  `x0`, or that something writes while the kernel runs, is outside these
  rules: the firmware's boot protocol vouches for that address.

## Examples

### ex1: The resources of the 8 GB model

A tree with the three RAM ranges of the 8 GB model, UART10 and a GIC-400,
at `0x1000_0000`, with the image `0x8_0000+0x2_0000`, gives 3 RAM banks of
8 GiB less 4 MiB, the device windows `0x10_7d00_1000+0x1000`,
`0x10_7fff_9000+0x1000` and `0x10_7fff_a000+0x2000`, and the page
`0x1_0000_0000+0x1000` above 4 GiB.

### ex2: An image that reaches into the tree is refused

With the tree of ex1 at `0x1000_0000`, an image from `0x8_0000` that ends
one byte above the tree is refused with `Handoff`; one that ends at the
tree is accepted. This is the rejected input of the feature.

### ex3: A search starts above the windows of the image and the tree

On the boot memory of ex1, a search for 32 KiB at 4 KiB alignment from
address 0 gives `0x1020_0000+0x8000`, the first page above the window of
the tree.

### ex4: The settings of the firmware are accepted and parity is not

The settings of a firmware that transmits at 115200 baud from a 48 MHz
clock, `UARTIBRD` 26, `UARTFBRD` 3, `UARTLCR_H` `0x70` and `UARTCR`
`0x301`, are accepted; the same with parity on, `UARTLCR_H` `0x72`, are
not.

### ex5: The control registers of the kernel tables pass

`SCTLR_EL1` `0x30d8_1805`, `MAIR_EL1` `0xff00` and `TCR_EL1`
`0x2_b519_3519` give no failed condition; `MAIR_EL1` `0x4400`, the
Non-cacheable attribute of QEMU virt, gives the failure bit 4.

## Design

- One image has one ELF entry, so the drop from EL2 is part of the cold
  entry of `krepi-arch`, which an entry at EL1 skips. The entry checks
  both caches of EL2, as the Linux arm64 boot protocol that the firmware
  follows allows the instruction cache to be on.
- The firmware passes the address of the tree in `x0`, and the board takes
  it from there, never from a constant: the bench compares the address
  that the image writes with `config.txt`. The hand-over profile is a
  constant of the board, which the core checks.
- UART10 keeps the divisors and the line control of the firmware, because
  the kernel does not know the clock of the UART; it checks only that the
  line is 8N1 and transmitting.
- EL1 runs in Non-secure state, where the group registers of the GIC-400
  read as zero and ignore writes, so the firmware puts interrupt 30 in
  group 1 and the driver writes no group register. The timer is the EL1
  physical timer, which the cold entry lets EL1 use.
- The image turns the caches on after it invalidates its own range by
  address, without a maintenance by set and way: it relies on the firmware
  to have written the image and the tree to the point of coherency and to
  have left no dirty line of them, a convention of the
  [trusted boundary](../../formal-verification.md#trusted-boundary).
- The search of the boot memory for free memory starts above the window
  of the image and the window of the tree, since the boot memory knows only
  the image as it is linked, not the rest of its window.
- The checks write their readings, not only their result, so that a board
  run records the values of the registers on that board.
- The checks that map one frame twice or change the frame of a page run in
  a test build with tables of its own, as the kernel tables map no page
  writable and executable and keep the image out of the direct map. The
  faults of the test build are instructions of named functions of the
  build, so that their addresses resolve to its lines.
- Excluded: secondary CPUs, the devices of RP1, another device tree or an
  overlay, a probe image, a command on the serial input, and any write
  of the EEPROM or the SD card.

## References

- Arm Limited, *Arm Architecture Reference Manual for A-profile
  architecture*, DDI 0487, version M.d, 2026,
  <https://documentation-service.arm.com/static/6abbec2a6db85c5e6614a4a1>.
- Arm Limited, *Arm Cortex-A76 Core Technical Reference Manual*, revision
  r4p1, document 100798_0401_00_en, 2020,
  <https://documentation-service.arm.com/static/5f562083235b3560a01e03bc>.
- Arm Limited, *Arm Cortex-A76 (MP052) Software Developer Errata Notice*,
  SDEN-885749, issue 34, 2026,
  <https://documentation-service.arm.com/static/6a74aed7ade024537d5a5f2a>.
- Arm Limited, *ARM Generic Interrupt Controller Architecture
  Specification, GIC architecture version 2.0*, IHI 0048B.b, 2013,
  <https://documentation-service.arm.com/static/5f8ff196f86e16515cdbf969>.
- Arm Limited, *CoreLink GIC-400 Generic Interrupt Controller Technical
  Reference Manual*, revision r0p1, DDI 0471B, 2012,
  <https://documentation-service.arm.com/static/5e8f15e27100066a414f7424>.
- Arm Limited, *PrimeCell UART (PL011) Technical Reference Manual*, revision
  r1p5, DDI 0183G, 2007,
  <https://documentation-service.arm.com/static/5e8e36c2fd977155116a90b5>.
- Raspberry Pi Ltd, *Raspberry Pi documentation: config.txt*,
  <https://www.raspberrypi.com/documentation/computers/config_txt.html>.
- Raspberry Pi Ltd, the device trees of the BCM2712 in the Raspberry Pi
  Linux tree, commit `ef71464298cd2dd89f6d190c08e812296240281e`,
  <https://github.com/raspberrypi/linux/blob/ef71464298cd2dd89f6d190c08e812296240281e/arch/arm64/boot/dts/broadcom/bcm2712.dtsi>.
- The Linux kernel, *Booting AArch64 Linux*,
  <https://docs.kernel.org/arch/arm64/booting.html>.

## Implementation

- `kernel/arch/src/boot.S`, included by `kernel/arch/src/boot.rs`: the
  drop of the cold entry from EL2 to EL1 and the arguments of
  `kernel_main`.
- `kernel/arch/src/gic.rs`, `kernel/arch/src/timer.rs`,
  `kernel/arch/src/cpu.rs` and `kernel/arch/src/cache.rs`: the Non-secure
  view of the GICv2 driver, the physical timer, the reads of `REVIDR_EL1`
  and `CNTPCT_EL0` and the invalidation of the image that the firmware
  hands over.
- `kernel/boards/pi5/link.ld`, which `kernel/boards/pi5/build.rs` hands
  the linker with a SHA-1 build-id: the image at `0x8_0000`, ending at or
  below `0x1000_0000`, with the vectors after the cold entry, the 64 KiB
  stack with its guard page and the build-id note.
- `kernel/boards/pi5/src/lib.rs`: the addresses of UART10 and the GIC-400,
  the console bounds, the CPU model, the timer interrupt, its priority and
  rate and the wait for it.
- `kernel/boards/pi5/src/main.rs`: `kernel_main` with its checks and
  records, the call of the boot wiring of the object table, the echo loop,
  the exception dispatch and the panic handler.
- `kernel/boards/pi5/src/uart10.rs`: `Settings`, `init`, `try_put`, `get`,
  and `print`, `write_echo`, `report_panic` and `report_fatal` within the
  bounds.
- `kernel/boards/pi5/src/handover.rs`: `HAND_OVER`, `IMAGE_START`,
  `IMAGE_WINDOW`, `SEARCH_FLOOR`, `find_available` and `wire`, with the
  slice of the tree and the two kernel table sets.
- `kernel/boards/pi5/src/resources.rs` with `resources/controller.rs`,
  `resources/devices.rs` and `resources/binding.rs`: the resources of the
  tree, the bindings of the GIC-400 and the timer, the device windows and
  the shared readings of the bindings.
- `kernel/boards/pi5/src/interrupts.rs`: `init`, `wait` and `handle`.
- `kernel/boards/pi5/src/self_check.rs`: the evaluation of the checks, the
  build-id of the note, the CPU identity and the reads of `MAIR_EL1`,
  `TCR_EL1` and `PAR_EL1`.
- `kernel/boards/pi5/examples/pi5-test.rs` with
  `kernel/boards/pi5/examples/aliases/mod.rs`, test code: the test build,
  its checks, its faults, its dispatch with the trace, and its translation
  tables.

## Verification

- **Host.** The tests of `kernel/boards/pi5/src/` run in the `test` and
  `test-release` steps of `cargo xtask check`: the vectors of the kernel
  resources, `fdt-pi5-kernel-1` to `-3`, and of the GIC-400 and the timer,
  `fdt-pi5-interrupts-1` to `-4` and `fdt-pi5-interrupts-adversarial-1` to
  `-8`, among the
  [Pi 5 device binding vectors](../../domains/boot-platform/fdt/contract.md#pi-5-device-binding-vectors)
  of the fdt contract, with their expected values, but the first input of
  `fdt-pi5-kernel-3`, which does not apply to the board; the device
  windows; the hand-over profile against the profile of the fdt
  component's tests, with the same boot memory on the trees of the
  vectors; the floor of the search on the boot memory of the 8 GB model;
  the shared readings of the bindings; the settings of UART10; the
  evaluation of the checks and of the build-id note; and the examples
  above. Three ignored tests, `fdt-pi5-interrupts-firmware-1` and `-2` and
  the assertions of `fdt-pi5-firmware-2` on the resources of the board,
  read the device trees that the Raspberry Pi firmware ships, and those
  merged with its overlays, from the directories that
  `KREPI_PI5_SOURCE_DTB_DIR` and `KREPI_PI5_VALIDATED_DTB_DIR` name; CI
  does not run them. The tests establish the rules on trees and values
  in host memory, not the board, its firmware or its registers.
- **QEMU.** None: the image does not run on QEMU. The QEMU boot suite runs
  the shared code of `krepi-arch` on QEMU virt, which enters at EL1, has no
  Security Extensions and uses the virtual timer, so it shows neither the
  drop from EL2, the Non-secure view nor the physical timer.
- **Board.** The entry `pi5-default` boots the image of a CI run ten times
  from the network on the bench, with the firmware, EEPROM and BL31 of the
  registry row that the run cites, and holds each transcript against its
  markers: every record in order, the entry at EL2 with EE, M, C and I
  clear and `_start` at `0x8_0000`, the tree at `0x1000_0000`, a
  Cortex-A76, the three checks without a failure, one interrupt 30 in the
  Non-secure view, enabled at `0x80`, then the echo of one line; and
  records the values of the registers. The entry `pi5-test` boots the test
  build of a CI run three times and holds each transcript against its
  markers: the three checks without a failure, the breakpoint with its
  syndrome, its trace ending at the root and its check, the Data Abort on
  `0x40_0000_3000` with its trace, and the halt; the program counters,
  link registers and return addresses that it records resolve with
  `cargo xtask symbolize` and the ELF of the same CI run. A run of both
  entries on the images of the CI run 46833692544 of commit
  `9b0ebadf4f0cfaf09ff68710fa1a89cf19a86324`, `krepi-pi5` with the
  SHA-256 `1fa3441eabfd5db9b519b439f65f510447b30481a96c2d2dfb8f2591987f3e26`
  and `pi5-test` with
  `35398adedbc28ddfffb4d01f8c031a8f7cf3a614a935059a9ab4015489f78521`,
  passed on the bench of row 2 of the registry, which the
  [board note](../../boards/pi5.md) describes: `pi5-default` in ten cold
  boots of ten and `pi5-test` in three of three. Its receipt is kept in the
  private bench instance at commit
  `0024bf7eb9c35e0c6d49be4a977a7009634bbc21`, `receipt.json` with the
  SHA-256 `926781c950542fe2c6cb7cdee12db81c58bdf696ee3b586faefecf199f70c0ba`.
  In it the default image writes the CPU identity that the board note
  gives in every cold boot, and the test build passes its three checks
  with the caches on, with `stale=` above 0, so that the cache held the
  page that `invalidate-to-poc` reads; the addresses of its two faults
  resolve, with `cargo xtask symbolize` and the ELF of that CI run, to the
  breakpoint in `pi5_test_breakpoint` and the load in
  `pi5_test_unmapped_read` of `kernel/boards/pi5/examples/pi5-test.rs` and
  to their callers. The
  receipt shows the behaviour on that board with that firmware and bench;
  another firmware, bench tool or bench needs another run.
- **Proofs.** None: no theorem covers the feature, and the boot contract
  lists its code as
  [open obligations](../../domains/boot-platform/boot/contract.md#open-obligations).
- **Unverified.** The effect of the clean to the point of unification,
  which the CPU of the board does not need for its instruction fetches, as
  its `CTR_EL0.IDC` reads 1; the fatal exception path and the panics of
  the default image on the board, which a passing run does not take; a
  tree of another RAM model; the drain bound and the discard of UART10 and
  an interrupt that is active at the setup.

## Limitations

- One CPU: the secondary CPUs stay with the firmware.
- The default image takes one timer interrupt and no device interrupt.
- The default image checks the cache maintenance with the caches on only
  for the invalidation of the image; the publication of code, the TLB
  invalidation and the invalidation to the point of coherency are checked
  by the test build, with tables of its own.
- The exception record of the default image carries no frame trace; only
  the test build writes one.
- Erratum 2307838 of the Cortex-A76 is not mitigated: the `ESR` of an
  exception record may show `ISV` set for an external abort on a
  translation table walk, as the
  [board note](../../boards/pi5.md#errata) says.
- The devices of RP1, the SD card and the other devices are not used.
