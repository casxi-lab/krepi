---
id: krepi.platform.pi5-pcie
title: PCIe link to RP1
status: implemented
modules:
  - kernel/arch/src/cpu.rs
  - kernel/arch/src/gic.rs
  - kernel/boards/pi5/examples/loopback/mod.rs
  - kernel/boards/pi5/examples/pi5-rp1.rs
  - kernel/boards/pi5/src/interrupts.rs
  - kernel/boards/pi5/src/main.rs
  - kernel/boards/pi5/src/pcie.rs
  - kernel/boards/pi5/src/pcie/baseline.rs
  - kernel/boards/pi5/src/pcie/device.rs
  - kernel/boards/pi5/src/pcie/endpoint.rs
  - kernel/boards/pi5/src/pcie/host.rs
  - kernel/boards/pi5/src/pcie/opened.rs
  - kernel/boards/pi5/src/pcie/phy.rs
  - kernel/boards/pi5/src/pcie/records.rs
  - kernel/boards/pi5/src/pcie/registers.rs
  - kernel/boards/pi5/src/pcie/sysinfo.rs
  - kernel/boards/pi5/src/resources.rs
  - kernel/boards/pi5/src/resources/pci.rs
  - kernel/boards/pi5/src/resources/rp1.rs
  - kernel/boards/pi5/src/rp1_interrupts.rs
tests:
  - kernel/boards/pi5/src/pcie/tests.rs
  - kernel/boards/pi5/src/pcie/tests/model.rs
  - kernel/boards/pi5/src/resources/tests.rs
  - kernel/boards/pi5/src/resources/tests/pci.rs
  - kernel/boards/pi5/src/resources/tests/rp1.rs
  - kernel/boards/pi5/src/resources/tests/rp1/fixture.rs
  - kernel/boards/pi5/src/rp1_interrupts/tests.rs
suites:
  - pi5-default
  - pi5-rp1
theorems: none
related:
  - krepi.platform.pi5-boot
  - krepi.platform.device-tree
---

# PCIe link to RP1

## Summary

The Raspberry Pi 5 default image brings up the PCIe link to RP1, the chip
that holds the Ethernet, USB, GPIO and display interfaces of the board. It
finds the link in the device tree, records what the firmware left in it,
resets the root complex, trains the link to four lanes at 5 GT/s,
identifies RP1 and leaves the hand-over baseline: every inbound and outbound
window closed, and the base address registers of RP1 and the addresses of
outbound window 0 cleared. The feature belongs to the kernel
at EL1 and is the ground for the drivers of RP1 devices. It drives no
device of RP1 and gives RP1 no way to memory. A test build, `pi5-rp1`, takes
one interrupt of RP1 on the line that all of its sources share, which the
kernel demultiplexes.

## Interface

- **Serial console.** Between `CASXI_ENTRY` and `CASXI_DTB` the image
  writes `CASXI_PCIE_STAGE name=<step>` before each step and these records,
  whose forms the
  [boot contract](../../domains/boot-platform/boot/contract.md#records)
  gives: `CASXI_PCIE_FIRMWARE`, `CASXI_PCIE_LINK`, `CASXI_RP1_BARS`,
  `CASXI_CHECK name=pcie-baseline`, `CASXI_RP1_SYSINFO` and the check again.
  A bring-up that fails writes `CASXI_PCIE_FAIL`, and
  `CASXI_PCIE_CONTAINED` once it has tried to put RP1 back in reset.
- **Kernel functions.** `krepi_pi5::pcie::device::start`, which the default
  image gives `handover::wire`; `pcie::bring_up`, the steps over any
  `pcie::Io`; `resources::Resources::add_rp1`, the binding with its
  windows; and `rp1_interrupts`, with `pcie::open` for the window on RP1 that
  it needs. The
  [entry points of the contract](../../domains/boot-platform/pcie-rp1/contract.md#entry-points)
  list them.
- **Board run.** The entries `pi5-default` and `pi5-rp1` of the
  [regression list](../../../hil/regression.toml).
- **Test build.** `pi5-rp1` needs a wire with a resistor between GPIO17 and
  GPIO27 and writes `CASXI_RP1_IRQ` and `CASXI_CHECK name=rp1-sources`.

## Semantics

The [contract](../../domains/boot-platform/pcie-rp1/contract.md) of the
component states the rules; in short:

- **Order.** The link comes up before the kernel tables are built, with the
  MMU and the caches off, so the tables map none of its windows.
- **Admission.** One device tree, that of the board, and one state of the
  firmware are accepted: the bridge out of reset, the link down, RP1 in
  reset, no bus access enabled. Anything else is refused before a write.
- **Failure.** After a failure RP1 is held in reset with its windows closed
  and the boot goes on without it. When that cannot be shown, or when the
  firmware left another state, the image panics. The test build `pi5-rp1`,
  which needs RP1, panics after every failure.
- **Bounds.** Every wait is bounded, at most 210 ms in all on a running
  counter. A bus transaction that never completes stops the CPU; the last
  `CASXI_PCIE_STAGE` names the step.
- **Interrupts.** A source of RP1 is delivered when it is raised and enabled.
  One that is raised without being enabled is left alone, whoever owns it.
- **Undefined.** A driver finds the baseline only after `start` returned
  without a failure record.

## Examples

### ex1: The link comes up and leaves the baseline

From a firmware state with the stale addresses `0x12_0000` and `0x42` in
outbound window 0, `0xabf1_cef2` in the memory window of the bridge and
`0x41_0000` and `0x40_0000` in two BARs of RP1, the ten steps run, record
these values, and end with the six BARs and the two window addresses 0 and
the memory window closed.

### ex2: An address that the firmware left is refused

When the third BAR of RP1 keeps the address `0x40_0000` although 0 was
written, the step `Baseline` fails, the failure names offset `0x8018` with
that value, and RP1 is held in reset.

### ex3: Another state of the firmware is refused without a write

With the bridge in reset, another device or revision, a link that is up or
in L23, RP1 out of reset, a command bit set or a calibration under way, the
step `Firmware` fails with `Handoff` and no register is written; with the
bridge in reset, no register of the root complex is even read.

### ex4: A link that does not train leaves RP1 in reset

When the link never comes up, the step `Training` ends after 20 polls with
`LinkDown`; RP1 is in reset, every window is closed, and its configuration
space was not accessed.

### ex5: The windows of the link join the device windows

On the tree of the board, `add_rp1` adds the root complex, the calibration,
the bridge reset and the first page of RP1 to the three device windows of
the boot; a tree whose root complex asks for a reset delay is refused, and
the three windows stay as they were.

### ex6: A source that krepi does not own is not delivered

With the Ethernet controller, source 6, and the pins, source 0, raised and
only source 0 enabled, `demultiplex` gives source 0 alone.

### ex7: A source that is not enabled is not delivered

With only source 6 raised and only source 0 enabled, or with every source
raised and none enabled, `demultiplex` gives none.

## Design

- **Before the MMU.** The link needs four device windows for a fraction of a
  second. Bringing it up before the tables exist keeps five tables out of
  the lower kernel set, whose number bounds the size of the image. The
  accesses are Device-nGnRnE either way.
- **Steps over an interface.** The steps are plain code over the trait
  `Io`. The host tests run them on a model that panics on an access that
  could hang the CPU or open a way to memory.
- **Zero instead of restoring.** The prototype restored the addresses that
  it found. Here the registers of the baseline have one value, whatever the
  firmware left. The
  [contract](../../domains/boot-platform/pcie-rp1/contract.md#the-baseline)
  lists the registers of other windows that keep an address.
- **Check apart from the writes.** The baseline is read again as a whole,
  so that a register that a later write disturbs shows.
- **One reset path.** The bridge is reset through the reset controller of
  the SoC, as Linux does on the BCM2712.
- **Copy of the enable bits.** The kernel masks with a copy that it holds
  against the registers when it takes the interrupts and when it stops a
  source, since each read of RP1 is a transaction on the link.
- **Several CPUs.** Only the boot CPU runs; the state has no lock.
- Excluded: ASPM and the L1 substates, inbound windows, bus mastering,
  hot-plug, and any root complex but that of RP1.

## References

The [contract](../../domains/boot-platform/pcie-rp1/contract.md#references)
cites the Linux drivers, the RP1 manual, the PCI Express specification and
the Arm architecture manual.

## Implementation

- `pcie.rs`: `bring_up`, the steps in their order, the check of the
  firmware state and the types of the results; `pcie/records.rs` their text.
- `pcie/registers.rs`: the offsets. `pcie/host.rs`: the calibration, the
  bridge reset, the configuration of the root complex, its windows and the
  containment. `pcie/phy.rs`: the PHY and the training.
  `pcie/endpoint.rs`: the configuration space of RP1. `pcie/baseline.rs`:
  the baseline and its check. `pcie/sysinfo.rs`: the BAR sizes, the open
  window and the two registers of RP1.
- `pcie/opened.rs`: the window that stays open for a test build.
  `rp1_interrupts.rs`: `demultiplex` and `Interrupts`. `interrupts.rs`:
  `handle_shared`, on the shared peripheral interrupts of `gic.rs` of
  `krepi-arch`. `examples/pi5-rp1.rs` and `examples/loopback/`: the test
  build and its two pins.
- `pcie/device.rs`: the register accesses, the waits on the counter and
  `start`, for the bare-metal target only, with the pending SError of
  `cpu.rs` of `krepi-arch`.
- `resources/rp1.rs`: the binding and `add_rp1`; `resources/pci.rs`: the
  windows of a PCI host bridge.

## Verification

- **Host.** The tests of `kernel/boards/pi5/src/pcie/`, of
  `rp1_interrupts` and of `resources/tests/{pci,rp1}.rs` run in the `test` and `test-release` steps
  of `cargo xtask check`. They establish the order and values of the writes,
  the refusals, the containment, each part of the baseline check, the
  demultiplexing and the binding, on a model and on built trees; not the behaviour of the hardware.
  The model answers as the steps expect of the hardware, and is no evidence
  of it. The test `discovers_rp1_in_all_merged_firmware_profiles` reads the
  trees of the firmware and is ignored in CI.
- **QEMU.** None: QEMU virt has no RP1.
- **Board.** The entry `pi5-default` requires the records of the link, the
  baseline and RP1 in each of its ten cold boots and records their values;
  `pi5-rp1` requires one interrupt of source 0 in each of three. A run of
  both entries on the images of the CI run 53073568175 of commit
  `95fa897f3cddf3c0ef596c2a01902e48f72035ab`, `krepi-pi5` with the SHA-256
  `38fe31df291162ebd7ec3b69e5dc59bebc94a359e7fafa9a8ec6b72fe6ba8b78` and
  `pi5-rp1` with
  `17a1501305a123e4e64368256007ab0cd20b5ec93cb0846b60458f99b79d2c7d`,
  passed with the firmware of row 2 of the registry: `pi5-default` in ten
  cold boots of ten and `pi5-rp1` in three of three. Its receipt is kept in
  the private bench instance at commit
  `483dc296e658d6139d893497dfe1c408cecf6deb`, `receipt.json` with the
  SHA-256 `c8906c4ebd19db25377fa9edcf50528aab3be9a2b96272e002a363a875d5133d`.
  The [board note](../../boards/pi5.md#pcie-link-and-rp1) gives the values.
- **Proofs.** None: the
  [open obligations](../../domains/boot-platform/pcie-rp1/contract.md#open-obligations)
  list the code.
- **Unverified.** Every failure path on the board; a second interrupt of a
  source after its acknowledgement, as each cold boot takes one; the C1
  stepping of the BCM2712.

## Limitations

- No interrupt of RP1 reaches EL0, and no driver uses the link.
- The default image does not map the registers after the MMU is on.
- The low-power states of the link are off.
- An SError that the firmware routes to EL3 is not seen.
