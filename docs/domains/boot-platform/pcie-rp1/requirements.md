---
features:
  - krepi.platform.pi5-pcie
---

# PCIe and RP1 requirements

The observable behaviour of the `pcie-rp1` component of the
[boot and platform](../README.md) domain. The rules that its code and tests
follow are in the [contract](contract.md).

## Sources

- The steps of the link, the baseline, the reads of RP1 and the binding are
  ported from the prototype tree with their host tests; the porting records
  [pcie](../../../porting/pcie.md) and
  [resources](../../../porting/resources.md) name the taken paths and the
  changes. The interrupts are ported in the same way, except that the
  prototype did not demultiplex
  ([rp1_interrupts](../../../porting/rp1_interrupts.md)).
- The registers and their values are checked against the sources that the
  [contract](contract.md#references) cites.

## Configurations

- **Raspberry Pi 5.** The board of the
  [board note](../../../boards/pi5.md), one CPU, the default image
  `krepi-pi5` at EL1 before its MMU is on, and for the interrupts the test
  build `pi5-rp1` after it. QEMU virt has no RP1.

## Requirements

### PCI-R01

**The link comes up at every cold boot.** The default image brings the link
to RP1 up before its kernel tables exist and writes `CASXI_PCIE_LINK` with
four lanes at 5 GT/s, bits 7 to 4 of the status `0xb` and bits 9 to 0 of the
link status `0x42`, and `CASXI_RP1_SYSINFO` with the chip ID `0x20001927`
and an ASIC as platform. The criterion: three cold boots in a row each write
both records with these values and reach `CASXI_READY`.

- **Examples.** [ex1](../../../features/platform/pi5-pcie.md#ex1-the-link-comes-up-and-leaves-the-baseline)
  of the PCIe link feature document. The rejected case is
  [ex4](../../../features/platform/pi5-pcie.md#ex4-a-link-that-does-not-train-leaves-rp1-in-reset).
- **Entry points.** `krepi_pi5::pcie::device::start` and
  `krepi_pi5::pcie::bring_up`.
- **Contract.** [Steps](contract.md#steps),
  [Place in the boot](contract.md#place-in-the-boot) and
  [Platform parameters](contract.md#platform-parameters).
- **Specification.** None: no specification covers the component.
- **Proof path.** None: the [open obligations](contract.md#open-obligations)
  of the contract carry its code.
- **Evidence.** The host tests hold the writes of the steps against their
  list on a model of the registers. The entry `pi5-default` of the
  [regression list](../../../../hil/regression.toml) requires both records in
  each of its ten cold boots, and the
  [feature](../../../features/platform/pi5-pcie.md#verification) cites a run
  that passed. The host tests do not show that the hardware trains.

### PCI-R02

**The hand-over baseline holds whatever the firmware left.** After
the bring-up every inbound and outbound window, the MSI target, the
decoding and the bus mastering of both ends are closed, and the addresses of
window 0 and the six BARs of RP1 are 0. The image records what the firmware
left before it changes it, checks every part of the baseline again and
writes `CASXI_CHECK name=pcie-baseline` with 0 failures, before and after it
reads the registers of RP1. An address of the firmware that stays in one of
these registers is refused, and the failure names it. The contract lists the
registers of windows that keep an address. The criterion: the host tests
change each bit of the baseline alone, and each is refused with its register;
each cold boot of the board writes the two check records.

- **Examples.** [ex1](../../../features/platform/pi5-pcie.md#ex1-the-link-comes-up-and-leaves-the-baseline)
  and, rejected,
  [ex2](../../../features/platform/pi5-pcie.md#ex2-an-address-that-the-firmware-left-is-refused).
- **Entry points.** `krepi_pi5::pcie::bring_up`.
- **Contract.** [The baseline](contract.md#the-baseline).
- **Specification.** None: no specification covers the component.
- **Proof path.** None, as for PCI-R01.
- **Evidence.** The host tests of `kernel/boards/pi5/src/pcie/tests.rs`; the
  markers of `pi5-default` for the board, as for PCI-R01. RP1 is in reset
  when the firmware hands over. Once released, its first three BARs read
  `0xffffc000`, `0xffc00000` and `0xffff0000` on the board, not 0
  and not addresses of the firmware: the refusal of such an address is shown
  on the model only.

### PCI-R03

**A failure is reported and leaves RP1 without a way to memory.** Each step
announces itself with `CASXI_PCIE_STAGE`, every wait is bounded, and a
failure writes `CASXI_PCIE_FAIL` with the step, the error and the register
read last, and once a register was written `CASXI_PCIE_CONTAINED` with the
outcome of the containment. When RP1 is back in reset with its windows closed
the boot goes on to `CASXI_READY`; when a state of the firmware was not
understood, when the containment fails or when an SError is pending, the
image panics. The criterion: the host tests reach every error of the steps
and each outcome, and find RP1 in reset after every failure that wrote a
register and whose containment held.

- **Examples.** Accepted,
  [ex4](../../../features/platform/pi5-pcie.md#ex4-a-link-that-does-not-train-leaves-rp1-in-reset),
  whose boot goes on; rejected,
  [ex3](../../../features/platform/pi5-pcie.md#ex3-another-state-of-the-firmware-is-refused-without-a-write).
- **Entry points.** `krepi_pi5::pcie::device::start` and
  `krepi_pi5::pcie::bring_up`.
- **Contract.** [Failure](contract.md#failure) and
  [Work bounds](contract.md#work-bounds).
- **Specification.** None: no specification covers the component.
- **Proof path.** None, as for PCI-R01.
- **Evidence.** The host tests of `kernel/boards/pi5/src/pcie/tests.rs`.
  The entry `pi5-default` forbids `CASXI_PCIE_FAIL`, so a passing run shows
  no failure path on the board.

### PCI-R04

**Only the RP1 of the board is accepted.** The image takes the addresses of
the link from the device tree and accepts one description, that of the
board; another root complex, reset, translation or wiring is refused before
any register of the link is touched, with `CASXI_HANDOVER_FAIL step=rp1`.
The criterion: the vectors of the binding give their expected results, and
a tree with any one property of the binding changed is refused.

- **Examples.** [ex5](../../../features/platform/pi5-pcie.md#ex5-the-windows-of-the-link-join-the-device-windows),
  with a refused tree.
- **Entry points.** `krepi_pi5::resources::Resources::add_rp1`.
- **Contract.** [Binding](contract.md#binding).
- **Specification.** None: no specification covers the component.
- **Proof path.** None, as for PCI-R01.
- **Evidence.** The host tests of
  `kernel/boards/pi5/src/resources/tests/rp1.rs` and `tests/pci.rs` on trees
  that they build. An ignored test reads the trees that the firmware ships,
  merged with its overlays; CI does not run it. `pi5-default` runs with the
  tree of the firmware of its registry row.

### PCI-R05

**Only an enabled source of RP1 is delivered.** All sources of RP1 share one
line, and one that krepi does not own may be raised on it at any time. The
kernel delivers a source when it is raised and its enable bit is set, and
neither delivers nor acknowledges another. The criterion: the two host
examples, and on the board three cold boots of `pi5-rp1` that each drive one
edge of a pin and write `CASXI_RP1_IRQ` with interrupt 261, the count 1 and
source 0 alone, then `CASXI_CHECK name=rp1-sources` with 0 failures.

- **Examples.** Accepted,
  [ex6](../../../features/platform/pi5-pcie.md#ex6-a-source-that-krepi-does-not-own-is-not-delivered);
  rejected,
  [ex7](../../../features/platform/pi5-pcie.md#ex7-a-source-that-is-not-enabled-is-not-delivered).
- **Entry points.** `krepi_pi5::rp1_interrupts::demultiplex` and
  `krepi_pi5::rp1_interrupts::Interrupts`.
- **Contract.** [Interrupts](contract.md#interrupts).
- **Specification.** None: no specification covers the component.
- **Proof path.** None, as for PCI-R01.
- **Evidence.** The host tests of
  `kernel/boards/pi5/src/rp1_interrupts/tests.rs`; the entry `pi5-rp1` of the
  regression list, which passed in the run that PCI-R01 refers to. The
  Ethernet source was raised in it and was not delivered.

## Liveness, time and performance

A bring-up ends: its waits take at most 210 ms in all on a running counter,
and a counter that stands still ends it within about 5 s
([platform parameters](contract.md#platform-parameters)). Only a bus
transaction that never completes escapes these bounds. No requirement limits
the time that a successful bring-up takes.

## Scope

- No device of RP1 is driven, and the default image takes no interrupt of
  RP1; `pi5-rp1` uses two pins. The choice between the shared line and
  messages for the drivers in EL0, and their delivery to EL0, are open.
- No inbound window is opened: DMA of a device of RP1 needs one, and the
  authority for it.
- The low-power states of the link are off.
- The other root complexes of the BCM2712 are not touched.

## Contract sections without a requirement

- [Register access](contract.md#register-access) states how the code of
  every requirement reaches a register.
- [Check and execute](contract.md#check-and-execute),
  [Determinism](contract.md#determinism) and
  [State fields](contract.md#state-fields) bind the code without an
  observable behaviour of their own.
