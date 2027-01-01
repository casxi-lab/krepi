# PCIe and RP1 contract

This page governs the code of the `pcie-rp1` component of the
[boot and platform](../README.md) domain: the bring-up of the PCIe link
between the BCM2712 and RP1 on the Raspberry Pi 5, the hand-over baseline
that it leaves, the binding of the two in the device tree, and the
demultiplexing of the interrupts of RP1 on their shared line. The records
of the link are those of the [boot contract](../boot/contract.md#records),
and so is the console that writes them. The observable behaviour that these
rules serve, with its evidence, is in the [requirements](requirements.md),
the other document of the component. How a driver in EL0 receives an
interrupt of RP1 is not part of these rules.

## Terms

- **Root complex.** The PCIe controller of the BCM2712 to which RP1 is
  soldered, at `0x10_0012_0000`, one of several of the SoC. Its registers
  hold a window on the configuration space of the device behind the link.
- **Bridge reset.** Line 44 of the reset controller of the SoC at
  `0x10_0150_4318`: bit 12 of its second bank.
- **RP1 in reset.** `PERST#` asserted: bit 2 of `PCIE_CTRL`, `0x4064`, is 0.
- **Outbound window.** A range of CPU addresses that the root complex
  forwards to the bus; there are 4. **Inbound window.** A range of the bus
  that it forwards to memory; there are 10, and the target of its internal
  MSI controller beside them.
- **Baseline.** The state that the link has when a driver of an RP1 device
  takes it over ([The baseline](#the-baseline)).
- **Containment.** What a failed bring-up does last
  ([Failure](#failure)).
- **Source.** One of the 61 interrupt inputs of RP1, numbered from 0: 0 is
  the GPIO pins 0 to 27, 6 the Ethernet controller.
- **Shared line.** INTA of the link, on which every enabled source of RP1
  shows as one level: interrupt 261 of the GIC-400.

## Entry points

| Entry | Kind | Callers | Rules |
| --- | --- | --- | --- |
| `krepi_pi5::pcie::device::start` | `unsafe` function | `kernel_main` of the Raspberry Pi 5 default image and of the test build `pi5-rp1`, through `handover::wire`, once, on the boot CPU before the MMU is on | [Place in the boot](#place-in-the-boot), [Failure](#failure) |
| `krepi_pi5::pcie::bring_up` | Function, host-testable | `pcie::device::start` | [Steps](#steps), [The baseline](#the-baseline), [Failure](#failure), [Register access](#register-access) |
| `krepi_pi5::resources::Resources::add_rp1` | Function, host-testable | `pcie::device::start` | [Binding](#binding) |
| `krepi_pi5::resources::pci::PciSpan::decode`, `Ranges::new`, `Ranges::windows` and `Ranges::to_parent` | Functions, host-testable | The binding of RP1 | [Binding](#binding) |
| `krepi_pi5::resources::Resources::add_inta` | Function, host-testable | The hand-over of the test build `pi5-rp1`, after `start` | [Binding](#binding) |
| `krepi_pi5::pcie::open`, and `enter`, `read`, `write`, `expect`, `set`, `delay`, `config`, `set_config`, `signal_intx`, `close` and `fail` of the `Opened` that it returns | Functions, host-testable | The test build `pi5-rp1` | [Steps](#steps), [Register access](#register-access), [Failure](#failure) |
| `krepi_pi5::pcie::device::Registers::new` | `unsafe` function | The test build `pi5-rp1`, once, on the boot CPU after the hand-over | [Place in the boot](#place-in-the-boot), [Register access](#register-access) |
| `krepi_pi5::rp1_interrupts::demultiplex`, and `Interrupts::take`, `enabled`, `enable`, `raw`, `acknowledge` and `disable` | Functions, host-testable | The test build `pi5-rp1`; its dispatch for `demultiplex`, `raw` and `acknowledge` | [Interrupts](#interrupts) |
| `krepi_arch::cpu::system_error_pending` | Function | `pcie::device` | [Processor registers](../boot/contract.md#processor-registers) of the boot contract |

## Extractability

No code of this component follows the
[provable Rust subset](../../../conventions/provable-subset.md): it is board
support outside the provable core, and the
[open obligations](#open-obligations) carry it.

## Binding

`Resources::add_rp1` accepts one description, that of the board. It finds
RP1 through its one GPIO controller, `raspberrypi,rp1-gpio`, and the root
complex as the parent of RP1, since several root complexes share the
`compatible` `brcm,bcm2712-pcie`. It requires each of these, and that every
node with its ancestors is enabled:

- the registers of the root complex, `0x10_0012_0000+0x9310`, 4 lanes, a
  link speed of at most generation 2, PCI domain 2 and, when the property is
  present, the buses 0 to 255;
- its two resets by name: `rescal`, a `brcm,bcm7216-pcie-sata-rescal` at
  `0x10_0011_9500+0x10`, and `bridge`, line 44 of a `brcm,brcmstb-reset` at
  `0x10_0150_4318+0x30`;
- its `ranges`: 32-bit memory from PCI address 0 at `0x1f_0000_0000` and
  prefetchable 64-bit memory at `0x1c_0000_0000`, and the peripherals of
  RP1, `0x41_0000` bytes, at PCI address 0;
- its interrupts 233 and 234 and those of the GPIO controller, and the
  clocks of RP1 with an oscillator of 50 MHz;
- no clock, power domain, PHY, supply or reset delay of the root complex,
  which the bring-up does not serve.

Any other tree is `Error::Rp1`. The four windows, the root complex, the
calibration, the bridge reset and the first page of RP1, join the device
windows as whole pages; a window that the list refuses is `Error::Device`,
and a failure leaves the list as it was. `add_inta` then requires the
`interrupt-map` of the root complex to give the four INTx pins the
interrupts 261 to 264, level-sensitive, returns 261, and adds four windows
of RP1 in the same way: the control registers and the RIO of the pins 0 to
27 with their aliases, `0x4000` bytes each, their pads, and the interrupt
registers. The binding says nothing of the state of the link. A PCI address goes through a window only when the space
and the prefetchable bit of its tag are those of the window, and the whole
span fits in that one window.

## Place in the boot

`start` runs in the hand-over of the board, after the resources of the tree
are known and before the kernel tables are built, with the MMU and the
caches off. Every data access is then Device-nGnRnE at its physical
address, so no window of the link is in the kernel tables, and the size of
these tables does not depend on it. Two conditions follow:

- RP1 has no way to memory while `start` runs, nor after it returns: the
  invalidation of the image that follows in the hand-over relies on no
  device writing the image
  ([boot contract](../boot/contract.md#cache-and-tlb-maintenance)).
- After the MMU is on, an image that uses a window of the link maps it: the
  closure that it gives `handover::wire` returns the windows, and the lower
  kernel set maps them as Device memory at their physical addresses. The
  default image returns none; `pi5-rp1` returns the eight of the link and
  creates no process, so its larger table set takes from no budget.

## Steps

The steps run in this order. Before each one the image writes
`CASXI_PCIE_STAGE` with its name. Each register that a step writes is read
back, except the mask-set registers, which hold no value, `0x416c`, whose
read decides a value, and `0x1100` and `0x1104`, which the PHY answers.

| Step | Registers | Action | Longest wait |
| --- | --- | --- | --- |
| `Firmware` | Bridge reset `0x20`; root complex; calibration `0x0` | Requires the bridge out of reset before any access to the root complex; records what the firmware left; requires the device ID `0x271214e4`, revision `0x500`, a root port with no link and not in L23, RP1 in reset, no command bit and no calibration under way | 1 µs, which shows that the counter runs |
| `Calibration` | Calibration `0x0`, `0x8` | Starts the resistor calibration, waits for its status and clears the start bit | 10 × 100 µs |
| `Reset` | Bridge reset `0x18`, `0x1c`, `0x20`; `0x4064`, `0x4304` | Asserts and releases the bridge reset, keeps RP1 in reset and powers the SerDes | 3 × 100 µs |
| `Host` | `0x0004`, `0x4044`, the inbound and outbound windows, `0x4410`, `0x4510` | Closes the windows as for the baseline and masks the interrupts of the root complex | - |
| | `0x4008`, `0x04dc`, `0x1804`, `0x043c`, `0x0188` | Bursts of 512 bytes, failed configuration reads all ones, four lanes without L0s and L1, the class of a bridge, little-endian | - |
| | `0x40a4`, `0x4170`, `0x40a8`, `0x405c` | A failed read gives all ones and no bus error; the bus gives up after about 250 ms, the retry of a configuration access after about 240 ms | - |
| | `0x416c`, `0x40a0`, `0x00bc` | Errata of the bus interface: bit 7 off, bits 11 to 13 on, and where bit 12 stays 0, as on the C1 stepping, at most 15 requests; no vendor messages; no ASPM and no clock power management | - |
| `Phy` | `0x1100`, `0x1104`, `0x184c` | Eight writes to the PHY for the 54 MHz reference clock: `0x1f`=`0x1600`, `0x16`=`0x50b9`, `0x17`=`0xbda1`, `0x18`=`0x0094`, `0x19`=`0x97b4`, `0x1b`=`0x5030`, `0x1c`=`0x5030`, `0x1e`=`0x0007`; the clock period `0x12` | 8 × 10 × 10 µs, 100 µs |
| `Training` | `0x04dc`, `0x00dc`, `0x4304`, `0x4064`, `0x4068`, `0x00bc`, `0x04f8` | Generation 2 as limit and target; releases RP1 from reset; requires the link up with four lanes at 5 GT/s; leaves the reference clock always on | 100 ms, then 20 × 5 ms |
| `Endpoint` | `0x0018`, `0x9000`, configuration space | Names bus 1; requires the ID `0x00011de4` of RP1 and header type 0; turns decoding, bus mastering and INTx off; reads the six BARs, before any write to them, writes the records of the link and of RP1, and then requires the type of 32-bit memory that is not prefetchable | - |
| `Baseline` | Those of the baseline | Sets the baseline and checks it | - |
| `Sysinfo` | The BARs, outbound window 0, `0x0020`, both command registers; RP1 `0x0`, `0x4` | Requires the BAR sizes 16 KiB, 4 MiB and 64 KiB; assigns `0x410000`, 0 and `0x400000`; opens 1 MiB from `0x1f_0000_0000` to bus address 0 and the memory decoding, not the bus mastering; requires `CHIP_ID` `0x20001927` and bits 1 and 0 of `PLATFORM` 2, an ASIC | - |
| `Close` | Those of the baseline | Sets the baseline and checks it again | - |

`bring_up` ends there. `open` starts the use of RP1 by a test build, and
`Opened::close` runs `Close` once more:

| Step | Registers | Action | Longest wait |
| --- | --- | --- | --- |
| `Open` | Those of the baseline and of `Sysinfo` | Checks the baseline, assigns the BARs as `Sysinfo` does and opens 2 MiB, `0x4070` and `0x0020` with the limit `0x10_0000` | - |
| `Interrupts` | The configuration space and the interrupt registers of RP1; in `pi5-rp1` also the two pins and the GIC-400 | [Interrupts](#interrupts) | 100 µs, in which the pins settle |

- The order, the values and the waits are those of the prototype, which ran
  them on the board; the source of the Linux driver and the reset drivers
  confirm each register and value but the device ID and the revision of the
  root complex, which the prototype read
  ([porting record](../../../porting/pcie.md)). Where Linux chooses
  otherwise, the values are those of the prototype: L1 is not reported
  either, the reference clock never stops, and no vendor message is
  accepted.
- The bridge reset goes only through the reset controller of the SoC. The
  register at `0x9210` of the root complex, which is its reset on other
  chips of the family, read `0xdeaddead` on the prototype's board; no step
  accesses it.
- `PERST#` is released only after every inbound window, the MSI target and
  the bus mastering of the root complex read back closed.

## The baseline

After a successful bring-up:

- the link is up with four lanes at 5 GT/s, RP1 is out of reset, ASPM and
  the clock power management are off, the bridge is out of reset and no
  calibration runs;
- the bus behind the link is bus 1, `0x0018`, and the window on the
  configuration space selects device 0, function 0 on it, `0x9000`;
- the root complex decodes no memory and masters no bus; its ten inbound
  windows with their remap registers, its MSI target and its four outbound
  windows are closed;
- the bus address of outbound window 0, `0x400c` and `0x4010`, is 0, and the
  memory window of the bridge, `0x0020`, is closed;
- RP1 decodes nothing, masters no bus and signals no INTx, and its six BARs
  are 0.

The check reads every part again after the writes. It is a check of its own,
not the sum of the read-backs, and the failure names the register that
breaks it with its value. A bring-up runs it twice, the second time after the
registers of RP1 were read; each time that it holds the image writes
`CASXI_CHECK name=pcie-baseline` with 0 failures.

An address that stayed in a closed window would be taken over unseen by
whoever opens the window next. The baseline clears those that a driver needs
first, the six BARs and the bus address of outbound window 0. It writes no
address into the registers below. They hold what the firmware or the reset
of the bridge left, and whoever opens one of them writes all of it first:

- the bus addresses of outbound windows 1 to 3, `0x4014` to `0x4028`;
- the address bits of the inbound windows and of the MSI target, which are
  closed, with their high words, which no record holds;
- the I/O window of the bridge, `0x001c` with its high half `0x0030`, which
  no record holds, and its prefetchable window, `0x0024` to `0x002c`. They have no closed bit: they pass nothing as long
  as the root complex decodes and masters nothing, and in the step `Sysinfo`
  the CPU sends only the two reads;
- the expansion ROM register of RP1, which is not accessed; a reset clears
  its enable bit.

## Failure

- **SError.** SErrors stay masked in the hand-over and after it, so one that
  shows only after the last step is not seen. Before the first step,
  and at the end of each step, the code completes its accesses and reads the
  pending bit `ISR_EL1.A`. One that is pending before the first step came
  from before the image and is `InheritedSystemError`; a later one is
  `SystemError`, with the step at whose end it was seen. An SError that EL3
  takes does not show here: the rule relies on the firmware to leave SErrors
  to EL1.
- **Nothing written.** A failure before the first write, `Untouched`, leaves
  the state of the firmware, which was not understood; no containment runs.
- **Containment.** After a write, the code takes the bridge out of reset if
  needed, puts RP1 in reset, closes the windows and stops a calibration that
  it started, trying each part when another fails, and the windows as far as
  the first that does not close. `HeldInReset` means that every part read
  back and no SError is pending; otherwise the outcome is `Failed`. While
  the bridge is in reset the root complex is not accessed.
- **Records.** `CASXI_PCIE_FAIL` names the step, the error and, if one was
  read, the register read last. It is written before the containment, so
  that an access of the containment that never completes does not hide it.
  With `InterruptController`, an error of the GIC-400, that register is still
  one of RP1.
  `CASXI_PCIE_CONTAINED` follows the containment: `held=1` when every part
  read back, `serror=1` when an SError is pending. `HeldInReset` is `held=1`
  with `serror=0`; after `Untouched` this record is missing.
- **Then.** After `HeldInReset` the default image goes on without RP1, and
  `pi5-rp1` panics with `RP1 link not up`. After
  `Untouched` and `Failed` RP1 might reach memory, and `start` panics with
  `PCIe link not contained`. A tree without the binding of the link panics
  with `Pi 5 resources rejected`, after `CASXI_HANDOVER_FAIL step=rp1`, or
  `step=inta` for the interrupts of `pi5-rp1`.
- **After `open`.** A failure is recorded and contained in the same way, and
  its outcome is never `Untouched`. Between the record and the containment
  `pi5-rp1` turns the outputs of its two pins off, whether or not it found
  them at rest, as far as RP1 answers; a failure of `close` finds the pins
  put back and touches them no more. After the containment it panics with
  `RP1 interrupt not delivered`, whatever the outcome.
- A read that ends in a synchronous abort is taken by the exception vectors:
  the image writes `CASXI_EXCEPTION` and halts, without a containment.
- A transaction that never completes stops the CPU: no bound in the code
  covers it. The step written last names where. The rules that keep it from
  happening are the check of the bridge reset before the first access, the
  check of the link before each access to RP1, and the timeouts of the
  `Host` step. No rule covers the calibration: according to the Linux driver
  its registers may not answer once the root complex that it counts as
  number 1 is turned off, and it does not say which reset line that is. The
  code records the state of the lines 32 to 63 before it reads them.

## Register access

- A register access is one aligned 32-bit volatile access within the window
  of its block, followed by `DSB SY` and `ISB`.
- The configuration space of RP1 is accessed only after `PCIE_STATUS` was
  read with the link up, for each access, and with bus 1, device 0,
  function 0 selected. A register of RP1 is read only with the link up and
  the window open.
- A command or link control register shares its word with status bits that
  clear when written as 1: that half is written as 0.
- The bring-up writes no register of RP1 itself and uses none of its
  devices. The accesses of an `Opened` go to RP1 one by one, each after a
  read of the link up, and it has one owner: `pi5-rp1` hands it to the
  dispatch by unmasking IRQs, and takes it back by masking them. In between
  it makes one write of its own, which drives its pin.

## Interrupts

RP1 can signal a source as a message of its own or all sources on the shared
line. Which of the two the drivers in EL0 will use is open; these rules hold
for the shared line, as the prototype used it on the board.

- **Demultiplexing.** The status words `0x108` and `0x10c` of the interrupt
  registers hold the raw state of all sources, enabled or not. The sources
  that interrupt are those raised in them whose enable bit, bit 0 of
  `MSIX_CFG(n)` at `0x008 + 4n`, is set. A raised source that is not enabled,
  such as that of the Ethernet controller, is neither served nor acknowledged
  nor a failure.
- **Copy of the enable bits.** The kernel masks with its own copy, so an
  interrupt costs two reads of RP1 and not 63. `Interrupts` alone writes the
  registers, changes the copy with them, and compares all 61 with it when it
  takes the interrupts, when all must be clear and none under test, and
  after it disabled a source.
- **Admission.** `take` requires a list of capabilities that ends and has
  one MSI-X, with MSI and MSI-X off, and the sources as above. Then it sets
  the interrupt pin of RP1 to INTA; the pin is no part of the baseline, and
  nothing puts it back. `enable` requires a source that is not raised and
  turns INTx on in the command register, and `disable` turns it off.
- **Order at an interrupt.** The dispatch acknowledges interrupt 261,
  disables it at the distributor and reads that back, since its level may
  stay up until the source is quiet; reads the status words; quiets the device;
  acknowledges the source, `IACK` of `MSIX_CFG(n)`, which must then read
  quiet; and ends the interrupt
  ([boot contract](../boot/contract.md#interrupts)). An interrupt without
  an enabled source is a failure, and so is a line that does not read back
  disabled.
- **Stopping.** The device is quieted first, then the source acknowledged
  and disabled and INTx turned off, and last interrupt 261, disabled since
  the dispatch, is cleared at the distributor and must stay so.
- **Pins of `pi5-rp1`.** GPIO17 drives GPIO27 through a resistor of the
  bench, with IRQs unmasked before the edge: that the shared line stays up
  until the source is served is not documented. The build requires both at
  rest before it configures them, turns the output of GPIO17 on last and low,
  never that of GPIO27, and puts the registers of both back. Only a
  [failure](#failure) turns their outputs off without that check.

## Platform parameters

| Parameter | Use | Raspberry Pi 5 |
| --- | --- | ---: |
| `LINK_POLLS[0]` | Reads of the counter that every wait may make | 1,000 |
| `LINK_POLLS[1]` | Further reads for each microsecond of the wait | 50 |
| `LINK_POLLS_CACHED` | The same two with the caches on, after `open` | 1,000 and 1,000 |
| `SHARED_PRIORITY` | The priority of interrupt 261, that of the timer | `0x80` |

The waits run on `CNTPCT_EL0` at 54 MHz, which `start` requires of
`CNTFRQ_EL0`. The two parameters only bound a counter that stands still.
With the caches off, a read of the counter with its loop takes well over
20 ns, so a wait on a running counter never reaches the bound, and at most
about 1 µs, so the longest wait, 100 ms, ends after about 5 s when the
counter stands still. With the caches on such a read takes at least 1 ns.

## Check and execute

`add_rp1` and `add_inta` complete every check of the tree and build the new
list of windows before they replace the old one. `open` first checks the
baseline, `take` the capabilities and the sources of RP1, and `enable` that
its source is at rest. Until then the first two write only `0x9000`, which
selects RP1 for an access to its configuration space, and `enable` nothing.
A failure ends in the [containment](#failure). `bring_up` writes no register
before the `Firmware` step has passed its checks. From then on each step checks
what it reads as it goes, as the hardware gives no way to check a whole
bring-up first; its write phase can fail with every error of the step and
ends in the containment.

## Work bounds

- `add_rp1` and `add_inta` walk the tree a fixed number of times and read at
  most 16 windows of a `ranges`.
- `bring_up` makes a fixed number of register accesses besides the polls of
  the table of the [steps](#steps), whose waits are at most 210 ms in all on
  a running counter. A counter that stands still ends the first wait that
  meets it, and with it the bring-up.
- The containment makes a fixed number of register accesses and at most one
  wait of 100 µs.
- `take` reads at most 49 capabilities and the registers of the 61 sources.
  `disable` reads the 61 again. `open`, `enable`, `close` and an interrupt
  take a fixed number of accesses.

## Determinism

The code makes no internal choice. The records follow from the registers,
and the number of polls of a wait from the time that the hardware takes,
which no record shows.

## State fields

| Field | Class | Lock or owner | Linearization point | Publication |
| --- | --- | --- | --- | --- |
| The registers of the root complex, line 44 of the reset controller and the configuration space of RP1 | Shared | The boot CPU alone, in the hand-over; after it, in `pi5-rp1`, through one `Opened` | The volatile access to the register | `none`: no other CPU runs, and the default image does not use them after `start` |
| The interrupt registers of RP1 and the copy of their enable bits | Shared | The boot CPU alone, through one `Interrupts` | The volatile access to the register | `none` |
| The resistor calibration, which the SATA PHY shares | Shared | The boot CPU alone; no code uses the SATA PHY | The volatile access to the register | `none` |
| The device windows of the resources | Shared, read-only after the hand-over | The boot CPU, in the hand-over | The assignment in `add_rp1` and `add_inta` | `none` |

## Testing obligations

- Host tests run the steps on a model of the registers that panics on an
  access to the root complex in reset, on a configuration access without the
  link, on a read of RP1 without the window, on a write of a BAR that
  decodes, and whenever RP1 is out of reset with a way to memory.
- They hold the writes and waits up to the first configuration access
  against the list of the steps, and break each check: every bit that the
  firmware must leave and every bit of the baseline alone, every window
  register, every wait, each identity and the link at each configuration
  access.
- The interrupts run on the same model, with the Ethernet source raised all
  the while: what is delivered, that no write names a source of another
  owner, each source enabled or under test, message interrupts on, a list of
  capabilities of another form, a source that does not stop, a write that
  does not hold, no access after the link is lost, and a failure that is
  recorded before the owner of the window quiets RP1.
- The binding is tested on the vectors of the fdt contract and on trees
  that change one property at a time.
- The board shows what no model can: that the hardware does what the
  registers say, with the MMU and the caches off, and that an edge of a pin
  arrives as interrupt 261. The register frames of the GIC-400 and the pins
  have no model: their read-backs on the board check them.

## Open obligations

| Obligation | Kind | Verified state | Carrier | Stage | Test |
| --- | --- | --- | --- | --- | --- |
| `kernel/boards/pi5/src/pcie` | `code` | Neither | The proof of device authority and IRQ routing | `0.2` | - |
| `kernel/boards/pi5/src/pcie.rs` | `code` | Neither | The proof of device authority and IRQ routing | `0.2` | - |
| `kernel/boards/pi5/src/pcie/device.rs#Registers::read` | `mmio` | Neither (reads a register of the root complex, of its reset and calibration, of the configuration space of RP1 or of RP1 itself) | The proof of device authority and IRQ routing | `0.2` | - |
| `kernel/boards/pi5/src/pcie/device.rs#Registers::write` | `mmio` | Neither (writes a register of the root complex, of its reset and calibration, of the configuration space of RP1 or, in a test build, of its pins and interrupts) | The proof of device authority and IRQ routing | `0.2` | - |
| `kernel/boards/pi5/src/pcie/device.rs#Registers::new` | `unsafe` | Neither (its caller vouches for the mapped windows of the tree and their use by one CPU with IRQs masked) | The proof of device authority and IRQ routing | `0.2` | - |
| `kernel/boards/pi5/src/pcie/device.rs#start` | `unsafe` | Neither (its caller vouches for the registers of the tree, their use by one CPU and the MMU off) | The proof of device authority and IRQ routing | `0.2` | - |
| `kernel/boards/pi5/src/resources/pci.rs` | `code` | Neither | The proof of device authority and IRQ routing | `0.2` | - |
| `kernel/boards/pi5/src/resources/rp1.rs` | `code` | Neither | The proof of device authority and IRQ routing | `0.2` | - |
| `kernel/boards/pi5/src/rp1_interrupts.rs` | `code` | Neither | The proof of device authority and IRQ routing | `0.2` | - |

## Legacy test vectors

The component has no specification, so it freezes no test vectors of its
own. The vectors of its binding are `fdt-pci-1` to `-5`, `fdt-pi5-rp1-1` to
`-6`, `fdt-pi5-rp1-resources-1` and `-2` and `fdt-pi5-rp1-firmware-1` of the
[fdt contract](../fdt/contract.md#pi-5-device-binding-vectors); the porting
records of the [link](../../../porting/pcie.md) and of the
[interrupts](../../../porting/rp1_interrupts.md) list their tests.

## References

- The Linux kernel for the Raspberry Pi, commit
  `703bc4e92a9f98d797f0289bf2adb1e8b04c4bbb`:
  [`pcie-brcmstb.c`](https://github.com/raspberrypi/linux/blob/703bc4e92a9f98d797f0289bf2adb1e8b04c4bbb/drivers/pci/controller/pcie-brcmstb.c)
  for the registers, the errata and the PHY values,
  [`reset-brcmstb.c`](https://github.com/raspberrypi/linux/blob/703bc4e92a9f98d797f0289bf2adb1e8b04c4bbb/drivers/reset/reset-brcmstb.c)
  and
  [`reset-brcmstb-rescal.c`](https://github.com/raspberrypi/linux/blob/703bc4e92a9f98d797f0289bf2adb1e8b04c4bbb/drivers/reset/reset-brcmstb-rescal.c)
  for the two resets, and
  [`rp1.dtsi`](https://github.com/raspberrypi/linux/blob/703bc4e92a9f98d797f0289bf2adb1e8b04c4bbb/arch/arm64/boot/dts/broadcom/rp1.dtsi)
  for the binding.
- Raspberry Pi Ltd, *RP1 Peripherals*, release 1.1, 2023,
  <https://datasheets.raspberrypi.com/rp1/rp1-peripherals.pdf>: the address
  map of RP1 and its three BARs; chapter 3, the pins; chapter 6, the
  sources, `MSIX_CFG` and the raw status words. It describes the sources
  as messages and says nothing of the shared line, for which the prototype
  is the source.
- PCI-SIG, *PCI Express Base Specification*, revision 5.0, 2019: the
  configuration space and the 100 ms after a reset.
- Arm Limited, *Arm Architecture Reference Manual for A-profile
  architecture*, DDI 0487, version M.d, 2026,
  <https://documentation-service.arm.com/static/6abbec2a6db85c5e6614a4a1>:
  `ISR_EL1` and the attributes of accesses with the MMU off.
