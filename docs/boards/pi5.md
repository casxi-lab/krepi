# Raspberry Pi 5 board note

This note records the Raspberry Pi 5 on which krepi obtains its board
results: the firmware that the board runs, the boot configuration of the
image, the supply, cooling and devices of the bench, how the bootloader is
recovered, how the bench switches the board off and serves an earlier
image, the CPU identity and the PCIe link read on the board, and the review
of the errata of its CPU. The board support itself is the feature
[`krepi.platform.pi5-boot`](../features/platform/pi5-boot.md), and
[board runs](../conventions/testing.md#board-runs) describes how a run on
the bench becomes evidence.

The values of the firmware and the bench below are those of row 2 of the
[firmware and lab registry](../../hil/registry.toml), the row that the
board runs of the feature cite. The registry is their record: rows are
appended and never changed, and a run that cites a later row runs under the
values of that row.

## Firmware

Row 2 describes a Raspberry Pi 5 of revision code `d04171`, the 8 GB
model, with PCB revision 4, without an SD card. The board boots from the
network: the bench serves its payload over TFTP.

| Part | Version |
| --- | --- |
| Bootloader in the EEPROM | Release of 2026/09/25, hash `1accd665` |
| BOOTSYS | Release of 2026/09/25, hash `1accd665` |
| BL31 | `v2.6(release):v2.6-241-g36761b276` |

The configuration of the bootloader, such as its boot order and TFTP
prefix, is held by the private bench instance; the row records it only by
its keyed digest, as the comments of the registry describe. The payload
of every cold boot holds three boot files:

| File | Source |
| --- | --- |
| `config.txt` | [`kernel/boards/pi5/config.txt`](../../kernel/boards/pi5/config.txt) of this repository, below |
| `bcm2712-rpi-5-b.dtb` | `boot/bcm2712-rpi-5-b.dtb` of `raspberrypi/firmware` at `dcca4969e53d2a25e688f0f228a09486786d54c0` |
| `overlays/bcm2712d0.dtbo` | `boot/overlays/bcm2712d0.dtbo` of `raspberrypi/firmware` at the same commit |

The row gives the SHA-256 of each file.

The rules of the board rely on the firmware of the row to enter the image
at EL2 in Non-secure state with the MMU off, to hold the other CPUs, and to
leave the image and the tree written to the point of coherency without a
dirty line, as the
[firmware handoff](../domains/boot-platform/README.md#firmware-handoff)
and the [trusted boundary](../formal-verification.md#trusted-boundary)
record.

The rules of the board also rely on the firmware of the row to put
interrupt 30, the Non-secure physical timer of the boot CPU, in group 1 of
the GIC-400. krepi runs in Non-secure state, where the group registers read
as zero and ignore writes, so it can neither read nor set the group
([interrupt controllers](../domains/boot-platform/README.md#interrupt-controllers)).
In every cold boot of the run that the
[feature](../features/platform/pi5-boot.md#verification) cites, the default
image reads interrupt 30 back enabled at priority `0x80`, which it would
read as 0 and `0x00` in group 0, and takes it; a firmware that leaves it in
group 0 fails the entry `pi5-default`.

The [PCIe link to RP1](../features/platform/pi5-pcie.md) comes up from the
state that the firmware of the row leaves: the bridge of the root complex
out of reset, no link and RP1 in reset. The image checks that state and
refuses another. It also relies on the firmware to leave SErrors to EL1,
which it cannot check: one that EL3 takes does not show in the
[bring-up](../domains/boot-platform/pcie-rp1/contract.md#failure).

## Boot configuration

[`kernel/boards/pi5/config.txt`](../../kernel/boards/pi5/config.txt) has
the SHA-256
`945d25595b2f52f61de90cbab12453534a1329563022c7eaf4a15d296209c7d8`, which
row 2 records for commit `80aa7cefc54241ef773a0efe74ca5f5321a6844b`, the
commit that added it. The default image and the three test builds boot with
it, under the file name `krepi-pi5.img`. Its lines:

| Line | Purpose |
| --- | --- |
| `kernel=krepi-pi5.img` | The file that the firmware loads as the kernel: the flat image that `cargo xtask image` writes |
| `kernel_address=0x80000` | The address at which the firmware loads the image, where `_start` is linked; the image does not rely on the default load address of the firmware, and its entry record shows `_start` at this address |
| `device_tree_address=0x10000000` | The address at which the firmware places the device tree, just above the window of the image, `[0x8_0000, 0x1000_0000)`; the image takes the address from `x0`, and the entry `pi5-default` of the [regression list](../../hil/regression.toml) expects this address in the record `CASXI_DTB` |
| `device_tree_end=0x10200000` | The end of the window of the device tree; the search of the boot memory for free memory, `handover::find_available`, starts at this address at the lowest; the storage of the object table lies right after the image |
| `auto_initramfs=0` | The firmware loads no initial RAM disk |
| `uart_2ndstage=1` | The later stage of the firmware writes its log to the serial console, whose lines the bench tool reads, among them the start of the operating system |

The file sets no `initramfs`, `dtoverlay`, `arm_64bit` or `enable_uart`.
The image loads no RAM disk and needs no other device tree or overlay, and
the board runs show that, without the last two, the firmware enters the
image in AArch64 and leaves UART10 enabled for it: the image writes no
record otherwise.

## Supply, cooling and devices

| Part | Model |
| --- | --- |
| Supply | Raspberry Pi 27W USB-C Power Supply |
| Cooling | Raspberry Pi Active Cooler |
| Relay that switches the supply | LCUS-1 USB relay module (CH340) |
| Meter that confirms the supply | Adafruit 5832 INA228 board (15 mOhm shunt) with Adafruit 4471 MCP2221A bridge |
| Serial adapter of the console | Waveshare Industrial USB TO TTL (D), FT232RNL, set to 3.3 V |

The relay reports only that it sent a command, so the meter confirms each
power-on and each power-off. The serial adapter is on the three-pin debug
connector of the board, UART10, at 115200 baud, 8 data bits, no parity and
1 stop bit. krepi does not drive the fan of the cooler.

## Recovery of the bootloader

The bootloader of the Raspberry Pi 5 is in its EEPROM. When it is damaged,
or has to be brought back to the release of a registry row, a bootloader
recovery image on an SD card writes it again: at power-on the ROM of the
BCM2712 runs `recovery.bin` from the boot partition of an SD card in place
of the bootloader, and `recovery.bin` writes the `pieeprom.bin` beside it
to the EEPROM. The ROM does not load `recovery.bin` over TFTP, so the bench
cannot recover a damaged bootloader from the network.

**Running it writes the EEPROM.** Each recovery needs the authorization of
the owner of the bench, given each time. Nothing in this repository runs
it: no check, tool or board run writes an SD card or the EEPROM. The
commands are written here so that a recovery, once authorized, is done in
one known way.

For the release of row 2, the network variant of the bootloader recovery
image of the rpi-eeprom release `v2026.09.25-2712` is written to a spare SD
card on a host. Each command after the download runs only if the one
before it succeeded, so the card is written only after the digest of the
archive has been checked:

```sh
curl -LO https://github.com/raspberrypi/rpi-eeprom/releases/download/v2026.09.25-2712/rpi-boot-eeprom-recovery-2026-09-25-2712-network.zip
echo 'b40780fc7389dab788027a3f6569bb07bcb05020d9118139ff486d2592296c76  rpi-boot-eeprom-recovery-2026-09-25-2712-network.zip' | shasum -a 256 -c &&
  unzip rpi-boot-eeprom-recovery-2026-09-25-2712-network.zip &&
  sudo dd if=rpi-boot-eeprom-recovery-2026-09-25-2712-network.img of=<card> bs=1048576 &&
  sync
```

`<card>` is the whole device of the SD card, which `dd` overwrites: for
example `/dev/sdX` on Linux, or `/dev/rdiskN` on macOS after
`diskutil unmountDisk`. The archive holds one file,
`rpi-boot-eeprom-recovery-2026-09-25-2712-network.img`, a disk image whose
FAT32 partition holds `recovery.bin`, `pieeprom.bin`, `pieeprom.sig` and a
`README.txt`. Raspberry Pi Imager writes such an image from its utility
images, under Bootloader, but of its current release, which restores row 2
only when it is the release of the row.

Before the card goes in, `kyto-bench power-off` switches the supply off.
While the card is in the board, no run of the bench, a scheduled one
included, may power it, since every power-on with the card in runs
`recovery.bin` and writes the EEPROM again; the power-on of the recovery
is the owner's, not a run's.

With the card in, the supply comes on once. After at least 10 seconds, the
green LED of the board blinks rapidly when the EEPROM was written, and an
HDMI display shows green; another blink pattern, or red on the display,
means that the write failed. The supply then goes off with
`kyto-bench power-off` and the card comes out, as row 2 records no SD card.

The image writes the bootloader with the configuration of the image, not
that of the bench. Until the configuration whose digest the row records is
applied again, the board does not match row 2, and a run on it is no
evidence under that row. Applying that configuration writes the EEPROM
again and needs the same authorization; nothing in this repository does
it. A recovery to another release needs a new row.

The search of the ROM for `recovery.bin` and the recovery image are
described in the Raspberry Pi documentation at the commit that the board
description of the bench tool pins, in
[EEPROM boot flow](https://github.com/raspberrypi/documentation/blob/21d772e7ee022e36a8f43c3ee75e20ca359fb832/documentation/asciidoc/computers/raspberry-pi/bootflow-eeprom.adoc)
and
[Raspberry Pi boot EEPROM](https://github.com/raspberrypi/documentation/blob/21d772e7ee022e36a8f43c3ee75e20ca359fb832/documentation/asciidoc/computers/raspberry-pi/boot-eeprom.adoc);
the wait and the signals of the LED and the display are those of the
`README.txt` of the image.

## Power-off and rollback

The [kyto](https://github.com/casxi-lab/kyto) bench tool at the commit of
the row, `855423c0d39dfb8a862ce06feab9ffea78258741`, switches the supply
and serves the payload, as its
[commands without a run](https://github.com/casxi-lab/kyto/blob/855423c0d39dfb8a862ce06feab9ffea78258741/docs/bench/formats.md#commands-without-a-run)
describe.

- **Power-off.** Every cold boot of a run ends with a power-off, which
  readings of the meter must confirm. Outside a run, such as after a fault
  or before the board is handled,
  `kyto-bench power-off --instance <file>` sends one power-off and takes
  readings until they confirm it: it exits with 0 when they do and with 3,
  `BENCH FAULT`, when they do not or a device failed.
- **Rollback.** Over TFTP the board is served the payload of the last
  generation that a run or a publication of the bench tool made. To serve
  the images of an earlier CI run again, the run plan that the private
  bench instance binds from a registry row, the regression list and those
  images is published, after `kyto-bench power-off` has confirmed the
  supply off, with
  `kyto-bench publish --plan <file> --instance <file> --payload-root <dir> --entry <name>`:
  it checks the payload of the entry, sends no power command and refuses
  unless readings confirm the supply off within the timeout of the
  instance configuration, makes that payload the generation that the board
  is served and checks the copy served. It never switches back and writes
  no receipt, so it is no evidence: a run publishes and checks a
  generation of its own.

## CPU identity

The default image writes `MIDR_EL1` and `REVIDR_EL1` of the boot CPU in its
record `CASXI_CPU`. In every cold boot of the run that the
[feature](../features/platform/pi5-boot.md#verification) cites they read:

| Register | Value | Reading |
| --- | --- | --- |
| `MIDR_EL1` | `0x414fd0b1` | Implementer `0x41`, Arm; variant 4; architecture `0xf`; part number `0xd0b`, Cortex-A76; revision 1: a Cortex-A76 r4p1 |
| `REVIDR_EL1` | `0x0` | No bit set |

Issue 34 of the errata notice gives the meaning of the bits of
`REVIDR_EL1` for r1p0 to r3p1 only, none for r4p1, so the reading changes
no row of the errata below.

## PCIe link and RP1

In the run of 1 January 2027 (UTC) that the
[feature](../features/platform/pi5-pcie.md#verification) cites, with the
firmware of row 2, the records of the link were the same in each of the ten
cold boots of the default image and the three of `pi5-rp1`:

| Reading | Value | Meaning |
| --- | --- | --- |
| Left by the firmware | Inbound window 1 `0x15`, the remap registers of inbound windows 0 and 1 `0x1`; MSI target `0xfffffffd`; outbound window 0 to bus address `0x8000_0000`; memory window of the bridge `0xbff08000` | Windows that the firmware left set; the baseline closes them all |
| `PCIE_STATUS` | `0x0003e0b0` | Bits 7, 5 and 4: a root port, the data link active and the PHY link up |
| Link status | `0x9042` | Four lanes at 5 GT/s |
| BARs of RP1 before any write to them | `0xffffc000`, `0xffc00000`, `0xffff0000`, 0, 0, 0 | No address of the firmware: RP1 is in reset when the firmware hands over |
| `CHIP_ID`, `PLATFORM` of RP1 | `0x20001927`, `0x00000002` | The RP1 that the image accepts, an ASIC |
| Checks of the baseline | 0 failures | Twice in the default image, three times in `pi5-rp1` |

In `pi5-rp1` one rising edge on GPIO17, wired to GPIO27, came as one interrupt
261. The raw status of RP1 was `0x41`: the pins, source 0, and the Ethernet
controller, source 6, which krepi had not enabled. Only source 0 was
delivered.

## Errata

Source: Arm Limited, *Arm Cortex-A76 (MP052) Software Developer Errata
Notice*, document number SDEN-885749, issue 34, 2026-06-25,
<https://documentation-service.arm.com/static/6a74aed7ade024537d5a5f2a>.

The review covers the errata that the notice lists as present in r4p1 and
that concern translation and the MMU, TLB invalidation, cache maintenance,
atomic instructions, exceptions or the timers: 9 of the 36 errata of r4p1,
none of them in cache maintenance or the timers. The other 27 concern
debug, the performance monitors, RAS and error correction, trace, the
power-down sequence and speculation controls. Each is marked:

- **Not applicable:** its conditions cannot arise in the code that krepi
  runs on the board, without a workaround.
- **Mitigated:** the code that krepi runs meets a condition of the
  erratum, and krepi applies the workaround of the notice, which keeps the
  erratum from occurring.
- **Not mitigated:** its conditions can arise, and krepi applies no
  workaround.

| Erratum | Title | Mark | Reason |
| --- | --- | --- | --- |
| 1946160 | Atomic instructions with acquire semantics might not be ordered with respect to older stores with release semantics | Not applicable | Condition 1 needs a load atomic, `CAS` or `SWP` instruction with acquire semantics, which only the Large System Extensions provide; krepi builds for `aarch64-unknown-none-softfloat`, an Armv8.0-A target without them, and its Pi 5 images hold no such instruction and no store-release |
| 2356586 | Continuous failing STREX because of another PE executing prefetch for store behind consistently mispredicted branch | Not applicable | The erratum needs a second CPU that prefetches for store while the first retries a store-exclusive; krepi runs on CPU 0 alone, its cold entry parks any other CPU and the firmware holds the others, and its Pi 5 images hold no store-exclusive, `PLDW` or `PRFM PST` instruction |
| 3696297 | Changing block size without break-before-make or mis-programming contiguous hint bit can lead to a livelock | Not applicable | krepi never sets the contiguous bit and never replaces a valid translation table entry by another, so a block never grows without break-before-make; the one page change, in the test build, writes an invalid entry and invalidates the TLB before the new page entry |
| 3888013 | Loads issued to Non-Cacheable or Device GRE memory can violate ordering requirements | Not applicable | Before the MMU is on, every data access is Device-nGnRnE; with it and the caches on, krepi maps device registers as Device-nGnRnE and memory as Normal Write-Back, never Device-GRE or Normal Non-cacheable; the test build reads one Non-cacheable alias, but no translation table change, code change, load-acquire or non-temporal load lies between those reads |
| 4095607 | Incorrect address calculations at 0xFFFF_0000_0000_0000 | Not applicable | Both translation regions of krepi are 39 bits wide, `T0SZ` and `T1SZ` 25, so `0xFFFF_0000_0000_0000` lies outside both and no instruction runs there; the vectors lie in the image at its own low address, which the tables map unchanged, and `SCTLR_EL1.IESB` is 0 |
| 4193800 | Completion of affected memory accesses might not be guaranteed by completion of a TLBI | Not applicable | The erratum needs a store on one CPU and a broadcast TLB invalidation on another; krepi runs on CPU 0 alone and the firmware holds the other CPUs, which never run with the translation tables of krepi, so a `TLBI VAAE1IS` of krepi covers no store of another CPU |
| 1346756 | TLBI does not treat upper ASID bits as zero when TCR_EL1.AS is 0 | Mitigated | `TCR_EL1.AS` is 0, and krepi applies the workaround: its one TLB invalidation by address, `TLBI VAAE1IS`, carries bits 12 to 55 of the address in bits 0 to 43 of its operand and 0 above, and `TLBI VMALLE1` and `TLBI VMALLS12E1` take no operand |
| 2307838 | ESR_ELx.ISV can be set incorrectly for an external abort on translation table walk | Not mitigated | No workaround exists, and a double-bit error or external abort on a table walk is a hardware event that krepi cannot exclude; krepi classifies an exception by its vector and `ESR_EL1.EC` alone and never reads `ISV`, so the effect is that the `ESR` in the exception record may show `ISV` set for such an abort |
| 3607350 | PSTATE.{PAN,UAO} synchronization might not be honored while MSR PSTATE is speculative | Not applicable | The only condition is an `MSR` to `PSTATE.PAN` or `PSTATE.UAO`, which krepi never executes: its Pi 5 images hold no such instruction |

A change that meets a condition of an erratum reopens it:

- Starting the secondary CPUs reopens 2356586 and 4193800. The workaround
  of 4193800, CVE-2025-10263, is a second `TLBI` and `DSB` after the `DSB`
  that completes a broadcast invalidation, which
  `krepi_arch::cache::invalidate_tlb_page` does not execute.
- A mapping of Device-GRE or Normal Non-cacheable memory outside the test
  build reopens 3888013, and code built with the Large System Extensions
  reopens 1946160.
- Setting the contiguous bit, or replacing a valid entry by another,
  reopens 3696297; a translation region that reaches
  `0xFFFF_0000_0000_0000`, such as a 48-bit upper region, reopens 4095607;
  an operand of a TLB invalidation with any of bits 56 to 63 set while
  `TCR_EL1.AS` is 0 reopens 1346756; an `MSR` to `PSTATE.PAN` or
  `PSTATE.UAO` reopens 3607350; and a change of the test build that puts a
  translation table change, a code change or a load-acquire followed by a
  non-temporal load between its reads of the Non-cacheable alias reopens
  3888013.
- A CPU of another variant or revision needs the errata reviewed again for
  it.

A reader of an exception record ignores `ISV` in its `ESR` when the fault
status code is that of a synchronous external abort or of a parity or ECC
error on a translation table walk (2307838).
