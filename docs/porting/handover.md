---
source: prototype@ec8305c618a8f4e84e0707fa56beac5673f4675e
paths:
  - src/board/pi5/kernel/memory.rs
  - src/board/pi5/boot_memory.rs
destination:
  - kernel/boards/pi5/src/handover.rs
  - kernel/boards/pi5/src/handover/tests.rs
treatment: ported
features:
  - krepi.platform.pi5-boot
---

# Porting record: kernel/boards/pi5/src/handover.rs

## Summary

The hand-over of the Raspberry Pi 5 board crate, the module `handover`:
`wire` takes the device tree at the address that the firmware passes in
`x0`, checks it against the hand-over profile of the board, writes its
resources, builds the two kernel table sets of the image, invalidates the
image in the caches and turns the MMU on with the caches on. It takes from
`discover` of `src/board/pi5/kernel/memory.rs` the reading of the tree, the
slice of its 40-byte header, the bound of its `totalsize` at 128 KiB and
the slice of the tree, its parse, the image from `0x8_0000` to
`__image_end` and the call of the resources of the Pi 5, which are
[resources](resources.md). It takes from `report` of
`src/board/pi5/boot_memory.rs`, the hand-over of the prototype's probe, the
check of the size of the tree before the slice and the searches for free
memory of the boot memory, whose lower bound changes. The kernel tables
are built as the QEMU virt wiring [boot_memory](boot_memory.md) builds
them, with the layout and the adapter of [mmu](mmu.md), and the
invalidation of the image is that of [cache](cache.md). The constants of
the hand-over and `find_available` are plain code with host tests; the
statics and `wire` are compiled only for the bare-metal target. The legacy
area `src/board` is ported, as
[porting](../conventions/porting.md#classification-of-the-legacy-areas)
classifies it.

## Changes

- **The address of the tree.** `wire` takes the address in `x0` as given
  and compares it with no constant: the legacy `discover` asserted that it
  was `PI5_DTB_ADDRESS`, `0x100_0000`, and `report` refused any address but
  `0x20_0000`. Before any read, `device_tree` requires the address to be a
  multiple of 8, at or above `__image_end` and such that 128 KiB after it
  fit in 64 bits, and panics with `device tree address out of bounds`
  otherwise. The bench compares the address that the image writes in
  `CASXI_DTB` with the `device_tree_address` of `config.txt`.
- **The tree.** `device_tree` forms the slice of the header and then of
  `totalsize` bytes once that is from 40 to 128 KiB, and panics with
  `device tree size out of bounds` in place of `invalid DTB size`; the
  magic and the layout, which `report` checked by hand, are checks of
  `Fdt::parse`, whose failure panics with `invalid device tree` in place
  of `invalid firmware DTB`.
- **The profile.** `HAND_OVER`, a tree of at most 128 KiB at a multiple of
  8 whose root `compatible` holds `raspberrypi,5-model-b` and
  `brcm,bcm2712`, is the hand-over profile that the board gives
  `Fdt::discover_boot_memory`, in place of `PI5_MAX_BLOB_SIZE` and the
  fixed checks of the legacy `discover_pi5_boot_memory`. `IMAGE_START`,
  `0x8_0000`, is the address of the image, and `IMAGE_WINDOW`,
  `[0x8_0000, 0x1000_0000)`, the window of the image below the tree, which
  `link.ld` keeps the image in.
- **The resources.** `store_resources` writes the resources of the tree
  once into the static `RESOURCES`, in a call of its own, and panics with
  `Pi 5 resources rejected` in place of `Pi 5 resource contract`.
- **The search.** `find_available` raises the lower bound of a search of
  the boot memory to `SEARCH_FLOOR`, `0x1020_0000`, the end of the window
  of the tree of `config.txt`, so that no search returns memory of the
  window of the image or of the tree: the boot memory knows only the image
  as it is linked and the tree, not the rest of the window of the image,
  which the boot bundle of a later image fills. `report` searched its
  32 KiB pool from `0x40_0000` below `0x1000_0000`, inside the window of
  the image. The search for the page above 4 GiB, from `0x1_0000_0000`
  below `1 << 39`, keeps its bounds and goes through `find_available` in
  [resources](resources.md).
- **The kernel tables.** `wire` reads the physical address size, executes
  the plan of `kernel_map` on the lower kernel set, of 32 tables, with the
  layout of `krepi_arch::mmu::layout`, which maps UART10 and the
  distributor and the CPU interface of the GIC-400, as one window, as
  `Device`, and the plan of `direct_map` with the boot memory map on the
  direct map, of 80 tables, each a static of the image, as the QEMU virt
  wiring does. It then calls `invalidate_handoff_image` on
  `[__text_start, __image_end)` within `IMAGE_WINDOW` and `mmu::enable`
  with the caches on. The legacy Pi 5 kernel did these steps in
  `src/mmu.rs` and `src/board/cached.rs`, whose records are
  [boot_memory](boot_memory.md) and [mmu](mmu.md). A refused layout or
  plan panics with `kernel tables rejected`, an unsupported size with
  `unsupported physical address size`.
- **Failure records.** Before the panic of a failed step, `report` writes
  `CASXI_HANDOVER_FAIL step=<step> error=<error>` to UART10: the step,
  `address`, `size`, `parse`, `resources`, `tree-pages`, `layout`,
  `kernel-map` or `direct-map`, and what it refused, the `Debug` form of
  the error that the step returned or the refused `x0` or `totalsize`; the
  [PCIe link](pcie.md) writes it for the step `rp1`, and the test build
  `pi5-rp1` for the step `inta`. A
  static panic message does not name the error, and the legacy steps
  wrote none.
- **Devices before the MMU.** `wire` calls a closure of its caller between
  the resources and the kernel tables, for a device that the image brings up
  with the MMU off: the [PCIe link](pcie.md) of the default image. The
  prototype brought it up after the MMU was on. The closure returns the
  windows, at most `DEVICE_WINDOWS`, that the lower kernel set maps besides
  those of UART10 and the GIC-400: none for the default image, eight for
  `pi5-rp1`.
- **Checks.** `wire` asserts that the MMU is off (`MMU must be off`) and
  returns `Wired`, with the span of the tree, the link symbols, the
  physical address size, the range that it invalidated, the resources and the
  `Counts` of the plan of the direct map, which the image writes in its
  records and checks.
- **Annotations.** The module documentation names the feature with
  `//! Feature: krepi.platform.pi5-boot`.

## Tests carried over

None: the legacy files held no host tests. The new tests of
`handover::tests` hold `HAND_OVER` against the profile of the fdt
component's tests, `PI5_HAND_OVER` of `kernel/src/fdt/tests/profiles.rs`,
whose values they copy, with the same boot memory on the trees of the
kernel resources; the floor of the search on the boot memory of the 8 GB
model, with the tree at `0x1000_0000`; and an example of the feature
document.

## Behaviour changes

| Change | Evidence |
| --- | --- |
| The address of the tree comes from `x0` and is compared with no constant | `resources::tests::kernel::kernel_rejects_wrong_dtb_and_image_colliding_with_its_buffer`, without the input of the tree at another address; the marker of the tree of the entry `pi5-default`, which requires `0x1000_0000` |
| A search of the boot memory for free memory starts at `0x1020_0000` at the lowest, outside the windows of the image and of the tree | `handover::tests::a_search_never_returns_memory_of_the_image_or_tree_windows`, `handover::tests::ex3_a_search_starts_above_the_windows_of_the_image_and_the_tree` |
| The image builds the kernel tables, invalidates itself and turns the MMU on with the caches on | The check records of the entry `pi5-default` on the bench |
| A failure of the hand-over writes `CASXI_HANDOVER_FAIL` and panics with one of its static messages, without the records of the probe | No test takes the panics; the entry `pi5-default` forbids the record |

## Hardware evidence to re-obtain

- On a Raspberry Pi 5 of 8 GB: the tree that the firmware hands over at
  `0x1000_0000`, its boot memory map and the kernel tables of the whole
  RAM with the caches on, with the firmware, EEPROM and BL31 versions of a
  registry row: the records of the entry `pi5-default` on the bench.

## Not carried over

- From `src/board/pi5/kernel/memory.rs`: the comparison with
  `PI5_DTB_ADDRESS`; the feature profiles that chose the RP1 windows, which
  `add_rp1` and `add_inta` of [resources](resources.md) add in their place;
  the resources of the SD card, which come with it; the
  legacy `BootInfo`; and the record `CASXI_PI5_KERNEL_MEMORY`, whose counts
  `CASXI_DTB` partly takes.
- From `src/board/pi5/boot_memory.rs`: the fixed address `0x20_0000`; the
  volatile reads of the header byte by byte, as the slice is formed only
  after the checks of the address; the records `CASXI_PI5_FDT`,
  `CASXI_PI5_RAM`, `CASXI_PI5_RESERVED`, `CASXI_PI5_DTB`,
  `CASXI_PI5_IMAGE`, `CASXI_PI5_INTERRUPTS` and `CASXI_PI5_CHECK_FAIL` of
  the probe; its `Resources` with the pool of 32 KiB, which no code of the
  image allocates; and its own call of the binding of the GIC-400, which
  [resources](resources.md) makes.
