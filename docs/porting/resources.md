---
source: prototype@ec8305c618a8f4e84e0707fa56beac5673f4675e
paths:
  - src/platform/pi5.rs
  - src/platform/devices.rs
  - src/platform/mod.rs
  - src/platform/tests.rs
  - src/fdt/pi5.rs
  - src/fdt/pi5/binding.rs
  - src/fdt/pi5/interrupts.rs
  - src/fdt/pi5/interrupts/tests.rs
  - src/fdt/pi5/interrupts/tests/adversarial.rs
  - src/fdt/pi5/interrupts/tests/firmware.rs
  - src/fdt/pi5/tests.rs
  - src/fdt/pi5/tests/builder.rs
  - src/fdt/pi5/tests/firmware.rs
  - src/fdt/pi5/tests/kernel.rs
destination:
  - kernel/boards/pi5/src/resources.rs
  - kernel/boards/pi5/src/resources
treatment: ported
features:
  - krepi.platform.pi5-boot
---

# Porting record: kernel/boards/pi5/src/resources.rs

## Summary

The resources of the Raspberry Pi 5 in the device tree that the firmware
hands over, the module `resources` of the board crate with its submodules.
`Resources::discover` is `Pi5Resources::discover` of `src/platform/pi5.rs`:
the boot memory of the tree, the boot memory map of all its RAM with the
image and the tree as boot storage, the GIC-400 and the timer, UART10, the
register windows of the devices and a page of RAM above 4 GiB.
`resources::controller` is the binding of the GIC-400 and the timer of
`src/fdt/pi5/interrupts.rs`, with the check of the root `compatible` of
`src/fdt/pi5.rs`; `resources::devices` is the list of device windows of
`src/platform/devices.rs`, with its error `DeviceSize` of
`src/platform/mod.rs`; and `resources::binding` holds the readings that the
bindings share, of `src/fdt/pi5/binding.rs`. The tests of these files come
with them, with the builder of the test trees of
`src/fdt/pi5/tests/builder.rs` and the helpers of `src/fdt/pi5/tests.rs`
that they use. The provable core `krepi-kernel` received the rest of these
legacy files ([fdt](fdt.md)); the Pi 5 device bindings, the kernel
resources and the device windows are board support and are not part of
its fdt component, whose
[contract](../domains/boot-platform/fdt/contract.md#pi-5-device-binding-vectors)
freezes their vectors for the board. The module reads the tree only
through the node access of that component and is plain code with host
tests. The legacy areas `src/platform` and `src/fdt` are ported, as
[porting](../conventions/porting.md#classification-of-the-legacy-areas)
classifies them.

## Changes

- **The address of the tree.** `Resources::discover` takes the address of
  the tree as given: `Pi5Resources::discover` refused any address but
  `PI5_DTB_ADDRESS`, `0x100_0000`, with `Handoff`. An image that does not
  start at `0x8_0000`, is empty or ends above the tree is still `Handoff`.
- **Errors.** `Error` has `Fdt`, `Plan`, `Device`, `Handoff` and `Uart`, in
  place of `Pi5Error` with `Fdt`, `Plan`, `Handoff`, `Uart` and `Rp1`:
  `Device` carries the errors of the device windows, which the shared
  `platform::Error` held, and `Rp1` goes with RP1.
- **Discovery.** The boot memory comes from `Fdt::discover_boot_memory`
  with the hand-over profile `HAND_OVER` of [handover](handover.md), in
  place of `discover_pi5_boot_memory`, and the boot memory map from
  `MemoryPlan::all_ram`, as before. The checks of UART10, its node at
  `/soc@107c000000/serial@7d001000`, its `compatible` `arm,pl011`, every
  ancestor enabled and its one window translating to
  `0x10_7d00_1000+0x200`, are the private `check_uart`, with the constants
  `UART`, `UART_PATH` and `UART_REG`. The page above 4 GiB comes from
  `handover::find_available` as a `Span`, in place of a `PhysRange`, and
  keeps the assertion that the boot memory map leaves it available, now
  with the message `high page outside the boot memory map` and a
  `# Panics` section.
- **The controller.** `controller::discover(tree)` is the method
  `Fdt::discover_pi5_interrupts`, and `Interrupts`, `TimerPpi` and
  `PpiTrigger` are `Pi5Interrupts`, `Pi5TimerPpi` and `Pi5PpiTrigger`
  without the prefix. The limit of the size of the tree is the
  `max_blob_size` of `HAND_OVER`; `check_root` is `check_compatible` of
  `src/fdt/pi5.rs`, unchanged; `flag` reads an empty property as the
  legacy `Node::flag_property` did, which the node access of the core does
  not offer; the windows of `reg` come from the iterator of the core,
  which gives spans, as `Node::reg` has checked every entry; and the
  nodes are walked with `while let`, as the iterators of the core
  implement no `Iterator` ([fdt](fdt.md)). The rules and their order are
  unchanged, and each function is documented with its errors.
- **The bindings.** The readings of `binding` are `pub`, where they were
  `pub(super)`, for the bindings of other devices of the board, and are
  documented with their errors. `single_reg` keeps its checks; an empty
  `reg` is refused by the core before it, with `BadProperty`.
- **The device windows.** `Devices` holds `Span` values, in place of
  `PhysRange`, with its own `DeviceError`: `InvalidRange`, `Overflow`,
  `Alignment`, `DeviceSize`, `Overlap` and `Capacity`, in the order of the
  legacy checks; the unused slots are empty spans, in place of copies of
  the first RAM bank.
- **Tests.** The builder of the test trees is
  `resources::tests::builder`, `pub(crate)`, and `root`, `ram` and `finish`
  of `src/fdt/pi5/tests.rs` are helpers of `resources::tests`. The address
  of the tree in the tests of the kernel resources is `0x100_0000`, the
  prototype's fixed address, as test data. The ignored tests read their
  directories from `KREPI_PI5_SOURCE_DTB_DIR` and
  `KREPI_PI5_VALIDATED_DTB_DIR`, in place of `CASXI_PI5_SOURCE_DTB_DIR` and
  `CASXI_PI5_VALIDATED_DTB_DIR`, and bound their files by the size of
  `HAND_OVER`. The GPIO windows of RP1 that fill the list of device windows
  are written in the test, in place of the constant of the legacy RP1 link.
- **Annotations.** Each file names the feature with
  `//! Feature: krepi.platform.pi5-boot`.

## Tests carried over

| Legacy tests | krepi tests |
| --- | --- |
| `src/fdt/pi5/tests/kernel.rs`, 3 tests | `resources::tests::kernel`, with the same names; `kernel_rejects_wrong_dtb_and_image_colliding_with_its_buffer` without its input of the tree 8 bytes above the fixed address |
| `src/fdt/pi5/interrupts/tests.rs`, 4 tests | `resources::tests::controller`, with the same names and expected values |
| `src/fdt/pi5/interrupts/tests/adversarial.rs`, 8 tests | `resources::tests::controller::adversarial`, with the same names and expected values |
| `src/fdt/pi5/interrupts/tests/firmware.rs`, 2 ignored tests | `resources::tests::controller::firmware`, ignored, with the same names |
| `merged_firmware_preserves_placeholder_ram_and_boot_exclusions` of `src/fdt/pi5/tests/firmware.rs`, its assertions on the kernel resources: the UART, the distributor and no page above 4 GiB | `resources::tests::firmware::merged_firmware_preserves_placeholder_ram_and_boot_exclusions`, ignored, with the tree at `0x20_0000` |
| `src/platform/tests.rs`: `preserves_high_device_addresses_and_adjacent_gic_windows`, `device_windows_must_be_valid_disjoint_and_bounded`, `devices_cannot_alias_ram_outside_the_managed_window` and `optional_controller_window_preserves_device_order_and_failure_is_atomic` | `resources::tests::devices`, with the same names and expected values |

These are the vectors `fdt-pi5-kernel-1` to `-3`, `fdt-pi5-interrupts-1` to
`-4`, `fdt-pi5-interrupts-adversarial-1` to `-8` and
`fdt-pi5-interrupts-firmware-1` and `-2` of the fdt contract, the
assertions of `fdt-pi5-firmware-2` on the board, and the device windows.
New tests: `resources::tests::binding`, the shared readings of the bindings
on a tree of a bus with two devices, and two examples of the feature
document in `resources::tests::kernel`.

## Behaviour changes

| Change | Evidence |
| --- | --- |
| A tree at another address than the prototype's fixed one is not refused | `resources::tests::kernel::kernel_rejects_wrong_dtb_and_image_colliding_with_its_buffer`, whose three images are still refused; `resources::tests::kernel::ex1_the_resources_of_the_8_gb_model`, with the tree at `0x1000_0000` |
| An image that reaches into the tree is refused, one that ends at it is accepted | `resources::tests::kernel::ex2_an_image_that_reaches_into_the_tree_is_refused` |
| The errors of the device windows are `DeviceError`, carried by `Error::Device` | `resources::tests::devices::device_windows_must_be_valid_disjoint_and_bounded` |
| The shared readings of the bindings are `pub` and refuse an empty `reg` through the core | `resources::tests::binding::a_single_window_translates_to_its_physical_address` |

## Hardware evidence to re-obtain

- On a Raspberry Pi 5 of 8 GB, the resources of the tree that the firmware
  hands over: the RAM banks and bytes of `CASXI_DTB` and the windows of
  UART10 and the GIC-400 that the image uses, in the records of the entry
  `pi5-default` on the bench, with the firmware, EEPROM and BL31 versions
  of a registry row.

## Not carried over

- From `src/platform/pi5.rs`: `PI5_DTB_ADDRESS`, now test data only; the
  modules `rp1` and `sdio` with `Pi5Rp1Profile` and `Pi5Error::Rp1`, which
  come with the PCIe link to RP1 and the SD card.
- From `src/platform/mod.rs`: all but the error `DeviceSize`. The memory
  plan, its errors and `range` are in the core ([fdt](fdt.md)); `mapping`
  and `rp1` come with their components.
- From `src/platform/tests.rs`: its other 13 tests, which the core took
  ([fdt](fdt.md)), and the helper `physical`.
- From `src/fdt/pi5.rs`: all but `check_compatible`, which the core took or
  left as its record states ([fdt](fdt.md)).
- From `src/fdt/pi5/tests.rs`: its tests and the helpers `reservations` and
  `report`, which the core took ([fdt](fdt.md)).
- From `src/fdt/pi5/tests/firmware.rs`: the assertions on the boot memory
  and `source_firmware_rejects_dynamic_reservations`, which the core took
  ([fdt](fdt.md)).
- From `src/fdt/pi5/interrupts.rs`: the form of a method of `Fdt` and the
  re-export of its types by the legacy `fdt` module.
