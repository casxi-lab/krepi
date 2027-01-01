---
source: prototype@ec8305c618a8f4e84e0707fa56beac5673f4675e
paths:
  - src/board/pi5/kernel/mod.rs
  - src/board/pi5/kernel/link.ld
  - src/entry.rs
  - src/main.rs
  - boot/pi5-kernel/config.txt
  - src/diagnostics/frames.rs
  - src/fault.rs
destination:
  - kernel/boards/pi5/Cargo.toml
  - kernel/boards/pi5/build.rs
  - kernel/boards/pi5/link.ld
  - kernel/boards/pi5/config.txt
  - kernel/boards/pi5/src/lib.rs
  - kernel/boards/pi5/src/main.rs
  - kernel/boards/pi5/examples/pi5-test.rs
  - kernel/boards/pi5/examples/aliases/mod.rs
treatment: ported
features:
  - krepi.platform.pi5-boot
  - krepi.platform.pi5-pcie
  - krepi.kernel.object-table
---

# Porting record: kernel/boards/pi5/src/lib.rs

## Summary

The crate roots of the Raspberry Pi 5 board crate `krepi-pi5`, the build
of its default image and its test builds. The library root takes from
`src/board/pi5/kernel/mod.rs`, the board module of the prototype's Pi 5
kernel, the constants that the boot uses: the CPU model of its identity
check and the timer interrupt 30 of the physical timer. The binary root
`src/main.rs` is the default image: `kernel_main`, which takes the
arguments of the Pi 5 entry `pi5_probe_main` of `src/entry.rs`, with the
initialization checks of `kernel_start` and `initialize` of the legacy
`src/main.rs`, which the [qemu-virt](qemu-virt.md) record takes for QEMU
virt, the boot records, the call of the hand-over, the checks with the
caches on, the timer interrupt, the echo loop, the exception dispatch and
the panic handler. The link script `link.ld` takes the layout of
`src/board/pi5/kernel/link.ld`; a new build script hands it to the linker
for the bare-metal target, and a new `config.txt` gives the firmware the
image and the window of the tree, with the lines of the legacy
`boot/pi5-kernel/config.txt` that still apply.

After its checks the default image builds the object table:
`image::object_storage` calls the boot wiring of the object table,
`object_wiring::carve`, on the default capacity record of the board and
forms the slices of the eight allocations that it carves from the page
ownership table that the wiring builds from the boot memory map of the
hand-over, and `kernel_main` calls `Tables::new` of `capabilities` and
`ObjectTable::new` on them. This wiring, the module `object_wiring` and the
test build of the object table, the example `examples/pi5-object-table.rs`,
which writes the boot memory map and the allocations, are new code, not
taken from the prototype tree. The test build `examples/pi5-rp1.rs` is in
[rp1_interrupts](rp1_interrupts.md).

The test build, the example `examples/pi5-test.rs` with the module
`examples/aliases/mod.rs` that only it declares, is test code, written new
but for the rules of its trace. With translation tables of its own and the
caches on, it checks the publication of code through two aliases, the
change of a page by break-before-make and the invalidation to the point of
coherency, which the QEMU test images `code-publication`,
`invalidate-tlb-page` and `invalidate-to-poc` check with the caches off;
then it takes a breakpoint and a Data Abort at EL1, whose addresses
[`cargo xtask symbolize`](tools-symbolize.md) resolves with its ELF. Its
trace record walks the frame records by the rules of the bounded walk of
the legacy `src/diagnostics/frames.rs`, which `src/fault.rs` called for its
fault record, with the changes below: the two files are listed for those
rules, and the code of neither is taken. The probe program of the legacy
Pi 5 tree is not ported, as below.

The modules of the library but `object_wiring` have records of their own:
the UART driver [uart10](uart10.md), the interrupt wiring
[interrupts](interrupts.md), the resources of the device tree
[resources](resources.md), the hand-over [handover](handover.md), the PCIe
link [pcie](pcie.md), the interrupts of RP1 [rp1_interrupts](rp1_interrupts.md)
and the checks of the image [self_check](self_check.md). The legacy area
`src/board` is ported, as
[porting](../conventions/porting.md#classification-of-the-legacy-areas)
classifies it; `src/main.rs`, `src/entry.rs` and `boot/` lie outside the
areas that the classification lists and are ported in part with each
board's image, as for QEMU virt.

## Changes

- **Manifest.** The manifest is new. The crate is the member `boards/pi5`
  of the kernel workspace and depends on `krepi-arch` and the provable core
  `krepi-kernel` only; its one binary, `krepi-pi5`, has no tests, which are
  those of its library.
- **Constants.** `TIMER_INTID` keeps 30 and `CPU_MODEL` names the
  Cortex-A76 of the identity record. `UART_BASE`, `0x10_7d00_1000`, is the
  `BASE` of the legacy `src/board/pi5/uart.rs`; `GIC_DISTRIBUTOR` and
  `GIC_CPU` are the first two windows of the GIC-400 that the legacy
  binding checked; `TIMER_PRIORITY` is `0x80`, as on QEMU virt, where the
  legacy Pi 5 driver gave the timer `0x40` under a priority mask of `0x80`,
  which `Gic::init` sets to `0xff` ([gic](gic.md)); `TIMER_RATE`, 100,
  gives the 10 ms period of the legacy timer;
  `INTERRUPT_WAIT_MS`, 1,000, bounds the wait for it; `CONSOLE_BOUNDS`
  holds the console bounds of QEMU virt as platform parameters of the
  board; and `BOARD` names the board in the boot record.
- **Entry.** `kernel_main(dtb, entry_level, entry_control, start)` takes
  the arguments of `pi5_probe_main(dtb, el, control, affinity)`, with the
  address of `_start` in place of `MPIDR_EL1`, and does not build the
  legacy record `Info`. The cold entry installs the exception vectors, so
  the write of `VBAR_EL1` of `pi5_probe_main` is not taken.
- **Checks.** The initialization checks keep the order and conditions of
  the QEMU virt image, each an `assert!` with a static message: BSS, data,
  EL1, the MMU and the caches off, the CPU identity, `SCTLR_EL1.EE` and the
  trap of FP/SIMD. The CPU identity check `verify_cpu` is
  `self_check::cpu_identity` ([self_check](self_check.md)). The image then
  writes a word of BSS with the caches off, which the check of the image
  reads back with the caches on.
- **Records.** The image writes `CASXI_BOOT kernel=krepi
  board=raspberry-pi-5 el=1 build=<build-id>`, `CASXI_ENTRY` with the level
  of the entry, the `SCTLR_EL2` that the cold entry read, its EE, M, C and
  I bits and the address of `_start`, `CASXI_DTB` after the hand-over,
  `CASXI_CPU` with `MIDR_EL1` and `REVIDR_EL1`, the three `CASXI_CHECK`
  records, `CASXI_IRQ`, `CASXI_UART` with the settings that the firmware
  left in UART10, and `CASXI_READY`, in place of the legacy banner, the
  records `CASXI_PI5_UART`, `CASXI_PI5_KERNEL_MEMORY` and
  `CASXI_PHYSICAL_IRQ` and the runtime. The three check records and
  `CASXI_IRQ` are written whether their checks hold or not; after
  `CASXI_UART` the image panics with the message of the first failed one,
  in place of `CASXI_READY`, so that a failed run still shows the readings
  of every step.
- **Interrupt.** The image sets the interrupts up after the checks with
  the caches on and waits for one timer interrupt
  ([interrupts](interrupts.md)), where the legacy kernel set up a periodic
  timer and left IRQs unmasked.
- **Dispatch.** `exception_dispatch` returns from an IRQ through
  `interrupts::handle`; every other exception writes the exception record
  and `CASXI_HALTED` through `uart10::report_fatal` and halts, in place of
  the legacy dispatch with its user, IRQ and MMU recovery steps.
- **Panic and echo.** The panic handler writes the static message and the
  location through `uart10::report_panic` and halts, as on QEMU virt. After
  `CASXI_READY` the image echoes each received byte through
  `uart10::write_echo`; a byte received with an error panics with `UART
  receive error`, as the legacy `PollingSerial::read` did.
- **Host.** On the host the binary is an empty program; the image module
  and the panic handler are compiled only for the bare-metal target.
- **Link script.** The link script keeps the memory layout at `0x8_0000`,
  the program headers, the sections, with the exception vectors in
  `.text.vectors` after the cold entry, the guard page, the 64 KiB stack
  and the build-id note, and the assertions on the entry, the alignment of
  the vectors and of the stack and the 36 bytes of the note. Its
  `LENGTH` is `0xff8_0000`, so that the image ends at or below
  `0x1000_0000`, the end of the window of the image below the tree of
  `config.txt`, where the legacy image ended below its fixed tree at
  `0x100_0000`. The comments are written again and name the feature. The
  read-only data start at a page that the location counter takes before
  the note, which an assertion checks, so that the note keeps the alignment
  of 4 that tools that read notes require; the legacy script aligned the
  note itself to the page.
- **Build script.** The build script is new. When the target OS is `none`
  it passes the binaries and the examples `-T<crate>/link.ld` and
  `--build-id=sha1`, which the `.cargo/config.toml` of the repository root
  also gives, and nothing on the host.
- **Line tables.** The release profile of the kernel workspace keeps the
  line tables of this crate, `debug = "line-tables-only"`, so that the
  addresses of a fault record resolve to files and lines; they change the
  ELF and its build-id, not the code. They hold the absolute paths of the
  build directory, so only the ELF of the CI run that built an image
  resolves the records of that image.
- **Test build.** `kernel_main` of the test build ignores its arguments,
  checks EL1, little-endian data, the MMU and the caches off and 40-bit
  physical addresses, and writes `CASXI_BOOT` with its build-id and
  `CASXI_TEST image=pi5-test`. It maps the image by pages, UART10 and, at
  `0x40_0000_0000`, the executable alias of a code frame, a page whose
  frame changes, the Non-cacheable alias of a data frame and an unmapped
  page, and turns the MMU on with the caches on after it has invalidated
  its own range. The checks `code-publication`, `tlb-page-change` and
  `invalidate-to-poc` write `CASXI_CHECK` with a mask of failed conditions,
  bit 0 the MMU and both caches on, and their readings, and the build goes
  on after a failure. The breakpoint `BRK #0xc5` in `pi5_test_breakpoint`
  and the load in `pi5_test_unmapped_read` are instructions of named
  functions with line tables, so that their addresses resolve to lines of
  the build. The dispatch writes the exception record of
  [fault](fault.md), then `CASXI_TRACE class=<class> pc= lr= fp= frames=
  stop= returns=` and returns past the first breakpoint, after which
  `CASXI_CHECK name=breakpoint` checks what it saw; any other exception
  writes `CASXI_HALTED` and halts.
- **Trace.** The walk follows the legacy walk: at most 16 records of `x29`
  and `x30`, from the frame pointer of the frame; it ends at the root,
  whose frame pointer is 0, at the limit before a read, at a frame pointer
  that is not a multiple of 16, at a record outside the stack and at a
  frame pointer not above the one before, and it never reads at a return
  address. It changes three things. It does not write the return address
  of the outermost record, whose saved frame pointer is the root, as that
  address lies in the assembly of the cold entry, which has no line table;
  the legacy walk wrote it, and `frames=` is the number of addresses
  written. Its stops, which the record shows, are `end`, `depth`,
  `alignment`, `bounds` and `order`, in place of the legacy `end`,
  `depth_limit`, `misaligned`, `out_of_bounds` and `non_increasing`. And it
  finds a frame pointer not above the one before in the next round, after
  the checks of the depth, the alignment and the bounds, where the legacy
  walk stopped as soon as it had read the record, so a chain for which
  several stops hold may stop otherwise: after a 16th record whose saved
  frame pointer is not above it, the legacy walk stopped with
  `non_increasing` and this walk stops with `depth`. The stack is
  `[__stack_bottom, __stack_top)` of the link script, where the legacy walk
  started at the saved stack pointer, and the trace is one record with the
  return addresses, in place of the legacy records `CASXI_DIAG`, `CASXI_BT`
  for each frame and `CASXI_TRACE` with its stop pointer.
- **Boot configuration.** `config.txt` keeps `kernel_address=0x80000`,
  `auto_initramfs=0` and `uart_2ndstage=1`, names the flat image
  `krepi-pi5.img` in `kernel`, and places the tree at
  `device_tree_address=0x10000000` with `device_tree_end=0x10200000`, the
  window of the tree above that of the image, in place of `0x1000000`.

## Tests carried over

None: the legacy files held no host tests. The tests of the crate are those
of its modules, which their records list.

## Behaviour changes

| Change | Evidence |
| --- | --- |
| The image writes its records in the order of the Changes, with the build-id, the entry, the tree, the CPU, the checks, the interrupt and the settings of the UART, in place of the legacy banner and diagnostic records | The markers of the entry `pi5-default` of the HIL regression list on the bench |
| After `CASXI_READY` the image echoes each received byte and no byte triggers a command | The step of the entry `pi5-default`, which sends a line and expects its echo |
| The image ends at or below `0x1000_0000`, below the window of the tree | The assertion of `link.ld`, which fails the link of a larger image |
| An exception other than the IRQ of the timer writes its record and halts | No test: the default image takes no other exception |
| The test build checks the publication of code, a page change and the invalidation to the point of coherency with the caches on, and writes each check with its readings | The markers of the entry `pi5-test` of the HIL regression list on the bench |
| The test build returns past a breakpoint and halts after a Data Abort, each with the exception record and a trace that ends at the root | The markers of the entry `pi5-test`, which require `stop=end` and a return address |

## Hardware evidence to re-obtain

- The cold boot of the default image on a Raspberry Pi 5 from the network
  with the `config.txt` of the crate, its records and its echo, ten times:
  the entry `pi5-default` on the bench, with the firmware, EEPROM and BL31
  versions of the registry row that its run cites.
- The checks and the two faults of the test build, three times, with its
  PC, link register and return addresses resolved by
  [`cargo xtask symbolize`](tools-symbolize.md) with the ELF of the same CI
  run: the entry `pi5-test` on the bench.

## Not carried over

- From `src/board/pi5/kernel/mod.rs`: the modules `rp1`, `rp1_link` and
  `rp1_mmio`, which are [pcie](pcie.md); `rp1_gpio`, the report of the polled
  loopback, which krepi does not run; their feature profiles, which are
  retired; `topology` and `CPU_PROFILE`, which come with secondary
  CPUs, while the new boot wiring of the object table reads the CPU nodes
  with the profile `Pi5` of the fdt contract; the choice of the `cached` or
  `uncached` MMU configuration by feature, as the image always turns the
  caches on with the configuration of [mmu](mmu.md); the alias of the
  interrupt wiring and `discover_memory`, which are
  [interrupts](interrupts.md) and [handover](handover.md); and `LABEL`,
  `CLOCK_NAME` and `TIMER_NAME`, the names of the legacy diagnostic
  records. The counter of the console is an
  import of [uart10](uart10.md).
- From `src/entry.rs`: `Info`, the write of `VBAR_EL1` of
  `pi5_probe_main`, the QEMU entry, which [qemu-virt](qemu-virt.md)
  records, and the fixture entry of a test feature.
- From `src/main.rs`: the runtime, the serial diagnostics, the resource
  controller, the user domains, the CPU-local record and the multicore
  start, as for QEMU virt ([qemu-virt](qemu-virt.md#not-carried-over)).
- From `src/board/pi5/kernel/link.ld`: the section `.text.user` with the
  user probe page and its assertions, and the assertion on the vectors of
  the probe.
- From `boot/pi5-kernel/config.txt`: the `[pi5]` filter, `arm_64bit=1`,
  `enable_uart=1` and the overlay of the probe. The image needs no overlay
  and no other device tree. The board runs showed that the firmware leaves
  UART10 enabled for the image with `uart_2ndstage=1` alone, as it does for
  its own log: `uart10::init` halts without a record otherwise.
- The probe program `src/board/pi5/probe.rs` with its link script
  `src/board/pi5/link.ld` and its interrupt report
  `src/board/pi5/irq_report.rs` are not ported: krepi builds no probe
  image, and the default image writes its own entry, build-id and check
  records.
- From `src/diagnostics/frames.rs` and `src/fault.rs`: the code of the walk,
  `walk_frames` with its reader and `TraceStop`, and of the trace,
  `append_trace` and `stack_bounds`, whose rules, with the changes above,
  the test build keeps in code of its own; the stops `invalid_bounds`,
  `address_overflow` and `unreadable`, as the stack bounds are link symbols
  and a read of the stack does not fail; and the stop pointer and the
  records `CASXI_DIAG` and `CASXI_BT`. The frame trace of the fault record
  of the kernel is left as the [fault](fault.md#not-carried-over) record
  says, and the rest of `src/fault.rs` is in the [qemu-virt](qemu-virt.md),
  [console](console.md) and [fault](fault.md) records.
- From `src/diagnostics/tests.rs`: the 11 tests of the walk at lines 1-215,
  as the code that they test is not taken and the walk of the test build
  is compiled only for the bare-metal target, where the entry `pi5-test`
  runs it on the board.
