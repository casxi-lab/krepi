# Boot contract

This page governs the code of the `boot` component of the
[boot and platform](../README.md) domain: the cold entry of a kernel image,
with the drop of a CPU that enters at EL2 to EL1, the exception vectors of
EL1 with the frame that they save, the processor primitives that EL1 code
reads, the cache and TLB maintenance of the executing CPU with the
cache-line walks of a range, the GICv2, the generic timer, the serial
console and the exception record, which the boards share, and the QEMU
virt board support with its PL011 driver, its interrupt wiring, its default
image and its test images. The entry points of the Raspberry Pi 5 board
support, its UART10 driver, its interrupt wiring, its hand-over, its
checks and its default image, are listed here too, with the open
obligations of its code; the rules that they follow beyond the shared
code are those of the
[boot and platform](../README.md#qemu-virt-and-pi-5-board-support) domain
page. The observable behaviour that these rules serve, with its evidence,
is in the [requirements](requirements.md), the other document of the
component.

## Terms

- **Cold entry.** `_start`, the ELF entry point of an image, which the
  machine enters on its first CPU with the MMU and the caches off.
- **Boot CPU.** The CPU whose `MPIDR_EL1` affinity levels 0, 1 and 2 are all
  0. Only the boot CPU runs kernel code here.
- **Default image.** The release build of the binary `krepi-qemu-virt` for
  the target `aarch64-unknown-none-softfloat`: the one image of QEMU virt,
  which holds no diagnostic operation, fault probe or command that a
  received byte triggers.
- **Record.** A line of the serial console that starts with `CASXI_` and
  ends in CR LF, in a form that [Records](#records) fixes.
- **Console bounds.** The `Bounds` of a board: the attempts that one byte
  of a record may take, the attempts of the failure marker and the window of
  one record on the counter.
- **Platform parameter.** A spin limit, timeout or window that a board
  gives with a documented value, never a constant tuned on one machine.
- **Exception vectors.** `__exception_vectors`, the table of the 16 entries
  that the CPU branches to through `VBAR_EL1` when it takes an exception to
  EL1.
- **Frame.** The 304 bytes that an entry saves on `SP_EL1`: the general
  registers, the stack pointer above the frame and the exception registers,
  the `Frame` of `krepi_arch::exception`.
- **Dispatch.** `exception_dispatch`, the function of each image that the
  vectors call with the frame.
- **Test image.** An example of the QEMU virt board crate: an image that
  links the production code of the default image and adds its own
  `kernel_main`, dispatch and trigger sequence, for the QEMU boot suite. It
  is test code, not a production image. The test image that replaces the
  entry of a page by break-before-make turns the MMU on with translation
  tables of its own, which are test code too; the test images of the cases
  `boot-memory` and `kernel-memory` turn it on with the kernel tables of the
  boot wiring of the board, which are production code.
- **Cache-line walk.** The addresses that `krepi_arch::cache_range::lines`
  gives for a range of bytes: one for each cache line that a byte of the
  range lies in, from the line of the first byte to the line of the last.
- **Point of unification.** For a CPU, the point by which its instruction
  and data caches and its translation table walks see the same copy of a
  memory location; for an inner-shareable domain, the point by which those
  of all its CPUs do, as the Arm Architecture Reference Manual defines it.
- **Point of coherency.** The point at which all observers that can access a
  memory location see the same copy of it, for accesses of any memory type
  and cacheability, as the manual defines it; often the main memory.
- **Inner-shareable domain.** The CPUs to which an inner-shareable
  maintenance instruction is broadcast and for which `DSB ISH` waits; the
  [SMP design rules](../../../conventions/smp.md#s6c-tlb-invalidation) use
  it for TLB invalidation. On QEMU virt with one CPU it holds that CPU.

## Entry points

| Entry point | Kind | Called by | Rules |
| --- | --- | --- | --- |
| `_start` in `kernel/arch/src/boot.S` | Hardware entry | The machine, at the ELF entry point, at EL1 or EL2 | [Cold entry](#cold-entry) |
| `__exception_vectors` in `kernel/arch/src/exception.S` | Hardware entry, 16 entries | The CPU, through `VBAR_EL1`, at an exception taken to EL1 | [Exception vectors](#exception-vectors), [Frames](#frames) |
| `kernel_main` in `kernel/boards/qemu-virt/src/main.rs` | Rust entry, `extern "C" fn() -> !` | `_start`, once, on the boot CPU | [Initialization checks](#initialization-checks), [Echo](#echo) |
| `exception_dispatch` in `kernel/boards/qemu-virt/src/main.rs` | Rust entry, `extern "C" fn(&mut Frame)` | The vectors, with every exception masked | [Dispatch](#dispatch) |
| The panic handler of the default image | Rust panic | A failed check or any other panic | [Records](#records), [Console output](#console-output) |
| `krepi_qemu_virt::uart::print` | Function | Kernel code of the boot CPU | [Console output](#console-output) |
| `krepi_qemu_virt::uart::write_echo` | Function | The echo loop | [Echo](#echo) |
| `krepi_qemu_virt::uart::report_panic` | Function | The panic handler | [Records](#records), [Console output](#console-output) |
| `krepi_qemu_virt::uart::report_exception` and `report_fatal` | Functions | The dispatches | [Records](#records), [Dispatch](#dispatch) |
| `krepi_arch::fault::report` and `report_fatal` | Functions, host-testable | The UART driver of a board; `report` also the dispatch of the Raspberry Pi 5 test builds | [Records](#records), [Console output](#console-output) |
| `krepi_qemu_virt::uart::init`, `try_put` and `get` | Functions | `kernel_main` and the console functions | [Console output](#console-output) |
| `krepi_arch::console::print`, `write`, `echo`, `report_panic`, `failure_marker`, `report_failure` and `window_ticks` | Functions, host-testable | The UART driver of a board; `report_failure` also the dispatch of the Raspberry Pi 5 test builds | [Console output](#console-output), [Echo](#echo) |
| `verify_cpu` in `kernel/boards/qemu-virt/src/main.rs` | Function | `kernel_main` | [Initialization checks](#initialization-checks) |
| `kernel_main` in `kernel/boards/pi5/src/main.rs` | Rust entry, `extern "C" fn(u64, u64, u64, u64) -> !` | `_start`, once, on the boot CPU, with the `x0` of the firmware, the level and the `SCTLR` of the entry and the address of `_start` | [Cold entry](#cold-entry), [Firmware handoff](../README.md#firmware-handoff), [QEMU virt and Pi 5 board support](../README.md#qemu-virt-and-pi-5-board-support), [Raspberry Pi 5 board note](../../../boards/pi5.md) |
| `exception_dispatch` in `kernel/boards/pi5/src/main.rs` | Rust entry, `extern "C" fn(&mut Frame)` | The vectors, with every exception masked | [Dispatch](#dispatch), [Interrupt controllers](../README.md#interrupt-controllers), [Raspberry Pi 5 board note](../../../boards/pi5.md) |
| The panic handler of the Raspberry Pi 5 default image | Rust panic | A failed check or any other panic | [Records](#records), [QEMU virt and Pi 5 board support](../README.md#qemu-virt-and-pi-5-board-support), [Raspberry Pi 5 board note](../../../boards/pi5.md) |
| `krepi_pi5::uart10::init`, `try_put`, `get`, `print`, `write_echo`, `report_panic` and `report_fatal` | Functions | `kernel_main`, the echo loop, the panic handler and the dispatch of the Raspberry Pi 5 default image; `init`, `try_put`, `print` and `report_panic` also the Raspberry Pi 5 test builds, `report_fatal` also `pi5-rp1` | [Records](#records), [Echo](#echo), [QEMU virt and Pi 5 board support](../README.md#qemu-virt-and-pi-5-board-support), [Raspberry Pi 5 board note](../../../boards/pi5.md) |
| `krepi_pi5::interrupts::init`, `wait` and `handle`, and, for the shared line of a device, `handle_shared`, `wait_shared` and the constant `GIC` | Functions and a constant | `kernel_main` of the Raspberry Pi 5 default image, and its dispatch for `handle`; the test build `pi5-rp1` in the same way, and the last three alone | [Interrupts](#interrupts), [Interrupt controllers](../README.md#interrupt-controllers), [Raspberry Pi 5 board note](../../../boards/pi5.md) |
| `krepi_pi5::handover::wire` | `unsafe` function | `kernel_main` of the Raspberry Pi 5 default image and of its test builds `pi5-object-table` and `pi5-rp1`, once, on the boot CPU with the MMU and the caches off; it calls the closure of its caller for the devices that come up before the MMU is on, for the default image and `pi5-rp1` the [PCIe link to RP1](../pcie-rp1/contract.md#place-in-the-boot), and maps the windows that it returns | [Cache and TLB maintenance](#cache-and-tlb-maintenance), [Firmware handoff](../README.md#firmware-handoff), [QEMU virt and Pi 5 board support](../README.md#qemu-virt-and-pi-5-board-support) for its failure record, [Raspberry Pi 5 board note](../../../boards/pi5.md) |
| `krepi_pi5::handover::report`, and the constant `DEVICE_WINDOWS` | Function and constant | `handover::wire`; `pcie::device::start` for the first and the test build `pi5-rp1` for both, in the closure that they give `wire` | [QEMU virt and Pi 5 board support](../README.md#qemu-virt-and-pi-5-board-support) |
| `krepi_pi5::handover::find_available` | Function, host-testable | The boot code of the Raspberry Pi 5 that searches the boot memory for free memory | [Firmware handoff](../README.md#firmware-handoff), [Raspberry Pi 5 board note](../../../boards/pi5.md) |
| `krepi_pi5::resources::Resources::discover` | Function, host-testable | `handover::wire` | [Firmware handoff](../README.md#firmware-handoff), [QEMU virt and Pi 5 board support](../README.md#qemu-virt-and-pi-5-board-support), [Interrupt controllers](../README.md#interrupt-controllers), [Raspberry Pi 5 board note](../../../boards/pi5.md) |
| `krepi_pi5::self_check::entry_bits`, `control_failures`, `translation_failures`, `image_failures`, `pattern` and `BuildId::from_note`, and `cpu_identity`, `memory_attributes`, `translation_control` and `translate` | Functions, the first six host-testable | `kernel_main` of the Raspberry Pi 5 default image; `BuildId::from_note` also the Raspberry Pi 5 test builds, `translate` also the test build `pi5-test` | [Processor registers](#processor-registers), [QEMU virt and Pi 5 board support](../README.md#qemu-virt-and-pi-5-board-support), [Raspberry Pi 5 board note](../../../boards/pi5.md) |
| `krepi_arch::exception::Class::of`, `Class::name` and `exception_class` | Functions, host-testable | The exception record; `Class::of` and `Class::name` also the dispatch of the Raspberry Pi 5 test build | [Records](#records) |
| `krepi_qemu_virt::irq::init` and `handle` | Functions | The test images that take an interrupt: their `kernel_main` and their dispatch; the module `transition` of the board crate, for an IRQ from EL0, for one pending before a return to EL0 and after the wait of an idle CPU, before it enters the dispatch of the core; and `el0_dispatch` of the test images `el0-processes` and `context-switch` | [Interrupts](#interrupts) |
| `krepi_arch::gic::Gic::new` | `unsafe` function | The interrupt wiring of a board and the test images | [Interrupts](#interrupts) |
| `krepi_arch::gic::Gic::init`, which returns a `View` or an `Active`, `enable_ppi`, `ppi_state`, which returns a `PpiState`, `acknowledge`, `end` and `disable`, `configure_spi`, `enable_spi`, `disable_spi` and `drain_spi`, which may return an `SpiError`, `krepi_arch::gic::barrier` and `interrupt_id` | Functions | The interrupt wiring of a board and the test images | [Interrupts](#interrupts) |
| `krepi_arch::timer::stop_virtual`, `arm_virtual`, `stop_physical` and `arm_physical` | Functions | The interrupt wiring of a board and the test images | [Interrupts](#interrupts) |
| `krepi_arch::cpu::exception_level`, `main_id`, `revision_id`, `system_control`, `counter_frequency`, `virtual_counter`, `physical_counter`, `cpacr`, `irq_pending`, `system_error_pending` and `wait_for_interrupt`, and the constants `MIDR_PART_MASK` and `MIDR_CORTEX_A76` | Functions and constants | Kernel code at EL1 | [Processor registers](#processor-registers) |
| `krepi_arch::cpu::halt` | Function | Fatal paths | [Processor registers](#processor-registers) |
| `krepi_arch::cache::clean_code_to_pou` and `invalidate_code_to_pou` | Functions | Kernel code that publishes code that it wrote, on the executing CPU; the test images and the Raspberry Pi 5 test build | [Cache and TLB maintenance](#cache-and-tlb-maintenance) |
| `krepi_arch::cache::invalidate_to_poc` | `unsafe` function | Kernel code that owns the blocks of a range whose cached data it discards; the test images and the Raspberry Pi 5 test build | [Cache and TLB maintenance](#cache-and-tlb-maintenance) |
| `krepi_arch::cache::invalidate_tlb_page` | Function | Kernel code that changed a translation of the executing CPU's tables; the test images and the Raspberry Pi 5 test build | [Cache and TLB maintenance](#cache-and-tlb-maintenance) |
| `krepi_arch::cache::invalidate_handoff_image` | `unsafe` function | The boot code of a board whose firmware hands over the image, before it turns the caches on; the Raspberry Pi 5 test build | [Cache and TLB maintenance](#cache-and-tlb-maintenance) |
| `krepi_arch::cache_range::lines`, `data_lines`, `instruction_lines`, `handoff_lines` and `MAX_RANGE_BYTES` | Functions and a constant, host-testable | The cache maintenance of `krepi_arch::cache`, `handoff_lines` that of `invalidate_handoff_image` | [Cache-line walks](#cache-line-walks) |

## Extractability

No code of this component follows the
[provable Rust subset](../../../conventions/provable-subset.md): the cold
entry, the exception vectors, the processor primitives, the cache and TLB
maintenance and its cache-line walks, the GICv2 and timer drivers, the
console, the exception record, the board support and the PL011 driver are
none of the modules that the subset lists, and
its page-table logic leaves the barrier, cache and TLB instructions to
adapters. The section therefore
lists no source paths, and the `subset` step of `cargo xtask check` checks
no file of this component.

## Cold entry

- `_start` masks debug, SError, IRQ and FIQ exceptions with `DAIF` before
  anything else.
- A CPU that is not the boot CPU waits in a `WFE` loop and never enters
  Rust. The boot CPU keeps the address at which `_start` runs, from `ADR`,
  the exception level of the entry and the value of the `SCTLR` of that
  level. At EL1 it goes on at once with the setup of EL1 below, at EL2 it
  first drops to EL1 as the next item states, and at any other level it
  waits in the same loop.
- At EL2 the boot CPU waits in the same loop unless `SCTLR_EL2` has EE (bit
  25), M (bit 0), C (bit 2) and I (bit 12) clear: EL2 data accesses
  little-endian, and the MMU and both caches of EL2 off. It then sets EL2
  up for an EL1 without stage 2 and drops to EL1h, in this order:
  `HCR_EL2` with only RW set, so that E2H, TGE and every trap and route are
  clear, then `ISB`; `VTTBR_EL2` 0; `MDCR_EL2` with HPMN the number of
  event counters, `PMCR_EL0.N`, and TPM, TPMCR and every other field 0, as
  the [address-space contract](../../memory/address-space/contract.md#el0-controls)
  requires of the EL0 control registers; `VPIDR_EL2` and `VMPIDR_EL2` the
  values of `MIDR_EL1` and `MPIDR_EL1`; `CPTR_EL2` `0x33ff`, its RES1 bits
  without a trap of FP/SIMD; `HSTR_EL2` 0; `CNTHCTL_EL2` with EL1PCTEN and
  EL1PCEN, `CNTVOFF_EL2` 0 and `CNTHP_CTL_EL2` 0; `SCTLR_EL1` `0x30d00800`,
  the RES1 bits of the Cortex-A76 and SPAN, so that an exception to EL1
  leaves `PSTATE.PAN` as it is, with the MMU, the caches, the alignment
  checks and big-endian data off; `CPACR_EL1`, `TPIDR_EL1`, `MDSCR_EL1`,
  `CNTKCTL_EL1`, `CNTP_CTL_EL0` and `CNTV_CTL_EL0` 0, then `ISB`; `DSB SY`,
  `TLBI VMALLS12E1`, `DSB SY` and `ISB`; and an `ERET` to the setup of EL1
  at EL1h with every exception masked, `SPSR_EL2` `0x3c5`.
- At EL1 the boot CPU sets `CPACR_EL1.FPEN` to 0, so that FP/SIMD
  instructions trap at EL0 and EL1, clears `TPIDR_EL1`, selects `SP_EL1`
  and sets the stack pointer to `__stack_top`. After the cold entry only
  the FP/SIMD save and restore of the
  [context](../context/contract.md#fpsimd-and-tls-state) component change
  `FPEN`: the restore sets it to `0b11` at each return to EL0 and the save
  back to 0 at each entry from EL0, so that it is 0 whenever Rust code of
  the kernel runs.
- It clears `[__bss_start, __bss_end)` with 8-byte stores, writes the
  address of `__exception_vectors` to `VBAR_EL1` followed by an `ISB`, then
  clears the whole stack, `[__stack_bottom, __stack_top)`, with 8-byte
  stores, clears the frame pointer and the link register and calls
  `kernel_main`. If `kernel_main` returned, the CPU would wait in the same
  `WFE` loop.
- No instruction of `_start` writes `x0`: `kernel_main` receives in `x0`
  the value that the machine gave the entry, such as the address of the
  device tree that the firmware of a board passes, in `x1` the exception
  level of the entry, 1 or 2, in `x2` the value of `SCTLR_EL1` or
  `SCTLR_EL2` at the entry and in `x3` the address at which `_start` runs.
  The `kernel_main` of QEMU virt, an `extern "C" fn() -> !`, ignores them.
- Every exception stays masked: neither the cold entry nor the default
  image clears a bit of `DAIF`. An exception at EL2, or one before
  `VBAR_EL1` is written, is outside these rules: no code of the component
  handles it.
- The link script places `_start` first, at the start of the image's RAM,
  `0x4020_0000` on QEMU virt, and the exception vectors after it, aligned
  to the 2 KiB that `VBAR_EL1` requires; aligns the stack, 64 KiB with a
  4 KiB guard below it, and the ends of BSS to 4 KiB; requires a GNU
  build-id note of 36 bytes, a SHA-1 build-id; and requires the image to end
  within the 128 MiB of RAM that the runner gives QEMU virt, which is also
  QEMU's default. A link that breaks
  one of these rules fails. The default image is entered at `_start`; a test
  image names its own entry, `krepi_test_entry`, which branches to `_start`
  or, on the machine with EL2, drops to EL1 and returns to `_start`.

## Exception vectors

- `__exception_vectors`, in the section `.text.vectors`, holds the 16
  entries of the architecture, 128 bytes apart: vectors 0 to 3 for the
  current exception level with `SP_EL0`, 4 to 7 for the current level with
  `SP_ELx`, 8 to 11 for a lower level in AArch64 and 12 to 15 for a lower
  level in AArch32, each four in the order synchronous, IRQ, FIQ and SError.
- Vectors 8 and 9, the synchronous exceptions and the IRQs from EL0 in
  AArch64, store `x0` and `x1` in the 16 bytes below `SP_EL1`, put their
  own number into `x0` and branch to `__el0_entry` of the
  [address-space](../../memory/address-space/contract.md#entry-and-return)
  component, which saves the user context and does not come back to the
  save path below. The rest of this section, the rules of the table and
  [Frames](#frames) hold for the other 14 vectors.
- Every other entry needs a valid `SP_EL1` with 304 bytes below it. It
  moves `SP_EL1` down by 304 bytes, stores `x0` and `x1` at the new stack
  pointer, puts its own number into `x0` and branches to the common save
  path.
- The save path stores `x2` to `x30` and the vector number in the frame,
  keeps the vector number in `x19`, stores the stack pointer above the
  frame, `ELR_EL1`, `SPSR_EL1`, `ESR_EL1` and `FAR_EL1`, and 0 in the
  reserved word, sets D, A, I and F in `DAIF` and calls
  `exception_dispatch` with the address of the frame.
- When the dispatch returns, the path sets D, A, I and F in `DAIF` again,
  whatever the dispatch unmasked. It returns only for vectors 4 to 7,
  which it tells by the number in `x19`, not by the frame: it writes the
  frame's `ELR` and `SPSR` to `ELR_EL1` and `SPSR_EL1`, clears `x0` to `x30`,
  loads each of them from the frame, releases the frame and executes
  `ERET`. For any other vector it waits with every exception masked in a
  `WFE` loop forever.
- The entries save no FP/SIMD state, `SP_EL0` or other system register. For
  the entries of `SP_EL0` and of a lower level, the stack pointer in the
  frame is the address above the frame on `SP_EL1`, not the interrupted
  stack pointer.

The rules of the saved and restored state, each an
[open obligation](#open-obligations) with its test:

| Label | Statement |
| --- | --- |
| `frame` | The entry allocates the 304-byte frame on `SP_EL1`, 16-byte aligned, just below the interrupted stack pointer, and records that stack pointer, the top of the frame. |
| `save-general` | `x0` to `x30` are stored in the frame before any of them is changed: the entry stores `x0` and `x1` before it writes the vector number, and the save path the others before it uses them. |
| `save-system` | `ELR_EL1`, `SPSR_EL1`, `ESR_EL1`, `FAR_EL1` and the vector number are stored in the frame, and the reserved word is 0. |
| `mask` | The dispatch is entered with D, A, I and F set, and the return path sets them again before it loads `ELR_EL1` and `SPSR_EL1`, so no SError, IRQ, FIQ or debug exception that D masks is taken during the dispatch or the return; a synchronous exception of the dispatch itself is taken and nests, with a frame of its own below the first. |
| `restore-elr-spsr` | Before the return, `ELR_EL1` and `SPSR_EL1` are loaded from the frame: a change of the frame's `ELR` by the dispatch takes effect, and the interrupted `PSTATE`, NZCV, DAIF and the mode, comes back. |
| `clear-and-load` | Before the return, `x0` to `x30` are cleared and then each loaded from the frame, so no value that the dispatch left reaches the interrupted code. |
| `release` | The return releases the frame: after it, the stack pointer is that of the interrupted code. |
| `no-fp-state` | Entry and return save and restore no FP/SIMD state: FP/SIMD instructions at EL1 trap through `CPACR_EL1.FPEN`, which is 0 at EL1 outside the FP window of the [context](../context/contract.md#fpsimd-and-tls-state) component, whose save and restore, at the entry from EL0 and the return to it, are the only code of the kernel that changes it after the cold entry. |

## Frames

The frame is the `repr(C)` structure `Frame` of `krepi_arch::exception`,
304 bytes, a multiple of 16; constant assertions fix each offset, and
`exception.S` writes and reads the frame at the same offsets.

| Offset | Field | Content |
| ---: | --- | --- |
| 0 | `x` | `x0` to `x30`, 8 bytes each |
| 248 | `sp` | The stack pointer above the frame |
| 256 | `elr` | `ELR_EL1`, which the return loads back |
| 264 | `spsr` | `SPSR_EL1`, which the return loads back |
| 272 | `esr` | `ESR_EL1` |
| 280 | `far` | `FAR_EL1` |
| 288 | `vector` | The number of the entry, 0 to 15 |
| 296 | `reserved` | 0 |

## Dispatch

- Each image defines `exception_dispatch` as an unmangled
  `extern "C" fn(&mut Frame)`. The vectors call it on `SP_EL1` below the
  frame with every exception masked; it may change the frame, and after a
  return from vectors 4 to 7 the changes of `elr`, `spsr` and `x` become the
  state of the interrupted code. Exceptions that it unmasks are masked
  again when it returns.
- The dispatch of the default image writes the exception record of the
  frame and `CASXI_HALTED` with `uart::report_fatal` and halts. The default
  image never unmasks an exception, so only a synchronous exception of its
  own code reaches it.
- A dispatch writes the console only through the exception record and, in
  a test image, its self-check records, and the code that it interrupts is
  then between two console accesses: the default image takes no
  asynchronous exception, and a test image unmasks one only in code that
  does not write.

## Interrupts

- `irq::init` runs with IRQs masked and leaves them masked. It stops the
  virtual timer, sets the GICv2 at `GIC_DISTRIBUTOR` and `GIC_CPU` up with
  `Gic::init`, and panics with `interrupt active at GIC setup` when that
  fails, enables the timer interrupt `TIMER_INTID`, 27, with
  `Gic::enable_ppi` at `TIMER_PRIORITY`, arms the virtual timer for one
  period after the virtual count of now and completes the writes with
  `barrier`.
- `Gic::new`, an `unsafe` function, names a GICv2 by the base addresses of
  its distributor and its CPU interface; its caller vouches that they are
  the register frames of a GICv2 reached as Device memory, and that one CPU
  uses the controller with IRQs masked. `irq` names the GICv2 of QEMU virt
  so.
- `Gic::init` reads `GICD_TYPER`: its `SecurityExtn` bit, 10, gives the
  view of the registers, `View::Single` without the Security Extensions,
  as QEMU virt has with `secure=off`, and `View::NonSecure` with them, the
  view of a GICv2 such as the GIC-400 to EL1 in the Non-secure state; its
  `ITLinesNumber`, bits 0 to 4, the `N + 1` words of the implemented
  interrupts. Before any write it reads `GICD_ISACTIVERn` of each word and
  fails with `Active`, the lowest active ID, when one is active: it neither
  ends nor deactivates the interrupt, whose end only its handler can give.
  Otherwise it disables the distributor and the CPU interface, writes every
  bit of `GICD_ICENABLERn` of each word, which disables every implemented
  interrupt that the view shows, the SGIs where the GIC lets them be
  disabled, puts the private interrupts in group 0 in the single view,
  sets the priority mask to `0xff` and the binary point to 0, and enables
  the distributor and the CPU interface again, with an end of interrupt
  that drops the priority and deactivates together, and returns the view.
  Group 0 is signalled as IRQs in the single view. In the Non-secure view
  the group registers read as zero and ignore writes, so `Gic::init` does
  not write them; bit 0 of the two control registers enables group 1, the
  interrupts of group 0 are invisible, and a board relies on its firmware
  to have put its interrupts in group 1. `Gic::enable_ppi` clears the
  pending state of a PPI, sets its priority, makes it level-sensitive and
  enables it. `Gic::ppi_state` reads back the enable bit and the priority
  byte of a PPI and writes nothing; in the Non-secure view both read as
  zero for an interrupt of group 0. `Gic::enable_ppi` and `Gic::ppi_state`
  with an ID that is not a PPI, and `Gic::disable` with a special ID, panic
  before any access.
- For a shared peripheral interrupt, `Gic::configure_spi` requires it neither
  enabled nor active, takes the CPU from the target registers of the private
  interrupts, which must name one, writes the priority, the target and the
  level-sensitive configuration, and drains it; `Gic::drain_spi` disables it,
  requires it not active and clears its pending state. They, `enable_spi` and
  `disable_spi` read each write back and fail with `SpiError`, also when the
  firmware left the interrupt in group 0, and panic for an ID that is not
  an SPI. On the Raspberry Pi 5 `handle_shared` disables the line of the
  device at the distributor before it serves the device, and ends the
  interrupt after; a line that does not read back disabled is not served.
- `irq::handle` runs with every exception masked: in the dispatch of an IRQ, or,
  for an IRQ from EL0, for one pending before a return to EL0 and after the wait
  of an idle CPU, in the code that `el0_dispatch` of an image calls, before that
  code enters the core. It acknowledges the interrupt with `GICC_IAR`. A special
  ID, 1020 to 1023, returns without an end of interrupt. The timer interrupt
  re-arms the timer one period after now, so that its level drops; any other
  interrupt is disabled. Then `barrier`, the end of interrupt with the whole
  acknowledged value in `GICC_EOIR`, and `barrier` again. Each acknowledged
  interrupt is ended once.
- The period is the counter frequency divided by `TIMER_RATE`, rounded up
  and at least 1.
- An image whose scheduler takes the timer over, a test image whose root the
  core dispatches, sets
  the timer after `irq::handle` returns to the timer deadline that the
  [scheduler](../../scheduling/scheduler/contract.md#platform-parameters-and-time)
  gives, the deadline of the next dispatch or the wake time of an idle
  CPU, with `timer::set_virtual_deadline`, before it returns to EL0 or
  waits; so its timer follows those deadlines, not the period.
- The default image calls neither function: it never unmasks IRQs, so no
  IRQ reaches its dispatch.

## Initialization checks

`kernel_main` first sets the PL011 up, then checks, in this order, and
panics with the message in brackets when a check fails:

1. a word in BSS reads 0 (`BSS not initialized`);
2. a word in the data section reads its initial value (`data not
   initialized`);
3. `CurrentEL` is EL1 (`kernel requires EL1`);
4. `SCTLR_EL1` has the MMU, the data cache and the instruction cache off
   (`MMU/cache must be off`);
5. `MIDR_EL1` names an Arm Cortex-A76 of any variant and revision: its
   implementer and part number, `MIDR_EL1 & 0xff00_fff0`, are
   `0x4100_d0b0` (`QEMU Cortex-A76 required`); the `CASXI_CPU` record
   follows the check;
6. `SCTLR_EL1.EE` is 0, so that EL1 data accesses are little-endian (`EL1
   data must be little-endian`);
7. `CPACR_EL1.FPEN` is 0 (`FP/SIMD must trap`).

The checks read the CPU and two words of the image and write nothing but
the records. Once all have passed, the image writes `CASXI_BOOT` and
`CASXI_READY`.

## Records

Every record is one line that ends in CR LF. The text of a boot record
holds no time, and no count or address but in the count records of the
test image of `boot-memory`, the allocation records of the test image of
`object-table` and the publication and EL0 records of the test images whose root
the core dispatches, whose counts and addresses are the same at
every cold boot of their image, in the entry records of the test images of
`process-faults` and `process-end`, and in the page and entry records of the test
image of `el0-processes`, the rounds record of the test image of
`asid-reuse` and the two times of `CASXI_SETTLE` in that of `process-end`, which
run once, the return address of the timer interrupt and the times
differing between runs, and in the records of the PCIe link of the Raspberry
Pi 5, which hold the values of its registers; the `midr` field is the value that
the CPU reports, and the fields of the exception record are the registers of the
exception.

| Record | Form | Written | Then |
| --- | --- | --- | --- |
| `CASXI_CPU` | `CASXI_CPU model=cortex-a76 midr=0x` and the 16 lowercase hexadecimal digits of `MIDR_EL1` | Once, when the CPU check passes | The last two checks |
| `CASXI_BOOT` | `CASXI_BOOT kernel=krepi board=qemu-virt el=` and the exception level from `CurrentEL` in decimal, `1` | Once, after every check has passed | `CASXI_READY` |
| `CASXI_READY` | `CASXI_READY` | Once, after `CASXI_BOOT` | The echo; no other record follows unless a console write fails, the kernel panics or an exception is taken |
| `CASXI_PANIC` | A line break, then `CASXI_PANIC` and, after a space, the message of the panic when it is a static text, or `dynamic_panic_message_omitted` | At a panic | `CASXI_PANIC_LOCATION` when the panic has a location, then `CASXI_HALTED` |
| `CASXI_PANIC_LOCATION` | `CASXI_PANIC_LOCATION file=<path> line=<line> column=<column>`, the numbers in decimal | After `CASXI_PANIC` | `CASXI_HALTED` |
| `CASXI_EXCEPTION` | A line break, then `CASXI_EXCEPTION vector=<n> ESR=0x<16> ELR=0x<16> FAR=0x<16> SPSR=0x<16> class=<class>`: the vector number in decimal, the four registers of the frame in 16 lowercase hexadecimal digits, and the class of the table below | When a dispatch reports an exception | `CASXI_HALTED` on a fatal path; otherwise the dispatch returns |
| `CASXI_UART_FAIL` | A line break, then `CASXI_UART_FAIL reason=` and `clock`, `length`, `deadline`, `stalled` or `format` | When a console write fails | `CASXI_HALTED` |
| `CASXI_DISPATCH_HALT` | A line break, then `CASXI_DISPATCH_HALT` | Once, when the [dispatch](../../runtime-sdk/dispatch/contract.md#the-halt) of the core gives the halt, in an image whose root it dispatches; an error before the first return of the root is a panic instead | `CASXI_HALTED` |
| `CASXI_HALTED` | `CASXI_HALTED` | Last, on a fatal path | The CPU masks every exception and waits forever |
| `CASXI_TEST` | `CASXI_TEST image=<image>`, the name of the test image | First, in a test image only | `CASXI_MEMORY` in the test image of `boot-memory`; `CASXI_ALLOCATION` in the test image of `object-table`; `CASXI_PANIC` in the test image of `object-table-too-large`; `CASXI_PUBLISH` in the test images whose root the core dispatches; `CASXI_PAGE` in the test image of `el0-processes`; `CASXI_ROUNDS` in the test image of `asid-reuse`; the self-checks in the test images of `context-switch` and `context-validate`; `CASXI_DTB` in the test build `pi5-object-table` and `CASXI_PCIE_STAGE` in `pi5-rp1`; otherwise the records of the exceptions that the image takes |
| `CASXI_MEMORY` | `CASXI_MEMORY tree=<bytes> ram=<n> reserved=<n> boot=<n> managed=<n> usable=<n>`, in decimal: the `totalsize` of the device tree and the numbers of RAM banks, firmware reservations, spans of boot storage, managed banks and usable ranges of the boot memory map | Once, after `CASXI_TEST`, in the test image of `boot-memory` only | `CASXI_TABLES` |
| `CASXI_TABLES` | `CASXI_TABLES lower=<tables>,<blocks>,<pages> direct=<tables>,<blocks>,<pages>`, in decimal: for the lower kernel set and for the direct map, the tables in use, the root and one for each table that its plan zeroed, and the block and the page descriptors that its plan stored; the test build `pi5-object-table` of the Pi 5 writes the counts of the direct map alone, `CASXI_TABLES direct=<tables>,<blocks>,<pages>` | Once, after `CASXI_MEMORY`; on the Pi 5 after the firmware reservations of the boot memory map | The self-checks of the image; on the Pi 5 the first `CASXI_ALLOCATION` |
| `CASXI_ALLOCATION` | `CASXI_ALLOCATION name=<allocation> pages=<n> start=0x<16> end=0x<16>`: the name of an allocation of the [storage of the object table](../../objects-capabilities/objects/contract.md#storage-carved-at-boot), `processes`, `threads`, `endpoints`, `notifications`, `device-grants`, `capability-tables`, `region-tables` or `write-sets`, its pages in decimal, and the start and the end of its physical range in 16 lowercase hexadecimal digits | Once for each allocation, in their order, after `CASXI_TEST`, in the test image of `object-table` only | The next allocation record, then the self-checks of the image |
| `CASXI_PUBLISH` | `CASXI_PUBLISH start=0x<16> pages=<n>`: the start of the pages of the code of an RX segment of the root in the boot bundle, in 16 lowercase hexadecimal digits, and their number in decimal, of the [first process](../../memory/address-space/contract.md#first-process-and-boot-information) | Once for each RX segment of the root, in the order of the directory, after `CASXI_TEST` and after its code is published, only in the test images whose root the core dispatches | The next publication record, then `CASXI_EL0` |
| `CASXI_EL0` | `CASXI_EL0 entry=0x<16> stack=0x<16> asid=<n>`: the root entry and the top of the root's stack in 16 lowercase hexadecimal digits, and the ASID of the root's address space in decimal | Once, after the publication records and before the first return to EL0, only in the test images whose root the core dispatches | The self-checks of the root, then the self-check `stack-depth` of the image |
| `CASXI_PAGE` | `CASXI_PAGE asid=<n> va=0x<16> pa=0x<16>`: the ASID of a process in decimal, and the address and the physical page of the first page of its RW segment in 16 lowercase hexadecimal digits | Once for each of the first two processes, after its creation, in the test image of `el0-processes` only | The next page record, then the records of the entries from EL0 |
| `CASXI_ENTRY` | `CASXI_ENTRY vector=<n> ESR=0x<16> ELR=0x<16> FAR=0x<16> class=<class>`: the vector number in decimal, the three registers of the entry in 16 lowercase hexadecimal digits and the class of the [exception classes](../../memory/address-space/contract.md#exception-classes) of the address-space contract in lowercase with hyphens, such as `data-abort`; for a user fault followed by ` cause=<n> ec=0x<2>` and ` address=0x<16>` or ` address=none`: the cause value of the [user faults](../../memory/address-space/contract.md#user-faults), the exception class in 2 lowercase hexadecimal digits and the address of the fault record | For each entry from EL0 that the case judges, in the test image of `el0-processes`, and for each user fault in those of `process-faults` and `process-end`, only | The next entry record or a self-check |
| `CASXI_ROUNDS` | `CASXI_ROUNDS rounds=<n> asid=<n>`: in decimal, the rounds of the creation and the end of a process and the ASID of the first | Once, after the last round, in the test image of `asid-reuse` only | The self-checks of the image |
| `CASXI_CHECK` | `CASXI_CHECK name=<check> failures=0x<16>`: the name of a self-check and the mask of its failed checks in 16 lowercase hexadecimal digits, 0 when every check held | Once for each self-check of a test image, and for each check of the default image of the Raspberry Pi 5 | The next self-check, `CASXI_RESUMED`, an entry record in the test image of `el0-processes`, after `pcie-baseline` `CASXI_PCIE_STAGE` or, in the default image, `CASXI_DTB`, `CASXI_PCIE_STAGE` after `rp1-sources`, `CASXI_DISPATCH_HALT` in the test images of `dispatch`, `process-faults` and `process-end`, `CASXI_SETTLE` in the last of these after `expiry`, the exception record of the trap that ends the test image of `context-switch`, or nothing when the vectors halt after the dispatch that wrote it |
| `CASXI_SETTLE` | `CASXI_SETTLE waits=<n> alone=<n> together=<n>`: in decimal, the number of waits that one transition ends at their deadline, and the ticks from its timer interrupt to the next instruction of the root, for a transition that ends the wait of the root alone and then for one that ends them all | Once, after the self-check `expiry`, in the test image of `process-end` only | The next self-check |
| `CASXI_PCIE_STAGE` | `CASXI_PCIE_STAGE name=<step>`, a name of the [steps](../pcie-rp1/contract.md#steps) of the PCIe link or `Contain` | In the default image of the Raspberry Pi 5 and in `pi5-rp1`, before each step and before a [containment](../pcie-rp1/contract.md#failure) | The records of the step, the next `CASXI_PCIE_STAGE` when it has none, or `CASXI_PCIE_FAIL`; `CASXI_PCIE_CONTAINED` after `Contain` |
| `CASXI_PCIE_FIRMWARE` | `CASXI_PCIE_FIRMWARE reset=0x<8>`, then `<offset>=0x<8>` for each of 16 registers of the root complex, the offset in 4 hexadecimal digits, then `outbound=` with 5 words for each of the 4 outbound windows, the bus address low and high, the base and limit and their high words, and `inbound=` with 2 for each of the 10 inbound windows, the BAR and its remap register, separated by commas | Once, in the step `Firmware`, before any register is written | `CASXI_PCIE_STAGE` or `CASXI_PCIE_FAIL` |
| `CASXI_PCIE_LINK` | `CASXI_PCIE_LINK reset=0x<8> calibration=0x<8> status=0x<8> link=0x<4> control=0x<8> speed=<n> width=<n>`: the reset lines, the status of the calibration, `PCIE_STATUS`, the PCIe link status and `PCIE_CTRL`, and the speed and width of the link status in decimal | Once, in the step `Endpoint` | `CASXI_RP1_BARS` |
| `CASXI_RP1_BARS` | `CASXI_RP1_BARS id=0x<8> class=0x<8> header=0x<8> command=0x<4> bars=` and the six base address registers of RP1, separated by commas, as read before any write to them | Once, after `CASXI_PCIE_LINK` | `CASXI_PCIE_STAGE` or `CASXI_PCIE_FAIL` |
| `CASXI_RP1_SYSINFO` | `CASXI_RP1_SYSINFO chip=0x<8> platform=0x<8> masks=` and the six size masks of the base address registers, separated by commas | Once, at the end of the step `Sysinfo` | `CASXI_PCIE_STAGE` or `CASXI_PCIE_FAIL` |
| `CASXI_RP1_IRQ` | `CASXI_RP1_IRQ intid=<n> irqs=<n> count=<n> raw=0x<8>,0x<8> enabled=0x<16> sources=0x<16> raised=0x<8> levels=0x<8>`: the interrupt ID of the shared line, the IRQs that the CPU took in the wait, also those that were gone when it acknowledged them, and how often the line was taken, in decimal, the raw status words of RP1, the copy of the enable bits, the sources that interrupt, and the pins that interrupt and the levels of the pins, as the dispatch found them or, when it did not read them, as they are after the wait | Once in the test build `pi5-rp1`, after the wait for the interrupt, unless RP1 stops answering before they are read | `CASXI_CHECK name=rp1-sources`, or `CASXI_PCIE_FAIL` |
| `CASXI_PCIE_FAIL` | `CASXI_PCIE_FAIL stage=<step> error=<error>` and, when a register was read, `block=<window> offset=0x<4> value=0x<8>` of the last one | Once, when a step of the link fails | `CASXI_PCIE_STAGE name=Contain` when a register was written, `CASXI_PANIC` otherwise |
| `CASXI_PCIE_CONTAINED` | `CASXI_PCIE_CONTAINED held=<n> serror=<n>`, each 0 or 1: whether every part of the [containment](../pcie-rp1/contract.md#failure) read back, and whether an SError is pending | Once, after a containment | `CASXI_DTB` in the default image after `held=1 serror=0`, `CASXI_PANIC` otherwise |
| `CASXI_RESUMED` | `CASXI_RESUMED` | Last, in a test image only, when its code resumes after the exceptions | The CPU masks every exception and waits forever |

The class of an exception follows from its vector and, at vector 4, from
the exception class `EC`, bits 26 to 31 of `ESR_EL1`, as the Arm
Architecture Reference Manual encodes it:

| Class | Vectors | Syndrome |
| --- | --- | --- |
| `brk` | 4 | EC `0x3c`: a `BRK` instruction in AArch64 state |
| `fp` | 4 | EC `0x07`: an FP/SIMD access that `CPACR_EL1.FPEN` traps |
| `sync` | 4 with any other EC; 0, 8 and 12 with any syndrome | - |
| `irq` | 1, 5, 9 and 13 | - |
| `fiq` | 2, 6, 10 and 14 | - |
| `serror` | 3, 7, 11 and 15 | - |

The class `serror` follows from the vector alone; the syndrome of an
SError has the exception class `0x2f`.

The architecture defines no value of `FAR_EL1` for a breakpoint, an FP/SIMD
trap, an IRQ or an SError, and none of `ESR_EL1` for an IRQ or an FIQ; the
record writes the registers as the frame holds them.

The reasons of `CASXI_UART_FAIL` stand for the failures of a console write:
`clock` for bounds or a counter that give no valid window, `length` for a
record longer than 1,024 bytes, `deadline` for a record that took longer
than its window, `stalled` for a byte that the device refused as often as
the bounds allow, and `format` for a formatter that failed.

## Console output

- `uart::init` disables the PL011, masks and clears its interrupts, turns
  DMA off, sets the divisor of 115200 baud for a 24 MHz clock, 8 data bits,
  no parity, 1 stop bit with the FIFOs on, and enables the UART with its
  transmitter and receiver, without flow control.
- `try_put` writes a byte only when the transmit FIFO is not full, and
  `get` reads one only when the receive FIFO is not empty; neither waits.
- A record is formatted without allocation, with each LF written as CR LF,
  and is at most 1,024 bytes long after that expansion.
- Each attempt to write a byte first reads the counter: once the window has
  passed since the start of the record, the write fails. A byte that the
  device refuses as often as `attempts_per_byte` fails the write, also when
  the counter stops. A written byte renews that allowance, never the window.
- A failed write can leave a prefix of the record on the device. It never
  restarts, and the caller does not report the record as written: the PL011
  driver writes the failure marker of the failure, `CASXI_UART_FAIL` and
  `CASXI_HALTED`, with at most `failure_attempts` attempts in all, without
  formatting or the counter, and halts the CPU.
- A panic writes its record line by line, each line a record within the
  bounds: `CASXI_PANIC`, `CASXI_PANIC_LOCATION` when the panic has a
  location, and `CASXI_HALTED`. A line that fails ends the panic record, and
  the PL011 driver writes the failure marker and halts; a message too long
  for one record fails with `length`.
- The exception record and, on a fatal path, `CASXI_HALTED` are written as
  records of their own within the bounds; a line that fails is followed by
  the failure marker and the halt, not by the next line.
- Only the boot CPU writes. An exception dispatch writes only the
  exception record and, in a test image, its self-check records, with every
  exception masked, between two console accesses of the code that it
  interrupted ([Dispatch](#dispatch)), and no dispatch reads the console.

## Echo

- After `CASXI_READY`, `kernel_main` loops forever: it takes the next
  received byte, when there is one, and writes it back with
  `uart::write_echo`, which writes the byte unchanged and, after a carriage
  return (`0x0d`), a line feed (`0x0a`). No other byte is translated, added
  or dropped, and no received byte starts any other action.
- An echo is written within the same bounds as a record and fails in the
  same ways, except that it has no formatting to fail.

## Processor registers

- The functions of `krepi_arch::cpu` read `CurrentEL`, `MIDR_EL1`,
  `REVIDR_EL1`, `SCTLR_EL1`, `CNTFRQ_EL0`, `CNTVCT_EL0`, `CNTPCT_EL0`,
  `CPACR_EL1` and, for `irq_pending` and `system_error_pending`, `ISR_EL1` of
  the CPU that executes them, at EL1. They touch no memory. `MIDR_PART_MASK` selects the implementer and the
  part number of a value of `MIDR_EL1`, which are `MIDR_CORTEX_A76` on a
  Cortex-A76.
- `virtual_counter` and `physical_counter` execute `ISB` before they read
  `CNTVCT_EL0` and `CNTPCT_EL0`, so that the read follows the instructions
  before it, and are never merged with another read.
- `wait_for_interrupt` executes `WFI`, which an interrupt that is pending for
  the CPU ends also while it is masked, and takes no interrupt itself.
- `halt` masks every exception of the executing CPU and waits in a `WFE`
  loop forever; other CPUs are not stopped.

## Cache and TLB maintenance

The functions of `krepi_arch::cache` maintain the caches and the TLB for
the executing CPU, at EL1, by address. A CPU calls each for its own
maintenance: the final `ISB`, where there is one, synchronizes only that
CPU, and maintenance on behalf of another CPU, with its acknowledgement, is
not provided. No function reports a result.

| Function | Sequence | Shareability |
| --- | --- | --- |
| `clean_code_to_pou(start, bytes)` | `DC CVAU` on each line of the walk at `CTR_EL0.DminLine`, then `DSB ISH` | The cleans reach the data caches of every CPU of the inner-shareable domain for Inner or Outer Shareable memory, which includes every data access with the MMU off, and of the executing CPU alone for Non-shareable memory; `DSB ISH` waits for them in the inner-shareable domain |
| `invalidate_to_poc(start, bytes)` | `DSB SY`, `DC IVAC` on each line of the walk at `CTR_EL0.DminLine`, `DSB SY`, `IC IALLU`, `DSB SY`, `ISB` | Each `DC IVAC` invalidates its line up to the point of coherency in the data caches of every CPU of the Outer Shareable domain for Device, Non-cacheable or Write-Through memory, which includes every data access with the MMU off, and of the domain of its Shareability attribute for other Normal memory; `DSB SY` waits in the whole system; `IC IALLU` acts on the executing CPU alone |
| `invalidate_handoff_image(start, bytes, window)` | `DSB SY`, `DC IVAC` on each line of the walk of `cache_range::handoff_lines` within `window` at `CTR_EL0.DminLine`, `DSB SY`, `IC IALLU`, `DSB SY`, `ISB` | With the MMU off, each `DC IVAC` invalidates its line up to the point of coherency in the data caches of every CPU of the Outer Shareable domain; `DSB SY` waits in the whole system; `IC IALLU` acts on the executing CPU alone |
| `invalidate_tlb_page(address)` | `DSB ISH`, `TLBI VAAE1IS` with bits 12 to 55 of the address, `DSB ISH`, `ISB` | The entries of the EL1&0 regime for the address, with any ASID and from any level of the walk, on every CPU of the inner-shareable domain; the barriers act there |
| `invalidate_code_to_pou(start, bytes)` | `IC IVAU` on each line of the walk at `CTR_EL0.IminLine`, then `DSB ISH` and `ISB` | The invalidations reach the instruction caches of every CPU of the inner-shareable domain for Inner or Outer Shareable memory, which includes Non-cacheable memory and every instruction fetch with the MMU off, and of the executing CPU alone for Non-shareable memory |

- The line sizes come from `CTR_EL0` at each call: the smallest data cache
  line, `DminLine`, and the smallest instruction cache line, `IminLine`.
  The two data cache functions walk `[start, start + bytes)` with
  `cache_range::data_lines` and `invalidate_code_to_pou` with
  `cache_range::instruction_lines`, each given the value of `CTR_EL0` and
  limited to `MAX_RANGE_BYTES` ([Cache-line walks](#cache-line-walks)).
- Code is published by `clean_code_to_pou` and then
  `invalidate_code_to_pou` of the same range; another CPU that is to
  execute the code executes its own `ISB`, or another context
  synchronization event, after the publication. The invalidation of the
  instruction cache is needed also for Non-cacheable memory and with the
  caches off.
- A changed translation is followed by `invalidate_tlb_page` of each page
  that it translates; the change itself, such as break-before-make, follows
  the [SMP design rules](../../../conventions/smp.md#s6c-tlb-invalidation)
  and is the caller's.
- `invalidate_to_poc` is an `unsafe` function: an invalidation discards
  data that was written and not yet cleaned, and it may act on as much as a
  cache writeback granule, `CTR_EL0.CWG`, at most 2 KiB, around each line.
  Its caller owns every naturally aligned 2 KiB block that the range
  touches, and no cache holds data of those blocks that must be kept.
- `invalidate_handoff_image` is an `unsafe` function, which the boot code
  of a board calls once, at EL1 with the MMU and the caches off, every
  exception masked and no other CPU running, before it turns the caches
  on. Its range is the whole linked image, with its BSS, stacks and
  tables, which starts at the start of `window`, the reserved window of the
  image of the platform, and the kernel owns alone. No device writes the
  image between its load and the call: the firmware writes only its reserved
  regions, by the convention below, and on the Raspberry Pi 5 the
  [PCIe link](../pcie-rp1/contract.md#place-in-the-boot), which comes up
  before the call, gives RP1 no way to memory: every inbound window and the
  bus mastering of both ends are off. It discards the stale
  lines of the image and no other line, and invalidates no cache by set
  and way: it relies on the firmware, which wrote the image, the device
  tree and the other files that it loaded to the point of coherency and
  left no dirty line of them, the convention of the
  [trusted boundary](../../../formal-verification.md#trusted-boundary).
- With the MMU off, every address below the implemented physical address
  size is mapped, writable and executable, and a larger one makes a data
  cache function raise an Address size fault and may make
  `invalidate_code_to_pou` raise one. With the MMU on, an address that the
  current translation does not map makes a data cache function raise a
  Translation fault and may make `invalidate_code_to_pou` raise one, an
  entry whose access flag is 0 may make any range function raise an Access
  flag fault, as the implementation defines, and an address without write
  permission makes `invalidate_to_poc` raise a Permission fault; each fault
  is taken as a Data Abort, which the vectors report. A TLB invalidation
  never raises an abort.
- The asm of the maintenance instructions is not `nomem`, so the memory
  accesses of the code before a call stay before its instructions.

## Cache-line walks

- `lines(start, bytes, field, limit)` gives the cache-line walk of
  `[start, start + bytes)` for lines of `4 << field` bytes, the encoding of
  `DminLine` and `IminLine` in `CTR_EL0`: the address of the line of
  `start`, rounded down to a multiple of the line size, and every line
  after it that starts below `start + bytes`. It gives `None`, before any
  address, when `bytes` is 0 or above `limit`, when `field` is above 15 or
  when `start + bytes` does not fit in 64 bits.
- `data_lines(ctr, start, bytes)` gives the walk of `lines` at the field
  `DminLine`, bits 16 to 19, of `ctr`, a value of `CTR_EL0`, with the limit
  `MAX_RANGE_BYTES`; `instruction_lines(ctr, start, bytes)` gives it at the
  field `IminLine`, bits 0 to 3. They are the walks of the
  [cache maintenance](#cache-and-tlb-maintenance) by address.
- `handoff_lines(start, bytes, field, window)` gives the same walk for the
  whole image that firmware hands over, with the length of `window` as the
  limit, and `None` unless the image starts at `window.start`, the window
  is not empty, `start`, `bytes` and `window.end` are multiples of 4 KiB,
  `field` is at most 10, a line of at most 4 KiB, and the image ends within
  the window.
- `MAX_RANGE_BYTES`, 64 KiB, is the limit of one call of the
  [cache maintenance](#cache-and-tlb-maintenance) by address.
- The walks touch no memory and execute no maintenance instruction; they
  are compiled on the host too.

## Platform parameters

| Parameter | Use | QEMU virt |
| --- | --- | ---: |
| `attempts_per_byte` | Refusals of one byte before a record fails | 1,000,000 |
| `failure_attempts` | Attempts of the failure marker in all | 1,000,000 |
| `window_ms` | Longest time of one record on the counter | 250 ms |
| `TIMER_RATE` | Timer interrupts per second, whose inverse is the period of the timer that `irq::handle` re-arms; an image whose scheduler takes the timer over sets it to the scheduler's deadlines instead | 100 |

At 115200 baud a record of 1,024 bytes takes about 89 ms on the wire, so the
window leaves room for a whole record; QEMU does not model the baud rate.
The Raspberry Pi 5 values are given by its board support.

## Check and execute

- A console write checks its bounds before it reads the counter or touches
  the device: attempts per byte of 0, or a window of 0 ticks or of at least
  `2^63` ticks, fail with `clock` before the first write. Its write phase
  can fail with `length`, `deadline`, `stalled` or `format` and leaves the
  bytes written so far.
- `kernel_main` sets the console up, which writes the PL011, before its
  checks, so that a failed check can be reported. The checks themselves
  write nothing but records.
- The range functions of the cache maintenance check the range with
  `cache_range::data_lines` or `instruction_lines` before any maintenance
  instruction, and panic when it refuses the range: `clean_code_to_pou` and
  `invalidate_code_to_pou` with `bounded code cache walk`,
  `invalidate_to_poc` with `bounded cache walk`. `invalidate_handoff_image`
  checks the image with `cache_range::handoff_lines` first and panics with
  `bounded image cache walk` when it refuses it. The TLB function checks
  nothing and does not fail.
- `Gic::init` checks the active state of every implemented interrupt before
  it writes a register, and fails without a write.

## Work bounds

- `_start` clears BSS and the 64 KiB stack once: its loops run at most once
  per 8 bytes of each. Its other instructions, the drop from EL2 among
  them, are a fixed sequence without a loop.
- A console write makes at most `attempts_per_byte` attempts for each of at
  most 1,024 bytes and ends at the latest when its window has passed on a
  running counter. The failure marker makes at most `failure_attempts`
  attempts.
- The echo loop does not end: each pass reads the receive FIFO once and
  writes at most two bytes within the bounds of a record.
- An exception entry and its return run a fixed sequence of instructions
  without a loop. The dispatch of the default image writes two records
  within the console bounds and halts.
- `Gic::init` reads and writes at most the 32 words of the active and
  enable registers that `ITLinesNumber` allows, and otherwise, with
  `irq::init` and `irq::handle`, makes a fixed number of register accesses
  without a loop, as does each function on a shared peripheral interrupt.
- A range function of the cache maintenance walks at most
  `MAX_RANGE_BYTES / line + 1` lines, 1,025 at 64-byte lines, and runs a
  fixed sequence of barriers; the TLB function runs a fixed sequence
  without a loop. `invalidate_handoff_image` walks at most one line for
  each line of `window` and runs a fixed sequence of barriers.

## Determinism

The component makes no internal choice. Every record follows from the
state of the CPU and the bytes received, in a fixed order. Whether a console
write fails by its window depends on the counter, which is time:
[ND-01](../../../security.md#nd-01) of the register of
[permitted nondeterminism](../../../security.md#permitted-nondeterminism).
Which bytes arrive, and when, is the input of the echo. When a timer
interrupt arrives, and so which instruction it interrupts, depends on the
counter as well.

## State fields

| Field | Class | Lock or owner | Linearization point | Publication |
| --- | --- | --- | --- | --- |
| The PL011 registers | Shared | The boot CPU alone; a dispatch writes them only between two accesses of the code that it interrupted, with every exception masked ([Dispatch](#dispatch)) | The volatile access to the register | `none`: its single owner never changes |
| The BSS and data probe words of the default image | Shared, read-only after load | The boot CPU, which only reads them | Their initialization by the cold entry and the load of the image | `none`: no CPU writes them after the cold entry |
| The boot stack, `[__stack_bottom, __stack_top)` | Per-CPU, of the boot CPU | The boot CPU | - | `none` |
| `DAIF`, `CPACR_EL1`, `SCTLR_EL1`, `TPIDR_EL1`, `VBAR_EL1` and the stack pointer of EL1, and the registers of EL2 and of EL1 that the cold entry writes before it drops a CPU from EL2 | Per-CPU | The executing CPU | The `ISB` after the cold entry's writes, before the `ERET` for those of the drop; for the eight EL0 bits of `SCTLR_EL1`, the `ISB` after `krepi_arch::el0::write_controls`; for `CPACR_EL1.FPEN`, also the `ISB` after each write of the FP/SIMD save and restore of the [context](../context/contract.md#state-fields) component | `none` |
| The frame of an exception, 304 bytes on `SP_EL1` | Per-CPU, of the CPU that took the exception | Its exception entry, then its dispatch, then its return | - | `none`: the return releases it |
| `ELR_EL1`, `SPSR_EL1`, `ESR_EL1` and `FAR_EL1` | Per-CPU | The exception entry and the return path of the executing CPU | The `ERET` | `none` |
| The distributor and CPU interface registers of the GICv2 | Shared | The boot CPU alone: `irq::init` with IRQs masked, then `irq::handle` in the dispatch of an IRQ, in `el0_dispatch` of an image that enters EL0, or in the module `transition` of the board crate | The volatile access to the register | `none`: its single owner never changes |
| `CNTV_CTL_EL0`, `CNTV_CVAL_EL0`, `CNTP_CTL_EL0` and `CNTP_CVAL_EL0` | Per-CPU | The executing CPU | The `ISB` after the writes | `none` |
| The cache lines of a maintained range and the TLB entries of a maintained page | Shared: maintained in the inner-shareable domain or, for an invalidation to the point of coherency, in the shareability domain of the memory | The caller, which owns the range or changed the translation | The `DSB` that completes the function | `none`: the functions publish nothing; the protocol of the caller, such as the publication of code or break-before-make, does |

## Testing obligations

- The host tests of `kernel/arch/src/console/` cover the console
  logic: the expansion of LF, the echo of every kind of byte, the panic
  record with a static message, with a message that is not static, without
  a location and with a message too long for a record, each failure of a
  write with its marker, the bounds of the failure marker and the
  conversion of the window into ticks, with values written from this page.
  The tests taken from the prototype tree keep their expected values.
- The host tests of `kernel/arch/src/fault/` hold the bytes of
  the exception record and of the fatal path against the record table, and
  those of `kernel/arch/src/exception/` the class of each vector and
  syndrome, with syndromes written from the Arm Architecture Reference
  Manual.
- The host tests of `kernel/arch/src/cache_range/` hold the cache-line
  walks: the tests taken from the prototype tree, with their expected
  values, of partial lines, exact boundaries, refused ranges and the walk of
  a whole image in the windows of the Raspberry Pi 5 and of QEMU virt, the
  examples of a range with unaligned ends and of empty and oversized
  ranges, and the walks of the maintenance at a value of `CTR_EL0` whose
  line fields differ and at one with bit 3 set in both line fields, with
  the line size of each walk and its limit.
- The QEMU boot suite boots the default image on QEMU virt and holds its
  transcript against the records of this page, written into the suite, not
  taken from an earlier run. Three cold boots give identical transcripts.
- The suite also boots each other test image once, and the test images of
  `boot-memory`, `object-table` and `root-boot` three times each, whose three
  transcripts must be identical byte for byte, and holds each transcript
  against an exact sequence of records: the start record `CASXI_TEST
  image=<image>`, for the test image of `boot-memory` its two count
  records, with the counts that the suite computes from the contracts of
  the fdt and page-tables components, the RAM that the runner gives the
  machine, the symbols of the ELF file of the image and the `totalsize` of
  the device tree that QEMU dumps for the same machine with `dumpdtb`, for
  the test image of `object-table` its eight allocation records, with the
  pages and ranges that the suite computes from the objects contract for
  the default capacity record of the board from the same RAM, symbols and
  tree, the exception records of the case, and then `CASXI_HALTED`, or the
  self-check records `CASXI_CHECK name=<check> failures=0x<16>` of the
  image, each with no failure, and `CASXI_RESUMED`, or, for the test images of
  `dispatch`, `process-faults` and `process-end`, `CASXI_DISPATCH_HALT` and
  `CASXI_HALTED`, or, for an image whose
  vectors halt after its dispatch, those self-check records alone. The
  return address of each exception record must be that of a symbol of the
  ELF file of the image, among them an absolute symbol that names an
  address in the direct map, or lie between two such symbols. The test
  image of `object-table-too-large`, whose capacity record does not fit
  that RAM, holds the start record, the panic record `CASXI_PANIC objects:
  InsufficientMemory`, its `CASXI_PANIC_LOCATION` and `CASXI_HALTED`. Each
  rule of the saved and restored state has one test, a self-check of a test
  image or a case of the suite, named in the
  [open obligations](#open-obligations).
- The suite boots four test images of the cache and TLB maintenance, each
  testing one function of `krepi_arch::cache` and the publication of code
  with the clean before it, and holds each transcript against its start
  record, one self-check with no failure and `CASXI_RESUMED`, with no
  exception record. One of them turns the MMU on with translation tables of
  its own to replace the entry of a page by break-before-make; the others
  run with the MMU off. The caches stay off, and QEMU's TCG does not model
  them, so the cases show that the instructions execute and, for the TLB,
  that the page is translated through its new entry, not an effect on a
  cache.
- The test images that wait for an interrupt wait for at most 1,000 ms on
  the counter, a platform parameter of QEMU virt for these images, where
  the timer interrupt comes after one period of 10 ms.
- No test bounds the time that a step takes, and the guest takes its
  windows and spin limits from the platform parameters.

## Open obligations

| Obligation | Kind | Verified state | Carrier | Stage | Test | Lines |
| --- | --- | --- | --- | --- | --- | --- |
| `kernel/arch/src/boot.S` | `assembly` | Neither | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | 145 |
| `kernel/arch/src/exception.S` | `assembly` | Neither | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | 145 |
| `kernel/arch/src/exception.S#frame` | `register-state` | Neither | The proof of the register state that exception entry and return save, restore and clear | `0.2` | `frame-records-interrupted-sp` | - |
| `kernel/arch/src/exception.S#save-general` | `register-state` | Neither | The proof of the register state that exception entry and return save, restore and clear | `0.2` | `entry-saves-general-registers` | - |
| `kernel/arch/src/exception.S#save-system` | `register-state` | Neither | The proof of the register state that exception entry and return save, restore and clear | `0.2` | `frame-records-system-registers` | - |
| `kernel/arch/src/exception.S#mask` | `register-state` | Neither | The proof of the register state that exception entry and return save, restore and clear | `0.2` | `dispatch-masks-daif` | - |
| `kernel/arch/src/exception.S#restore-elr-spsr` | `register-state` | Neither | The proof of the register state that exception entry and return save, restore and clear | `0.2` | `return-restores-elr-and-pstate` | - |
| `kernel/arch/src/exception.S#clear-and-load` | `register-state` | Neither | The proof of the register state that exception entry and return save, restore and clear | `0.2` | `irq-preserves-registers` | - |
| `kernel/arch/src/exception.S#release` | `register-state` | Neither | The proof of the register state that exception entry and return save, restore and clear | `0.2` | `return-restores-sp` | - |
| `kernel/arch/src/exception.S#no-fp-state` | `register-state` | Neither | The proof of the register state that exception entry and return save, restore and clear | `0.2` | `el1-fp-trap`; `context-switch`: `exception 1` | - |
| `kernel/arch/src/exception.rs` | `code` | Neither | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | - |
| `kernel/arch/src/gic.rs` | `code` | Neither | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | - |
| `kernel/arch/src/gic.rs#Gic::new` | `unsafe` | Neither (its caller vouches for the register frames of a GICv2 and their use by one CPU) | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | - |
| `kernel/arch/src/gic.rs#read` | `mmio` | Neither (reads a GICv2 register) | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | - |
| `kernel/arch/src/gic.rs#write` | `mmio` | Neither (writes a GICv2 register) | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | - |
| `kernel/arch/src/gic.rs#barrier` | `unsafe` | Neither (executes `DSB SY` and `ISB`) | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | - |
| `kernel/arch/src/timer.rs` | `code` | Neither | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | - |
| `kernel/arch/src/timer.rs#stop_virtual` | `unsafe` | Neither (writes `CNTV_CTL_EL0`) | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | - |
| `kernel/arch/src/timer.rs#arm_virtual` | `unsafe` | Neither (writes `CNTV_CVAL_EL0` and `CNTV_CTL_EL0`) | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | - |
| `kernel/arch/src/timer.rs#stop_physical` | `unsafe` | Neither (writes `CNTP_CTL_EL0`) | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | - |
| `kernel/arch/src/timer.rs#arm_physical` | `unsafe` | Neither (writes `CNTP_CVAL_EL0` and `CNTP_CTL_EL0`) | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | - |
| `kernel/arch/src/cpu.rs` | `code` | Neither | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | - |
| `kernel/arch/src/cpu.rs#exception_level` | `unsafe` | Neither (reads `CurrentEL`) | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | - |
| `kernel/arch/src/cpu.rs#main_id` | `unsafe` | Neither (reads `MIDR_EL1`) | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | - |
| `kernel/arch/src/cpu.rs#revision_id` | `unsafe` | Neither (reads `REVIDR_EL1`) | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | - |
| `kernel/arch/src/cpu.rs#system_control` | `unsafe` | Neither (reads `SCTLR_EL1`) | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | - |
| `kernel/arch/src/cpu.rs#counter_frequency` | `unsafe` | Neither (reads `CNTFRQ_EL0`) | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | - |
| `kernel/arch/src/cpu.rs#virtual_counter` | `unsafe` | Neither (reads `CNTVCT_EL0`) | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | - |
| `kernel/arch/src/cpu.rs#physical_counter` | `unsafe` | Neither (reads `CNTPCT_EL0`) | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | - |
| `kernel/arch/src/cpu.rs#cpacr` | `unsafe` | Neither (reads `CPACR_EL1`) | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | - |
| `kernel/arch/src/cpu.rs#interrupt_status` | `unsafe` | Neither (reads `ISR_EL1`) | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | - |
| `kernel/arch/src/cpu.rs#wait_for_interrupt` | `unsafe` | Neither (waits with `WFI`) | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | - |
| `kernel/arch/src/cpu.rs#halt` | `unsafe` | Neither (writes `DAIF`, waits with `WFE`) | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | - |
| `kernel/arch/src/cache.rs` | `code` | Neither | The proof of the cache and TLB maintenance primitives and of the cache maintenance ranges | `0.2` | - | - |
| `kernel/arch/src/cache.rs#ctr` | `unsafe` | Neither (reads `CTR_EL0`) | The proof of the cache and TLB maintenance primitives and of the cache maintenance ranges | `0.2` | - | - |
| `kernel/arch/src/cache.rs#clean_code_to_pou` | `unsafe` | Neither (cleans the data cache lines of a range to the point of unification) | The proof of the cache and TLB maintenance primitives and of the cache maintenance ranges | `0.2` | - | - |
| `kernel/arch/src/cache.rs#invalidate_to_poc` | `unsafe` | Neither (invalidates the data cache lines of a range and the instruction caches of the executing CPU) | The proof of the cache and TLB maintenance primitives and of the cache maintenance ranges | `0.2` | - | - |
| `kernel/arch/src/cache.rs#invalidate_handoff_image` | `unsafe` | Neither (invalidates the data cache lines of the image that firmware handed over and the instruction caches of the executing CPU) | The proof of the cache and TLB maintenance primitives and of the cache maintenance ranges | `0.2` | - | - |
| `kernel/arch/src/cache.rs#invalidate_tlb_page` | `unsafe` | Neither (invalidates the TLB entries of one page) | The proof of the cache and TLB maintenance primitives and of the cache maintenance ranges | `0.2` | - | - |
| `kernel/arch/src/cache.rs#invalidate_code_to_pou` | `unsafe` | Neither (invalidates the instruction cache lines of a range) | The proof of the cache and TLB maintenance primitives and of the cache maintenance ranges | `0.2` | - | - |
| `kernel/arch/src/cache_range.rs` | `code` | Neither | The proof of the cache and TLB maintenance primitives and of the cache maintenance ranges | `0.2` | - | - |
| `kernel/arch/src/console.rs` | `code` | Neither | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | - |
| `kernel/arch/src/console` | `code` | Neither | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | - |
| `kernel/arch/src/fault.rs` | `code` | Neither | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | - |
| `kernel/boards/pi5/src` | `code` | Neither | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | - |
| `kernel/boards/pi5/src/handover.rs#wire` | `unsafe` | Writes the translation tables that the page-table logic describes: calls the closure of its caller for the devices of the image, forms the only references to the two kernel table sets of the image and the handles of their pools, once, before the MMU is on, executes the plans of both sets, invalidates the image in the caches and turns the MMU on with the caches on | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | - |
| `kernel/boards/pi5/src/handover.rs#device_tree` | `unsafe` | Neither (forms the byte slice of the tree at the address that the firmware passes in `x0`, first of its 40-byte header and then of `totalsize` bytes) | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | - |
| `kernel/boards/pi5/src/interrupts.rs#GIC` | `unsafe` | Neither (names the GIC-400 of the Raspberry Pi 5 through `Gic::new`) | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | - |
| `kernel/boards/pi5/src/interrupts.rs#unmask_until` | `unsafe` | Neither (writes `DAIF`, unmasking IRQs and masking them again) | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | - |
| `kernel/boards/pi5/src/uart10.rs#read` | `mmio` | Neither (reads a UART10 register) | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | - |
| `kernel/boards/pi5/src/uart10.rs#write` | `mmio` | Neither (writes a UART10 register) | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | - |
| `kernel/boards/pi5/src/uart10.rs#init` | `unsafe` | Neither (executes `DSB SY` and `ISB`) | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | - |
| `kernel/boards/pi5/src/self_check.rs#memory_attributes` | `unsafe` | Neither (reads `MAIR_EL1`) | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | - |
| `kernel/boards/pi5/src/self_check.rs#translation_control` | `unsafe` | Neither (reads `TCR_EL1`) | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | - |
| `kernel/boards/pi5/src/self_check.rs#translate` | `unsafe` | Neither (executes `AT S1E1R` and reads `PAR_EL1`) | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | - |
| `kernel/boards/pi5/src/main.rs#image::initialize` | `unsafe` | Neither (reads two words of the image and writes a third) | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | - |
| `kernel/boards/pi5/src/main.rs#image::build_id` | `unsafe` | Neither (forms the byte slice of the build-id note of the image) | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | - |
| `kernel/boards/pi5/src/main.rs#image::hand_over` | `unsafe` | Neither (calls the hand-over once, on the boot CPU, with the `x0` of the firmware and the bring-up of the PCIe link, and vouches that no device writes the image) | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | - |
| `kernel/boards/pi5/src/main.rs#image::check_image` | `unsafe` | Neither (reads three words and the read-only pattern of the image) | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | - |
| `kernel/boards/pi5/src/main.rs#image::kernel_main` | `unsafe` | Neither (exports the unmangled symbol that the cold entry calls) | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | - |
| `kernel/boards/pi5/src/main.rs#image::exception_dispatch` | `unsafe` | Neither (exports the unmangled symbol that the vectors call) | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | - |
| `kernel/boards/qemu-virt/src` | `code` | Neither | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | - |
| `kernel/boards/qemu-virt/src/irq.rs#GIC` | `unsafe` | Neither (names the GICv2 of QEMU virt through `Gic::new`) | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | - |
| `kernel/boards/qemu-virt/src/uart.rs#read` | `mmio` | Neither (reads a PL011 register) | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | - |
| `kernel/boards/qemu-virt/src/uart.rs#write` | `mmio` | Neither (writes a PL011 register) | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | - |
| `kernel/boards/qemu-virt/src/main.rs#image::initialize` | `unsafe` | Neither (reads two words of the image) | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | - |
| `kernel/boards/qemu-virt/src/main.rs#image::kernel_main` | `unsafe` | Neither (exports the unmangled symbol that the cold entry calls) | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | - |
| `kernel/boards/qemu-virt/src/main.rs#image::exception_dispatch` | `unsafe` | Neither (exports the unmangled symbol that the vectors call) | The proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites | `0.2` | - | - |

## Legacy test vectors

The component has no specification, so it freezes no test vectors. The
prototype tests that the console and the cache-line walks took over are
host tests of their code, with their expected values, and the porting
records of the [console](../../../porting/console.md) and of
[cache_range](../../../porting/cache_range.md) list them.

## References

- Arm Limited, *Arm Architecture Reference Manual for A-profile
  architecture*, DDI 0487, version M.d, 2026,
  <https://documentation-service.arm.com/static/6abbec2a6db85c5e6614a4a1>:
  `CurrentEL`, `MIDR_EL1`, `REVIDR_EL1`, `SCTLR_EL1`, `CPACR_EL1`,
  `CNTFRQ_EL0`, `CNTVCT_EL0`, `CNTPCT_EL0`, `DAIF` and `WFE`; the exception
  entry and return, the vector table and `VBAR_EL1`; `ESR_EL1` with the
  exception classes `0x07`, `0x2f` and `0x3c`, `ELR_EL1`, `SPSR_EL1` and
  `FAR_EL1`; for the cold entry at EL2 and the test image that enters at
  EL2, `SCTLR_EL2`, `HCR_EL2` with RW, E2H, TGE, AMO and VSE, `VSESR_EL2`,
  `VTTBR_EL2`, `MDCR_EL2` with `PMCR_EL0`, `VPIDR_EL2`, `VMPIDR_EL2`,
  `CPTR_EL2`, `HSTR_EL2`, `CNTHCTL_EL2`, `CNTVOFF_EL2`, `CNTHP_CTL_EL2`,
  `MDSCR_EL1`, `CNTKCTL_EL1`, `TLBI VMALLS12E1`, `ELR_EL2`, `SPSR_EL2` and
  the return to EL1; the generic timer, `CNTV_CTL_EL0`, `CNTV_CVAL_EL0`,
  `CNTP_CTL_EL0` and `CNTP_CVAL_EL0`, `ISR_EL1` and `WFI`; the cache and TLB
  maintenance: `CTR_EL0`, `DC CVAU`, `DC IVAC`, `IC IVAU`, `IC IALLU`,
  `TLBI VAAE1IS`, `DSB` and `ISB`, the points of unification and of
  coherency and the scope of the maintenance instructions, the publication
  of code with Non-cacheable memory and the concurrent modification of
  instructions, the TLB maintenance and the attributes of memory with the
  MMU off; and, for the images that turn the MMU on, the VMSAv8-64
  descriptors of the 4 KiB granule, `MAIR_EL1`, `TCR_EL1`, `TTBR0_EL1`,
  `SCTLR_EL1` and `TLBI VMALLE1`.
- Arm Limited, *Learn the architecture - AArch64 memory management Guide*,
  version 1.4, document 101811_0104_01_en, 2024,
  <https://documentation-service.arm.com/static/670e4dc89fbc7343d3e4cee1>:
  chapter 8, the maintenance of the TLB.
- Arm Limited, *ARM Generic Interrupt Controller Architecture
  Specification, GIC architecture version 2.0*, IHI 0048B.b, 2013,
  <https://documentation-service.arm.com/static/5f8ff196f86e16515cdbf969>:
  the distributor
  and CPU interface registers, `GICD_TYPER` and the active state, the
  interrupt groups with and without the Security Extensions and the
  Non-secure view of the registers, the acknowledgement, the special
  interrupt IDs and the end of interrupt.
- Arm Limited, *Arm Cortex-A76 Core Technical Reference Manual*, revision
  r4p1, document 100798_0401_00_en, 2020,
  <https://documentation-service.arm.com/static/5f562083235b3560a01e03bc>:
  the implementer and part number in `MIDR_EL1`, `REVIDR_EL1`, the RES1
  bits and SPAN of `SCTLR_EL1` and the number of event counters in
  `PMCR_EL0`.
- Arm Limited, *PrimeCell UART (PL011) Technical Reference Manual*, revision
  r1p5, DDI 0183G, 2007,
  <https://documentation-service.arm.com/static/5e8e36c2fd977155116a90b5>:
  the registers, flags and divisors.
- The QEMU Project, *'virt' generic virtual platform*,
  <https://www.qemu.org/docs/master/system/arm/virt.html>: the machine, its
  options and its RAM.
- The QEMU Project, QEMU 8.2.2, `hw/arm/virt.c` and `include/hw/arm/bsa.h`,
  <https://gitlab.com/qemu-project/qemu/-/blob/v8.2.2/hw/arm/virt.c>: the
  addresses of the PL011 and the GICv2 and the interrupts of the timers.
