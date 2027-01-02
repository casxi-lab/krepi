<picture>
  <source media="(prefers-color-scheme: dark)" srcset=".github/assets/logo-dark.svg">
  <img alt="krepi" src=".github/assets/logo.svg" height="64">
</picture>

# krepi

[![check](https://github.com/casxi-lab/krepi/actions/workflows/check.yml/badge.svg?branch=main)](https://github.com/casxi-lab/krepi/actions/workflows/check.yml?query=branch%3Amain)
[![formal](https://github.com/casxi-lab/krepi/actions/workflows/formal.yml/badge.svg?branch=main)](https://github.com/casxi-lab/krepi/actions/workflows/formal.yml?query=branch%3Amain)

krepi is a microkernel for AArch64, written in Rust, whose kernel code is
being proved, component by component, to refine independent specifications
in Lean 4. The name comes from κρηπίς, the stepped platform that a temple
stands on.

In krepi's design, the kernel runs at EL1 and keeps only what needs
privilege: memory protection, scheduling, communication between processes
and interrupt delivery. Ordinary drivers, file systems, program loading and
system policy are to run as processes at EL0, each in its own address
space, with only the capabilities that the system grants them.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset=".github/assets/architecture-dark.svg">
  <img alt="The layers of krepi. At EL0, planned: the root, the system services, the device drivers and the applications, which reach the kernel through system calls, IPC, notifications and shared pages, all authorized. At EL1, the kernel: the provable core, whose items are each to refine a Lean specification (the refinement of fdt, page_tables, objects, context, ledger, capabilities, ipc, waits and vm proved under the premises of their proof paths, that of ipc also under assumptions on waits and scheduler; the decoding of dispatch with a proved specification and code, tested on the host and not proved; loader with a proved specification and code, tested on the host and not proved; scheduler with code tested on the host and on QEMU virt and no specification yet; creation with a proved specification and code, tested and not proved; the kernel root with code, tested, and no specification; lifecycle with a proved specification and code of six of its ten entries, tested on the host and not proved), returns write plans to the architecture crate, which carries them out on the hardware; the board crates pass board values to the core. The architecture and board code, with its assembly, unsafe and MMIO, is tested and listed as open obligations. Below: the Raspberry Pi 5 and QEMU virt." src=".github/assets/architecture.svg" width="840">
</picture>

krepi is at an early stage, and it is not a verified kernel. It boots on
QEMU virt and on a Raspberry Pi 5, and the code of nine kernel components is
proved to refine their specifications, under the premises that their proof
paths state, and for one of them, IPC, under assumptions on functions of the
waits and the scheduler that its proof does not cover. It runs programs at
EL0 only in test images on QEMU virt, and no user programs yet; see
[status](#status).

## How krepi is verified

<picture>
  <source media="(prefers-color-scheme: dark)" srcset=".github/assets/verification-dark.svg">
  <img alt="How krepi is verified. From the documents: the requirements and contract of a component; the Lean specification with its properties and tests, written from them and never from the code; and the statements of the theorems. The specification and the statements are on the statement side, whose changes need an approved hash. From the code: the production Rust, implemented against the contract, which the pinned Charon turns into LLBC and the pinned, patched Aeneas into generated Lean definitions. The refinement proofs, outside the statement hash and checked by the gate, show that the definitions of each target refine its specification. The proof gate in CI runs tool qualification, extraction, the Lean build, the axiom allowlist, leanchecker replay, the comparator, the rejection of mutants and the statement guard." src=".github/assets/verification.svg" width="840">
</picture>

**Proofs about the code that runs.** Charon reads the kernel's production
Rust, Aeneas translates it into Lean definitions, and handwritten Lean
proofs show that those definitions refine a specification. No hand-written
model of the code stands in between: a proof covers the source that is
compiled into the image, with its machine integers, error paths and
failure behaviour. A theorem says nothing beyond its statement, and what a
proof still assumes is listed with it
([formal verification](docs/formal-verification.md)).

**Specifications come first.** A kernel component starts as requirements
and a contract below [subject domains](docs/domains/README.md). Its Lean
specification is written from those documents, never from the code, and it
is executable: it has tests of its own, and once the code exists, the
frozen test vectors of the component run through both the specification
and the Rust host tests, as they do today for the device tree and the page
tables. The Rust, whether new or ported, follows the contract, and its
refinement of the specification is proved afterwards.

**A proof gate that tests its own tools and proofs.** The proofs are
checked in CI, and the results are required checks on `main`.

- The proof tools are pinned by commit or SHA-256, with Aeneas and Charon
  built from source, and installed in a container image that is pinned by
  its digest.
- A qualification crate holds the code shapes that the proof targets use,
  with what the pinned tools are expected to do with each, so a change in
  how a tool translates them fails the gate.
- Each proof target registers mutants, small edits of its source that its
  proofs must reject; if its proofs still hold for one of them, the gate
  fails.
- Only allowlisted axioms are accepted, `leanchecker` replays every
  module, and a comparator checks each proved theorem against its
  registered statement.
- Once a week the whole gate runs again from scratch on `main`, and a
  canary runs it with the head of Aeneas to see what an upgrade would
  break.

**Kernel code shaped for proof.** The provable core follows a
[provable Rust subset](docs/conventions/provable-subset.md). An entry
checks a request completely before it changes any state, allocates nothing
at run time and does a bounded amount of work, and objects refer to each
other through flat relations. The core does not touch hardware: it
returns [write plans](#write-plans) for the architecture crate to carry
out. The core names no board either. What differs between boards reaches
it as values, and its specifications and proofs hold for every value.

### Write plans

The core never touches the hardware, so that all of it stays in the
sequential Rust that Aeneas translates. An entry that changes the
translation tables checks the whole request first and then returns a
write plan: the ordered steps of the change. The architecture crate
executes the steps in order, and no step fails
([write plans and publication](docs/domains/memory/page-tables/contract.md#write-plans-and-publication)).

<picture>
  <source media="(prefers-color-scheme: dark)" srcset=".github/assets/write-plans-dark.svg">
  <img alt="A write plan. An entry of the core, Tables::map_page, checks the request and returns the plan of the change: with one new level 3 table, Zero(t3), Store(t3, ...), Fence, Store(t2, ...) and Sync, so that the new table is written and fenced before it is linked and the plan ends with Sync. Under the premises of the proof path, the entry is proved to return the plan of its specification for every input. The architecture crate's mmu::apply executes the steps in order on the translation tables and the TLBs; it is tested and listed as open obligations, and the hardware model is assumed." src=".github/assets/write-plans.svg" width="840">
</picture>

The refinement proofs of the page tables therefore cover the plans as
well: under the premises of their proof path, an entry returns, for every
input, the plan of its specification, ordering rules included, such as
writing and fencing a new table before linking it and ending the plan with
`Sync`. The execution is not proved yet: `krepi_arch::mmu::apply` and the
`unsafe` code that stores, zeroes and synchronizes are listed as open
obligations and tested on QEMU and on the Pi 5, where the boot maps of
`kernel_map` and `direct_map` give plans of the same shape. How the MMU
walks the tables and how the TLBs hold them belong to the hardware model,
which stays an assumption
([trusted boundary](docs/formal-verification.md#trusted-boundary)).
`map_page` itself is called by the module `creation`, for the pages of the
first process and of a child, and by the operations of the module `vm`, for
those of private memory; both return its write plans in the same way.

## Hardware

The Raspberry Pi 5 (BCM2712, four Cortex-A76 cores) is the target board,
and QEMU virt with a Cortex-A76 is where generic mechanisms are tried
first. A result on QEMU is never taken for a result on the Pi 5. A
hardware-in-the-loop bench boots the images that CI built on a real Pi 5:
it switches the board's power and captures the serial console from power-on
([board runs](docs/conventions/testing.md#board-runs)). Only CI runs and
bench runs count as evidence; local runs are for development. CI runs are
public, while the bench receipts are kept privately and cited by their
SHA-256. Each board has one image that serves every function, and the
kernel's data structures are designed for several CPUs, such as the four
cores of the Pi 5, although the kernel runs on one for now.

## Status

What boots today:

- **QEMU virt.** The default image starts at EL1, reads the device tree,
  builds the boot memory map and the kernel page tables, turns the MMU on,
  builds the capability tables and the object table and echoes its serial
  input. On every pull request, CI boots it together with test images that
  exercise exceptions, cache and TLB maintenance, the kernel memory, the
  object table and the capabilities of a process.
- **Raspberry Pi 5.** The default image, entered by the firmware at EL2,
  drops to EL1, reads the device tree that the firmware hands over, turns
  the MMU and the caches on, takes a timer interrupt, builds the capability
  tables and the object table and echoes its serial input on UART10.
- **EL0 on QEMU virt.** Test images run processes of a test harness at
  EL0, each in an address space of its own, through the kernel's entry
  from EL0 and return to it. The programs of four of them make the twenty-six
  system
  calls that exist: on capabilities, `yield`, `sleep`, those with which one
  creates endpoints, notifications and a child process from an image of its boot
  bundle, those with which one calls, receives, replies, signals and waits, and
  those with which one manages its private memory.
- **Not yet.** There is no resident root and no service, so no user program runs.

Where each component stands:

| Component | Scope | Status |
| --- | --- | --- |
| Device tree (`fdt`) | Bounded parsing of the device tree that the firmware hands over | The code refines its specification under the premises of its [proof path](docs/domains/boot-platform/fdt/proof.md) |
| Page tables (`page_tables`) | The translation tables, the kernel mappings, the direct map and the page ownership table | The code refines its specification under the premises of its [proof path](docs/domains/memory/page-tables/proof.md), among them a boot memory map that the `fdt` entries built; a few functions are open obligations |
| Object table (`objects`) | Kernel objects, generations, quotas and write-set transactions | The code refines its specification under the premises of its [proof path](docs/domains/objects-capabilities/objects/proof.md) |
| Saved user context (`context`) | A thread's saved user context and its validation before each return to EL0 | The code refines its specification under the premises of its [proof path](docs/domains/boot-platform/context/proof.md) |
| Budget ledger (`ledger`) | The accounting of scheduling budgets | The code refines its specification under the premises of its [proof path](docs/domains/scheduling/budget-ledger/proof.md) |
| Scheduler (`scheduler`) | The run queues of a CPU, the choice of the next thread and the end of its dispatch | Requirements and contract written; code written and tested on the host and on QEMU virt, no specification yet |
| Capabilities (`capabilities`) | The capability table of each process: lookup, derivation, revocation and transfer | The code refines its specification under the premises of its [proof path](docs/domains/objects-capabilities/capabilities/proof.md) |
| Boot, architecture and board code | Cold entry, exception vectors, caches and TLBs, the MMU, drivers | Tested on QEMU and on the Pi 5; not proved |
| Address spaces (`address_space`) | ASIDs, the table pool, the boot bundle and the root plan, the entry from EL0 and the return to it | Tested on the host and on QEMU virt; not proved |
| IPC (`ipc`) | Endpoints, calls, receives and one-shot replies, the transfer of a capability with a message and the loan of a budget | The code refines its specification under the premises of its [proof path](docs/domains/ipc-waits/ipc/proof.md) and under assumptions on five functions of the waits, which the proof of the waits covers on its own copy of the definitions, with a check that both state the same, and on three of the scheduler, which no theorem proves; three theorems, under all eight assumptions, follow budgets, the outcome of a wait and a revocation over a whole transaction. Tested on the host and, through its three system calls, between two processes on QEMU virt; the system call that creates an endpoint reaches it too |
| Waits (`waits`) | What a blocked thread waits for: calls and receives, notifications, deadlines and wait sets | The code refines its specification under the premises of its [proof path](docs/domains/ipc-waits/waits/proof.md); the constructors of its state and the function that gives the endpoint of a source are open obligations. Tested on the host and, through its six system calls, `sleep` among them, on QEMU virt |
| System-call dispatch (`dispatch`) | The decoding of a system call with the checks of its version, number and registers, and the composition of each entry from EL0 | Specification of the decoding and its properties proved, none yet of the entries that compose; code of the decoding, of twenty-six operations, of the composition of an entry and of the round trip of plans, tested on the host, with test images for QEMU virt, and not proved |
| Loader validation (`loader`) | The kernel's validation of a program image that the EL0 loader loaded | Specification and its properties proved; code tested on the host and on QEMU virt, not proved |
| Process creation (`creation`) | The boot of the first process, the root, and the creation of objects and of child processes by a program | Specification and its properties proved; code of the boot of the root and of every creation, tested on the host and on QEMU virt, and not proved |
| Virtual memory (`vm`) | The private memory of a process: the regions of its VM window, the page pool and the limits of commits | The code refines its specification under the premises of its [proof path](docs/domains/memory/vm/proof.md); eight functions that no entry reaches, among them the reads of the configuration, are open obligations, and so is the execution of its plans. The five operations with their system calls, and the page pool, from which a child takes its pages, tested on the host and on QEMU virt |
| Process lifecycle (`lifecycle`) | The exit, the faults and the kill of a process, and the release of what it holds | Specification and its properties proved; code of six of its ten entries, tested on the host, and not proved; no system call reaches the exit, the query or the watch of a process yet, and a user fault still halts the system |
| Kernel root (`KernelRoot`) | The state that the entries of the core share | Written, with the state of the components that have code, and tested; not proved |

All code outside the nine proved targets is unverified. Each privileged
site that no proof covers yet, such as `unsafe` code, assembly, MMIO and
register state, is listed as an open obligation in
[`verification/open.json`](verification/open.json) with the proof that is
to close it. The tag `v0.1.0-dev.3` marks the latest checkpoint; its notes
(`git show v0.1.0-dev.3`) list what was proved then and the CI runs that
show it.

The serial output of the QEMU virt default image in CI, at commit
`77b1360`; the last line echoes the line that the test sends:

```text
CASXI_CPU model=cortex-a76 midr=0x00000000414fd0b1
CASXI_BOOT kernel=krepi board=qemu-virt el=1
CASXI_READY
casxi-sim-check
```

In a later run of the QEMU boot suite, the test image of the object table
reports where it placed each pool of kernel objects and the capability
tables, then checks both and uses the capabilities of one process:

```text
CASXI_TEST image=object-table
CASXI_ALLOCATION name=processes pages=4 start=0x0000000040100000 end=0x0000000040104000
CASXI_ALLOCATION name=threads pages=4 start=0x0000000040104000 end=0x0000000040108000
CASXI_ALLOCATION name=endpoints pages=4 start=0x0000000040108000 end=0x000000004010c000
CASXI_ALLOCATION name=notifications pages=4 start=0x000000004010c000 end=0x0000000040110000
CASXI_ALLOCATION name=device-grants pages=1 start=0x0000000040110000 end=0x0000000040111000
CASXI_ALLOCATION name=capability-tables pages=2944 start=0x00000000402ae000 end=0x0000000040e2e000
CASXI_ALLOCATION name=region-tables pages=64 start=0x0000000040111000 end=0x0000000040151000
CASXI_ALLOCATION name=write-sets pages=12 start=0x0000000040151000 end=0x000000004015d000
CASXI_CHECK name=capability-tables failures=0x0000000000000000
CASXI_CHECK name=object-table failures=0x0000000000000000
CASXI_CHECK name=first-capability failures=0x0000000000000000
CASXI_CHECK name=forged-handle failures=0x0000000000000000
CASXI_CHECK name=out-of-range-handle failures=0x0000000000000000
CASXI_CHECK name=stale-handle failures=0x0000000000000000
CASXI_CHECK name=revocation-steps failures=0x0000000000000000
CASXI_CHECK name=revocation-order failures=0x0000000000000000
CASXI_CHECK name=revocation-end failures=0x0000000000000000
CASXI_CHECK name=stack-depth failures=0x0000000000000000
CASXI_RESUMED
```

Much of the boot, board and tooling code, and the code of the `fdt` and
`page_tables` modules, is ported from an earlier prototype that is not
public. Each ported module has a porting record
([porting](docs/conventions/porting.md)) and is tested, and proved where
required, again here.

## Getting started

The Rust toolchain is pinned in [`rust-toolchain.toml`](rust-toolchain.toml),
and [`toolchains.toml`](toolchains.toml) gives the exact versions of clang,
lld and QEMU that the checks expect on macOS (arm64) and on Linux
(aarch64). From the repository root:

```sh
cargo xtask check --skip-formal   # the host checks, without the formal step
cargo xtask formal check          # kernel functions against proof targets and open obligations
cargo xtask qemu-boot             # build the kernel images and boot them on QEMU virt
```

CI runs the host checks, with the formal step, and the QEMU suites on every
pull request to `main`; on a development machine they serve to reproduce a
failure ([contributing](CONTRIBUTING.md#tooling)). Without `--skip-formal`,
`cargo xtask check` also runs the formal step, which needs a
`linux-aarch64` host with Docker and the pinned proof-tool image and fails
elsewhere ([testing](docs/conventions/testing.md#entry-points)).

To build the QEMU virt default image and boot it once, recording its
serial output below `artifacts/`:

```sh
cd kernel
cargo build --locked --release --target aarch64-unknown-none-softfloat -p krepi-qemu-virt --bin krepi-qemu-virt
cd ..
cargo xtask qemu --timeout 5 kernel/target/aarch64-unknown-none-softfloat/release/krepi-qemu-virt
```

`cargo xtask image --output-dir <dir>` writes the Raspberry Pi 5 default
image, among others; [Raspberry Pi 5](docs/boards/pi5.md) describes how
the firmware loads it. How the proof gate runs, locally and in CI, is in
[formal verification](docs/formal-verification.md#gate-run).

## Repository layout

| Path | Contents |
| --- | --- |
| [`kernel/`](kernel/) | The kernel workspace: the provable core `krepi-kernel` in `src/`, the AArch64 crate in `arch/`, the QEMU virt and Raspberry Pi 5 board crates in `boards/`, the ABI crate in `abi/`, and compile-fail tests |
| [`user/`](user/) | The user-space workspace; its SDK crate re-exports the ABI crate and defines no interface of its own yet |
| [`verification/`](verification/) | The Lean project: the specifications in `Krepi/Spec`, their properties in `Krepi/SpecProperties`, the statements of the theorems in `Krepi/Statements`, the proofs in `Krepi/Proofs`, the tests of the specifications in `Krepi/SpecTests` and the qualification of the tools; the registries of proof targets, open obligations, axioms and trusted items; the manifest of the proof tools |
| [`xtask/`](xtask/) | `cargo xtask`: the repository checks, the image builds, the QEMU runner and suites, and the proof gate |
| [`tools/`](tools/) | Host tooling for tests: an ELF reader, the serial transport and capture, the QEMU runner and the parsers of serial records |
| [`hil/`](hil/) | The regression list of the hardware-in-the-loop bench and the registry of firmware and bench configurations |
| [`docs/`](docs/) | Architecture, security model, verification, subject domains and conventions |

## Where krepi is going

krepi is to run applications for mathematics, science and programming as
ordinary processes: a computer algebra system, graphing, compound
documents, Python programming and local Lean proof checking. Further out are
the full Rust `std`, C and C++ standard libraries, POSIX, Linux binary compatibility, CPython with
native extensions, Lean and Lake on the device, and parallel execution on
all four cores with the controls staying responsive under full load. The
kernel stays `no_std`; compatibility layers and frameworks are user-space
services and libraries. [Subject domains](docs/domains/README.md) give the
whole target scope.

The first release, 0.1.0, is planned to:

- boot on QEMU virt and on the Raspberry Pi 5 straight into a resident root
  process, without waiting for serial input;
- run the file, block, stream and UART services as separate EL0 processes;
- run the calculator of the CAS library, built from a pinned commit, as a
  job over the serial console, with a budget, cancellation, forced stop
  and reclamation of its resources, and with the same output bytes on a
  development host, on QEMU and on the Pi 5;
- run small Rust `std`, C and C++ programs built with the krepi SDK;
- ship a default image without diagnostic commands or fault probes;
- check in CI the proofs of the kernel object core, capabilities, IPC and
  waits, system-call dispatch and loader validation, and publish a
  declaration of what is proved and which items are trusted.

None of this works yet. Beyond the first release, the aim of the
verification is a reproducible argument of functional correctness and
security for a declared configuration of the privileged kernel, covering
the Rust code, the necessary assembly, concurrency and the delivered
binary. The [proof layers](docs/formal-verification.md#proof-layers) say
what each layer proves and what it does not.

## Documentation

| Topic | Documents |
| --- | --- |
| Design | [Architecture](docs/architecture.md) and [security model](docs/security.md), both the target design; [subject domains](docs/domains/README.md), [feature index](docs/features/README.md), [Raspberry Pi 5](docs/boards/pi5.md) |
| Verification | [Formal verification](docs/formal-verification.md), [provable Rust subset](docs/conventions/provable-subset.md), [formal upgrade](docs/formal-upgrade.md) |
| Working on krepi | [Contributing](CONTRIBUTING.md), [testing](docs/conventions/testing.md), [porting](docs/conventions/porting.md), [SMP design rules](docs/conventions/smp.md), [documentation conventions](docs/conventions/documentation.md) |

## Related repositories

| Repository | Role |
| --- | --- |
| [casxi-lab/kalyx](https://github.com/casxi-lab/kalyx) | The CAS library, which is to run on krepi as an ordinary user program |
| [casxi-lab/kosmo](https://github.com/casxi-lab/kosmo) | The desktop environment of krepi and the GUI framework for its desktop applications |
| [casxi-lab/kyto](https://github.com/casxi-lab/kyto) | The device hardware and the hardware-in-the-loop bench tool |

## License

krepi is released under the [MIT License](LICENSE). Copyright (c) 2026 The
casξ Authors; see [AUTHORS](AUTHORS).
