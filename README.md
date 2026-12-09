<picture>
  <source media="(prefers-color-scheme: dark)" srcset=".github/assets/logo-dark.svg">
  <img alt="krepi" src=".github/assets/logo.svg" height="64">
</picture>

# krepi

[![check](https://github.com/casxi-lab/krepi/actions/workflows/check.yml/badge.svg?branch=main)](https://github.com/casxi-lab/krepi/actions/workflows/check.yml?query=branch%3Amain)
[![formal](https://github.com/casxi-lab/krepi/actions/workflows/formal.yml/badge.svg?branch=main)](https://github.com/casxi-lab/krepi/actions/workflows/formal.yml?query=branch%3Amain)

krepi is a microkernel for AArch64, written in Rust, whose kernel code is
being proved correct in Lean 4 against independent specifications. It is
the operating system of casξ, a portable workstation for mathematics,
science and programming. The name comes from κρηπίς, the stepped platform
that a temple stands on.

The kernel runs at EL1 and keeps only what needs privilege: memory
protection, scheduling, communication between processes and interrupt
delivery. Drivers, file systems, program loading and system policy run as
ordinary processes at EL0, each in its own address space, with only the
capabilities that the system grants them.

krepi is at an early stage. It boots on QEMU virt and on a Raspberry Pi 5,
and the code of two kernel components is proved to refine its
specification. It does not run user programs yet; see [status](#status).

## What makes krepi different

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
is executable: it has tests of its own, and frozen test vectors run through
both the specification and the Rust host tests. The Rust is written
against the contract, and its refinement of the specification is proved
afterwards.

**A proof gate that tries to break itself.** The proofs are checked in CI,
and the results are required checks on `main`.

- The proof tools are built from pinned sources into a container image
  that is pinned by its digest.
- A qualification crate records what the pinned tools do with each code
  shape that the kernel uses, so a change in how a tool translates is seen.
- A proof target registers source mutants of its code, which its proofs
  must reject: a proof that still holds for wrong code fails the gate.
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
other through flat relations. The core does not touch hardware: an entry
that changes the page tables returns a write plan, which the architecture
crate carries out. The core names no board either. What differs between
boards reaches it as values, and its specifications and proofs hold for
every value.

**Built for the real board.** The Raspberry Pi 5 is the target board, and
QEMU virt is where generic mechanisms are tried first. A result on QEMU is
never taken for a result on the Pi 5. A hardware-in-the-loop bench boots
the images that CI built on a real Pi 5: it switches the board's power and
captures the serial console from power-on
([board runs](docs/conventions/testing.md#board-runs)). Only CI runs and
bench runs count as evidence; local runs are for development. Each board
has one image that serves every function, and the kernel's data structures
are designed for four cores although the kernel runs on one for now.

## Status

What boots today:

- **QEMU virt.** The default image starts at EL1, reads the device tree,
  builds the boot memory map and the kernel page tables, turns the MMU on,
  builds the kernel object table and echoes its serial input. On every
  pull request, CI boots it together with test images that exercise
  exceptions, cache and TLB maintenance, the kernel memory and the object
  table.
- **Raspberry Pi 5.** The default image, entered by the firmware at EL2,
  drops to EL1, reads the device tree that the firmware hands over, turns
  the MMU and the caches on, takes a timer interrupt, builds the object
  table and echoes its serial input on UART10.
- **Not yet.** There are no EL0 processes, system calls, IPC, resident
  root or services, so no user program runs.

The serial output of the QEMU virt default image in CI, at commit
`77b1360`; the last line echoes the line that the test sends:

```text
CASXI_CPU model=cortex-a76 midr=0x00000000414fd0b1
CASXI_BOOT kernel=krepi board=qemu-virt el=1
CASXI_READY
casxi-sim-check
```

In the same run, the test image of the object table reports where it placed
each pool of kernel objects, then checks the table:

```text
CASXI_TEST image=object-table
CASXI_ALLOCATION name=processes pages=4 start=0x0000000040100000 end=0x0000000040104000
CASXI_ALLOCATION name=threads pages=4 start=0x0000000040104000 end=0x0000000040108000
CASXI_ALLOCATION name=endpoints pages=4 start=0x0000000040108000 end=0x000000004010c000
CASXI_ALLOCATION name=notifications pages=4 start=0x000000004010c000 end=0x0000000040110000
CASXI_ALLOCATION name=device-grants pages=1 start=0x0000000040110000 end=0x0000000040111000
CASXI_ALLOCATION name=capability-tables pages=128 start=0x0000000040111000 end=0x0000000040191000
CASXI_ALLOCATION name=region-tables pages=64 start=0x0000000040191000 end=0x00000000401d1000
CASXI_ALLOCATION name=write-sets pages=4 start=0x00000000401d1000 end=0x00000000401d5000
CASXI_CHECK name=object-table failures=0x0000000000000000
CASXI_RESUMED
```

Where each component stands:

| Component | Scope | Status |
| --- | --- | --- |
| Device tree (`fdt`) | Bounded parsing of the device tree that the firmware hands over | The code refines its specification |
| Page tables (`page_tables`) | The kernel page tables and the direct map | The code refines its specification, except a few functions that are open obligations |
| Object table (`objects`) | Kernel objects, generations, quotas and write-set transactions | Specification and its properties proved; code with host tests; refinement not yet proved |
| Saved user context (`context`) | A thread's saved user context and its validation before each return to EL0 | Specification and its properties proved; no code yet |
| Budget ledger (`ledger`) | The accounting of scheduling budgets | Specification and its properties proved; no code yet |
| Boot, architecture and board code | Cold entry, exception vectors, caches and TLBs, the MMU, drivers | Tested on QEMU and on the Pi 5; not proved |
| Capabilities, IPC, waits, scheduling, address spaces, VM, process creation and lifecycle, system-call dispatch, loading | The rest of the kernel | Requirements and contracts written; no code yet |

Everything outside the two proved targets is unverified. Each privileged
site that no proof covers yet, such as `unsafe` code, assembly, MMIO and
register state, is listed as an open obligation in
[`verification/open.json`](verification/open.json) with the proof that is
to close it. The tag `v0.1.0-dev.1` marks the latest checkpoint; its notes
(`git show v0.1.0-dev.1`) list what was proved then and the CI runs that
show it.

Much of the boot, board and tooling code is ported from an earlier
prototype that is not public. Each ported module has a porting record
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

On a `linux-aarch64` host with Docker and the pinned proof-tool image,
`cargo xtask check` runs the formal step as well; elsewhere CI runs it
([testing](docs/conventions/testing.md#entry-points)).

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
| [`user/`](user/) | The user-space workspace; its SDK crate defines no interface yet |
| [`verification/`](verification/) | The Lean project: the specifications in `Krepi/Spec`, the statements of the theorems in `Krepi/Statements`, the proofs in `Krepi/Proofs`, the tests of the specifications in `Krepi/SpecTests` and the qualification of the tools; the registries of proof targets, open obligations, axioms and trusted items; the manifest of the proof tools |
| [`xtask/`](xtask/) | `cargo xtask`: the repository checks, the image builds, the QEMU runner and suites, and the proof gate |
| [`tools/`](tools/) | Host tooling for tests: an ELF reader, the serial transport and capture, the QEMU runner and the parsers of serial records |
| [`hil/`](hil/) | The regression list of the hardware-in-the-loop bench and the registry of firmware and bench configurations |
| [`docs/`](docs/) | Architecture, security model, verification, subject domains and conventions |

## Where krepi is going

krepi is to become the platform that the casξ applications run on: the
computer algebra system, graphing, compound documents, Python programming
and local Lean proof checking, each as ordinary processes. Further out are
Rust `std`, C and C++, POSIX, Linux binary compatibility, CPython with
native extensions, Lean and Lake on the device, and parallel execution on
all four cores with the controls staying responsive under full load. The
kernel stays `no_std`; compatibility layers and frameworks are user-space
services and libraries. [Subject domains](docs/domains/README.md) give the
whole target scope.

The first release, 0.1.0, is planned to:

- boot on QEMU virt and on the Raspberry Pi 5 straight into a resident root
  process;
- run the file, block, stream and UART services as separate EL0 processes;
- run the casξ calculator as a job over the serial console, with the same
  output bytes on a development host, on QEMU and on the Pi 5;
- run small Rust `std`, C and C++ programs built with the krepi SDK;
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
| Design | [Architecture](docs/architecture.md), [security model](docs/security.md), [subject domains](docs/domains/README.md), [feature index](docs/features/README.md), [Raspberry Pi 5](docs/boards/pi5.md) |
| Verification | [Formal verification](docs/formal-verification.md), [provable Rust subset](docs/conventions/provable-subset.md), [formal upgrade](docs/formal-upgrade.md) |
| Working on krepi | [Contributing](CONTRIBUTING.md), [testing](docs/conventions/testing.md), [porting](docs/conventions/porting.md), [SMP design rules](docs/conventions/smp.md), [documentation conventions](docs/conventions/documentation.md) |

## Related repositories

| Repository | Role |
| --- | --- |
| [casxi-lab/kalyx](https://github.com/casxi-lab/kalyx) | The CAS library, which runs on krepi as an ordinary user program |
| [casxi-lab/kosmo](https://github.com/casxi-lab/kosmo) | The user interface and graphical shell, on top of the system services |
| [casxi-lab/kyto](https://github.com/casxi-lab/kyto) | The casξ hardware and the hardware-in-the-loop bench tool |

## License

krepi is released under the [MIT License](LICENSE). Copyright (c) 2026 The
casξ Authors; see [AUTHORS](AUTHORS).
