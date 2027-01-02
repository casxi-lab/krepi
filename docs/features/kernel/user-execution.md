---
id: krepi.kernel.user-execution
title: User execution
status: implemented
modules:
  - kernel/src/address_space.rs
  - kernel/src/address_space/asids.rs
  - kernel/src/address_space/directory.rs
  - kernel/src/address_space/pool.rs
  - kernel/arch/src/el0.rs
  - kernel/arch/src/el0.S
  - kernel/boards/qemu-virt/src/root.rs
tests:
  - kernel/src/address_space/tests.rs
  - kernel/src/address_space/tests/asids.rs
  - kernel/src/address_space/tests/classes.rs
  - kernel/src/address_space/tests/directory.rs
  - kernel/src/address_space/tests/examples.rs
  - kernel/src/address_space/tests/layout.rs
  - kernel/src/address_space/tests/plan.rs
  - kernel/src/address_space/tests/pool.rs
  - kernel/src/address_space/tests/results.rs
  - kernel/arch/src/el0.rs
  - kernel/boards/qemu-virt/src/root/tests.rs
  - kernel/boards/qemu-virt/src/object_table/tests.rs
  - user/harness/src/lib.rs
suites:
  - qemu-boot
theorems: none
---

# User execution

## Summary

User execution runs the threads of processes at EL0, each process in an
address space of its own: its lower tables, in the segment of its process
slot of a table pool that the boot carves once, and an ASID that tags its
translations, which returns to the free ASIDs only after a release plan
has invalidated it on every CPU that may hold it. Every page of a process
lies in the EL0 window `[0x4000000000, 0x8000000000)`, which the kernel's
own mappings never reach. The kernel checks the range of each user buffer
before it copies and classifies each exception that EL0 takes. For the
first process, the root, the core gives the checks of the boot-bundle
directory of the image and the plan, with a page of boot information, from
which the boot creates it.

The address spaces and the values in this document are kernel state in
EL1, owned by the kernel; no ASID, generation or table is an output to EL0.
This feature does not write tables, which the page-tables component does;
it does not keep the saved context of a thread, which the
[saved user context](context.md) feature does; and it does not create, end
or schedule processes, which the creation, lifecycle and scheduler
components compose from its entries. The module of the core holds the
values and the checks; the adapter `el0`
of the architecture crate holds the entry from EL0, the return to it and
the EL0 controls, and test images of QEMU virt boot the root at EL0 from
their boot bundles. The default images do not enter EL0 yet.

## Interface

The module `address_space` of the core crate `krepi-kernel` has no ABI
operation. Its entries are those of the component's
[contract](../../domains/memory/address-space/contract.md#entry-points):

- The constants of the EL0 layout, of the table pool, of the directory and
  of the boot information, among them `EL0_START`, `EL0_END`, `BOOT_INFO`,
  `BUNDLE_WINDOW`, `TABLES_PER_SPACE` and `SEGMENT_PAGES`.
- `asid_capacity(asid_bits, tcr_as)`, the ASID capacity from
  `ID_AA64MMFR0_EL1.ASIDBits` and `TCR_EL1.AS`; `check_processes`, which
  refuses a process capacity above it or above the 255 slots of an
  allocator with `AsidCapacity`; and
  `check_kernel_ranges`, which refuses a kernel layout that reaches the EL0
  window with `KernelLayout`.
- `TablePool::pages`, `new` and `segment`: the segment of each process slot
  in the pool, 33 pages for its 32 tables and the record of those in use.
- `Asids::new`, `choose`, `take`, `release_plan` and `release`: the ASID
  allocator, with `Exhausted`, `GenerationExhausted` and `InvalidToken`;
  `Space::new`, `join` and `ttbr0`: the record of an address space, its CPU
  record and its value of `TTBR0_EL1`.
- `check_range(address, length, lower, upper, limit)`: the range of a user
  buffer, with `TooLong` and `Address`.
- `classify(vector, esr)`: the class of an exception from EL0 and the cause
  of a user fault.
- `Directory::parse`, `entry` and `capacity_record`: the checks of the
  boot-bundle directory, each with its error; `Directory::root_plan` and
  `BootInfo::new`: the mappings and pages of the root and its boot
  information.

The boot wiring, code of the board crates, and the module `creation` of the
core, for the root and a child, call the entries that are `pub`;
`release_plan`, `release`, `check_range` and `classify` are `pub(crate)`, for
the modules of the core that compose them. Every error is one of
`AddressSpaceError`.

## Semantics

- **Checks first.** Every entry makes its checks in the order of the
  contract before any write and returns the first error; an entry that
  fails changes nothing. `choose` and `release_plan` write nothing, and
  their write phases `take` and `release` do not fail.
- **ASIDs.** An allocator holds the ASIDs 1 to its number, at most 255; ASID
  0 is the kernel's. `choose` gives the lowest free ASID whose generation is
  below $2^{64} - 1$; `take` holds it and raises its generation, so a token
  of an earlier generation names nothing. A generation never wraps: an ASID
  at the last one is not taken again before the next boot.
- **Release.** A release is a plan and its confirmation: `release_plan`
  gives the ASID with the CPUs of the record of its address space, on each
  of which the architecture crate invalidates it, and only `release` frees
  it. A plan that has not been followed by `release` keeps the ASID held.
- **User buffers.** A buffer longer than its limit is refused whatever its
  address; an empty one is accepted with no range; any other is accepted
  only when it lies in its window without wrapping.
- **Directory.** The directory is untrusted input: seven checks in a fixed
  order, each with its own error and without a fallback, bound its size,
  its entries, at most 8 root's segments that share no page, the root entry
  and at most one capacity record.
- **Bounds.** `choose` scans at most 255 slots, `Directory::parse` reads
  each entry once and compares each root's segment with at most 7 others,
  and every other entry takes a fixed number of steps. Nothing is
  allocated.

## Examples

### ex1: The lowest free ASID with a new generation

An allocator of two ASIDs gives the tokens `1:1` and `2:1`. After the
release of `1:1`, the next allocation gives ASID 1 again, as `1:2`.

### ex2: An ASID stays held until its plan is confirmed

The address space of ASID 1, which CPUs 0 and 1 have joined, gives a
release plan of ASID 1 for CPUs 0 and 1. Until `release` confirms the plan,
an allocator of one ASID gives `Exhausted`; after it, ASID 1 is free.

### ex3: The value of TTBR0_EL1

The address space of ASID 3 with its root at `0x40080000` loads
`0x0003000040080000`: the root in bits 1 to 47, `CnP` 0 and the ASID in bits
48 to 63.

### ex4: A buffer longer than its limit is refused first

A buffer of `0x2001` bytes at address 0 with a limit of `0x2000` is refused
with `TooLong`, although its address lies outside the EL0 window; a buffer
of `0x2000` bytes there is refused with `Address`. This is the rejected
input of the feature.

### ex5: A ninth root's segment is refused

A directory whose entries are nine root's segments of one page each fails
check 5 with `Segment`; the same directory with eight passes.

### ex6: A read of a guard page is a data translation fault

A read of the guard of a stack takes a Data Abort with a level 3
translation fault, `EC` `0x24` and `DFSC` `0b000111`, which `classify`
gives as the class `DataAbort` with the cause `DataTranslation`.

## Design

- **Values in layer 1.** The module refers to no other module of the core;
  it holds values and checks, and the operations that span several modules,
  the creation and the reclamation of a process and each return to EL0, are
  composed above it. It names the kinds of mappings of the root by an
  access of its own.
- **Plans instead of callbacks.** The release of an ASID gives a plan that
  the architecture crate executes, and the plan of the root gives the
  mappings that the creation component writes, so the module touches no
  register and calls no hardware action.
- **Fixed segments.** The table pool is one holder carved at boot, so a
  process creation and reclamation take and return no page and the page
  ownership table keeps its extents.
- **8-bit ASIDs.** Both boards run with `TCR_EL1.AS` 0, so the allocator of
  a boot holds at most 255 ASIDs, which bounds the scan of `choose`.
- **Several CPUs.** The allocator and the CPU records are shared state under
  their tokens; a CPU joins the record of an address space before it loads
  it and leaves it only with the release, so a plan names every CPU whose
  TLB may hold the ASID. With one CPU the executing CPU holds every token.
- **Provable shapes.** The module follows the provable Rust subset: one
  loop per function, over an array or a slice by index, a check that
  combines comparisons in the condition of an `if` or as the value of a
  function, and private fields for the types that keep an invariant.

## References

- Arm Limited, *Arm Architecture Reference Manual for A-profile
  architecture*, DDI 0487, version M.d, 2026: `TTBR0_EL1`, `TCR_EL1`,
  `ID_AA64MMFR0_EL1`, `TLBI ASIDE1` and the exception classes and fault
  status codes of `ESR_EL1`.
- Arm Limited, *Arm Cortex-A76 Core Technical Reference Manual*, revision
  r4p1, 2020: `ASIDBits` of the core of both boards.

## Implementation

- `kernel/src/address_space.rs`: the constants, the value types, the error
  enumeration, `asid_capacity`, `check_processes`, `check_kernel_ranges`,
  `check_range` and `classify`.
- `kernel/src/address_space/asids.rs`: `Asids::new`, `choose`, `take`,
  `release_plan` and `release`, and `Space::new`, `join` and `ttbr0`.
- `kernel/src/address_space/pool.rs`: `TablePool::pages`, `new` and
  `segment`.
- `kernel/src/address_space/directory.rs`: `Directory::parse`, `entry`,
  `capacity_record` and `root_plan`, and `BootInfo::new`.
- `kernel/arch/src/el0.S` and `kernel/arch/src/el0.rs`: `__el0_entry`,
  `__el0_return`, the weak default `el0_dispatch`, `write_controls`,
  `load_kernel_tables`, `invalidate_asid` and `asid_fields`.
- `kernel/boards/qemu-virt/src/root.rs`: the boot of the root on QEMU virt:
  the carving of its storage, the calls of the module `creation` of the core
  with the execution of the plans that it gives
  ([kernel root and the boot of the root](root.md)), the copy of its RW
  segments and boot information and the publication of its code, and the
  context and the value of `TTBR0_EL1` of its first return; the board's boot
  check of the process capacity is in `object_table.rs`.

## Verification

- **Host.** The tests of the module run in the `test` and `test-release`
  steps of `cargo xtask check`: `asid_capacity` with its four combinations
  of inputs and `check_processes` with 255 and 256 processes, with 8-bit and
  with 16-bit ASIDs; the allocator with its choices, generations, plans and
  invalid tokens; the CPU record and `ttbr0`; `check_kernel_ranges` on a
  range that ends at `EL0_START` and one a page beyond, and the layouts of
  both boards; the table pools of 64 and of 255 processes carved from the
  page ownership table of the 8 GB Raspberry Pi 5, each adding at most one
  extent, with disjoint segments; `classify` on every exception class at
  vector 8, with every fault status code of both aborts, and vector 9; each
  check of the directory at its limit and one beyond, each pair of
  consecutive checks with the error of the earlier, and the directories
  without a capacity record and with 8 and 9 root's segments; `root_plan`
  with exactly the tables left and one more; the layout of the boot
  information; the examples above; and the 28 frozen
  [vectors](../../domains/memory/address-space/contract.md#legacy-test-vectors)
  that have a case of the component, whose outputs the results test writes.
  The tests of the adapter hold the value of `SCTLR_EL1` that it writes and
  its ASID operands; those of the board the pairing of the RW segments with
  the private pages, the pages of each mapping and the order of the boot
  checks of the capacity record; those of the harness its checks of the
  boot information and the directory. They establish the rules on values
  in host memory.
- **Compile-time guards.** The `subset` step of `cargo xtask check` builds
  two compile-fail cases below `kernel/compile-fail/`: `Asids` and
  `AsidChoice` deriving `Clone`, which the assertions of the module refuse.
- **QEMU and board.** The QEMU boot suite (`cargo xtask qemu-boot`, the
  suite `qemu-boot` of `suites.toml`) boots the test image `root-boot` of
  QEMU virt three times. It boots the root program of the EL0 test harness
  from its boot bundle; each transcript must show the publication of the
  pages of the RX segment that the directory of the bundle gives, the entry
  to EL0 at its root entry with the stack top and ASID 1, the root's six
  self-checks and that of the image, `stack-depth`, with no failure, and
  the three must be identical. The test images `dispatch`, `creation`, `vm`,
  `budget-schedule`, `process-faults` and `process-end`
  boot their own roots in the same way, once each, and these make system calls
  ([dispatch](dispatch.md)). The suite also requires the disassembly of
  `__el0_return` to switch the tables without a TLB invalidation. The test image
  `el0-processes` runs processes in two address spaces with the same addresses
  and their own pages, switches between them at calls and at the timer
  interrupt, continues a blocked call through the saved
  context and ends thirteen processes at their user faults; the suite judges the
  record of each entry from EL0 against the classes and causes of the
  contract and the syndromes of the Arm Architecture Reference Manual, and
  the image checks the entry and return rules of the open obligations. The
  test image `asid-reuse` creates and ends a process 256 times, releasing
  each address space in the order of the contract before ASID 1 is taken
  again. No board run enters EL0.
- **Proofs.** The target `address-space` of `verification/targets.json` is
  planned, with the functions of the contract's entry table as its roots;
  its code is extracted and type-checks, and no theorem about it is
  registered.

## Limitations

- Only the test images `root-boot`, `dispatch`, `creation`, `vm`,
  `el0-processes`, `asid-reuse`, `context-switch`, `context-validate`,
  `budget-schedule`, `process-faults` and `process-end` of QEMU virt run code at
  EL0; the default images do not boot the root.
- The FP/SIMD and TLS state of EL0 is saved and loaded by the adapter of
  the [saved user context](context.md) feature, whose test image
  `context-switch` tests `return-no-kernel-value` for it; the images of
  this feature test it for the general registers, `SP_EL0` and `NZCV`.
- QEMU virt under TCG does not check the alignment of the stack pointer, so
  the class `SpAlignment` has host tests and no QEMU case; and QEMU drops
  its cached translations at a change of ASID, so no QEMU case tells a
  missing invalidation of an ASID apart.
- Of the modules of the core `creation` composes the entries in the boot of the
  root and in the commit of a child, and [`dispatch`](dispatch.md) the class of
  an entry, the return and the segment of the lower tables that an operation on
  [private memory](private-memory.md) changes. The module `lifecycle` composes
  the release of an ASID and the reset of the lower tables in the destruction of
  a process ([process lifecycle](process-lifecycle.md)). A user fault ends its
  process, that of the root the system, but for those that the image `vm` takes
  itself.
- 16-bit ASIDs are not used: an allocator holds at most 255 ASIDs.
