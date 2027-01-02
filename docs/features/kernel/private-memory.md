---
id: krepi.kernel.private-memory
title: Private memory
status: implemented
modules:
  - kernel/src/vm.rs
  - kernel/src/vm/acknowledge.rs
  - kernel/src/vm/checks.rs
  - kernel/src/vm/operations.rs
  - kernel/src/vm/regions.rs
  - kernel/arch/src/frames.rs
operations:
  - reserve
  - commit
  - decommit
  - mprotect
  - release
tests:
  - kernel/src/dispatch/tests/halts.rs
  - kernel/src/dispatch/tests/memory.rs
  - kernel/src/vm/tests.rs
  - kernel/src/vm/tests/limits.rs
  - kernel/src/vm/tests/plans.rs
  - kernel/src/vm/tests/random.rs
  - kernel/src/vm/tests/refusals.rs
  - kernel/src/vm/tests/release.rs
  - kernel/src/vm/tests/revocation.rs
  - kernel/src/vm/tests/rig.rs
  - kernel/src/vm/tests/states.rs
  - kernel/src/vm/tests/vectors.rs
  - kernel/src/vm/tests/write_sets.rs
  - kernel/arch/src/frames.rs
suites:
  - qemu-boot
theorems:
  - Krepi.Proofs.Vm.Refinement.Operations.regionsNew
  - Krepi.Proofs.Vm.Refinement.Operations.reserve
  - Krepi.Proofs.Vm.Refinement.Operations.commit
  - Krepi.Proofs.Vm.Refinement.Operations.decommit
  - Krepi.Proofs.Vm.Refinement.Operations.mprotect
  - Krepi.Proofs.Vm.Refinement.Operations.release
  - Krepi.Proofs.Vm.Refinement.Steps.acknowledge
  - Krepi.Proofs.Vm.Refinement.Steps.revokeStep
related:
  - krepi.kernel.creation
  - krepi.kernel.dispatch
  - krepi.kernel.kernel-memory
  - krepi.kernel.object-table
  - krepi.kernel.root
  - krepi.kernel.user-execution
---

# Private memory

## Summary

A process reserves ranges of addresses for its own memory, commits pages in
them, changes the access of these pages, gives them back and releases the
ranges. The kernel does all of it in EL1, on the region table, the lower page
tables and the quota of that process and on the [page
pool](kernel-memory.md). The segments and the stack of an image belong to the
[creation](creation.md) of a process, and memory that processes share is not
provided. A program asks for it with five system calls of the
[dispatch](dispatch.md).

## Interface

| Operation | Number | Arguments from `x0` on | Result in `x1` |
| --- | --- | --- | --- |
| `reserve` | `0x0050` | `address`, or 0 for a place that the kernel chooses, `pages` | The start of the region |
| `commit` | `0x0051` | `address`, `pages` | None |
| `decommit` | `0x0052` | `address`, `pages` | None |
| `mprotect` | `0x0053` | `address`, `pages`, `protection` | None |
| `release` | `0x0054` | `address`, the start of a region | None |

None of them takes a handle or needs a right. `kernel/abi/inventory.toml` has
the errors of each in the order of its checks, and these statuses for them:

| Status | Errors |
| --- | --- |
| `INVALID_ARGUMENT` | `Alignment`, `Length`, `Window`, `Protection`, `NoRegion`, `RegionBounds` |
| `PERMISSION_DENIED` | `ExecuteDenied` |
| `INVALID_STATE` | `Overlap`, `WindowFull`, `AlreadyCommitted`, `NotCommitted` |
| `OVERFLOW` | `QuotaExceeded`, `CommitLimit`, `OutOfTables`, `RegionTableFull` |
| `NO_CAPACITY` | `OutOfPages` |

The [contract](../../domains/memory/vm/contract.md#errors) of the component says
what each error means, and that of the
[dispatch](../../domains/runtime-sdk/dispatch/contract.md#errors) how a program
tells those of one status apart.

- **Pages.** One call commits, gives back or changes from 1 to 512 pages, all in
  one region; the crate `krepi-abi` gives the 512 as `MAX_CALL_PAGES`. A reserve
  takes any number of pages that fits the window, and a release takes the whole
  region. The crate does not give the bounds of the window.
- **Protection.** 1 is read-only and 3 read and write. The bits of a protection,
  1 to read, 2 to write and 4 to execute, are in the module `protection` of
  `krepi-abi`. They are not those of a segment of an image, 4 to read, 2 to
  write and 1 to execute. In release 0.1 each refuses every value that the other
  accepts.
- **Entries.** Each operation is the entry of its name in `krepi_kernel::vm`, a
  row of the [entry table](../../domains/memory/vm/contract.md#entry-points).
  `reserve` gives its start at once. The other four give a `Step`: a write plan
  or a frame plan, which is executed before `acknowledge(process)` gives the
  next step; `Again`, after which the thread makes the same call again; the end;
  or a failure after the write-back, which the checks exclude and which halts
  the system. `revoke_step(process)` takes back every frame of a process whose
  address space is gone, in the same way, for the module `lifecycle` in the
  destruction of a process.

## Semantics

- **Authority.** An operation takes no handle and works on the process of its
  caller alone. Every region lies in the window from `0x4040000000` to
  `0x4080000000`, which holds nothing else, and has its start as its only name.
- **Refusal.** Every check comes before the first write, so a refused call
  changes nothing and gives no plan.
- **Placement.** With the address 0 a region goes to the lowest address at which
  it fits. Regions of one process never overlap, and a region that is being
  released keeps its range until the end.
- **Pages.** A committed page reads 0, can be written and cannot be executed. No
  frame has more than one mapping at EL0, and none is ever executable, so a
  protection with the bit to execute is refused.
- **Return of a frame.** A decommit and a release unmap a page, with the
  invalidation of its translation, then zero its frame, and only then return the
  frame to the pool and the page to the quota.
- **Limits.** A commit stays within the limit of the process on committed pages,
  the cap of the capacity record for every process, the 32 page tables of the
  process and the free frames of the pool, checked in this order. The capacity
  record gives the root its limit, and a creator gives a child a share of its
  own. A region table has the rows that the capacity record gives, at most 256,
  and is empty when a process starts.
- **Release in steps.** One step of a `release` goes through at most 64 pages.
  While pages are left the thread executes the call again, at once or after an
  interrupt or another thread, so a program sees one call with one result. From
  the first step on, `commit`, `decommit` and `mprotect` in the region are
  refused with `Pending`.
- **Plans in flight.** While a plan of a process is not acknowledged, every
  other operation of that process is refused, and those of other processes go
  on. The plans of a call, or of one step of a `release`, are all executed in
  one transition, and a process has one thread, so no program meets this refusal
  or `Pending`.
- **Undefined.** Nothing for the arguments of a call. The module cannot check
  three rules, which its callers keep: the dispatch lends it the parts of one
  process, that of the current thread; the board executes each plan once and in
  order; and `revoke_step` comes only after the invalidation of the ASID and the
  reset of the tables.

## Examples

Each starts with a process that has no region, and page 0 is that of
`0x4040000000`.

### ex1: A region goes into the lowest gap that fits

With regions at the pages 0 to 1 and 4 to 5, a reserve of 2 pages at the address
0 gives `0x4040002000`, and then one of 3 pages, which no gap holds, gives
`0x4040006000`.

### ex2: A commit maps zeroed frames page by page

After a reserve of 2 pages at `0x4040000000`, a commit of both gives the plan
that maps the first page with the frame on top of the free stack, readable and
writable. Its acknowledgement gives the plan of the second page with the next
frame, and that of the second plan ends the call. Both pages read 0.

### ex3: An mprotect passes over the pages that have the kind

Of three committed pages the first and the third are read-only. An `mprotect` of
all three with the protection 3 gives four plans: the first page is unmapped and
mapped again with the same frame, and then the third. The second gets none.

### ex4: A release of 130 pages takes three calls

With 130 committed pages in one region, two calls of `release` give the plans of
64 pages each and then `Again`, and the third those of the last two pages and
the end. Then every frame is free and the usage is 0.

### ex5: A refused request changes nothing

An `mprotect` of a committed page with the protection 5 is refused with
`ExecuteDenied`, and with 4 with `Protection`. A commit of one page beyond the
limit of the process is refused with `QuotaExceeded`. None gives a plan or
changes a field. These are rejected inputs of the feature.

## Design

A call changes page tables and frames through plans that the architecture crate
executes, one at a time, and the VM head of the process holds a cursor to the
next one. So the core touches no table and no frame, and a test can hold a call
between any two of its steps. The entry ends its own write set before it gives
the first plan, and its checks leave nothing to refuse after that, as long as
the caller passes the tables of that process. The dispatch takes the VM head,
the rows and the lower tables from the slot of the process in one function, for
an operation and for the acknowledgement of its plans, so the two cannot differ.

The rows of a region table lie in storage that the boot carves, linked in the
order of their addresses. The VM head beside them has the set of the rows in
use, the first row, the 2 MiB slots that have a page table, and the cursor. A
row counts its committed pages and does not name them, since the page tables
tell which they are. A page table that becomes empty stays with the process, so
a commit counts the tables that it needs from the slots alone.

A release is spread over several calls so that it can be interrupted between two
of them. A commit, a decommit and an `mprotect` are not, and are limited to 512
pages instead. With one CPU the executing CPU holds every token of the [state
fields](../../domains/memory/vm/contract.md#state-fields). Excluded are regions
as objects with handles, and callbacks that change memory and can fail.

## References

The [contract](../../domains/memory/vm/contract.md) of the component, with the
manual that its rules cite, its
[requirements](../../domains/memory/vm/requirements.md) and the [porting
record](../../porting/vm.md).

## Implementation

`vm.rs` has the types, the constants and the entries, `regions.rs` the rows and
the sets of a region table, `checks.rs` the checks of each operation,
`operations.rs` their writes and first plans, and `acknowledge.rs` the plans
that follow and the revocation. The page pool is part of the [kernel
memory](kernel-memory.md). `krepi_arch::frames` zeroes a frame, and
`krepi_arch::mmu` executes the write plans. The decoding of the calls and the
way from an entry to its result are part of the
[dispatch](dispatch.md#implementation), and so is the module of the board that
executes the plans.

## Verification

- **Host.** The tests of the module `vm` run in the `test` and `test-release`
  steps of `cargo xtask check`. They compare the whole state after each
  operation with one written from the contract, and before and after each error;
  break each pair of adjacent checks together, for the order; stay at each limit
  and go one beyond; hold a plan before its execution and before its
  acknowledgement; inject a fault into each of the five operations; and run
  random calls of several processes, with revocations, against a model of their
  own. The tests execute the plans on tables and frames of their own, so they
  show nothing of a CPU that uses the tables. Those of the adapter `frames` try
  each refusal of a zeroing and that a zero plan zeroes its frame alone and
  copies nothing, with a double in place of the write. The tests of the
  [dispatch](dispatch.md#verification) make the operations as system calls.
- **Vectors.** They replay the 107 cases of the [frozen
  vectors](../../domains/memory/vm/contract.md#legacy-test-vectors), and `cargo
  xtask formal vectors` compares their results with the replay of the
  specification.
- **Compile-time guards.** The `subset` step builds the cases
  `vm-regions-private-fields`, `vm-row-private-fields` and
  `vm-regions-no-clone`: no other module builds a VM head or a row, and no VM
  head is copied.
- **QEMU.** The case `vm` of `cargo xtask qemu-boot` boots a root program that
  makes the calls at EL0 ([testing](../../conventions/testing.md#entry-points)).
  It has each operation accepted and refused. Committed pages read 0, in RAM
  that the image has filled with a pattern before, and keep what is written. A
  write to a read-only page, the execution of a page of data and an access to a
  page that was given back are user faults, which the image takes and gives to
  the program. A commit beyond the limit of the root or beyond the cap changes
  nothing, and passes once enough pages are given back. A release of 256 pages
  goes on after a timer interrupt and ends with one result. In the case
  `creation` a child reserves a region, commits the one page that its share
  allows, uses it and releases the region. In the case `process-end` children
  commit pages, which are back in the pool after each is killed and reaped. Each
  case runs once, on `virt-8.2`
  with one Cortex-A76 and 128 MiB under TCG and with the caches off, so they
  show nothing of the caches or of other CPUs, and no case bounds the time of a
  call. They rely on the board code that executes the plans, whose `unsafe`
  sites are [open
  obligations](../../domains/memory/address-space/contract.md#open-obligations).
- **Board.** None: the boot of the Raspberry Pi 5 starts no root (planned).
- **Proofs.** The proof target `vm` of `verification/targets.json` has 13 roots:
  `Regions::new`, the five operations, `acknowledge` and `revoke_step`, whose
  theorems are those of `theorems`, and five functions of the capacity record
  and the page pool, whose theorems [kernel memory](kernel-memory.md) lists. Each
  theorem states that its function returns what the
  [specification](../../domains/memory/vm/specification.md) gives, with its next
  plan, or its error in the same order, and that a refusal writes nothing, for
  every input of its machine widths, under the premises of the [proof
  path](../../domains/memory/vm/proof.md#premises); one of `acknowledge` is that
  the last plan has been executed. The gate builds and audits the theorems and
  runs the registered mutants of the target, which the proofs reject. No theorem
  covers `head_key` and `borrows_nothing`, which are
  [open](../../domains/memory/vm/contract.md#open-obligations).
- **Unverified.** The `unsafe` zeroing of a frame, an [open
  obligation](../../domains/memory/vm/contract.md#open-obligations), beyond the
  zeros that the cases `vm` and `process-end` read; that the kernel calls the
  entries under the premises of their theorems; and the revocation in a running
  kernel, of which the cases `process-faults` and `process-end` see the number of
  the pages in use alone.

## Limitations

- Only the test images `vm`, `creation` and `process-end` of QEMU virt run a
  program that makes the calls. The default images run no program.
- One CPU: the invalidation of a translation on other CPUs is not covered.
- There is no executable memory and no page without access but one that is not
  committed.
- The cap of the default capacity record, 256 pages for each process, is a
  provisional value.
- The boot of the Raspberry Pi 5 carves no page pool (planned).
