---
id: krepi.kernel.private-memory
title: Private memory
status: partial
modules:
  - kernel/src/vm.rs
  - kernel/src/vm/acknowledge.rs
  - kernel/src/vm/checks.rs
  - kernel/src/vm/operations.rs
  - kernel/src/vm/regions.rs
  - kernel/arch/src/frames.rs
operations: none
tests:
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
suites: none
theorems: none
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
provided. The module `vm` of the core has the entries, and no system call
reaches them yet (planned).

## Interface

The entries of `krepi_kernel::vm`, rows of the [entry
table](../../domains/memory/vm/contract.md#entry-points) of the contract:

| Entry | Arguments of the call | Result |
| --- | --- | --- |
| `reserve` | `address`, or 0 for a place that the kernel chooses, and `pages` | The start of the region |
| `commit` | `address`, `pages` | None |
| `decommit` | `address`, `pages` | None |
| `mprotect` | `address`, `pages`, `protection` | None |
| `release` | `address`, the start of a region | None |

- **Pages.** One call commits, gives back or changes from 1 to 512 pages, all in
  one region. A reserve takes any number of pages that fits the window, and a
  release takes the whole region.
- **Protection.** 1 is read-only and 3 read and write. The bits of a protection,
  1 to read, 2 to write and 4 to execute, are not those of a segment of an
  image, 4 to read, 2 to write and 1 to execute. In release 0.1 each refuses
  every value that the other accepts.
- **Steps.** `reserve` gives its start at once. The other four give a `Step`: a
  write plan or a frame plan, which the caller executes before it calls
  `acknowledge(process)` for the next step; `Again`, after which the same call
  is made again; or the end. `revoke_step(process)` takes back every frame of a
  process whose address space is gone, in the same way.
- **Errors.** The [errors](../../domains/memory/vm/contract.md#errors) of the
  contract, in its order. The operation inventory gives each its status; the
  numbers of the operations in it are planned.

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
  process and the free frames of the pool, checked in this order. A region table
  has the rows that the capacity record gives, at most 256.
- **Release in steps.** One call of `release` goes through at most 64 pages and
  gives `Again` while pages are left. From the first call on, `commit`,
  `decommit` and `mprotect` in the region are refused with `Pending`.
- **Plans in flight.** While a plan of a process is not acknowledged, every
  other operation of that process is refused, and those of other processes go
  on.
- **Undefined.** Nothing for the arguments of a call. The caller of an entry
  keeps the rules that the module cannot check: it lends the parts of one
  process, executes each plan once and in order, and calls `revoke_step` only
  after the invalidation of the ASID and the reset of the tables.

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
the caller passes the tables of that process.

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
`krepi_arch::mmu` executes the write plans.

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
  copies nothing, with a double in place of the write.
- **Vectors.** They replay the 107 cases of the [frozen
  vectors](../../domains/memory/vm/contract.md#legacy-test-vectors), and `cargo
  xtask formal vectors` compares their results with the replay of the
  specification.
- **Compile-time guards.** The `subset` step builds the cases
  `vm-regions-private-fields`, `vm-row-private-fields` and
  `vm-regions-no-clone`: no other module builds a VM head or a row, and no VM
  head is copied.
- **QEMU.** None yet: a test image whose program makes the calls at EL0 is
  planned. No run shows the zeroing of a frame on a CPU.
- **Proofs.** The [specification](../../domains/memory/vm/specification.md) and
  its statements are proved. That the code refines it is not: the target `vm` of
  `verification/targets.json` is planned
  ([proof path](../../domains/memory/vm/proof.md)).
- **Unverified.** The `unsafe` zeroing of a frame, an [open
  obligation](../../domains/memory/vm/contract.md#open-obligations), and the use
  of the entries by the kernel, which has no caller for them yet (planned).

## Limitations

- No system call reaches the entries, so no program has private memory of this
  kind yet (planned).
- One CPU: the invalidation of a translation on other CPUs is not covered.
- There is no executable memory and no page without access but one that is not
  committed.
- The cap of the default capacity record, 256 pages for each process, is a
  provisional value.
- No process ends yet (planned), so only the tests take the frames of one back.
- The boot of the Raspberry Pi 5 carves no page pool (planned).
