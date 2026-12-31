---
source: prototype@ec8305c618a8f4e84e0707fa56beac5673f4675e
paths:
  - src/vm
destination:
  - kernel/src/vm.rs
  - kernel/src/vm
treatment: redesigned
features:
  - krepi.kernel.kernel-memory
  - krepi.kernel.private-memory
---

# Porting record: kernel/src/vm.rs

## Summary

The module `vm` of the provable core `krepi-kernel` holds the check of the VM
part of the capacity record, the page pool, from which the private pages of
images and the pages of private memory come, and the region tables with the five
operations on them, their acknowledgement and the revocation of the frames of a
process. It is written from the
[VM contract](../domains/memory/vm/contract.md) in the
[provable Rust subset](../conventions/provable-subset.md). The area `src/vm` of
the prototype is redesigned, as
[porting](../conventions/porting.md#classification-of-the-legacy-areas)
classifies it, and gives rules and tests and no code: the pages of all processes
together are bounded, `Limits::pages` of its registry; a request beyond a bound
is refused before anything changes; and a region that is being retired refuses
new use until its pages are free.

The adapter `krepi_arch::frames`, which copies bytes into a frame of the pool
and zeroes one, is new code.

## Changes

- **A pool in place of an allocator.** The prototype took the pages of each
  region from the page allocator of its execution manager, as one range, and
  zeroed them when it mapped the region. Here the boot carves one range of
  frames once and zeroes it, and a process takes single frames from the top of
  a stack.
- **Chains in place of ranges.** The prototype kept the range of each region in
  a table of fixed size. Here the metadata of the frames links those of each
  process, so the pool needs no table of ranges.
- **Limits from the boot.** The prototype fixed the pages of its registry, and
  what of them its control class kept, in the code that built it. Here the
  number of the frames is a field of the capacity record, which `check_config`
  checks, and no frame is kept back.
- **A row in place of an object.** The prototype kept the regions of all owners
  in one registry, each with an identifier from a counter, under a grant that a
  capability named. Here a region is a row in the table of its own process,
  named by its address, without a handle, a grant or a generation.
- **Head and rows apart.** The rows lie in storage that the boot carves. The VM
  head, which has the first row, the rows in use, the slots with a page table
  and the cursor, is a value beside them.
- **Reserve and commit apart.** One map of the prototype reserved a range and
  filled it. Here `reserve` takes addresses alone, and `commit`, `decommit` and
  `mprotect`, which has no counterpart there, work on pages of the region.
- **One window.** The prototype gave each grant a range of addresses. Here every
  process has the same window, and a reserve at the address 0 takes the lowest
  gap that fits.
- **No executable data.** The memory was always readable, writable and not
  executable. Here `mprotect` also makes a page read-only, and refuses the
  bit to execute.
- **Plans in place of callbacks.** The prototype changed tables and pages
  through callbacks of a whole region. Here each change of one page is a plan,
  one in flight at a time, and `acknowledge` gives the next one once it is
  executed.
- **A release in steps.** A large release takes several calls, and its progress
  is in the row.
- **Quota.** Committed pages count in the quota record of the process, beside a
  cap for every process, where the prototype summed the regions of a grant and
  of the registry.
- **The end of a process.** `revoke_step` takes back the frames along the chain
  of the process, after its tables are reset, where the prototype retired one
  region after the other.

## Tests carried over

The 15 tests of the area, `src/vm/tests.rs` and the two files below
`src/vm/tests`, are frozen as
[vectors](../domains/memory/vm/contract.md#legacy-test-vectors) of the contract,
107 lines from eight of them. `results_of_the_frozen_vectors` of
`kernel/src/vm/tests/vectors.rs` replays all of them, and their results are
compared with those of the specification. The other tests below
`kernel/src/vm/tests` are new.

These expected values differ from those of the prototype, as the table of the
vectors states for each:

- `Argument` is `Alignment`, `Length` or `Window` in `vm-2` and
  `vm-authority-5`, and a region at the address 0 succeeds.
- The one `Quota` of `vm-2` and `vm-3` is `QuotaExceeded` for the limit of the
  process and `OutOfPages` for the pages of all processes, which is also the
  exhaustion of memory in `vm-4`; `Capacity` is `RegionTableFull`.
- `Busy` in `vm-failures-2` is `InvalidState` outside the region that is
  released and `Pending` in it. A failed retirement there and in
  `vm-failures-3` and `vm-failures-4` is a plan that is not yet acknowledged.

The other seven tests have no line: they rest on capabilities, grants, DMA
regions, callbacks that fail, a busy execution manager or the identifiers of
regions.

## Behaviour changes

- **One error.** The two limits of pages of the prototype, that of a grant and
  that of the registry, share its error `Quota`. Here an empty pool has an
  error of its own, `OutOfPages`
  (`vm::tests::pool::a_refused_take_changes_nothing`).
- **The order of the frames.** The frames come in address order from a new pool
  (`vm::tests::pool::the_takes_give_the_frames_in_address_order`).
- **Finer errors for a commit.** The limit of the process, the cap of every
  process, its page tables and the free frames each have an error of their own,
  as the rows of its region table have for a reserve
  (`vm::tests::refusals::a_call_that_breaks_two_checks_gets_the_error_of_the_earlier`).
- **Committed or not.** A commit of a committed page is refused, and so are a
  decommit and an `mprotect` of a page that is not (the same test).
- **Write or execute.** An `mprotect` with the bit to execute is refused, so no
  page of data becomes executable
  (`vm::tests::limits::a_protection_is_read_with_or_without_write`).
- **Reuse of addresses.** A released range can be reserved again
  (`vm::tests::release::a_step_without_a_committed_page_gives_no_plan`), and its
  address names the new region, where the prototype gave each region an
  identifier and refused that of the old one. A page that takes a returned frame
  reads 0 (`vm::tests::plans::ex2_a_commit_maps_zeroed_frames_page_by_page`).
- **Calls during a release.** Until the release of a region is complete, the
  operations on its pages are refused, and while a plan is in flight every
  operation of the process
  (`vm::tests::release::a_held_plan_keeps_its_frame_off_the_pool_and_its_page_in_the_usage`).
- **A release in steps.** The release of more than 64 pages ends its first calls
  with `Again`, and only the last one completes it
  (`vm::tests::release::ex4_a_release_of_130_pages_takes_three_calls`).

## Hardware evidence to re-obtain

The prototype showed private memory on QEMU virt through its C runtime. The case
`vm` of `cargo xtask qemu-boot` shows it on QEMU virt with a root program, and
the case `creation` with a child, both in CI. A run on the 8 GB Raspberry Pi 5
is still to be obtained; it needs the boot wiring that boots a root there.

## Not carried over

- The grants, their capabilities and the reserves of the control class, which
  the [contract](../domains/memory/vm/contract.md#current-deviations) excludes.
- The trait `Backend`, whose callbacks can fail: a change of the bytes of a
  frame is a plan that the architecture crate executes.
- The identifiers of regions, `Registry::next` of `src/vm/mod.rs`, and the
  errors `Stale` and `GenerationExhausted`: an address names a region, and
  nothing refers to one.
- The retry of a failed retirement, `retry_retirements` of
  `src/vm/retirement.rs`, with the errors `Backend` and `Retirement`: no plan
  fails, so a release only goes on.
- The error of a busy execution manager, `Execution(Busy)`: with one CPU one
  transition runs at a time, and an operation works on the process of its
  caller.
