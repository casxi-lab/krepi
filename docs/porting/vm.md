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
---

# Porting record: kernel/src/vm.rs

## Summary

The module `vm` of the provable core `krepi-kernel` holds, so far, the check of
the VM part of the capacity record and the page pool, from which the private
pages of images and the pages of private memory are to come. It is written from
the [VM contract](../domains/memory/vm/contract.md) in the
[provable Rust subset](../conventions/provable-subset.md). The area `src/vm` of
the prototype is redesigned, as
[porting](../conventions/porting.md#classification-of-the-legacy-areas)
classifies it, and gives this part one rule and no code: the pages of all
processes together are bounded, `Limits::pages` of its registry, and a request
beyond that bound is refused before anything changes.

The rest of the area, the registry of grants and regions with its mapping and
its retirement, belongs to the operations on private memory, which have no code
yet (planned). The adapter `krepi_arch::frames`, which copies bytes into a
frame of the pool, is new code.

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

## Tests carried over

None yet. The 15 tests of the area are frozen as
[vectors](../domains/memory/vm/contract.md#legacy-test-vectors) of the
contract, and each line of them needs an operation that does not exist yet
(planned). The tests below `kernel/src/vm/tests` are new.

## Behaviour changes

- **One error.** The two limits of pages of the prototype, that of a grant and
  that of the registry, share its error `Quota`. Here an empty pool has an
  error of its own, `OutOfPages`
  (`vm::tests::pool::a_refused_take_changes_nothing`).
- **The order of the frames.** The frames come in address order from a new pool
  (`vm::tests::pool::the_takes_give_the_frames_in_address_order`).

## Hardware evidence to re-obtain

The prototype showed private memory on QEMU virt through its C runtime. Nothing
of it is shown here yet: it waits for the operations (planned).

## Not carried over

- The grants, their capabilities and the reserves of the control class, which
  the [contract](../domains/memory/vm/contract.md#current-deviations) excludes.
- The trait `Backend`, whose callbacks can fail: a change of the bytes of a
  frame is a plan that the architecture crate executes.
