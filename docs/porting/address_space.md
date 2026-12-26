---
source: prototype@ec8305c618a8f4e84e0707fa56beac5673f4675e
paths:
  - src/arch/aarch64/asid.rs
  - src/arch/aarch64/asid/tests.rs
  - src/execution/tests/creation.rs
  - src/execution/tests/layouts.rs
  - src/execution/tests/capacity.rs
  - src/userspace/tests.rs
  - src/arch/aarch64/address.rs
destination:
  - kernel/src/address_space.rs
  - kernel/src/address_space
treatment: redesigned
features:
  - krepi.kernel.user-execution
---

# Porting record: kernel/src/address_space.rs

## Summary

The module `address_space` of the provable core `krepi-kernel`, the core of
the [address-space contract](../domains/memory/address-space/contract.md):
the constants of the EL0 layout and of the table pool, the ASID allocator
with its tokens and release plans, the record of an address space, the
range check of user buffers, the classes of exceptions and user faults,
the boot-bundle directory, the plan of the root and its boot information.
It is written from the contract in the
[provable Rust subset](../conventions/provable-subset.md). The ASID
allocator is a redesign of the prototype's `src/arch/aarch64/asid.rs`: its
slots, generations and errors are kept, and its release, which took an
`FnOnce` callback that invalidated the ASID, is a plan and its
confirmation. The other parts are new code. The host tests of the paths
above are frozen as the contract's
[legacy test vectors](../domains/memory/address-space/contract.md#legacy-test-vectors);
those that have a case of this component are replayed in
`kernel/src/address_space/tests/results.rs`.

| Legacy path | krepi path |
| --- | --- |
| `src/arch/aarch64/asid.rs`: `AsidPool`, `AsidToken`, `AsidError` | `kernel/src/address_space.rs` and `kernel/src/address_space/asids.rs`: `Asids`, `AsidToken`, `ReleasePlan`, `AddressSpaceError` |
| `src/arch/aarch64/asid/tests.rs`: 7 tests, `as-01` to `as-07` | `kernel/src/address_space/tests/results.rs` |
| `src/execution/tests/creation.rs`: 7 tests, `as-08` to `as-14` | `kernel/src/address_space/tests/results.rs`, but `as-12` and `as-14`, below |
| `src/execution/tests/layouts.rs`: 4 tests, `as-15` to `as-18` | `kernel/src/address_space/tests/results.rs`, but `as-16`, below |
| `src/execution/tests/capacity.rs`: 3 tests, `as-19` to `as-21` | `kernel/src/address_space/tests/results.rs` |
| `src/userspace/tests.rs`: 10 tests, `as-22` to `as-31` | `kernel/src/address_space/tests/results.rs` |
| `src/arch/aarch64/address.rs`: 2 tests, `as-32` and `as-33` | The host tests of the page-tables rules that they test, below |

## Changes

- **Release.** The prototype's `release(token, invalidate)` checked the
  token, called `invalidate` with the ASID and freed the slot when it
  succeeded. Here `release_plan(space)` checks the token of an address space
  without writing and gives the ASID with the CPUs of its CPU record; the
  architecture crate invalidates the ASID on those CPUs; and
  `release(plan)` checks the token again and frees the slot. The invalidation
  cannot fail, so `InvalidationFailed` does not exist.
- **Allocation.** `allocate` is `choose`, which writes nothing, followed by
  `take`, which does not fail, so that a creation completes its checks
  before its first write.
- **Capacity.** The prototype's const generic capacity, checked by a panic,
  is the number of ASIDs given to `Asids::new` at boot, refused with
  `AsidCapacity` when it is 0, above the ASID capacity or above the 255
  slots of an allocator.
- **Errors.** The errors are one enumeration of the module,
  `AddressSpaceError`, whose name differs from the `Error` of the
  device-tree module.
- **The CPU record and `TTBR0_EL1`.** `Space` holds the token and the CPUs
  that may hold its translations; the prototype had no record and no value
  of `TTBR0_EL1`.
- **Layout.** The types are defined in `kernel/src/address_space.rs`, and
  the files below `kernel/src/address_space` hold their behaviour: the
  allocator and `Space` in `asids.rs`, the table pool in `pool.rs` and the
  directory, the root plan and the boot information in `directory.rs`.

## Tests carried over

The vector file `verification/vectors/memory/address-space.vectors` holds
the 28 vectors that have a case of this component, in 482 cases; each has a
test of its own in `kernel/src/address_space/tests/results.rs`, which
asserts the expected output of each case and writes the results for the
comparison with the specification. The expected outputs are those of the
contract's rows: the tests of the prototype's execution manager keep only
their calls of the allocator, the table pool and the range check, and a
failed invalidation is a plan that has not been followed by `release`
(`as-02`, `as-18`).

Without a case here, as the contract's rows state:

- `as-12`: the out-of-memory and metadata exhaustion of the page
  allocations of a creation. The pages of data and stacks belong to the
  creation component and the page ownership table, and the tables of a
  process take no page at its creation.
- `as-14`: the exhaustion of the owner identities of page allocations,
  which belong to the creation component; the table pool has one owner
  identity for the whole boot.
- `as-16`: layouts and quotas, which belong to the creation and VM
  components; threads own no kernel stack.
- `as-32`: the direct address, a rule of the page-tables component. Its
  cases are the host test `direct_addresses_keep_the_start_and_end_at_the_window`
  of `kernel/src/page_tables/tests/kinds.rs`.
- `as-33`: the value of `TCR_EL1` that `krepi_arch::mmu::enable` writes, a
  rule of the page-tables component. Its cases are the host tests
  `translation_control_sets_the_fields_of_the_contract`, for the widths of
  32 to 48 bits, the encodings 0 to 5, with the caches off and on, and
  `translation_control_refuses_other_widths`, for 52 bits, the encoding 6,
  of `kernel/arch/src/mmu/tests.rs`.

## Behaviour changes

Each behaviour change of the contract is fixed by the vector that it
changes and by the tests of the module: a release is a plan and its
confirmation, and a plan without `release` keeps the ASID held (`as-02`,
`as-18` and `a_release_plan_keeps_the_asid_held_until_release` of
`kernel/src/address_space/tests/asids.rs`); a capacity of 0 or above 255 is
refused with `AsidCapacity` instead of a panic (`as-06` to `as-08` and
`new_refuses_zero_and_more_than_the_capacity_or_the_slots`); a creation
takes no tables from a page allocator, and a process slot keeps its
segment, 33 pages for its 32 tables and the record of those in use
(`as-15`, `as-17`, `as-20`, `as-21` and the tests of
`kernel/src/address_space/tests/pool.rs`).

## Hardware evidence to re-obtain

The prototype's allocator was host-tested only. The release of an ASID
before its reuse, on QEMU virt, is krepi's own evidence of the adapter
that executes release plans: the test image `asid-reuse` takes ASID 1 256
times, each after the release in the order of the contract. QEMU drops its
cached translations at a change of ASID, so the evidence that the
invalidation alone removes them is for a board run.

## Not carried over

- The prototype's execution manager, its layouts, quotas, page allocations,
  kernel stacks and domain states: the contract's
  [legacy test vectors](../domains/memory/address-space/contract.md#legacy-test-vectors)
  give the component of each.
- `direct_address` and `translation_control` of
  `src/arch/aarch64/address.rs`, which the page-tables component and the
  architecture crate already provide.
- The `Default` implementation and the const generic capacity of
  `AsidPool`.
