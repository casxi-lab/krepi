---
id: krepi.kernel.object-table
title: Object table
status: implemented
modules:
  - kernel/src/objects.rs
  - kernel/src/objects/capacities.rs
  - kernel/src/objects/quota.rs
  - kernel/src/objects/table.rs
  - kernel/src/objects/write_set.rs
  - kernel/boards/qemu-virt/src/object_table.rs
  - kernel/boards/qemu-virt/src/main.rs
  - kernel/boards/pi5/src/object_wiring.rs
  - kernel/boards/pi5/src/main.rs
tests:
  - kernel/src/objects/tests.rs
  - kernel/src/objects/tests/capacities.rs
  - kernel/src/objects/tests/drt.rs
  - kernel/src/objects/tests/entries.rs
  - kernel/src/objects/tests/errors.rs
  - kernel/src/objects/tests/examples.rs
  - kernel/src/objects/tests/generations.rs
  - kernel/src/objects/tests/kernel.rs
  - kernel/src/objects/tests/quotas.rs
  - kernel/src/objects/tests/results.rs
  - kernel/src/objects/tests/rounds.rs
  - kernel/src/objects/tests/transactions.rs
  - kernel/src/objects/tests/boot.rs
  - kernel/boards/qemu-virt/src/object_table/tests.rs
  - kernel/boards/pi5/src/object_wiring/tests.rs
  - kernel/boards/pi5/src/object_wiring/tests/board_run.rs
suites:
  - qemu-boot
  - pi5-object-table
theorems:
  - Krepi.Proofs.Objects.Refinement.Capacities.validateCapacities
  - Krepi.Proofs.Objects.Refinement.Capacities.capacitiesAllocations
  - Krepi.Proofs.Objects.Refinement.Capacities.capacitiesRootLimits
  - Krepi.Proofs.Objects.Refinement.Table.objectTableNew
  - Krepi.Proofs.Objects.Refinement.Table.objectTableResolve
  - Krepi.Proofs.Objects.Refinement.Table.objectTableChoose
  - Krepi.Proofs.Objects.Refinement.Table.objectTableOccupy
  - Krepi.Proofs.Objects.Refinement.Table.objectTableRelease
  - Krepi.Proofs.Objects.Refinement.Quota.quotaRecordCheck
  - Krepi.Proofs.Objects.Refinement.Quota.quotaRecordCharge
  - Krepi.Proofs.Objects.Refinement.Quota.quotaRecordCredit
  - Krepi.Proofs.Objects.Refinement.Quota.quotaRecordSplit
  - Krepi.Proofs.Objects.Refinement.Quota.quotaRecordMerge
  - Krepi.Proofs.Objects.Refinement.Quota.quotaRecordStartRoot
  - Krepi.Proofs.Objects.Refinement.WriteSet.writeSetStage
  - Krepi.Proofs.Objects.Refinement.WriteSet.writeSetCommit
  - Krepi.Proofs.Objects.Refinement.WriteSet.writeSetDiscard
  - Krepi.Proofs.Objects.Refinement.Table.objectTableCounts
  - Krepi.Proofs.Objects.Refinement.Quota.quotaRecordUsage
---

# Object table

## Summary

The object table holds the kernel objects in fixed pools, one for each kind
with a pool: processes, threads, endpoints, notifications, the device
directory and device grants. A slot of a pool is free, allocated to an owner
or retired, and carries a generation, so that a reference to an object, its
pool number, slot number and generation, goes stale once the object is
released and never names a later object of the same slot. The capacities of
the pools come from the object part of the capacity record, which the boot
checks once and from which it computes the storage that it carves for the
table. Each calling domain has a quota record that bounds what it creates,
and the entries that change more than one item write them back from a
per-CPU write-set buffer at once, so that a failed operation changes
nothing.

The table is kernel state in EL1, owned by the kernel; EL0 names its objects
only through the capabilities of its capability table. This feature does not
create objects for EL0, keep capabilities or schedule threads: the creation,
capabilities, scheduler and lifecycle components compose its entries. The
boot wiring of a board carves the storage and builds the table; the feature
provides it for QEMU virt and for the Raspberry Pi 5, in their default
images and for their default capacity records, which take the same values.

## Interface

The module `objects` of the core crate `krepi-kernel` has no ABI operation.
Its entries are those of the component's
[contract](../../domains/objects-capabilities/objects/contract.md#entry-points):

- `validate_capacities(bytes, free, table_pool, cpus, others)`, checks 2 to
  5 of the capacity record, giving `Capacities` or `InvalidConfiguration` or
  `InsufficientMemory`; `Capacities::allocations`, the eight allocations of
  the storage with their pages and owner identities; and
  `Capacities::root_limits`, the root's starting limits.
- `ObjectTable::new(capacities, first, storage)`, the table on the slices of
  the carved storage, its pools numbered from `first`.
- `resolve`, `choose`, `occupy`, `release` and `counts` of the table, the
  seven entries of `QuotaRecord`, and `stage`, `commit` and `discard` of the
  write-set buffer.
- `occupant(pool, slot)` of the table: the reference and the owner of the object
  in a slot, or none. The dispatch finds with it whether an endpoint is served
  and which threads wait through a capability that is revoked, and `lifecycle`
  the thread of a process, in entries that have no caller yet; the destruction
  of a process is to find the objects of that process with it (planned).

The boot wiring may call the first three, which are `pub` with the value
types that they take and return; the others are `pub(crate)`, for the
modules of the core that compose them. The boot wiring of QEMU virt,
`krepi_qemu_virt::object_table`, gives the default record
`DEFAULT_CAPACITIES` and `carve`, which checks a record and carves its
storage after the boot wiring of memory; that of the Raspberry Pi 5,
`krepi_pi5::object_wiring`, gives the same and builds the page ownership
table of the kernel root from the boot memory map of the hand-over first.

## Semantics

- **Checks first.** Every entry makes its checks in the order of its rule
  before its first write and returns the first error, one of the nine of
  `ObjectError`; an entry that fails changes nothing, and no failure is
  counted.
- **Generations.** A slot starts free at generation 1; a release at
  generation `g` makes it free at `g + 1`, and a release at `2^64 - 1`
  retires it until the next boot. A retired slot is never chosen.
- **Resolution.** `resolve` is total: every representable reference gives
  the slot of a live object of the requested kind, `WrongPool` or
  `StaleReference`.
- **Choice.** An ordinary allocation takes the lowest free slot of the
  ordinary range of its pool; a control allocation takes the lowest of the
  reserved tail, then of the ordinary range.
- **Quotas.** A record holds a limit, an ordinary usage and a control usage
  for each of seven items. The ordinary usage is bounded by the limit; the
  limits of the objects of a child are split from its creator's and return
  on its reap.
- **Write sets.** An entry stages the items that it changes into the buffer
  of its CPU, changes the copies and commits them; a buffer holds 64 items.
  A test build can arm a fault-injection point of `commit`, which then
  discards the buffer; a production build cannot name an armed point.
- **Bounds.** Every entry reads or writes a fixed number of items, but
  `choose`, which scans at most one pool, `stage` and `commit`, which take at
  most 64 items, and `ObjectTable::new`, which writes each slot once at
  boot. Nothing is allocated after boot.

## Examples

### ex1: The default record gives eight allocations

The default record of the QEMU virt board, 64 processes, 256 threads,
endpoints, notifications and capability slots, 32 device grants, 64 VM
regions and a control reserve of one process and one thread, passes its
checks. For one CPU its eight allocations have 4, 4, 4, 4, 1, 2944, 64 and
12 pages, in the order processes, threads, endpoints, notifications, device
grants, capability tables, VM region tables and write-set buffers.

### ex2: Fewer threads than processes are refused

A record of 4 processes and 3 threads fails check 3 with
`InvalidConfiguration`, whatever the free pages: a process has one thread.
This is the rejected input of the feature.

### ex3: A released endpoint goes stale

In a table whose root holds an endpoint `3:0:1`, the release of the endpoint
frees its slot at generation 2; resolving `3:0:1` then gives
`StaleReference`, and the next endpoint in the slot is `3:0:2`.

### ex4: A failed write phase changes nothing

The boot of the root that stops at an armed fault-injection point of its
commit gives `InjectedFault` and leaves every slot, count and record of the
table as before; the process slot that the root's pair would take is still
free.

### ex5: A pool whose every slot is reserved

In a table of one process and one thread, each reserved, with the first pool
number 13, an ordinary choice of a process slot gives `PoolExhausted`, and
the root's pair, a control allocation, takes `13:0:1` and `14:0:1`.

### ex6: An endpoint beyond the limit

The root of a table with two endpoints, one of them reserved, has a limit of
one endpoint. Its first ordinary endpoint is charged to the root, its owner;
a second gives `QuotaExceeded` before any write.

## Design

- **Flat pools of slots.** Objects refer to each other by references, not
  by pointers, and a generation of each slot replaces the pool-wide counter
  of the prototype, so that one exhausted slot retires alone.
- **Storage carved at boot.** The table holds a mutable slice of the carved
  storage for each pool; the slots are of the C layout, so that zeroed pages
  hold valid values before `ObjectTable::new` writes them.
- **Check, then execute.** The composed entries make all checks first and
  write their write set back in one commit, with distinct keys, so the
  order of the write-back does not change the result.
- **Several CPUs.** The slots, counts and records are shared state under
  the token of their pool or record; the buffer is per-CPU, and each CPU
  increases its own audit counters, which other CPUs may read; both come in
  by `&mut`. With one CPU the executing CPU holds every token.
- **Provable shapes.** The module follows the provable Rust subset in the
  code shapes of its
  [proof path](../../domains/objects-capabilities/objects/proof.md): the
  entries that read a slot take the table by `&` and pass a view of it,
  with its slices reborrowed shared, to private functions that hold their
  checks, since the pinned tools reject a branch in a function that holds a
  shared reference to the table.

## References

- G. Klein et al., "Comprehensive Formal Verification of an OS
  Microkernel", ACM Transactions on Computer Systems 32(1), 2014.
- X. Chen et al., "Atmosphere: Practical Verified Kernels with Rust and
  Verus", SOSP 2025.

## Implementation

- `kernel/src/objects.rs`: the value types, the error enumeration, the
  constants with the owner identities and the sizes of the items, the
  fault-injection point and `validate_capacities`.
- `kernel/src/objects/capacities.rs`: the decoding of the record, checks 2
  to 4, the pages of check 5, `allocations` and `root_limits`.
- `kernel/src/objects/table.rs`: `ObjectTable::new`, `resolve`, `choose`,
  `occupy`, `release` and `counts`, with the copies that the buffer stages
  and writes back.
- `kernel/src/objects/quota.rs`: the seven entries of `QuotaRecord`.
- `kernel/src/objects/write_set.rs`: `stage`, `commit` and `discard`.
- `kernel/boards/qemu-virt/src/object_table.rs`: the default record of
  QEMU virt with its encoding, the checks in their order, that of the VM part
  first, the free pages that they take, the carving of the eight allocations in
  their order, each by `choose`, the zeroing through the direct map and
  `assign`, and the stop of the boot on an error;
  `kernel/boards/qemu-virt/src/main.rs`: `image::object_storage`, which forms
  the slices of the carved storage, and the call of `ObjectTable::new` in
  `kernel_main`, after `Tables::new` of the [capabilities](capabilities.md) has
  written the entries of the capability tables.
- `kernel/boards/pi5/src/object_wiring.rs` and
  `kernel/boards/pi5/src/main.rs`: the same for the Raspberry Pi 5, with
  the CPU profile of the board and the page ownership table of the kernel
  root, which the wiring builds from the boot memory map of the hand-over,
  keeps in a static and hands on; the default image builds the table after
  its checks with the caches on and before its ready record. The test build
  `kernel/boards/pi5/examples/pi5-object-table.rs` writes the boot memory
  map, the counts of the direct map and the allocations.

## Verification

- **Host.** The tests of the module run in the `test` and `test-release`
  steps of `cargo xtask check`: each check of the capacity record at its
  limit and one beyond, with the order of checks 4 and 5; the allocations
  of the default record and of a record at the limits against an
  independent computation; the stale reference of a released slot of each
  pool, generations after repeated releases and the retirement of slots at
  the largest generation; the quota entries, the record of the kernel
  domain, the root's starting limits and a creation at the limit of each
  counted item; Conservation over a tree of processes against an
  independent model; the ten fault-injection points, each with the keys of
  its write set; a buffer of 64 items and a 65th key; each error leaving
  every field as before; the process pool filled and emptied three times on
  the default record of QEMU virt; the examples above; and the 27 frozen
  [vectors](../../domains/objects-capabilities/objects/contract.md#legacy-test-vectors),
  whose outputs the results test writes for the comparison with the
  specification. They establish the rules on a table in host memory. The
  board's tests hold the encoding of the record, the default record equal
  to that of the core's tests and passing checks 2 to 5 on the runner's
  RAM, the free pages of the usable ranges, the carving in order at the
  lowest free pages and the message of a stop; a core test holds
  `stats().free` equal to the usable pages less the pages carved, through
  each allocation of the default record, on two boot memory maps. The
  tests of the Raspberry Pi 5 board hold the same for its wiring on the
  boot memory map of the 8 GB model with four CPUs, the CPU profile equal
  to the profile `Pi5` of the fdt contract, and the model of the board run
  below against the carving of the wiring; a core test holds that on that
  map each allocation adds at most one extent to the page ownership
  table. An ignored test reads the CPU nodes of the device trees of the
  firmware from `KREPI_PI5_SOURCE_DTB_DIR` and
  `KREPI_PI5_VALIDATED_DTB_DIR`; CI does not run it.
- **Compile-time guards.** The `subset` step of `cargo xtask check` builds
  seven compile-fail cases below `kernel/compile-fail/`: struct literals of
  `Capacities`, `ObjectTable`, `WriteSet` and `QuotaRecord` outside the
  module, which their private fields refuse; `ObjectTable` and `WriteSet`
  deriving `Clone`, which the assertions of the module refuse; and an armed
  fault-injection point outside the test module, which does not exist
  there.
- **QEMU.** The QEMU boot suite (`cargo xtask qemu-boot`, the suite
  `qemu-boot` of `suites.toml`) boots two test images of QEMU virt with one
  Cortex-A76 and 128 MiB of RAM. `object-table` runs the boot wiring with
  the default record three times; the pages and the physical ranges of its
  eight allocations must be those that the suite computes from the
  contract for the record, the RAM, the image and the device tree, the
  three transcripts identical, and the table built.
  `object-table-too-large` runs it with 65,536 capability slots for each
  process, which do not fit, and must stop the boot with
  `objects: InsufficientMemory`. The cases show the carving and the checks
  on QEMU, not on a board. After the table is built, `object-table` takes
  one process slot from it, for its checks of the
  [capabilities](capabilities.md) of that process.
- **Board.** The entry `pi5-object-table` of the HIL regression list,
  [`hil/regression.toml`](../../../hil/regression.toml), boots the test
  build of a CI run three times on the bench of a row of the
  [firmware and lab registry](../../../hil/registry.toml) and holds each
  transcript against its markers: the records in order, the eight
  allocations with the pages of the default record for four CPUs, the
  table built and no panic or exception; it records the range of each
  allocation. After `CASXI_DTB` the build writes the boot memory map,
  `CASXI_RAM start=0x<16> end=0x<16>` for each RAM bank and
  `CASXI_RESERVED start=0x<16> end=0x<16>` for the pages of each firmware
  reservation, `CASXI_TABLES direct=<tables>,<blocks>,<pages>` for the
  direct map, and then `CASXI_ALLOCATION name=<allocation> pages=<n>
  start=0x<16> end=0x<16>` for each allocation in its order. The ignored
  test of `object_wiring::tests::board_run` then reads the serial output
  of the three cold boots of its receipt from the directory that
  `KREPI_PI5_OBJECT_TABLE_RUN` names and the ELF of the same CI run from
  `KREPI_PI5_OBJECT_TABLE_ELF`, and requires the three to be identical and
  equal to the records that a model of the contract gives for the RAM
  banks and the firmware reservations that the build wrote, as the device
  tree of the firmware gives them, the tree and the image between
  `__text_start` and `__image_end` of the ELF, with the build-id of the
  ELF. It takes the boot memory map from the records of the build and
  checks it only against the number of banks and the bytes of RAM of
  `CASXI_DTB`, not against the tree; the pages of the allocations are
  those of the checks of the core, which the markers of the entry pin on
  their own. A run shows the carving on that board, its firmware and its
  RAM, not on another model, and takes no object from the table.
- **Proofs.** The proof target `objects` of `verification/targets.json`
  has the 19 functions of the contract's
  [entry table](../../domains/objects-capabilities/objects/contract.md#entry-points)
  as its roots. For each root, a theorem listed in `theorems` states that
  the function returns what the specification gives, for a write entry the
  buffer, the records or the table after it, or its error in the same
  order, and that a failure writes nothing, but that `commit` empties its
  buffer in both outcomes, for every input of its machine widths, under the
  premises of the
  [proof path](../../domains/objects-capabilities/objects/proof.md); the
  gate builds and audits them and runs the registered mutants of the
  target, which the proofs reject. The results that the host tests write
  are compared line by line with the replay of the specification by
  `cargo xtask formal vectors`.

## Limitations

- The boards carve the storage and build the table only with their
  default records: the boot wiring stops on a boot bundle that holds a
  record. The VM part of the record and its loading part
  ([load validation](dispatch.md)) are checked on QEMU virt alone, where
  check 5 counts the page pool and its metadata, which only an image that
  boots a root carves ([kernel memory](kernel-memory.md)).
- The boot wiring of QEMU virt reads the CPUs with the profile of the
  runner's machine, PSCI over HVC with one, two or four CPUs; on a machine
  with another CPU count or conduit it stops the boot with
  `CPU nodes rejected`. That of the Raspberry Pi 5 requires PSCI over SMC
  with four CPUs, and stops the boot with `CPU nodes rejected` otherwise,
  and carves a write-set buffer for each, while only CPU 0 runs.
- The operations of the [dispatch](dispatch.md) commit write sets with a buffer
  that the test image holds, and nothing uses the one that the boot carves for
  each CPU. The operations that create an object occupy its slot, and the close
  or the revocation of the last capability of an endpoint or a notification
  releases it. A process and a thread are never released yet (planned). Beside
  them the boot of the root ([kernel root](root.md)) occupies slots.
- A VM region row takes the 64 bytes of `vm::Row`, which that module asserts,
  and a capability entry the 736 bytes of the fields of the capabilities
  contract.
