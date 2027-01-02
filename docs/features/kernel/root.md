---
id: krepi.kernel.root
title: Kernel root and the boot of the root
status: implemented
modules:
  - kernel/src/lib.rs
  - kernel/src/creation.rs
  - kernel/src/creation/plans.rs
  - kernel/src/creation/root.rs
  - kernel/src/creation/staging.rs
  - kernel/boards/qemu-virt/src/root.rs
tests:
  - kernel/src/creation/root/old.rs
  - kernel/src/creation/staging/tests.rs
  - kernel/src/creation/tests.rs
  - kernel/src/creation/tests/boot.rs
  - kernel/src/creation/tests/checks.rs
  - kernel/src/creation/tests/results.rs
  - kernel/src/creation/tests/steps.rs
  - kernel/src/creation/tests/writes.rs
  - kernel/src/tests.rs
  - kernel/boards/qemu-virt/src/root/tests.rs
suites:
  - qemu-boot
theorems: none
related:
  - krepi.kernel.object-table
  - krepi.kernel.capabilities
  - krepi.kernel.context
  - krepi.kernel.creation
  - krepi.kernel.dispatch
  - krepi.kernel.kernel-memory
  - krepi.kernel.private-memory
  - krepi.kernel.process-lifecycle
  - krepi.kernel.scheduling
  - krepi.kernel.user-execution
---

# Kernel root and the boot of the root

## Summary

The kernel root is the one structure of the core that holds the state which
the kernel components share: the object table, the capability tables, the
ASIDs, the table pool, the limits of loading, the page pool, the saved
contexts, the address spaces, the region tables of private memory, the records
of the life of the processes and the
records of the waits and calls. An operation that composes several components
receives it, and lends each component the parts that it works on.

The boot of the root is the first use of it. It creates the root, the first
process, with its thread: their slots, the limits of the root, its first two
capabilities, the admission of its thread and its address space. It then gives
the plans of the lower page tables of the root, one at a time, and at the end
writes the initial context of its thread.

Both are kernel state and kernel code in EL1. No operation of the ABI makes a
root; those that a program calls reach the kernel root through the
[dispatch](dispatch.md). The boot wiring of QEMU virt uses both: the test images
`root-boot`, `dispatch`, `creation`, `vm`, `budget-schedule` and
`process-faults` boot their root through the feature
and enter it at EL0. The default images boot no root yet, and the other test
images that run processes at EL0 set them up themselves ([user
execution](user-execution.md)). The operations that create endpoints,
notifications and child processes are in the same module and have a [document of
their own](creation.md).

## Interface

The feature has no ABI operation. The two entries are `pub` functions of the
module `creation` of the core crate `krepi-kernel`, for the boot wiring, and
are rows of the [creation
contract](../../domains/objects-capabilities/creation/contract.md#entry-points):

- `boot_root(root, ledger, run_queues, buffers, segments, boot)`: creates the
  root process and its thread, and gives the process with the first plan.
- `acknowledge(root, buffers, segments, process)`: called once the plan in
  flight has been executed; gives the plan of the next page or, after the last
  page, the end.

Their value types are these:

- `RootBoot::new(plan, private_base, bundle_base, committed, now)`: the root
  plan of the boot bundle, the physical bases of the root's private pages and of
  the bundle, the root's limit of committed VM pages, `root_vm_pages` of the
  capacity record, and the time. The limit of private pages of loaded images is
  one of the limits of loading that the kernel root holds. The function gives
  none for a base that is not page aligned, or with which the address of a page
  of the plan does not fit 64 bits.
- `Segments::new(segments, kernel, kernel_base, bits)`: the storage of the
  lower tables that a caller lends for one call, a slice with one `Segment` of
  33 pages for each process slot, and the lower kernel set.
- `Buffers`: the write-set buffer and the audit counters of one CPU. Zeroed
  storage holds an empty one.
- `Process`: a reference to the created process. `parts` gives its pool
  number, its slot number and its generation.
- `Step`: `CloneKernel` with the plan that copies the lower kernel set and
  `MapPage` with the plan of one page, each with the number of the process slot
  whose segment it writes, or `Complete`; the commit of a child also gives
  `CopyFrame`, `Created` and `Failed`.
- `CreationError`: `RootSlots` and `InvalidState`, or the error of the
  component that refused; the others are those of the [operations](creation.md).
- `PROCESS_SLOT`, 0, and `THREAD_SLOT`, 1: the slots of the root's first two
  capabilities.

The boot wiring builds the root with `KernelRoot::new` from the object table,
its capacities and the number of its first pool, the capability tables, the
ASIDs, the table pool, the limits of loading that the boot accepted, the
[page pool](kernel-memory.md), the rows of the region tables with their number
for a process, the cap of the committed pages of a process and two groups of
tables, `SlotTables` and `CallTables`, each made with its `empty` function.
After the end of the boot it calls `KernelRoot::first_return(process, cpu)`,
which adds the CPU to the CPU record of the address space of the process and
gives the value of `TTBR0_EL1` and the saved context of its thread. These types
are in `kernel/src/lib.rs`, as are `Buffers`, `Segment` and `Segments`, which the
module `creation` also gives under its own name.

On QEMU virt the boot wiring is the module `root` of the board crate
`krepi-qemu-virt`:

- `root::page_pool(wired, config, processes)`: carves the page pool and then
  its metadata after the private pages of the root, checks that the pool begins
  with the first page of its range and has its number of frames, and gives the
  pool, which the image puts into the kernel root, with the range, in which
  the frame of every frame plan must lie.
- `root::boot(root, buffers, parts, published)`: calls `boot_root`, executes
  each plan and acknowledges it, and gives the root process. `parts` holds the
  memory of the boot, the bundle with its directory and its root plan, and the
  carved storage; `published` gets each range of published code.
- `root::first_return(root, cpu, process, now)`: starts the scheduler dispatch
  of the root's thread and gives its first return as the dispatch gives one,
  with the saved context, the value of `TTBR0_EL1` and the deadline for the
  timer. The module `transition` of the [dispatch](dispatch.md) calls it and
  makes the return.

## Semantics

- **Authority.** The kernel domain owns the root process and its thread. The
  root gets a capability to its process with every right to a process, and one
  to its thread with every right to a thread, with the handles `0@1` and
  `1@1`. It gets no capability to the device directory yet (planned).
- **Checks.** `boot_root` makes every check before its first write, in this
  order: a capability table has at least 2 slots (`RootSlots`); no root has
  been admitted (`AdmissionRejected`); an ASID is free; the private pages of
  the root are within its limit (`QuotaExceeded`); a process slot and a thread
  slot are free (`PoolExhausted`); and the caller has lent the segment of the
  chosen process slot (`InvalidState`). The first check that fails gives the
  error, and nothing changes.
- **What the boot charges.** The control usage of the kernel domain counts one
  child process, for the pair. The root is charged for the pages of its
  writable segments and for the 16 pages of its stack, not for the page of the
  boot information. Its limits of endpoints and notifications are what the
  control reserves leave of the pools, and its limit of child processes what
  they leave of the smaller of the process and the thread pool.
- **Admission.** The thread is admitted in the class control with every
  holding of the budget ledger, and is ready in the run queue of that class.
- **Round trip.** The caller executes each plan before it calls `acknowledge`
  for the next one. The staging record of the process holds the cursor, the
  page that comes next. The plans come in this order: the copy of the lower
  kernel set; then the pages of the boot information, of the segments in the
  order of the directory, of the stack and of the boot bundle. At the end the
  context of the thread gets the entry of the root and the top of its stack,
  and the staging record is empty.
- **What the boot wiring does between the plans.** It writes the private pages
  of the root and the boot information after it has executed the copy of the
  lower kernel set, before it acknowledges that copy. It publishes the code of
  the whole boot bundle, that of the images of children included, after the
  plan of the last page, before it acknowledges that one. It
  knows the last page by the number of pages of the root plan, and a step of
  another kind than the expected one stops the boot.
- **First return.** `KernelRoot::first_return` gives none and changes nothing
  for a process that is not live, that has no address space or no thread, or
  whose staging record holds a cursor, and `root::first_return` then stops
  the boot. Before it `root::first_return` calls `dispatch::start`, whose error
  stops the boot too, and after it `Context::validate`: a context that it
  refuses is the halt of the dispatch.
- **Refused acknowledgements.** `acknowledge` gives `InvalidState` for a
  process that is not live or has no cursor, and when the caller has not lent
  the segment of the process. If the page tables refuse a mapping, the cursor
  and the record of the tables stay as they were.
- **Errors after the first write.** The checks and the values that the boot
  wiring gives exclude them. If one comes all the same, the write set in
  progress is discarded, and those that were written back stay. So at any error
  of either entry, also one of a check, the boot wiring stops the boot and calls
  neither again: a second call could occupy a second pair of slots or skip the
  copy of the kernel tables.
- **Kernel root.** `KernelRoot::new` refuses, with `InvalidConfiguration`, an
  object table with more than 255 processes or more than 256 threads, endpoints
  or notifications; capacities or a page pool with another number of processes
  than the object table; another number of region rows than its processes times
  the regions of a process; and a wrong number of the first pool.
- **Bounds.** The boot scans the ASIDs, the process pool and the thread pool
  once. Its three write sets have 8, 3 and 1 items. An `acknowledge` changes 1
  item, the last one 2, and gives at most one plan. Nothing is allocated.
- **Undefined.** The entries cannot see whether a plan was executed. A caller
  that acknowledges a plan which it did not execute gets lower tables that do
  not map what the plans say.

## Examples

Examples 1 to 6 start from the same state: 4 processes, 8 threads and 16 slots
in each capability table, with a control reserve of one process and one thread,
and a root whose directory gives 4 segments in a bundle of 6 pages.

### ex1: The boot creates the root and nothing else

`boot_root` gives the process in slot 3 of the process pool, pool 1, at
generation 1, with the plan of the copy of the lower kernel set. Slot 3 is the
reserved slot of the pool; the thread takes slot 7, the reserved one of the
thread pool. The root is charged 19 private pages: 2 and 1 for its writable
segments and 16 for its stack. Beyond what the contract states for the root and
the kernel domain, no field changes.

### ex2: The first two capabilities of the root

A lookup of `0@1` in the table of the root finds its process with the rights
OBSERVE, CONTROL, GRANT, REVOKE and CREATE, and one of `1@1` its thread with
the first four. The other slots of the table are empty.

### ex3: One plan for each page

After the copy of the lower kernel set, `acknowledge` gives 29 plans: 1 page of
boot information at `0x4000000000`, 2 of code at `0x4000001000`, 1 of constants
at `0x4000003000`, 2 and 1 of data at `0x4000004000` and `0x4000006000`, 16 of
stack at `0x40001f0000` and the 6 of the bundle, each at its physical page and
with its kind. The call after the last gives `Complete`.

### ex4: The end writes the initial context

With `Complete`, the saved context of thread slot 7 has the return address
`0x4000001000`, the stack pointer `0x4000200000` and the status `0x340`, and
every other register 0. It passes `Context::validate` with the bounds of the
EL0 window. The staging record is empty.

### ex5: A capability table of one slot is refused

With one slot in each capability table there is no slot for the capability of
the root to its thread, so `boot_root` gives `RootSlots` and changes nothing.
This is the rejected input of the feature.

### ex6: A second boot is refused

A second `boot_root` gives `AdmissionRejected`, both while the plans of the
first are acknowledged and after its end, and changes nothing.

### ex7: The largest object table of a kernel root

`KernelRoot::new` accepts an object table with 255 processes and with 256
threads, endpoints and notifications. With one slot more in any of these pools
it gives `InvalidConfiguration`.

## Design

- **One root, lent in parts.** In the module `creation` the entries alone
  take the root. Each of them, like `KernelRoot::first_return`, lends the parts
  that it needs once, in one call. The functions below take
  parts, so each names what it can change. The pinned extraction tools also
  need this shape: they run out of memory on a function that lends the whole
  root again and again ([provable
  subset](../../conventions/provable-subset.md#constructs-the-tools-do-not-support)).
- **Tables behind the root.** The root itself has 5,864 bytes. It borrows the
  rows of the region tables, which the boot carves, and two structures by
  `&mut`: the context and the process of each thread with the address space, the
  VM head, the staging record and the lifecycle record of each process,
  596,528 bytes, and the
  records of the waits and calls, 235,536 bytes. The image keeps the root and
  both structures in statics: each structure is larger than the boot stack, and
  the first return to EL0 abandons that stack. They are two since the empty
  first one is zero in every byte, so that its static lies in `.bss` and takes
  no room in the image file; the second is not and lies in `.data`.
- **Occupied, then admitted.** The budget ledger and the scheduler look the new
  thread up in the object table as the last write-back left it. So the first
  write set occupies the slots, and a second one admits the thread. The checks
  exclude every refusal between the two, and no other entry runs there.
- **Values beside the write set.** The process of a thread, an address space, a
  lifecycle record, a
  cursor and a context are not in the copies of the write-set buffer. The entry
  stages the key of the slot and writes the value after the write-back. A
  context of 816 bytes would not fit a copy.
- **Plans, one at a time.** The module writes no page table. It gives a plan to
  its caller, which executes it. The cursor in the staging record takes the
  place of a list of plans.
- **Two addresses of a table.** The boot wiring writes a segment through the
  direct map, while the descriptors, `TTBR0_EL1` and the checks of the core use
  its physical base. It forms the slice of the segments anew for each call of an
  entry, so no reference to them outlives the plan that borrows it.
- **Several CPUs.** The kernel root is shared state under the tokens of its
  slots and pools. The ledger, the run queues and `Buffers` belong to one CPU
  and come in as arguments. With one CPU the executing CPU holds every token.
- **No copies.** `KernelRoot`, `SlotTables`, `CallTables` and the staging
  record are neither `Clone` nor `Copy`, so no two states of one slot can
  exist.

## References

- G. Klein et al., "Comprehensive Formal Verification of an OS Microkernel",
  ACM Transactions on Computer Systems 32(1), 2014: an operation that checks
  first and then executes without a failure.
- The [requirements](../../domains/objects-capabilities/creation/requirements.md)
  and the [contract](../../domains/objects-capabilities/creation/contract.md) of
  the creation component, with the prototype rules that they take, and the
  steps of the [first
  process](../../domains/memory/address-space/contract.md#first-process-and-boot-information)
  in the address-space contract.
- The [porting record](../../porting/creation.md) of the module `creation`.

## Implementation

- `kernel/src/lib.rs`: `KernelRoot` with `new` and `first_return`,
  `SlotTables` and `CallTables` with `empty`, and the storage types `Buffers`,
  `Segment` and `Segments`.
- `kernel/src/creation.rs`: the entries `boot_root` and `acknowledge`, those
  of the [operations](creation.md), their other value types and the error
  enumeration.
- `kernel/src/creation/root.rs`: the checks of the boot, its write sets and
  their write-back.
- `kernel/src/creation/plans.rs`: the first plan, the plan of each page, and
  the end of the boot.
- `kernel/src/creation/staging.rs`: the staging record with its cursor and the
  plan of an image, and the writes into the tables of the kernel root. The
  body of `spawn_segment` is part of the [load validation](dispatch.md).
- `kernel/boards/qemu-virt/src/root.rs`: the boot wiring of QEMU virt,
  `page_pool`, `boot` with the execution of the plans, and `first_return`. The
  file `kernel/boards/qemu-virt/examples/el0/kernel.rs` of the test images
  `root-boot`, `dispatch`, `creation`, `vm`, `budget-schedule` and
  `process-faults` builds the kernel root and calls `boot`.

## Verification

- **Host.** The tests run in the `test` and `test-release` steps of
  `cargo xtask check`. They compare the whole state after the boot with a model
  written from the contract, field by field; make each check fail alone, and
  each pair of checks together, for the order; count the items of every write
  set; inject a fault at the fault-injection point of the first write set; and
  refuse a call after the first write-back, for the write sets that stay. They
  replay the cases `cx-12.1` and `cx-12.2` of the [vector
  file](../../domains/objects-capabilities/creation/contract.md#legacy-test-vectors);
  the other cases are those of the [operations](creation.md), of
  which 17 are not answered yet, so no comparison with the specification
  reads the results (planned). The tests of the core execute no boot plan.
  A test of the board crate of QEMU virt executes them on host memory: the
  tables then map the kernel and the pages of the root, each with its kind, and
  nothing else, and no page is writable and executable. The other tests of the
  board crate show the place of the private pages and of the publication among
  the plans, the stop at a step out of order, the texts of six of the stops at
  an error, the parts in which long code is published, the address at which a
  segment is written, and that there is no first return before the end. Those of
  the crate root show what the first return gives and
  each process for which it gives none.
- **Compile-time guards.** The `subset` step of `cargo xtask check` builds five
  compile-fail cases below `kernel/compile-fail/`: `kernel-root-no-clone`,
  `kernel-slot-tables-no-clone`, `kernel-call-tables-no-clone` and
  `creation-staging-no-clone`, which derive `Clone` for a type that must not
  have it, and `creation-staging-private-fields`, which builds a staging record
  in another module.
- **QEMU.** The case `root-boot` of `cargo xtask qemu-boot` boots its test image
  three times on QEMU virt with one CPU, with the MMU on and the caches off. The
  image boots the root through the entries and enters EL0 on the tables that
  the plans made, with the scheduler dispatch of the root started and the timer
  armed. The transcript must show ASID 1, the six self-checks that the root
  makes at EL0, that of its two capabilities among them, and that
  the boot stack held at most 48 KiB
  ([testing](../../conventions/testing.md#entry-points)). The case shows the
  boot of one root from one small bundle; the limits, the charges and the
  refusals are left to the host tests.
- **Board.** None: no run on the Raspberry Pi 5 boots a root.
- **Proofs.** The specification of the creation component and its statements
  are proved. That the code refines it is not: the target `creation` of
  `verification/targets.json` is planned, and its nine roots exist, the two
  entries of this feature among them. Its proof is planned in the [proof
  path](../../domains/objects-capabilities/creation/proof.md). Three cases of
  the [tool qualification](../../formal-verification.md#qualification) record
  that the pinned tools translate the shapes of the kernel root:
  `borrowed-structure-in-field`, `root-lent-in-parts` and
  `plan-from-slice-element`.
- **What the tests cannot tell.** The write-back of a write set has four parts:
  the buffer, the counts of the capability tables, the ledger and the run
  queues. Only the first can fail, and the tests show that none of the others
  is then written. They do not show the order of the last three, nor which slot
  the write set of the address space holds, which only another CPU could see.
  Nor do they show that the CPU that the first return adds is the boot CPU.

## Limitations

- Only the test images `root-boot`, `dispatch`, `creation`, `vm`,
  `budget-schedule` and `process-faults` of
  QEMU virt boot their root through the feature. The default images
  boot no root, and the Raspberry Pi 5 has no boot wiring for it.
- The limit of private pages of loaded images is `root_private_pages` of the
  [loading
  part](../../domains/runtime-sdk/dispatch/contract.md#loading-configuration);
  its default, 510, is provisional.
- The boot information names no capability yet: its capability table is empty.
  It is to name the root's two capabilities by their fixed handles (planned).
- The root has two capabilities. The one to the device directory comes with the
  device-authority rules (planned).
