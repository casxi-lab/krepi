---
id: krepi.kernel.dispatch
title: System-call dispatch and load validation
status: implemented
modules:
  - kernel/src/loader.rs
  - kernel/src/loader/commit.rs
  - kernel/src/loader/limits.rs
  - kernel/src/loader/segment.rs
  - kernel/src/creation/segments.rs
  - kernel/src/dispatch.rs
  - kernel/src/dispatch/call.rs
  - kernel/src/dispatch/entry.rs
  - kernel/src/dispatch/messages.rs
  - kernel/src/dispatch/operations.rs
  - kernel/src/dispatch/returns.rs
  - kernel/src/dispatch/revocation.rs
  - kernel/src/dispatch/status.rs
  - kernel/boards/qemu-virt/src/transition.rs
  - kernel/abi/inventory.toml
  - kernel/abi/src/lib.rs
operations:
  - spawn_segment
tests:
  - kernel/boards/pi5/src/object_wiring/tests.rs
  - kernel/boards/qemu-virt/src/object_table/tests.rs
  - kernel/boards/qemu-virt/src/root/tests.rs
  - kernel/boards/qemu-virt/src/transition/tests.rs
  - kernel/src/creation/tests/spawn.rs
  - kernel/src/dispatch/tests.rs
  - kernel/src/dispatch/tests/bench.rs
  - kernel/src/dispatch/tests/composition.rs
  - kernel/src/dispatch/tests/creations.rs
  - kernel/src/dispatch/tests/halts.rs
  - kernel/src/dispatch/tests/memory.rs
  - kernel/src/dispatch/tests/messages.rs
  - kernel/src/dispatch/tests/model.rs
  - kernel/src/dispatch/tests/reads.rs
  - kernel/src/dispatch/tests/results.rs
  - kernel/src/dispatch/tests/revocations.rs
  - kernel/src/dispatch/tests/round_trip.rs
  - kernel/src/dispatch/tests/statuses.rs
  - kernel/src/dispatch/tests/vectors.rs
  - kernel/src/lifecycle/tests/calls.rs
  - kernel/src/loader/tests.rs
  - kernel/src/loader/tests/model.rs
  - kernel/src/loader/tests/order.rs
  - kernel/src/loader/tests/results.rs
suites:
  - qemu-boot
theorems: none
related:
  - krepi.kernel.capabilities
  - krepi.kernel.context
  - krepi.kernel.creation
  - krepi.kernel.ipc
  - krepi.kernel.object-table
  - krepi.kernel.private-memory
  - krepi.kernel.process-lifecycle
  - krepi.kernel.root
  - krepi.kernel.scheduling
  - krepi.kernel.waits
---

# System-call dispatch and load validation

## Summary

A program asks the kernel for an operation with an `svc #0`: the version of the
ABI, the number of the operation and its arguments are in registers. The first
part of the feature decodes such a call into its operation, or refuses it with a
status, makes the operation and writes its results.

Every entry from EL0 is one transition of the core. The waits whose deadlines
have passed end first; then the call, the interrupt or the user fault, which
ends the process of its thread, is handled; and then the
thread that the scheduler chooses returns to EL0, or the CPU waits when no
thread can run. On QEMU virt a module of the board crate enters the core and
executes what it gives, for the test images that boot a root.

A process creates a child by naming an image of the boot bundle and the
segments at which the child is to map it. The kernel parses no ELF file, but it
checks every such request itself, whatever a loader at EL0 has checked. The
second part is this validation: the checks of one segment, of the commit of an
image and of the limits of loading, and the operation `spawn_segment`, which
adds a checked segment to the plan of its caller.

A creation begins with `spawn_begin` ([creation](creation.md)). Its commit
gives plans, and so do the operations on [private memory](private-memory.md) but
`reserve`, and a `kill`; the board executes them one at a time within the same
transition.

The default images run no program. The boot of QEMU virt checks the limits of
loading once in every image; that of the Raspberry Pi 5 does not make this check
yet (planned).

The plan of an image and the limits are kernel state in EL1: the kernel root
holds the limits, and the staging record of each process its plan. The dispatch
keeps no state from one transition to the next.

## Interface

The ABI has thirty-one operations: `spawn_segment`, which belongs to this page,
and those of [scheduling](scheduling.md), [capabilities](capabilities.md),
[waits](waits.md), [messages](ipc.md), the [creation](creation.md), [private
memory](private-memory.md) and the [end of a process](process-lifecycle.md). The
inventory
`kernel/abi/inventory.toml` gives each its number, its arguments from `x0` on,
its results from `x1` on, the rights that it needs, its errors and the status of
each of its outcomes, and holds the
statuses, which a call gets in `x0`: 15 values from 0 to 15, of which 12 stays
unused. The crate `krepi-abi` gives a program these numbers and values as
constants, with the version, the rights, the flags of a segment, the bits of a
protection, the most pages of one call on private memory, the start of
the image window, the priority classes, the two fixed slots of a child, the
number of its grants, the bit that moves a capability with a call, the most
sources of a wait set, the most registrations for the death of a process, and
the selectors of `query` with the values of its results.

The entries of the core crate `krepi-kernel` are rows of the [entry
table](../../domains/runtime-sdk/dispatch/contract.md#entry-points). Those of
the module `dispatch` are, of which `compose_return` and `syscall` are
`pub(crate)`:

- `entry(root, cpu, lent, event, now)`: one transition at the
  time `now`. The `Cpu` lends the state of the executing CPU, and
  `lent` the boot bundle and the storage of the lower tables. The `Event` is an
  exception from EL0, an
  interrupt that is pending before a return, or the wake of an idle CPU. The
  `Transition` that it gives is the return of a thread, with its saved context,
  the value of `TTBR0_EL1` and the deadline for the timer; the wait of the CPU,
  with the time of its wake; a write plan, a frame plan or the release plan of an
  ASID, each with a `Pending`; or the halt.
- `resume(root, cpu, lent, pending)`: continues the transition once the plan
  that came with `pending` has been executed. Only the core makes a `Pending`,
  and it cannot be copied.
- `start(root, cpu, now)`: starts the first scheduler dispatch, that of the
  root, before its first return, and gives the deadline or an error.
- `compose_return(root, cpu, now)`: the end of every transition.
- `running(root, cpu)` and `counts(root)`: the process, the thread
  slot and the saved context of the current thread, and the allocated
  slots of four pools with the pages, the capabilities and the ASIDs in use, for
  the diagnostic calls of a test image.
- `syscall(immediate, registers)`: gives the operation that a call asks for, a
  `Call` with the values of its arguments, or the `Status` of the first check
  that fails. `registers` is an array of the values of `x0` to `x8`.

That of the module `loader` is:

- `validate(plan, step, limits)`: makes the checks of one step and gives what it
  accepts, or the error of the first check that fails. The step
  `Segment(segment)` gives the plan with the segment, `Commit(entry)` the number
  of private pages of the image, and `Limits(boot)` the limits.
- `Plan::new(image, offset, file_bytes)`: the plan of an image without a
  segment. It is `pub(crate)`: `spawn_begin`, the empty staging record and tests
  call it.

`validate` is `pub`, with its value types `Plan`, `Segment`, `Step`, `Limits`,
`Boot`, `Accepted` and `Error`, since the boot wiring calls it. A `Segment`
holds the five arguments of the operation: the offset of its bytes in the image,
their number, the virtual address, the size in memory, and the flags, 4 for R, 5
for RX and 6 for RW.

The module `creation` has the operation, a row of the [creation
contract](../../domains/objects-capabilities/creation/contract.md#entry-points):

- `spawn_segment(root, buffers, caller, offset, file_bytes, address,
  memory_bytes, flags)`: adds the segment to the plan that the process `caller`
  has staged. It is `pub(crate)`, for the dispatch.

The module `transition` of the QEMU virt board crate has two functions for an
image: `first_return` enters the root, and `exception` serves every later entry
from EL0. The image sees an entry first and may serve it itself, as a test image
does with its diagnostic calls.

An `Error` of the loading component reaches the caller of `spawn_segment` and
of `spawn_commit` as it is, in `CreationError::Loader`; for a commit `Entry`
comes as `EntryAlignment` or `EntrySegment`. On QEMU virt a refused limit stops
the boot with the text `loader: ` and the name of the error.

## Semantics

- **A call.** Its checks come in this order: the immediate of the `SVC` is 0
  (`UNSUPPORTED_OPERATION`); `x7` is the version 1 (`UNSUPPORTED_VERSION`);
  `x8`, all 64 bits of it, is the number of an operation
  (`UNSUPPORTED_OPERATION`); `x6` is 0, and then each argument register that the
  operation does not use (`INVALID_ARGUMENT`). They come before every check of
  the operation, and `syscall` writes nothing.
- **A transition.** It has one time, `now`. A wait whose deadline has passed
  ends before the event is handled: a sleep with `OK`, every other wait with
  `TIMED_OUT`. A thread runs on after its call or an interrupt, unless its call
  blocks or is `yield`, the deadline of its scheduler dispatch has passed or a
  thread of a higher class is ready. A `revoke` first ends each wait that goes
  through a capability that it withdraws, with `REVOKED`, or on a wait set with
  the position as removed; such a thread runs again once its capability is gone.
  An operation that gives plans ends within
  the same transition: the board executes each plan and enters the core with
  `resume`, without a read of the time, a timer or an interrupt between two.
- **The results.** A call that completes gets `OK` in `x0` and its results in
  `x1` to `x5`; a refused one gets its status. The registers of `x0` to `x5`
  without a value are 0, and every other register is kept. A call that blocks
  gets its result when its wait ends. An `exit`, and a `kill` that ends its
  caller, get none. A `revoke`, a `release` or a `kill` that has not finished
  gets none yet: the thread repeats the `SVC`, so the program sees one call.
- **Interrupts.** The board acknowledges and ends an interrupt before it enters
  the core with it, and arms the timer for the deadline that the core gives
  after that. No thread returns while an interrupt is pending: the core is
  entered with it first.
- **The end of a process.** A user fault and a saved context that
  `Context::validate` refuses end the process of the thread alone, and another
  thread runs ([process lifecycle](process-lifecycle.md)).
- **The halt.** The end of the root, by its `exit`, a `kill`, a user fault or a
  refused context, halts the system. So does a broken premise of the core, which
  no normal build meets.
  The board writes `CASXI_DISPATCH_HALT` and `CASXI_HALTED`.
- **Diagnostic numbers.** The numbers from `0x8000` to `0xFFFF` have no
  operation in the dispatch table of any image. A test image serves its own
  before it enters the core.
- **The status of an error.** Each error of the twelve components whose errors
  an operation can carry has one status. Two of the module `loader` have two: a
  full plan, `Capacity`, is the quota of the caller, `OVERFLOW`, and a plan
  without a segment at a commit is `INVALID_STATE`; an `Entry` that is not a
  multiple of 4 is an `INVALID_ARGUMENT`, and one in no RX segment an
  `INVALID_STATE`. An end beyond 64 bits, the
  error `Overflow`, is an `INVALID_ARGUMENT`. The errors that no program can
  cause have a status too. A handle whose capability a revocation is withdrawing
  gives `REVOKED`, as does a call, a receive or a wait on a notification that
  the revocation ends. Errors of one operation can share a status; the
  [contract](../../domains/runtime-sdk/dispatch/contract.md#errors) says how a
  program tells them apart.
- **The image window.** A child maps its segments and its initial stack from
  `0x4020000000` up. The limits give the size of this window. The stack takes
  its highest pages, and the page below the stack stays unmapped.
- **A segment.** Its checks come in this order: it is not empty and has no more
  bytes in the image than in memory (`Bounds`); address, offset and size are
  multiples of 4 KiB (`Alignment`); its ends fit 64 bits (`Overflow`); it is R,
  RX or RW (`Permissions`); an R or RX segment has as many bytes in the image as
  in memory, and the segment lies below the unmapped page (`Bounds`); a creation
  is staged (`NotStaged`); its bytes lie in the pages of the image
  (`Truncated`); it shares no page with a segment of the plan (`Overlap`); the
  plan has room for it (`Capacity`); and the RW segments stay within the private
  pages of an image (`PrivatePages`). So no page of a plan is both writable and
  executable.
- **A commit.** The entry is a multiple of 4 (`Entry`); a creation is staged
  (`NotStaged`) and its plan holds a segment (`Capacity`); the entry lies in an
  RX segment (`Entry`); and the RW segments and the stack stay within the
  private pages (`PrivatePages`). `spawn_commit` makes this step among its own
  checks.
- **The limits.** They are the seven fields of the loading part of the capacity
  record. The step checks the length of the record, the range of each field and
  the place of the stack (`InvalidConfiguration`), the page tables that the
  window needs (`WindowTables`), the private pages of the root
  (`RootPrivatePages`), and the pages and entries of the boot bundle
  (`BundleLimits`).
- **When the boot checks them.** The boot of QEMU virt makes the step after the
  checks of the object part of the record and before it carves any storage. The
  default image and the images of the object table have no boot bundle and check
  the limits with 0 for the facts of a bundle; the images that run a process at
  EL0 check them with their bundle.
- **A refused call changes nothing** but the registers of its results; a wait
  that ended before it stays ended. `validate` writes nothing. `spawn_segment`
  writes the new plan after its write set has been written back, so a refused
  segment and a write set that fails both leave the plan as it was.
- **A creation in progress.** A process whose staging record holds the cursor of
  a creation has nothing staged for `spawn_segment`, which gives `NotStaged`.
- **Bounds.** A step of a segment or of a commit walks at most the eight
  segments of a plan, a fixed number of times. The step of the limits has no
  loop.

The default record of each board holds these values. They are provisional until
tests measure them (planned):

| Field | Default | Where the value comes from |
| --- | ---: | --- |
| `image_window_pages` | 512 | The limits of the [test vectors](../../domains/runtime-sdk/dispatch/contract.md#legacy-test-vectors) |
| `image_segments` | 8 | The same limits; also the hard limit |
| `image_private_pages` | 64 | The same limits |
| `image_stack_pages` | 4 | The same limits; the larger stack of the prototype, 16 KiB |
| `root_private_pages` | 510 | The most that a plan of the root charges: 494 pages of segments and 16 of stack |
| `bundle_pages` | 256 | The 1 MiB of the prototype |
| `bundle_entries` | 64 | No source: it stands in for a measured value |

## Examples

The examples have the default window: 512 pages, a stack of 4 pages, 8 segments
and 64 private pages. The image has `0x1800` bytes, so its bytes lie in two
pages.

### ex1: Two segments join a plan

A page of instructions from the start of the image, RX at `0x4020000000`, and
then `0x800` bytes from offset `0x1000`, RW with one page of memory at
`0x4020001000`, are both accepted. After each call the plan holds the segment
after those before it, and no other field of the kernel state has changed.

### ex2: Refused segments leave the plan

With the plan of ex1, a segment of size 0 is refused with `Bounds`, one with the
offset 1 with `Alignment`, one with the flags 7, writable and executable, with
`Permissions`, one from the third page of the image with `Truncated`, the first
segment of ex1 again with `Overlap`, and an RW segment of 64 pages with
`PrivatePages`, since the plan has one private page already. With a limit of two
segments a third one is refused with `Capacity`. Each call leaves the plan as it
was. These are the rejected inputs of the feature.

### ex3: Nothing is staged

The first segment of ex1 is refused with `NotStaged` before the boot of the
root, while the staging record of the root holds the cursor of its boot, and
after the end of the boot, which empties the record.

### ex4: Calls that are decoded

With the immediate 0, the version 1 and every other register 0, the number
`0x0011` with 1, 2, 3 and 4 in `x0` to `x3` gives `derive` with the source 1,
the rights 2, the slot 3 and the badge 4. The number `0x0001` gives `yield`.

### ex5: Calls without an operation

A call of `copy`, `0x0010`, is refused with `UNSUPPORTED_OPERATION` when its
immediate is 1, with `UNSUPPORTED_VERSION` when its version is 0 or 2, and with
`UNSUPPORTED_OPERATION` when bit 32 of `x8` is set as well.

### ex6: Registers that must be 0

A call of `close`, which uses `x0` alone, is refused with `INVALID_ARGUMENT`
when `x1` or `x6` is 1.

### ex7: Two broken rules

A call with the immediate 1 and the version 2 is refused with
`UNSUPPORTED_OPERATION`, one with the version 0 and the unused number `0x7FFF`
with `UNSUPPORTED_VERSION`, and one of `copy` with bit 16 of `x8` set and an
`x6` of 1 with `UNSUPPORTED_OPERATION`: the status is that of the earlier check.

## Design

- **One inventory, written out twice.** The core depends on no crate, so the
  dispatch table and `krepi-abi` each hold the numbers, by hand. The step `abi`
  of `cargo xtask check` compares both with the inventory, and the inventory
  with the published operations, so that a number keeps its meaning
  ([testing](../../conventions/testing.md#entry-points)).
- **A `match`, not a registry.** The dispatch table is a `match` on the version
  and the number, with an arm for each operation: no function is kept in a
  table, and no macro writes one. The status of an error is a `match` without a
  wildcard arm, so an error that a component adds does not compile without one.
- **The core decides, the board executes.** The core reads no register and no
  clock: the event and the time come in as values, and the return, the wait, a
  plan or the halt goes out as one. The board decides no thread, no deadline
  and no status, so its order runs on the host with a double of the CPU.
- **Write sets of their own.** Each wait that ends, the operation, the stop of a
  thread and the choice of the next are written back one after the other, so an
  operation that fails undoes nothing of what came before it.
- **Checked where the authority is.** The runtime of a creator parses the ELF
  file at EL0. The kernel sees five numbers for each segment and checks them
  again, so an error of a parser at EL0 cannot make a page writable and
  executable or map bytes of another entry of the bundle.
- **One segment at a time.** Each segment is checked against those accepted
  before it. The fields of a plan are private to its module, so every plan has
  passed these checks, and a commit checks only what needs the whole plan.
- **A fixed order of errors.** The form of the arguments comes first, then the
  state of the kernel, then the quota of the caller. A call that breaks two
  rules gets the error of the earlier one.
- **Limits in the kernel root.** A segment, a commit and the boot of the root
  need the same limits. The boot puts what the step accepted into
  `KernelRoot`, which keeps it as one value that no entry writes, so no
  operation can run with other limits than those that were checked, and the boot
  of the root takes the limit of its private pages from there.
- **Values, not constants.** The limits are data of the capacity record, and the
  loops are bounded by hard limits of the module. Another value of a record
  changes neither the code nor its bounds.
- **Several CPUs.** `syscall` and `validate` work on values and keep no state; a
  transition writes the state of its own CPU, and other state while it holds the
  token. A staging record is per-process state under the token of the process
  slot, and the limits are read-only after boot.

## References

- TIS Committee, *Tool Interface Standard (TIS) Executable and Linking Format
  (ELF) Specification*, version 1.2, 1995: the flags of a program header, whose
  values the flags of a segment are.
- The [requirements](../../domains/runtime-sdk/dispatch/requirements.md) and the
  [contract](../../domains/runtime-sdk/dispatch/contract.md) of the dispatch
  component, and the
  [contract](../../domains/objects-capabilities/creation/contract.md) of the
  creation component.
- The porting records of the modules [`dispatch`](../../porting/dispatch.md) and
  [`loader`](../../porting/loader.md).

## Implementation

- `kernel/abi/inventory.toml` and `kernel/abi/src/lib.rs`: the inventory of the
  operations and the crate `krepi-abi`.
- `kernel/src/dispatch.rs`: `VERSION`, `syscall` with the dispatch table, and
  the checks of the registers that must be 0. `call.rs` beside it has the
  operations with their arguments, and `status.rs` the statuses and a function
  from the errors of each component to them and from the outcomes of a wait;
  `entry.rs` has the settlement of
  expired waits, the event and the steps of the operations that give plans,
  `messages.rs` what the operations on messages and wait sets take beside their
  entries, `revocation.rs` the steps of `revoke` with the waits that they end,
  `operations.rs` the end and the results of a call, and `returns.rs` the steps
  of the return.
- `kernel/boards/qemu-virt/src/transition.rs`: the interrupts, the timer, the
  plans, the wait and the return to EL0 around the core, and the records of the
  halt.
- `kernel/src/loader.rs`: the constants of the image window and the hard limits,
  the value types, `Plan::new` and `validate`.
- `kernel/src/loader/segment.rs`, `commit.rs` and `limits.rs`: the checks of the
  three steps.
- `kernel/src/creation/segments.rs`: the body of `spawn_segment`, its check, its
  write set of one item and the new plan. The entry is in
  `kernel/src/creation.rs`, and the staging record in
  `kernel/src/creation/staging.rs` ([kernel root](root.md)).
- The boot wiring of the object table of QEMU virt,
  `kernel/boards/qemu-virt/src/object_table.rs`, reads the limits from the
  record, counts the facts of the boot and makes the step
  ([object table](object-table.md)).

## Verification

- **Host, a call.** The tests of the module `dispatch` give each operation two
  sets of arguments, and try every immediate, every number of 16 bits with the
  version 1, examples of other versions and of larger numbers, each register
  that must be 0, and each pair of consecutive checks with a call that breaks
  both. 64 fixed seeds of 1,024 random calls each are compared with a model
  written from the inventory. Every error of the twelve components gets the
  status of the inventory. The 158 lines of the prototype's vectors for calls
  are replayed, and the results are compared with the specification.
- **Host, a transition.** Other tests enter the core with a kernel after the
  boot of its root and further threads. They compare the whole state after a
  refused call, the saved context after each end of a call, the order of waits,
  operation and return, and the causes of the halt, and that a user fault or a
  refused context of a child ends that child alone. Those of the board module run
  its order against a double of the CPU. The commit of a child, a `kill` and the
  operations on private memory run through `entry` and `resume` against a double
  that executes their plans, and a `Pending` that does not fit gives the halt.
  Messages, notifications and wait sets run through `entry` between threads of
  several processes, and a revocation ends their waits and makes the threads
  ready in the order of its steps.
- **The step `abi`.** It compares the text of the inventory, of the core and of
  `krepi-abi`; it runs none of the code.
- **Host, a request to load.** The tests of the module `loader` try each check
  at its edges, each pair of consecutive checks with a request that breaks both,
  and random plans against a model written from the contract, in which no page
  is writable and executable. They also replay the 8,222 lines of the [vector
  file](../../domains/runtime-sdk/dispatch/contract.md#legacy-test-vectors) that
  belong to it. The tests of `spawn_segment`
  stage a plan through `spawn_begin` and compare
  the whole state of the kernel before and after a call. Tests of the board
  crates run the step on the default record of each board, and those of QEMU
  virt show that a refused limit stops the boot before any storage is carved.
- **Compile-time guards.** Five cases below `kernel/compile-fail/` must fail:
  `loader-plan-private-fields` builds a plan in another module,
  `loader-plan-private-count` reads the number of its segments there,
  `dispatch-pending-private-fields` builds a `Pending` in another module,
  `dispatch-pending-private-time` reads its time there, and
  `dispatch-pending-no-clone` derives `Clone` for it.
- **QEMU.** The case `dispatch` of `cargo xtask qemu-boot` boots a root that
  makes 54 calls: each of seven operations refused; `copy`, `derive`,
  `close`, `yield` and `revoke` accepted, two revocations in three
  and in four entries; bad handles; unknown numbers and versions;
  and another immediate. It checks each status and result, the number of entries
  and, after each call, that the root can derive from its first two capabilities
  and that its `TTBR0_EL1` is the same. The root then sleeps, uses up its budget
  and goes on, and ends with a user fault, which halts the system. The case
  `creation` makes those that create ([creation](creation.md)), the case `vm`
  those on private memory ([private memory](private-memory.md)), the case
  `budget-schedule` those on messages, notifications and wait sets, by its root
  and its children ([messages](ipc.md), [waits](waits.md)), and the root
  of `root-boot` a few. Those of `dispatch`, `vm` and `root-boot` have one
  process on one CPU, so they show no switch to another thread; the cases
  `creation` and `budget-schedule` show it, to the children of their roots. The
  case `process-faults` makes each operation on a process refused and accepted,
  and a user fault or a refused context ends its children alone. The case
  `process-end` has the exits, the kills, the notifications and the reaps of
  children with objects and children of their own, and ends with the exit of its
  root ([process lifecycle](process-lifecycle.md)). An
  image of `cargo xtask
  qemu-boot` that builds the object table boots only when the step accepts the
  limits of its record. The transcript has no line for the step, and no image
  has a limit that it refuses.
- **Board.** None: the boot of the Raspberry Pi 5 does not make the step.
- **Proofs.** The statements of the
  [specification](../../domains/runtime-sdk/dispatch/specification.md) of the
  component are proved. That the code refines it is not: the targets `dispatch`
  and `loader` of `verification/targets.json` are planned, and so is `creation`,
  which has `spawn_segment` as a root. The status of an error is in no target.
  The composition of a transition, `resume` with it, is in none either.

## Limitations

- Only the test images of QEMU virt that boot a root
  enter and leave EL0 through the feature. The default images run no program,
  the other test images compose their returns themselves, and the Raspberry Pi 5
  has no such wiring (planned).
- A thread whose wait a revocation has ended is paused until a step removes its
  capability, and the steps take CPU time of the thread that calls `revoke`. So the
  pause can go on beyond the deadline of the wait: while threads of a higher class
  run, and without end when the revoker has no budget of its own, as one that has
  given all of it to a child during a call that it serves. A `revoke` of a
  capability above the one under revocation, by another holder, ends the pause too.
- One CPU runs.
- Only the boot of QEMU virt checks the limits of loading. That of the Raspberry
  Pi 5, which has no boot bundle yet, does not (planned); a host test checks the
  default record of that board.
- The default limits are provisional, and `bundle_entries` has no source.
- A boot bundle cannot bring limits of its own yet: an image stops on a bundle
  that holds a capacity record.
