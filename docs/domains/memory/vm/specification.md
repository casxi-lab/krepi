---
specifications:
  - Krepi.Spec.Vm.Basic
  - Krepi.Spec.Vm.Config
  - Krepi.Spec.Vm.Pool
  - Krepi.Spec.Vm.State
  - Krepi.Spec.Vm.Checks
  - Krepi.Spec.Vm.Operations
  - Krepi.Spec.Vm.Acknowledge
  - Krepi.Spec.Vm.Tokens
  - Krepi.Spec.Vm.Composed
  - Krepi.Spec.Vm.Witnesses.Fixture
  - Krepi.Spec.Vm.Witnesses.Pool
  - Krepi.Spec.Vm.Witnesses.Operations
  - Krepi.Spec.Vm.Witnesses.Steps
---

# VM specification

The Lean specification of the `vm` component, written from its
[requirements](requirements.md) and [contract](contract.md) and never from an
implementation. It is an executable model: every definition is computable and
public (`@[expose]`), none is `noncomputable` or chooses with
`Classical.choice`, and none loops: every recursion and every fold is
structural, over a list of the state, such as the rows of a region table, or
over the pages of a range. The modules lie below
[`verification/Krepi/Spec/Vm/`](../../../../verification/Krepi/Spec/Vm/) and
build on the specifications of the
[objects](../../objects-capabilities/objects/specification.md) and
[page-tables](../page-tables/specification.md) components
([Dependencies](#dependencies)). The [proof path](proof.md) gives the proof of
the code against this specification, by the formal target `vm`, under the
premises that it states. All the
entries below have code.

This page describes the modules of the state machine: the window, the
protections, the errors and the plans; the VM part of the capacity record; the
page pool; the state, with its local abstractions of the state of other
components; the checks of the five operations; the operations; the
acknowledgement of their plans and the revocation; the shared fields as
transactions that hold a token; and the calls, the steps of other components
and the reachable states. The thirteen functions of the twelve rows of
functions in the [entry table](contract.md#entry-points) are stated in
`Config`, `Pool`, `State`, `Operations` and `Acknowledge`, and its constants in
`Basic`.

The invariants, the properties and the alignment are stated in
[`verification/Krepi/SpecProperties/Vm/`](../../../../verification/Krepi/SpecProperties/Vm/),
`Invariants`, `Errors`, `Properties`, `Align`, `AlignPages` and
`AlignCreation`, and the specification tests in `Stp` below
[`verification/Krepi/SpecTests/Vm/`](../../../../verification/Krepi/SpecTests/Vm/),
all on the statement side. Each proposition that a theorem proves is a
definition there, registered in
[`verification/statements.json`](../../../../verification/statements.json), 150
in all: 111 of the invariants, 8 properties, 11 of the alignment and 20
specification tests. Its theorem below
[`verification/Krepi/Proofs/Vm/`](../../../../verification/Krepi/Proofs/Vm/)
has the name of the statement with a small first letter ([statements and
proofs](../../../formal-verification.md#statements-and-proofs)). The 83
witnesses that the specification is not vacuous are proved in the three modules
`Pool`, `Operations` and `Steps` below `Witnesses`, and five more beside the
specification tests ([Witnesses](#witnesses)).
[`Krepi.SpecTests.Vm.Replay`](../../../../verification/Krepi/SpecTests/Vm/Replay.lean)
replays the cases of the [vector
file](../../../../verification/vectors/memory/vm.vectors) through the
specification ([vector notation](#vector-notation)).

## Widths and quantifiers

An entry that writes takes the state and its arguments and gives an
`Except Error` of the state after it with its result. A failure is one error
and nothing else: a refused call gives no state and no plan, so its caller
keeps the state from before it. The entries act on the state as on the copies
of the write set of their caller; the write-set buffer, its staging, its commit
and its discard belong to the objects component and to the code of the entry.
The entries, their results and what each changes:

| Entry | Lean | Result | Changes |
| --- | --- | --- | --- |
| `check_config` | `checkConfig` | The `Config` | Nothing: a value |
| `Pool::new` | `Pool.new` | The pool | Nothing: a value |
| `Pool::free`, `Pool::next` | `Pool.free`, `Pool.next` | The number of the free frames; the address of the next frame of a chain, or none | Nothing: read entries |
| `Pool::take` | `State.take` | The physical address of the frame | The free stack, the chain of the process and its number of private pages that are not yet taken |
| `Regions::new` | `Regions.new` | The empty VM head | Nothing: a value |
| `reserve` | `State.reserve` | The start of the region | One new row of the region table |
| `commit` | `State.commit` | The first plan | The usage of committed VM pages; the count of the row, the slots with a table and the cursor; the number of tables in use; the free stack and the chain of the process |
| `decommit` | `State.decommit` | The first plan | The cursor |
| `mprotect` | `State.mprotect` | The first plan, or the result | The cursor; nothing when no page changes its kind |
| `release` | `State.release` | The first plan of the step, `Again`, or the result | The phase and the progress of the row, and the cursor; at a completion the row leaves the table |
| `acknowledge` | `State.acknowledge` | The next plan, `Again`, or the result | The effect of the plan, a leaf or the bytes of a frame, and the cursor; with a returned frame also the usage of the item of its kind, the chain and the free stack and, for a decommit or a release, the count of the row, which leaves the table at a completion |
| `revoke_step` | `State.revokeStep` | The first plan of the step, or the result | The cursor; with an empty chain the whole VM head |

Each entry is stated for all of its inputs at their machine widths, on every
state:

| Value | Lean type | Range |
| --- | --- | --- |
| `address`, `pages`, `protection` | `UInt64` | $[0, 2^{64})$: also addresses outside the window, counts of 0 and ranges that wrap |
| The reference `process` | `ObjectRef` | Every value, also a stale or foreign one |
| The record of `check_config` | `List UInt8` | Every list of bytes, of any length |
| The capacity `processes` of `check_config` | `UInt32` | $[0, 2^{32})$: the boot wiring reads it before the objects component has checked it |
| The base of the pool and the physical address of a frame | `UInt64` | $[0, 2^{64})$ |
| The number of frames and of process slots of `Pool::new` | `Nat` | Exact; the boot wiring passes `pool_pages` of the `Config` and the capacity of the process pool |
| Whether a fault-injection point is armed | `Bool` | Both, for the five operations; the other entries have none |
| A page, a frame, a region with its pages, its count and its progress, the number of tables in use | `Nat` | Exact |
| The bytes of a frame | `Nat` | A number that stands for the 4096 bytes, 0 exactly when each of them is 0 |

Inside a definition arithmetic is on `Nat`, which does not wrap: the end of a
range that wraps 64 bits lies outside the window, and a usage above its limit,
which a state may have, passes no check by a subtraction that stops at 0. The
functions are total, so "for every input the entry returns" holds of the
specification by construction. The results that the contract fixes are those on
states that the invariants describe ([Invariants](#invariants)); each statement
below names the premises that it takes, and a statement that names none holds
on every state.

## Model

### Basic

[`Basic.lean`](../../../../verification/Krepi/Spec/Vm/Basic.lean): the shared
values. The constants are `VM_START` = `0x4040000000`, `VM_END` =
`0x4080000000`, `MAX_REGIONS` = 256, `MAX_CALL_PAGES` = 512, `RELEASE_BATCH` =
64 and `MAX_POOL_PAGES` = 4,194,304 of this component, and `TABLES_PER_SPACE` =
32 of the address-space component. The two owner identities of the boot
carving, `OWNER_PAGE_POOL` and `OWNER_PAGE_FRAMES`, are not in the
specification ([Limits](#limits)). A page of the lower region is its number,
the address divided by 4096 (`pageOf`, `addressOf`), and `slotOf` its 2 MiB
slot, 0 to 511. A `Window` is a range of addresses; the rules on a window take
it as an argument, and the entries pass `WINDOW`.

`protectionValid`, `protectionExecutes` and `protectionKind` read the mask of
an `mprotect`: the values 1 and 3 give `UserReadOnly` and `UserReadWrite`, 5
and 7 are valid and ask for execute, and every other value is invalid. `Error`
has the 19 errors of the [error table](contract.md#errors) that a check of this
component gives, in its order; `wrongPool` and `staleReference`, which the
resolution of the reference of a process gives; and `injectedFault`, of a
fault-injection point of a test build. `Error.name` gives the name of the
contract, `Error.place` the place in the order of errors of the [security
model](../../../security.md#internal-choices), with 0 for
`InvalidConfiguration`, which stops the boot, and 9 for a fault, and
`Error.ofObject` reads an error of the objects component.

`EntryPoint` names the eight entries that write the state after the boot, and
`EntryPoint.errors` the errors of each in the order of its checks. A `Plan` is
what it changes: `map`, the write plan of `Tables::map_page` for a page, its
frame and a kind; `unmap`, that of `Tables::unmap_page`; and `zero`, the frame
plan `Zero`. `Copy`, the other form of a frame plan, is given by the creation
component alone. A `Step` is a plan, `again`, or `done`, the result, which
carries no value.

### Config

[`Config.lean`](../../../../verification/Krepi/Spec/Vm/Config.lean): the VM
part of the capacity record. `Part.decode` reads its four fields from the bytes
48 to 63 of a record of at least `RECORD_END` = 64 bytes, and none from a
shorter one; `Part.check2` and `Part.check3` are the second and the third
check, on the three counts of pages and on the reserved field. `checkConfig`
makes the three checks of [Configuration and the page
pool](contract.md#configuration-and-the-page-pool) in their order, all with
`InvalidConfiguration`, and gives a `Config`: the three values and the pages of
the two allocations that the boot wiring carves, `pool_pages` for the page pool
and `metadataPages` for the frame metadata, 16 bytes for each frame and 8 for
each process slot, rounded up to whole pages.

### Pool

[`Pool.lean`](../../../../verification/Krepi/Spec/Vm/Pool.lean): the page pool
as a value. A `Pool` holds the physical address of frame 0, the number of
frames, the free stack with its top first and, for each process slot, the
committed chain with its head first, a list of `Holding`, a frame with its
kind, `committed` or `loaded`. The links of the frame metadata in both
directions are the neighbours in the list (`after`, `before`). A frame is its
number in the pool, so no rule of this component reads a physical address:
`Pool.new`, `Pool::take` and `Pool::next` alone have one (`Pool.addressOf`,
`Pool.frameAt`).

`Pool.new` gives every frame free, the lowest on top, and empty chains; it
makes no check, as the contract gives none. `Pool.free` is the length of the
stack. `Pool.take` moves the top of the stack to the head of a chain, and
`Pool.giveBack` a frame from any place of a chain to the top of the stack.
`Pool.next` gives, for the address of a frame on a chain, that of the frame
linked after it, and none at the end of the chain, for a free frame and for an
address that is not that of a frame.

### State

[`State.lean`](../../../../verification/Krepi/Spec/Vm/State.lean): the state on
which the entries act, with the resolution of a reference and `Pool::take`. A
`State` has five fields:

- `kernel`, the state of the [composed
  layer](../../objects-capabilities/objects/specification.md#kernel) of the
  objects component: the object table with the quota record of each process,
  and its abstract counts of committed VM pages and of private pages of loaded
  images. `vm_regions` is read from its capacities (`State.rows`);
- `config`, the `Config` of the boot;
- `pool`, the page pool;
- `contents`, for each frame a number that stands for its bytes;
- `spaces`, for each process slot a `Space`: its region table and what the
  rules of this component read or write of the address space of its process.

A region table is one value, `Regions`: the regions in address order, each a
`Region` with its start, its pages, the count of its pages that hold a frame
and its `Phase`, live or pending with its progress; the 2 MiB slots of the
window that hold a level 3 table, each once; and the cursor. A `Cursor` is the
operation in progress, and `Cursor.plan` the plan in flight that follows from
it: a commit, a decommit, an `mprotect` or a step of a release with its `Work`,
the region, the page in flight, the end of its pages and the frame of that
page; or a step of a revocation with the frame in flight and the number of the
frames that it may still take.

Each of these fields is a **local abstraction**, as much of the state of
another component as the rules of this one read or write. The component named
here is to align it with its own state:

| Field | Abstracts | Written here by | Aligned by |
| --- | --- | --- | --- |
| `Space.leaves` | The leaves of the lower tables of the process that map a frame of the pool, among them every leaf of the VM window (`Leaf`) | The `acknowledge` of a write plan | The statements `PlansApply`, `OthersKeepTables` and `LookupMatchesLeaves` of this component, with the table set of the [page-tables specification](../page-tables/specification.md#map) |
| `Space.tables` | The number of the tables of its segment in use | A commit, which counts all the tables that it needs at its write-back, while the table set takes each with the plan that needs it | The same statements |
| `Space.reset` | Whether the lower tables of the process have been reset | No entry | The [lifecycle specification](../../objects-capabilities/lifecycle/specification.md), whose destruction resets them by the step `reset` of this one |
| `Space.untaken` | The private pages that the creation of the process has charged and not yet taken | `Pool::take` | The specification of the [creation](../../objects-capabilities/creation/specification.md) component, whose commit charges them in its first write set and takes them after the write-back of its second |
| `Space.outside` | The private pages of loaded images that are not frames of the pool, those of the root in its private allocation | No entry | The specification of the creation component, whose boot of the root charges them |
| `contents` | The bytes of a frame, the memory of its holder and no field of the kernel | The `acknowledge` of a zero plan | The proof of contexts, user copies and the private VM, by release 0.2, which describes the execution of the plans and the user memory |

`State.init` is the state before the boot of the root. `State.resolve` gives
the slot of a reference, or `WrongPool` or `StaleReference`; it asks whether
the reference resolves, not whether the process is Alive. `State.Running`,
`State.Reset` and `State.Loading` are the premises of the five operations, of
`revoke_step` and of `Pool::take` ([Composed](#composed)). `State.take` is
`Pool::take`: it changes no quota, since the commit of a creation has charged
the page before its write-back, and it counts one page less that is charged and
not yet taken.

### Checks

[`Checks.lean`](../../../../verification/Krepi/Spec/Vm/Checks.lean): the checks
that the five operations make before their first write, one definition for each
rule. None writes: each gives the error of the rule that a call breaks, or what
the later rules need of the state. In the order of the places:

- the form of the arguments: `checkAlignment`; `checkPlacement` for a
  `reserve`; `checkRange` for a commit, a decommit and an `mprotect`;
  `checkProtection`; and `checkStart` for a release;
- the region that the address names: `Regions.checkRegion`, that in which the
  first page of a range lies, when the range ends at or before its end; and
  `Regions.checkStarting`, that which starts at the address of a release;
- rights: `checkExecute`;
- object state: `Region.checkLive`; `Regions.checkIdle`, no plan in flight;
  `Space.checkNoneCommitted` and `Space.checkAllCommitted`; and
  `Regions.place`, the start of a new region, the address given when its range
  meets no region, pending ones included, or `Regions.lowest`, the lowest that
  fits;
- the quota of the caller: `State.checkRows`; `State.checkQuota`,
  `QuotaRecord::check` of the objects component; `State.checkCap`; and
  `Space.checkTables`, on `Regions.newTables`, a level 3 table for each new 2
  MiB slot of the range and the level 2 table of the window when no slot has
  one;
- shared capacity: `Pool.checkFree`, which gives the top frame of the stack.

`Regions.lowest` tries the start of the window and the ends of the regions in
address order, since from any other address the range could start one page
lower.

### Operations

[`Operations.lean`](../../../../verification/Krepi/Spec/Vm/Operations.lean):
`State.reserve`, `State.commit`, `State.decommit`, `State.mprotect` and
`State.release`. Each makes all its checks, in the order of its rule section,
before its first write; an armed fault-injection point refuses with
`InjectedFault` exactly the calls that would otherwise succeed with a write
set. The write-back is one step of the state, and only after it comes the first
plan, always that of the cursor in the new state.

- `State.reserve` inserts a live region without a committed page at its place
  in address order and gives its start.
- `State.commit` charges the pages by one step `count` of the composed layer of
  the objects component (`State.count`), raises the count of the region,
  records the slots, the tables and the cursor, and then takes the frames page
  by page (`Pool.takeCommitted`), so that the frame of each page is linked just
  before that of the page before it.
- `State.decommit` and `State.mprotect` look for the first page with work
  (`Space.next`): every page of a decommit has some, and an `mprotect` passes
  over the pages that have the requested kind and gives the result at once,
  with nothing changed, when all have it.
- `State.release` is one step of the long operation. It marks the region
  pending and moves its progress past the pages that the step examines, at most
  `RELEASE_BATCH`, before the plan of the first committed page among them.
  `State.endRelease` ends a step: with the completion when the progress has
  reached the end of the region or its count is 0, and with `Again` otherwise.
  A step without a committed page ends in the call itself.

### Acknowledge

[`Acknowledge.lean`](../../../../verification/Krepi/Spec/Vm/Acknowledge.lean):
`State.acknowledge` and `State.revokeStep`. A plan takes effect in the state
when it is acknowledged: `State.acknowledge` writes the effect of the plan in
flight, a leaf mapped or removed or a frame zeroed, and gives the next step,
which follows from the cursor and the state alone. The acknowledgement of a
zero plan returns the frame (`State.returnFrame`, `State.returnPage`): its
bytes are 0, one page of the item of its kind is credited, the count of its
region falls by one, it leaves the chain for the top of the free stack and the
cursor moves on, all in one step of the state, so that no state has a page
credited and its frame not back.

`State.revokeStep` gives the zero plan of the head of the chain, the first of at
most `RELEASE_BATCH` frames, the number that it writes into the cursor whatever
the length of the chain: `resetCountHolds` holds a state with 63 frames left in
the cursor and 2 on the chain ([Witnesses](#witnesses)). The acknowledgement of
the last of them gives `Again`, also when the chain is then empty. With an empty
chain it writes `Regions::new()` into the VM head and gives the result. Neither
entry has a fault-injection point, since both follow plans that have been
executed.

`State.acknowledge` gives `InvalidState` for a VM head without a plan in
flight, and in four branches that no state of the invariants reaches: a frame
on no chain, a credit that the objects component refuses, a commit whose next
page has no frame, and a cursor whose region is gone. `ErrorsAsListed` states
that where the invariants hold only the first refuses.

### Tokens

[`Tokens.lean`](../../../../verification/Krepi/Spec/Vm/Tokens.lean): the shared
rows of the [state fields](contract.md#state-fields) as transactions that hold
a token, in the way of the
[objects](../../objects-capabilities/objects/specification.md#tokens)
specification. A `TokenKey` is the token of a process, for its VM head, its
rows and its chain, or that of the page pool. `State.tokenKeys` names those of
a call: the token of the process, and that of the pool as well for
`Pool::take`, for a commit and for the `acknowledge` of a zero plan, the three
that take or return a frame. `Tokens.run` gives the result of the call when the
tokens cover them and none otherwise. With one CPU the executing CPU holds
every token, `Tokens.executing`, so every transaction is the entry itself.
`publishConfig` is the publication of the `Config` by the boot CPU: from no
`Config`, once, that which `check_config` gives; with the error of the check
there is still none.

No registered statement speaks of the tokens or of the publication. Two
witnesses do ([Witnesses](#witnesses)). `poolTakesToken` states for every
state, reference, entry and result that with every token a call is the entry
itself; that without the token of the process no entry is enabled; and that
without that of the pool the take, the commit and the `acknowledge` of a zero
plan are not enabled, while every other call needs the token of the process
alone. `configPublishedOnce` states for one record that the `Config` that
`check_config` gives is published, and nothing once one is, and that a record
of 63 bytes publishes none. `Pool::free` and `Pool::next` write nothing and are
no transactions here. The commit of a
[creation](../../objects-capabilities/creation/contract.md#child-processes)
calls both under tokens that it holds already: that of the page pool from its
check of `Pool::free` to its last take, and that of the child from its checks
to its result, under which its `acknowledge` reads the chain of the child with
`Pool::next` (One transition; The frame of a private page).

### Composed

[`Composed.lean`](../../../../verification/Krepi/Spec/Vm/Composed.lean): the
transitions of the state. A `Call` is a call of one of the eight entries,
without a fault-injection point, `State.Permits` its premise, and
`State.StepBy` a successful call of an entry with any arguments that satisfy
it. The entries do not check what their composers guarantee; the premises are:

| Premise | Of | What it says | Guaranteed by |
| --- | --- | --- | --- |
| `State.Running` | The five operations | The reference resolves, and the tables of the process have not been reset | The dispatch, since only the running thread of a live process calls them ([Extractability](contract.md#extractability)), and the [lifecycle](../../objects-capabilities/lifecycle/contract.md#destruction) component, which removes that thread before it resets the tables |
| `State.Loading` | `Pool::take` | `State.Running`, no plan in flight in the VM head, and a private page that is charged and not yet taken | The commit of a [creation](../../objects-capabilities/creation/contract.md#child-processes), which calls it after its write-back once for each private page |
| `State.Reset` | `revoke_step` | The reference resolves, and the tables of the process have been reset | The lifecycle component ([Revocation at process destruction](contract.md#revocation-at-process-destruction), Premises) |
| None on the state | `acknowledge` | The plan in flight has been executed; no field holds it | The [round trip of plans](../../runtime-sdk/dispatch/contract.md#the-round-trip-of-plans) of the dispatch |

`Other` names the steps of other components on the fields that they share with
this one, and `State.other` the state after one, none when its premises do not
hold. A step is at least as wide as what its component does: the premises are
those that make it that step and those that the rules of this component rely
on, and every other check of its component, such as the free frames that a
creation finds for its private pages or the state Dead of a process that is
reaped, only leaves fewer steps.

| Step | What it is, and of which component | Premises, and who guarantees them |
| --- | --- | --- |
| `kernel` with `bootRoot` | The [boot of the root](../../objects-capabilities/creation/contract.md#the-boot-of-the-root), of the creation component: `Regions::new()` in the VM head of the root, its root table in use, and its private pages outside the pool | The limit of committed VM pages is `root_vm_pages` of the `Config`, which the boot of the root passes to `root_limits` ([Quotas](contract.md#quotas)) |
| `kernel` with `spawn` | The write-back of the first write set of the commit of a [child process](../../objects-capabilities/creation/contract.md#child-processes), of the creation component: the same for the child, whose private pages are charged and not yet taken | None of this component |
| `kernel` with `reap` | The [reaping](../../objects-capabilities/lifecycle/contract.md#reaping) of a process, of the lifecycle component, which leaves the slot empty | The VM head is `Regions::new()`, as the completed revocation leaves it: the lifecycle component, whose order of the destruction has the revocation before the reaping |
| `kernel` with `create`, `releaseObject` or a `count` of capability slots | The creations and releases of endpoints and notifications and the counts of capability slots, of the creation, capabilities and lifecycle components; they touch no field of this one | None of this component. A `count` of committed VM pages or of private pages of loaded images is no step here: the entries of this component make them |
| `tables` | The plans of a creation that take tables of the segment: `clone_kernel_from` and `map_page`, of which that of a page that is no frame of the pool is this step alone | `State.Idle`, and the tables in use stay at most 32: the creation component. The [check of the loading part](../../runtime-sdk/dispatch/contract.md#loading-configuration) at boot leaves every child the tables of its image, and the root plan refuses a bundle that needs more than its segment has left ([table pools](../address-space/contract.md#table-pools)) |
| `copy` | The frame plan `Copy` of a creation, of the bytes of a file into a private page | `State.Idle`, and a loaded frame of the process that no page maps: the creation component, whose plans copy a page before they map it |
| `mapLoaded` | `map_page` of a private page of a creation, for writing | The same, a page below the VM window and a page without a leaf: the creation component, whose plans map each private page once |
| `write` | A store of a thread at EL0 to a page | `State.Running`, and a leaf of the page with the kind `UserReadWrite`: the hardware, by the descriptors that the [page-tables](../page-tables/contract.md#descriptors-and-attributes) component writes |
| `reset` | `Tables::reset` in the [destruction](../../objects-capabilities/lifecycle/contract.md#destruction) of a process, of the lifecycle component: no page stays mapped and the root table alone stays in use, while the VM head and the chain stay as they are until the revocation | `State.Idle`: the lifecycle component, which removes the thread of the process between two transitions, where the cursor is empty |

`State.Idle` is `State.Running` with no plan in flight in the VM head.
`State.Initial` holds of the states before the boot of the root: an object
table that `ObjectTable::new` builds, the `Config` that `check_config` gives
for its process capacity, and the pool that `Pool::new` gives for a range whose
start is a multiple of 4096, whose end is within the physical addresses and
whose frames are zero. `State.Reachable` holds of the states that successful
calls of the entries and steps of other components reach from them, in any
order. `fixtureReached` and `premisesDistinguish` give, for every kind of step
of another component, a state on which it is enabled, and `premisesRefuse` two
that a premise refuses ([Witnesses](#witnesses)).
The
[lifecycle specification](../../objects-capabilities/lifecycle/specification.md)
calls the step `reset`, `revoke_step` and `acknowledge` here for the reset
and the revocation of a destruction, and states that its reap and its
releases keep the invariants of this component (`ReapLayersHold` and its
like); that the transactions of the components are these steps is
to be stated with the composition, by release 0.2. The steps that make up a
creation or
a destruction are not composed here into one operation; that composition
belongs to the proof of object lifetimes, waits and sequential composition, by
release 0.2.

### Invariants

[`Invariants.lean`](../../../../verification/Krepi/SpecProperties/Vm/Invariants.lean)
of the properties: eleven invariants of the state, and the statements of their
establishment and of their preservation. The definitions extend the namespace
of the specification, so that they read as fields of its state; the statements
are in `Krepi.SpecProperties.Vm`. A structural invariant states the shape of
the values that the entries write; a functional invariant states what the state
means. Every invariant quantifies over the process slots, the rows, the leaves
or the frames of a state, so each is decidable in the specification;
`State.Holds`, their conjunction, is evaluated one invariant at a time, since
the instance of the whole is beyond the default `synthInstance.maxSize`. The
column "Boot check" says whether the kernel can check the invariant at boot on
its own state.

| Invariant | Kind | States | Established by | Preserved by | Read by | Boot check |
| --- | --- | --- | --- | --- | --- | --- |
| `State.WellFormed` | Structural | The state of the objects component is well-formed; it is booted, or no process slot holds a process; there is one space and one chain for each process slot, and one number for the bytes of each frame; the pool has the frames of the `Config`, whose three counts are within the bounds of `check_config`, from a multiple of 4096 on and within the physical addresses; and a slot without a process has the empty space | `ObjectTable::new`, `check_config`, the carving of the boot and `Pool::new` | Every step: none changes a capacity, the `Config` or the range of the pool; the boot of the root and the creation of a process write a new space, and a reap leaves the empty one | Every entry that reads or writes a slot by its number; `Pool::take` and `Pool::next`, which give an address | Yes, on the capacities, the `Config` and the range of the pool |
| `State.RegionsDisjoint` | Functional | A region table has at most `vm_regions` rows in use; each is a region of at least one page that starts at a multiple of 4096 and lies in the VM window, whose count and progress are at most its pages; and the rows are in address order, each ending at or before the start of the next | `Regions::new` | `reserve`, by its checks; a commit, whose pages are of its region and were not committed; a release, whose progress stops at the end of its region | Every operation that finds the region of an address; the lowest place of a `reserve`; the bound of the steps of a release | Yes, every region table is empty |
| `State.OneHolder` | Functional | The free stack and the chains of all process slots together hold every frame of the pool exactly once and nothing else, and the chain of a slot without a process is empty | `Pool::new`, whose stack holds every frame | `Pool::take` and a commit, which move the top of the stack to a chain; the `acknowledge` of a zero plan, which moves a frame of a chain to the top; a reap, whose process has usages of 0 and so an empty chain | Every step that names a frame | Yes, linear in the frames |
| `State.FreeFramesZero` | Functional | Each frame of the free stack reads 0, and so does each frame that a commit has taken for a page that it has not mapped yet | The carving of the pool, which zeroes it before `Pool::new` | The `acknowledge` of a zero plan; a commit, which takes free frames; a store and a copy, which write frames that the process holds and no commit has in transit | A commit, whose pages read 0 | No: the bytes of a frame are no field of the kernel, and the boot zeroes them itself |
| `State.LeavesHeld` | Functional | A page of a process has at most one leaf, and no two pages map one frame; a page of the VM window lies in a region of the process and maps a committed frame of it, read-write or read-only; a page below the window maps a loaded frame of it, read-write; no other page maps a frame of the pool; and a process whose tables have been reset maps nothing | The creation of a process, which starts with empty lower tables | The `acknowledge` of a map, whose frame is in transit, and of an unmap; a release that completes, whose region has no page left; the creation of a process, which maps each private page once, below the window; the reset | `reserve`, whose new region has no mapped page; the unmap plans, whose frame is on the chain; the credit, whose item is that of the kind; `NeverExecutable` | Yes, no lower table has a leaf |
| `State.CommittedMapped` | Functional | Unless the tables have been reset, each committed frame of a process is mapped by a page of it or is in transit | The creation of a process, whose chain has no committed frame | A commit, whose frames are in transit until each is mapped; the `acknowledge` of an unmap and of a zero plan | The end of a release: with no mapped page left in its region, no frame of the region is left on the chain | Yes, no process holds a frame |
| `State.CountsExact` | Functional | Unless the tables have been reset, the count of each region is the number of its mapped pages with the frames in transit of the operation on it | `reserve`, whose region has no mapped page | A commit, which raises the count by the frames that are then in transit; the `acknowledge` of a zero plan, which lowers it with the return of the frame | The end of a release, which completes a region whose count is 0; the return of a frame, whose region counts it | Yes, every region table is empty |
| `State.UsageCounted` | Functional | For every process slot, the usage of committed VM pages is the number of the committed frames of its chain, at most `vm_page_cap`; that of private pages of loaded images is the number of its loaded frames with the pages charged and not yet taken and those outside the pool; the abstract counts of the objects component are the same numbers; the control usages of both items are 0; the root has none to take, and no other process has any outside the pool | The state before the boot, without a usage or a frame | The boot of the root and the creation of a process, which charge the private pages; `Pool::take`, which takes one of them; a commit, which charges as many pages as it takes after its check of the cap; the return of a frame, which credits its item | The credit, which then finds its page; the checks of a commit; the reap of a process, which needs both usages at 0 | Yes, on the quota records and the chains |
| `State.TablesCounted` | Functional | For a process whose tables have not been reset: its slots are 2 MiB slots of the window, each once, with that of every mapped page of the window among them; and its root table and the tables of the window that the slots need are among its tables in use, at most 32. After the reset one table is in use | The creation of a process, which starts with its root table | A commit, which records the slots of its range, counts the tables that they need and checks the bound; the tables that a creation adds; the reset. No slot leaves a region table before the revocation completes | The check of the tables of a commit; the map plans, for which `map_page` finds its tables | Yes, no process has a table |
| `State.PendingSwept` | Functional | Unless the tables have been reset, no page of a pending region before its progress is mapped, but those that the step in progress has still to unmap | The first step of a release | Each later step, which starts at the progress; the `acknowledge` of its plans; a commit, which refuses a pending region | The end of a release: at the end of the region no page of it is mapped, so the row leaves the table and no frame is lost | Yes, every region table is empty |
| `State.CursorSettled` | Functional | The cursor of every process slot names a plan that the state admits ([below](#the-cursor-between-two-plans)) | `Regions::new`, which has no cursor | Each operation, which writes the cursor of its first page; `acknowledge`, which advances it or empties it; the other steps, which find no plan in flight in the VM head that they change | `acknowledge`, which then refuses only a VM head without a plan | Yes, no VM head has a cursor |

The reset removes every mapping and leaves the rows, their counts and the slots
as they are until the revocation completes, which lowers no count. So what
`CommittedMapped`, `CountsExact`, `TablesCounted` and `PendingSwept` say of the
mapped pages, the counts and the slots is said of a process whose tables have
not been reset. The **frames in transit** (`State.inTransit`) are the committed
frames that no page maps between two plans: those that a commit has taken for
its pages that are not mapped yet, that whose zero plan is in flight in a
decommit or a release, and that of the page of an `mprotect` whose map is in
flight.

The statements:

| Transition | Statements | Premises |
| --- | --- | --- |
| The state before the boot of the root | `Init<Invariant>`, 11 | `State.Initial` |
| Each of the eight entries that write the state | `<Entry><Invariant>`, 88: `Take`, `Reserve`, `Commit`, `Decommit`, `Mprotect`, `Release`, `Acknowledge` and `RevokeStep` with each invariant | `State.Holds` and `State.StepBy`, the premise of the composer with it |
| A step of another component | `Other<Invariant>`, 11 | `State.Holds` and `State.OtherStep` |
| Every reachable state | `ReachableHolds`, 1 | `State.Reachable`; the conclusion is `State.Holds`, and that the state of the objects component is reachable in its composed layer, so that what that component states of its reachable states holds of it, the [conservation](../../objects-capabilities/objects/contract.md#metadata-quotas) of the limits and usages among it |

**Outside the reachable states.** A statement of preservation takes the eleven
invariants and the premise of the call, and neither reachability nor a
functional invariant of the objects component. So it holds of states that the
kernel does not reach as well: states with plans of several processes in
flight, although no cursor crosses a transition, states with a usage above its
limit, which `usageAboveLimit` shows, and states in which a process has begun
its operations before its creation has taken every private page. The proof of a
composition can therefore use it between any two steps, and a host test may
build such a state.

#### The cursor between two plans

`State.cursorSettled` states what a cursor needs, by its operation:

- A commit, a decommit and an `mprotect` have their pages in a live region of a
  process whose tables have not been reset. No page that a commit has yet to
  map is mapped, the 2 MiB slot of each is recorded, and the frame in flight
  and those that the chain links before it are one for each of these pages,
  committed and mapped by no page. The page of a decommit or of an `mprotect`
  has the frame in flight, and each later page is committed.
- An `mprotect` asks for read-only or read-write, and a page whose unmap is in
  flight has another kind. The 2 MiB slot of its page is recorded.
- A step of a release has its pages in a pending region, up to its progress,
  and its page has the frame in flight.
- A step of a revocation is that of a process whose tables have been reset: its
  frame heads the chain, and the number of the frames that it may still take is
  at least that one and at most `RELEASE_BATCH`. The chain can have fewer.

The slot of an `mprotect` is a clause of its own because, between its two
plans, its page is not mapped: `State.TablesCounted` then says nothing of it,
and without the clause the other ten invariants would hold of a state from
which the second plan maps a page into a slot without a table.
`mprotectBetweenPlansHolds` shows such a state, on which the cursor alone is
not settled. The clause asks for nothing beyond the
[contract](contract.md#tables-and-extents), by which the slot of a page that
has been committed keeps its level 3 table until the reset;
`MprotectCursorSettled` establishes it from `State.TablesCounted`, since the
page is mapped when the cursor is written.

### Properties

[`Errors.lean`](../../../../verification/Krepi/SpecProperties/Vm/Errors.lean)
and
[`Properties.lean`](../../../../verification/Krepi/SpecProperties/Vm/Properties.lean):
eight properties of the entries. Each takes a state that keeps the invariants,
but the first two clauses of `FramesReturnZeroed`, on what `State.init` gives
and on the states before the boot, and the clause of `check_config`. The
expected values are written from the contract, with its numbers, and not by the
checks of the specification. The subject of several is the **run** of a call
(`runOf`): the call, and then the execution and the `acknowledge` of each plan
that it and its acknowledgements give, until one gives `Again` or a result,
within `MOST_PLANS` = 1,024 plans, two for each page of a decommit or an
`mprotect` of 512 pages. A run has no step of another process between two of its
plans.

- `ErrorsAsListed`: for any reference and any arguments, `Pool::take` and each
  of the five operations give the error of the first row of their table whose
  condition holds, and none when no row holds; an armed fault-injection point
  is a row after the others. There are six tables, `takeTable`, `reserveTable`,
  `commitTable`, `decommitTable`, `mprotectTable` and `releaseTable`, each a
  list of conditions with their errors in the order of the contract. An
  `mprotect` that no row refuses and that changes the kind of no page gives its
  result at once and leaves the state as it was, armed or not. `acknowledge`
  refuses, beside a reference that does not resolve, exactly a VM head without
  a plan in flight, and `revoke_step` exactly one with a plan in flight. And
  `check_config` refuses exactly the records of `configRefused`, with its one
  error, and gives every other the `Config` of `configOf`: its three values,
  and as the pages of the metadata the least number that holds their bytes.
- `ReservePlaces`: with `State.Running`, a `reserve` that succeeds gives the
  start of a region that lies in the window and meets no other region, pending
  ones included: the address given or, with the address 0, one below which the
  pages fit at no address of the window. The table has the rows that it had and
  one more, of that start and the pages asked for, live and with the count 0;
  and nothing else of the state changes.
- `CommitMapsZeroPages`: with `State.Running`, the run of a commit that
  succeeds ends with its result, after one plan for each page (`committedAs`).
  The top frames of the free stack, in their order, are those of the pages:
  each page has the map of its frame, read-write, and is mapped so at the end;
  each frame reads 0; and they are linked at the head of the chain, that of the
  last page first. The other pages and the bytes of the pool are as they were;
  the count of the region and the usage grow by the pages; the slots of the
  range are recorded beside those from before; and the tables grow by one for
  each new slot and by one for the first.
- `RangesChangeAsAsked`: with `State.Running`, the run of a decommit that
  succeeds gives for each page, in address order, its unmap and the zero plan
  of its frame; the frames go on top of the free stack one after the other, off
  the chain and at 0; no page of the range is mapped; the count and the usage
  fall by the pages; and the other pages, the region, the slots and the tables
  stay (`decommittedAs`). The run of an `mprotect` gives, for each page whose
  kind is not the one asked for, its unmap and its map with the same frame and
  that kind, and no other plan; at the end every page of the range has its
  frame and the kind asked for, and nothing but these leaves has changed
  (`protectedAs`).
- `FramesReturnZeroed`: `State.init` keeps the state of the objects component
  and the `Config` that it is given, and its pool starts at the base that it is
  given and has as many frames as `pool_pages` counts; before the boot of the
  root every frame is on the stack, the lowest on top. With `State.Loading`,
  `Pool::take` gives the address of the top frame, which reads 0 and becomes the
  head of the chain as a loaded frame, one page less is charged and not yet
  taken, and the VM head stays (`takenAs`). A call puts a frame on the free
  stack exactly when it is the `acknowledge` of the zero plan of that frame: the
  process held it, no page of any process maps it, before or after, it reads 0,
  it leaves the chain, whose other frames keep their order, for the top of the
  stack, and the ordinary usage of the item of its kind falls by one page, with
  the limits, the control usages and the other item as they were (`returnedAs`).
  A take and a commit take frames from the top alone; every other call, and
  every step of another component, leaves the pool as it was.
- `NeverExecutable`: no page of a process maps a frame of the pool with a kind
  that executes at EL0 or EL1; no plan that a call gives maps a frame with such
  a kind; and an `mprotect` with the execute bit is refused, with
  `ExecuteDenied` or for its form, its reference or its region.
- `LongOperationsComplete`: for a process without a plan in flight, by its own
  calls alone. A call of `release` for a region at its progress has the run of
  `releasedAs`: the unmap and the zero plan of each committed page among the
  next 64 at most, in address order, and then the result, without the region,
  when its pages are all examined or its count is 0, and otherwise `Again`, the
  region pending at the new progress with the count of the frames left. From
  its write-back on, before the first of its plans is executed, the region is
  pending at that progress. A region of $n$ pages, of which $d$
  have been examined, leaves the table within $\lceil (n - d) / 64 \rceil$
  calls, and at least one; then no page of its range is mapped, the usage is
  lower by exactly the count that it had, and the other regions and pages are
  as they were. A `revoke_step` gives the zero plans of the first 64 frames of
  the chain at most, in its order, and then `Again`, or the result for an empty
  chain; a process with $m$ frames is revoked within $\lceil m / 64 \rceil + 1$
  calls: it holds no frame, its VM head is empty and its usage of committed VM
  pages is 0, and so is that of private pages of loaded images when it has no
  page to take and none outside the pool ([Limits](#limits)). And in every
  state in which a step of a revocation may still take `left` frames, whatever
  other processes have taken or returned since the step began, the rest of the
  step gives the zero plans of the first `left` frames of the chain, or of all
  of them when it has fewer, and then `Again`, and leaves no cursor.
- `WritesWithin`: a call that succeeds under its premise leaves the `Config`,
  the range of the pool and, of every other process, the space, the chain, the
  quota record and the abstract counts as they were, and the bytes of every
  frame but that of an acknowledged zero plan. Of its own process, only an
  `acknowledge` changes a leaf, that of the page in flight alone; a region stays
  as it is unless it holds the address at which the call works, none has another
  start or other pages than before but that of a `reserve`, only a `release`
  changes the phase of one, so no acknowledgement moves its progress, and only
  the `revoke_step` that finds an empty chain frees every row; the slots change
  only with a commit and at the end of a revocation, and the number of tables
  only with a commit; the reset and the pages outside the pool stay, and those
  to take but for `Pool::take`; and the pool changes only with a take, a commit
  and the acknowledgement of a zero plan. The state of the objects component
  changes by exactly one step `count` with a commit and with the return of a
  frame (`countOf`), and by none otherwise.

### Alignment statements

[`Align.lean`](../../../../verification/Krepi/SpecProperties/Vm/Align.lean),
[`AlignPages.lean`](../../../../verification/Krepi/SpecProperties/Vm/AlignPages.lean)
and
[`AlignCreation.lean`](../../../../verification/Krepi/SpecProperties/Vm/AlignCreation.lean):
the transactions projected to the composed layer of the [objects
specification](../../objects-capabilities/objects/specification.md#kernel), what
the steps of the other components write and leave of this one, two relations of
constants with the [loading
component](../../runtime-sdk/dispatch/specification.md#loader-validate), and the
local abstractions aligned with the table set of the [page-tables
specification](../page-tables/specification.md#tables) and with the commit of
the [creation
specification](../../objects-capabilities/creation/specification.md#commit).

- `CommitProjects`: on a state that keeps the invariants, a commit that
  succeeds takes as many frames from the pool as it has pages, at least one,
  and is one step `count` of its process: the ordinary charge of these pages to
  the item of committed VM pages.
- `AcknowledgeProjects`: on such a state, an `acknowledge` that confirms the
  zero plan of a frame puts that frame, which the process held, on top of the
  free stack, and is one step `count`: the ordinary credit of one page to the
  item of committed VM pages for a committed frame, and to that of private
  pages of loaded images for a loaded one. One that confirms a map or an unmap
  leaves the free stack and the state of the objects component as they were.
- `OthersProject`: on every state, `Pool::take`, `reserve`, `decommit`,
  `mprotect`, a step of `release` and one of `revoke_step` leave the state of
  the objects component as it was.
- `OthersWriteWithin`: on a state that keeps the invariants, a step of
  `State.other` leaves the `Config`, and changes the state of the objects
  component only by the action that it is (`kernelBy`). It writes the bytes of
  one frame at most (`bytesBy`): a copy those of a loaded frame of its own
  process that no page maps, and a store those of the frame of a page of its own
  process that is mapped read-write. The space of each process is as before but
  for what the step writes (`spaceBy`): `tables` adds the tables that it takes
  to those in use; `mapLoaded` maps the frame that it names read-write at the
  page that it names; `reset` leaves no leaf, the root table alone and the mark
  of the reset, and the region table, its slots and its cursor as they were; and
  a step of the objects component writes only the space of a process that it
  creates, which has `Regions::new()`, no leaf, the root table alone and no
  mark, and that of a slot that it frees, which has no table and no mark. And a
  root that the step creates has the limit of committed VM pages `root_vm_pages`
  of the `Config`. The pool stays by `FramesReturnZeroed`. What premises a step
  has is no part of the statement ([Limits](#limits)).
- `WindowAboveImages`: the VM window starts at `IMAGE_END`, the end of the
  largest image window. For limits that the boot accepts, the image window of a
  child ends at or below that start, and so does every segment of a plan that
  the segment steps form with these limits; and every address below the end of
  the image window lies in a lower 1 GiB slot than the window.
- `ChildKeepsTables`: for limits that the boot accepts, with `kernel` tables of
  the copy of the lower kernel set and the others of the 32 left to EL0,
  `created` is the tables of the copy, one level 2 table and one level 3 table
  for each 2 MiB of the image window. At least two tables are then left; and
  while a process has at most `created` tables in use and no slot recorded, no
  commit within one 2 MiB slot is refused with `OutOfTables`. That a child has
  at most `created` tables is a premise ([Limits](#limits)).
- `PlansApply`, `OthersKeepTables` and `LookupMatchesLeaves` relate the space
  of a process to a table set `Tables .lower 32` in its segment (`Represents`):
  the table set is well-formed; its mappings of the pages of the VM window and
  of the frames of the pool are the leaves; its level 3 tables in the window
  are those of slots of the region table, and each slot has its table there or
  a page that the commit in progress has yet to map; and its tables in use,
  with those still to build (`toBuild`), are the tables of the space. A process
  whose tables have been reset is not related.
  - `PlansApply`: a map in flight is a plan that `Tables::map_page` gives on
    that table set, without an error, and an unmap one that
    `Tables::unmap_page` gives, with the address of the frame that the next
    plan zeroes or maps again; and the table set after the plan stands for the
    space after the `acknowledge`.
  - `OthersKeepTables`: after every other call, and after every step of another
    component that neither writes the lower tables of the process nor ends it,
    the same table set stands for the space; and for a process that the boot of
    the root or a creation has just made, that of `Tables::new` on zero tables
    stands.
  - `LookupMatchesLeaves`: for every page of the VM window,
    `Tables::lookup_page` gives a descriptor exactly when the space has a leaf
    of the page, that of its kind and its frame, both of which it determines,
    and `NotMapped` otherwise.
- `TakesMatchCreation`: the step `spawn` leaves the pool as it was and makes a
  process that waits for as many takes as it has private pages (`Awaits`). And
  for every commit of the creation specification that succeeds, every state
  with as many free frames as that component counted before it, and a process
  that waits for the private pages of the staged image, these takes succeed:
  they give the addresses of the top frames of the free stack in order and link
  each at the head of the chain, no page is left to take, the other chains and
  the objects component stay, and `Pool::free` is then what the creation counts
  after its commit.
- `PrivatePagesInOrder`: `Pool::next` gives the address of the frame linked
  after a frame of a chain, and none for the last, for a free frame and for an
  address of no frame on a chain. And for the plans that the creation
  specification gives for the commit of an image, `commitPlans`, when the chain
  of the child has a frame for each private page, the frame that the creation
  holds at each plan that names the private page `k` is the frame `k` of the
  chain from its head. That `commitPlans` is the list of the contract is a
  statement of that component: its `PlansInOrder` states of what the commit and
  `acknowledge` give that it is the list `imagePlans`, which is written from
  the contract.

So what the objects component states of the reachable states of its composed
layer, the conservation of limits, usages and holdings among it, holds of the
states that these entries reach.

### Specification tests

[`Stp.lean`](../../../../verification/Krepi/SpecTests/Vm/Stp.lean) states, for
each of the ten requirements VM-R01 to VM-R10, what the specification must
accept, with the result, and what it must reject, with the errors: twenty
propositions on concrete values, each of which a theorem of
`Krepi.Proofs.Vm.Stp` proves. Each instantiates the criterion of its
requirement or a rule of its text, which its docstring quotes. The states are
those of
[`Builder.lean`](../../../../verification/Krepi/SpecTests/Vm/Builder.lean),
made by the entries and the steps of other components from the state before the
boot (`setup`): the root R and two processes P and Q that it has created, with
the frames, the rows, the cap and the limit that a test gives. The expected
values are literals written from the requirements and the contract. A refused
call gives an error without a state, by the type of the entries, so the tests
compare no states there.

| Test | Requirement | Input and result |
| --- | --- | --- |
| `RegionsAccepted` | VM-R01 | With regions on the pages 0 to 1 and 5 to 8 of the window, a `reserve` at 0 of 3 pages starts at page 2, one of 4 pages at page 9; one of the last page of the window fills the fourth and last row; each adds its region alone |
| `RegionsRejected` | VM-R01 | 2 pages from the last page, and the page before the window, are `Window`; a range that meets a pending region in one page is `Overlap`; and a third region in a table of 2 rows is `RegionTableFull` |
| `CommitsAccepted` | VM-R02 | A commit of two pages on the two sides of a 2 MiB boundary: one map for each, read-write, on the two lowest frames, which read 0; the slots 0 and 1 and 3 tables more; and a store to the second page writes its frame alone. A commit of 512 pages gives its first plan, takes the 512 lowest frames of 513 and charges 512 pages |
| `CommitsRejected` | VM-R02 | 513 pages are `Length`; 3 pages of which the last alone is committed are `AlreadyCommitted` |
| `LimitsAccepted` | VM-R03 | A commit of 3 pages that exactly fills the limit, the cap, the free tables or the free frames, each in turn, succeeds, and one page more is `QuotaExceeded`, `CommitLimit`, `OutOfTables` or `OutOfPages`. From a record with 8 pages for the root and a cap of 7, the `Config` has both, a child with a share of 3 has the limit 3 and the root what its shares leave |
| `LimitsRejected` | VM-R03 | Of two limits broken together, the limit and the cap, the cap and the tables, and the tables and the frames, the earlier decides |
| `DecommitsAccepted` | VM-R04 | The decommit of the middle one of 3 pages, whose frame holds bytes: its unmap and the zero plan; the frame on top of the stack at 0, the usage lower by one, the region and the other pages as before; no store reaches the page; and the next commit takes the same frame, which reads 0 |
| `DecommitsRejected` | VM-R04 | 3 pages of which the last is not committed, and a second decommit of a page, are `NotCommitted`; one page beyond the region is `RegionBounds` |
| `ProtectionsAccepted` | VM-R05 | An `mprotect` of a read-write and a read-only page to read-only gives two plans, both for the first; the frames, the usage and the count stay; a store to that page is no step until an `mprotect` has made it read-write again |
| `ProtectionsRejected` | VM-R05 | In a pending region the masks 5 and 7 are `ExecuteDenied`, 1 is `Pending`, and 8 and 6 are `Protection`; and 5 is `ExecuteDenied` in a live one |
| `ReleasesAccepted` | VM-R06 | A release of 65 committed pages in two calls: 128 plans, `Again` and a pending region with the count 1; then two plans and the result, with no region, no page charged and every frame free and 0 |
| `ReleasesRejected` | VM-R06 | Between the steps `commit`, `decommit` and `mprotect` are `Pending` and a `reserve` `Overlap`; while a zero plan is held the frame is off the pool and its page in the usage, and `reserve` and `release` are `InvalidState`; its acknowledgement returns both and completes the release |
| `RevocationsAccepted` | VM-R07 | A process with 64 committed frames, a loaded one and a pending release is revoked in 3 calls, 64 zero plans, one, and none, to no frame, usages of 0 and an empty VM head; a commit of another process that takes the first frame returned in the middle of the first step leaves to the step the 63 frames that it had left |
| `RevocationsRejected` | VM-R07 | A `revoke_step` while a zero plan is in flight is `InvalidState`; and the region, the page, the usage, the chain and the bytes of the other process are the same before, after the first step and at the end |
| `ConfigurationsAccepted` | VM-R08 | A record of 64 bytes with the three counts at 1, and one with `pool_pages` at 4,194,304, whose metadata take 16,385 pages; the frames of a new pool are all free and 0 |
| `ConfigurationsRejected` | VM-R08 | A record of 63 bytes, one with each of the three counts at 0, one with `pool_pages` at 4,194,305 and one with `vm_reserved` at 1 |
| `FramesAccepted` | VM-R09 | Two processes commit a page at the same address and get two frames; when the first releases its page the frame is free and 0 and the page of the second keeps its bytes; the next commit of the second takes that frame, which no page of the first maps |
| `FramesRejected` | VM-R09 | A `decommit`, an `mprotect`, a `release` and a `commit` of one process at an address where the other alone has a region are `NoRegion`, while the `decommit` of the other there gives the plans of its page |
| `RefusalsAccepted` | VM-R10 | A commit that breaks the rules of five errors together, put right one rule at a time: `Alignment`, `Length`, `RegionBounds`, `AlreadyCommitted`, `QuotaExceeded`, and then its first plan |
| `RefusalsRejected` | VM-R10 | A commit beyond the free frames is `OutOfPages`, armed or not; at an armed fault-injection point each of the five operations fails that would succeed, and the same commit then succeeds; an `mprotect` with nothing to write meets no such point |

### Witnesses

The 83 theorems of the witnesses show on concrete states that no definition is
vacuous. They are in the modules `Pool`, 9, `Operations`, 57, and `Steps`, 17,
below [`Witnesses/`](../../../../verification/Krepi/Spec/Vm/Witnesses/), on the
literal state `F` of
[`Fixture.lean`](../../../../verification/Krepi/Spec/Vm/Witnesses/Fixture.lean),
after the boot of the root R and the creation of two processes P and Q, and on
changes of it. Every expected value is a literal worked out from the contract,
and each theorem is proved by evaluation, but `regionsNewOk`, which holds by
definition, the general part of `poolTakesToken`, and `fixtureReached`, which
composes evaluated steps. For each entry one theorem gives a success with what
it changes, others each of its errors, and for each operation one the pairs of
consecutive errors that one call can break together, with the error that
decides, conjoined from 44 private theorems; [Coverage](#coverage) lists the
witnesses of each error.

| Group | Theorems | What they show |
| --- | --- | --- |
| Successes, 13 | `checkConfigOk`, `poolNewOk`, `poolFreeOk`, `poolTakeOk`, `poolNextOk`, `regionsNewOk`, `reserveOk`, `commitOk`, `decommitOk`, `mprotectOk`, `releaseOk`, `acknowledgeOk`, `revokeStepOk` | The result of each of the thirteen entries and the state after it, up to the result for an operation |
| Errors, 53 | The theorems that name an entry and an error, such as `commitOutOfTables`; `<entry>BadReference` has both errors of a reference | Each error of the row of the entry |
| Orders, 5 | `reserveErrorOrder`, `commitErrorOrder`, `decommitErrorOrder`, `mprotectErrorOrder`, `releaseErrorOrder` | For each pair, that both are broken and which decides |
| Both answers | `notAlwaysRejecting`, `notAlwaysSucceeding`, `commitArmed` | `check_config` and each entry that writes the state accept a call and refuse one; and an armed fault-injection point fails where the call succeeds |
| Long operations | `pendingRegionsAlternate`, `emptyRegionReleases` | Two regions pending at once, each released in its two calls; and a region of 300 pages without a committed page released by one call without a plan |
| Limits | `tablesAtBound`, `usageAboveLimit` | A commit with every table in use, in a slot that has its table and in one that needs two; and a usage above its limit, which refuses a commit and no decommit |
| Other processes | `otherProcessInterleaves` | A commit of P goes on with its frames after Q has taken and returned a frame between two of its plans |
| Premises | `premisesDistinguish` | The premises of the operations and of `revoke_step` each hold on a state and fail on another, and those of steps of other components hold on states, with the state that each step gives |
| Tokens | `poolTakesToken`, `configPublishedOnce` | [Tokens](#tokens) |
| Reachability | `fixtureReached` | `F` is reachable from a state before the boot, by the boot of the root, the two creations and the tables of the two images |

With `fixtureReached`, `premisesDistinguish` shows that every kind of step of
another component has a state on which it is enabled, so no premise of
`State.other` excludes a step altogether.

Five more theorems at the end of
[`Builder.lean`](../../../../verification/Krepi/SpecTests/Vm/Builder.lean) are
not registered as witnesses. Four need the invariants, which the modules of the
specification do not import: `commitInFlightHolds`, `mprotectBetweenPlansHolds`
and `resetCountHolds` show that the states between two plans of a commit,
between the two plans of an `mprotect`, and after a reset with a count above 0
keep the invariants; and `propertiesApply` that the premises of each property
hold together with a call of which its conclusion speaks. The fifth,
`premisesRefuse`, shows two steps that the objects component allows and a
premise of `State.other` refuses: the boot of the root with a limit of committed
pages that is not `root_vm_pages`, one more and one less, and the reap of a
process whose region table still has a row.

## Design decisions

### Readings of the contract

Where the contract leaves a rule open, or two of its rules meet, the
specification takes the reading below. None changes what the contract requires.

| Reading | Contract | Basis |
| --- | --- | --- |
| A plan takes effect in the state when it is acknowledged. The state does not tell a plan that has been executed from one that has not, and `acknowledge` has as its premise that the plan has been | [Acknowledgement and reclamation](contract.md#acknowledgement-and-reclamation), The round trip of plans | A composer calls `acknowledge` only after the execution, and no plan fails. The tests put the memory beside the state (`Machine` of the builder), where the two differ |
| The return of a frame is one step of the state, which holds the credit, the count of the row, the chain, the free stack, the bytes and the next step | Acknowledgement and reclamation, Reclamation | The contract orders the writes within one `acknowledge`, the credit in the write set and the frame after the write-back; no other entry runs in between |
| A commit counts at its write-back all the tables that its range needs, and takes its frames in the same step; the table set takes each table with the plan that needs it | [Commit](contract.md#commit), Steps; [Tables and extents](contract.md#tables-and-extents), The count | The checks fix both, and none fails. `Represents` holds the difference, `toBuild` |
| One armed fault-injection point for each operation, at the end of its write phase; an `mprotect` that changes no page has none | [Check and execute](contract.md#check-and-execute); [Protection and W^X](contract.md#protection-and-wx), Steps | A fault at any item discards the same buffer, so every point gives the same outcome; a test for each point belongs to the implementation |
| `InvalidConfiguration` has the place 0 and an injected fault 9, outside the eight places of the security model | [Errors](contract.md#errors) | The first stops the boot before any call exists, and the second is no error of a call of EL0 |
| An error that a charge, a credit or a resolution of the objects component gives and that the error table does not name reads as `InvalidState` (`Error.ofObject`) | Errors, Totality | None reaches an entry: `ErrorsAsListed` states which errors an entry gives |
| The limits compare sums, the usage with the pages against the limit, the cap and the 32 tables | Commit, Checks, 4 | A state may have a usage above its limit, from which a difference would stop at 0 |
| The lowest place of a `reserve` is sought at the start of the window and at the ends of the regions | [VM window and regions](contract.md#vm-window-and-regions), Placement | From any other address the range could start one page lower. `ReservePlaces` states that it fits at no lower address |
| The rules on a window take it as an argument, and the entries pass the window of the contract; the cap, the pool and the rows are read from the state | [Work bounds](contract.md#work-bounds); [Configuration and the page pool](contract.md#configuration-and-the-page-pool) | The statements about the state hold for every `Config` that `check_config` gives and for every capacity record |
| A region that is pending keeps its row, its count and its range, and a `release` continues it from its progress, also when other operations have run between two steps | [Two-phase release](contract.md#two-phase-release), Pending | One thread meets no pending region of its own, but a host test does |
| A cursor is a state that any call can meet, and the plans of several processes may be in flight at once | Acknowledgement and reclamation, The round trip of plans | The contract gives the answer of every entry while a plan is in flight. That no cursor crosses a transition is a matter of the dispatch |
| A new process has its root table in use from the step that creates it, and a slot without a process has no table in use | Tables and extents, Tables | The segment that the carving leaves has the record 0 of tables in use, and `clone_kernel_from`, the first plan, writes the record; no entry of this component runs before it. The reset before the reaping leaves the root table of the segment in use, and no entry reads the number of a slot without a process |
| The steps of another component are at least as wide as what it does: a reset is admitted while a process has private pages to take, and a store while a plan is in flight | [Revocation at process destruction](contract.md#revocation-at-process-destruction); [State fields](contract.md#state-fields) | The invariants hold after these steps as well (`Other<Invariant>`), so a component that does less keeps them |

### Limits

What the specification does not state, or states under a premise, with who
carries it:

- **The row of a region.** A region has no row number here: a row is keyed by
  the start of its region, which names it at EL0. That a new region takes the
  lowest free row ([VM window and regions](contract.md#vm-window-and-regions),
  Rows) is therefore not in the state. The refinement governs it: its relation
  gives each region of the state a row of the code, and the row number is an
  internal identifier that no output carries. The number of the items of a
  write set, which counts the neighbours of a row, is the refinement's as well;
  `WritesWithin` states the fields that may change.
- **The tokens and the publication.** No registered statement speaks of them;
  the witnesses `poolTakesToken` and `configPublishedOnce` do
  ([Tokens](#tokens)). That the code takes the tokens is a matter of the
  callers, which pass the parts of the kernel root by `&mut`; with one CPU the
  executing CPU holds every token.
- **The usages after a revocation.** `LongOperationsComplete` gives the usage
  of private pages of loaded images as 0 at the completion under the premise
  that the process has no page to take and none outside the pool. The creation
  component guarantees the first: the commit of a child takes every private
  page before its first plan ([child
  processes](../../objects-capabilities/creation/contract.md#child-processes),
  After the write-backs, step 3), and it runs to its result in one transition,
  in which no other thread runs (One transition), so no destruction finds a
  page that is not taken. The root alone has pages outside the pool, by
  `State.UsageCounted`, and the root is not destroyed
  ([lifecycle](../../objects-capabilities/lifecycle/contract.md#the-root), No
  destruction). The usage of committed VM pages is 0 without a premise.
- **The tables of a child.** `ChildKeepsTables` has as a premise that at most
  `created` tables are in use when the child first commits. The creation
  component guarantees it: its plans take the tables of `clone_kernel_from` and
  those of the pages of the image window alone ([child
  processes](../../objects-capabilities/creation/contract.md#child-processes),
  After the write-backs, steps 4 to 6), which the [check of the loading
  part](../../runtime-sdk/dispatch/contract.md#loading-configuration) counts,
  one level 2 table and one level 3 table for each 2 MiB of the window. Here
  the step `tables` may add any number up to 32; that a creation adds as many
  as its plans take is to be stated with the composition.
- **The execution of the plans.** That a plan writes the descriptors, completes
  the invalidation or zeroes a frame is the premise of `acknowledge`. What a
  plan writes into the tables is a write plan of the page-tables component, by
  `PlansApply`; that the architecture crate executes it, that a frame holds the
  bytes of `contents` and what a store at EL0 does belong to the proof of
  contexts, user copies and the private VM, by release 0.2. The ASID and the
  TLB are not in the state.
- **Runs and other processes.** A run has no step of another process between
  two of its plans, and neither has a sequence of calls of `release` or
  `revoke_step`. `WritesWithin` states what a call of another process leaves
  alone, and the preservation of the invariants holds between any two steps;
  `LongOperationsComplete` states beside its calls what is left of a step of a
  revocation in any state. The composition of the others belongs to the proof
  of object lifetimes, waits and sequential composition, by release 0.2, and so
  does what decides whether a call that ended with `Again` is made again, a
  matter of the
  [dispatch](../../runtime-sdk/dispatch/contract.md#execution-again).
- **The steps of the other components.** `OthersWriteWithin` states what a step
  of `State.other` writes and what it leaves alone, and the statements
  `Other<Invariant>` that it keeps the invariants. No statement says that such a
  step has exactly the premises of what its component does. A premise wider than
  that leaves more to prove in these statements, and `OthersWriteWithin` refuses
  a step that would then write what it does not give, among others: a copy to a
  frame that a page maps; a store to a read-only page, which the test
  `ProtectionsAccepted` refuses as well; and the boot of the root with another
  limit of committed pages and the reap of a process whose region table has a
  row, which `premisesRefuse` refuses as well ([Witnesses](#witnesses)). None of
  the statements on the invariants, the properties and the alignment refuses a
  wider premise with which the step still writes what `OthersWriteWithin` gives
  and keeps the invariants, and nothing here refuses these: a copy after the
  reset of the tables, and tables added, a copy or a map while a plan of this
  component is in flight. No component makes such a step: the commit of a child
  holds the token of the child and runs to its result in one transition ([child
  processes](../../objects-capabilities/creation/contract.md#child-processes),
  One transition), the cursor is empty between transitions
  ([Terms](contract.md#terms), Cursor), and the plans of the boot of the root
  are acknowledged before the first return of the root ([the boot of the
  root](../../objects-capabilities/creation/contract.md#the-boot-of-the-root),
  After the second write-back). A reference that does not resolve but names the
  slot of a process would give no step that the reference of that process does
  not give. A premise narrower than that of the component would leave out states
  that it reaches, of which `ReachableHolds` would then say nothing. The table
  of [Composed](#composed) gives the rule behind each premise, and
  `fixtureReached` and `premisesDistinguish` show that each kind of step is
  possible with the result written there. That every transaction of these
  components is such a step is to be stated with the composition, by
  release 0.2. The
  [lifecycle specification](../../objects-capabilities/lifecycle/specification.md)
  calls `reset`, `revoke_step` and `acknowledge` here, and states that its
  reap and its releases keep the invariants of this component
  (`ReapLayersHold` and its like).
- **Reads.** `WritesWithin` states what an operation writes. That an operation
  reads no page and no frame of another process is no statement here: the
  entries compute their results from the resolution of the reference, the
  space, the chain and the quota record of its process, the capacities, the
  `Config` and the pool, and [VM-R09](#vm-r09) says who carries that the code
  does.
- **The boot.** The two owner identities, the carving of the pool and of its
  metadata, their zeroing, the extents that they add and the default record of
  a board are not in the specification; `State.Initial` takes the range as
  carved and zeroed. The page ownership table is stated by the
  [page-tables](../page-tables/specification.md#ownership) component, and the
  boot wiring calls it.
- **Values of the interface.** The operation numbers, the registers and the
  numeric values of the errors belong to the ABI inventory, which holds these
  operations, and the time that a step takes is not stated.

### Vector notation

The vector file holds the cases of [legacy test
vectors](contract.md#legacy-test-vectors): one line for each step of a test and
each value that its row asserts, with the output that it asserts, in the order
of the test. An input holds the whole test up to the case, six fields separated
by single spaces, in this order:

| Field | Meaning |
| --- | --- |
| `pool=` | The frames of the page pool |
| `vm_regions=` | The rows of a region table |
| `cap=` | `vm_page_cap` |
| `limit=` | The limit of committed VM pages of each of the processes A and B |
| `do=` | The earlier steps of the test and what the test itself writes, `-` for none, joined by `;`, run in order, their outputs dropped; the reads of a test, which change nothing, are not among them |
| `call=` | The step of the case |

The entries make the fixture, `setup` of the builder: the state after the boot
of the root and the creation of the processes A and B by it, without a region,
a private page or a table beside the root table. What no vector depends on is
fixed here: the pool starts at `0x100000`, there are 3 process slots, A in slot
0 and B in slot 1, and each has a limit of 4 private pages of loaded images.

A step is `<name>(<arguments>)`, the arguments joined by `,`. X is A or B; an
address and the value of a byte are in lowercase hexadecimal after `0x`, and a
count and the number of a frame in decimal, each without leading zeros:

| Step | Entry, composition or write |
| --- | --- |
| `reserve(X,<address>,<pages>)` | `reserve` |
| `commit(X,<address>,<pages>)` | `commit`, and the execution and the `acknowledge` of each plan up to the result |
| `revoke(X)` | The calls of `revoke_step`, with every plan, up to the result |
| `release_first(X,<address>)`, `revoke_first(X)` | One call of `release` or of `revoke_step` alone |
| `acknowledge(X)` | `acknowledge` of the plan in flight, which is executed first unless `execute` has done it |
| `finish(X)` | Everything from the plan in flight up to the result, with the calls that continue the operation after `Again` |
| `fill(X,<address>,<pages>,<byte>)` | What a test writes: the bytes of committed pages |
| `execute(X)` | What a test does: the execution of the plan in flight without its `acknowledge` |
| `reset(X)` | What a test writes: the reset of the lower tables of the process in its destruction |

The reads of a test are `free()`, the number of the free frames; `usage(X)`,
the usage of committed VM pages; `frames(X,<address>,<pages>)`, the frames that
map the pages; `bytes(<frame>)`; `region(X,<address>)`, the region that starts
there; `chain(X)`, the frames of the committed chain from its head; and
`unchanged()`, whether the state and the memory are those before the last of
the earlier steps.

The output of a step is `ok`, followed by `start=<address>` for a `reserve`, or
`err=<error>`; `release_first`, `revoke_first` and `acknowledge` give what the
entry gives: `plan=map(<address>,<frame>,<kind>)`, `plan=unmap(<address>)`,
`plan=zero(<frame>)`, `again` or `ok`. The reads give `ok <n>`; `usage=<n>`;
`frames=<frame>,...`, with `none` for a page that is not mapped and `frames=-`
for an empty chain; `bytes=<byte>`; `pages=<n> count=<n> phase=<phase>`, `live`
or `pending`, or `none`; and `unchanged` or `changed`.

`frames` and `bytes` read the memory that the executed plans have left, which
the replay keeps beside the state (`Machine`), since the state takes the effect
of a plan at its `acknowledge`. A step after which the two disagree gives
`misaligned`, and an operation of more than 200 steps `unfinished`; no vector
has such a step. An input of another form gives `malformed`: a field that is
unknown, missing, twice or in another place; a number in another form; an
unknown step or process, or a wrong number of arguments; a `fill` or a `frames`
at an address within a page, of no page or of more than 512; a `fill` of a page
that the process cannot write; an `execute`, a `finish` or a `reset` that the
state does not admit; `bytes` of a frame that the pool does not have; and
`unchanged` without an earlier step.

### Vector disposition

Of the 15 vectors of [legacy test vectors](contract.md#legacy-test-vectors),
the vector file holds eight, in 107 cases, and names the seven that have no
case with their reasons.

| Disposition | Vectors | Cases | Reason |
| --- | --- | ---: | --- |
| Replayed, 1 | `vm-2` | 16 | Every part of the row is a line |
| Replayed but for the parts that the contract marks as having no case, 7 | `vm-1`; `vm-3`; `vm-4`; `vm-authority-5`; `vm-failures-2`, `-3` and `-4` | 32; 13; 8; 11; 9, 12 and 6 | No identifier or generation of a region, no receipt, grant or capability to one, no control reserve, no quota of a grant and no plan that fails exists; that a process does not reach Dead before its frames return is a gate of the [lifecycle](../../objects-capabilities/lifecycle/contract.md#reaping) component |
| No case, 7 | `vm-authority-1` to `-4`; `vm-failures-1`, `-5` and `-6` | 0 | They name a capability, a grant, a DMA region, a backend that fails, a busy execution manager or the generation of a region, none of which exists here |

The comments of the vector file name the source of each vector, its number of
cases and the parts that have none. The replay module checks one case or more
of each of the eight vectors in 17 guards, and in one more that 25 inputs of
another form are refused; the whole file is replayed through the same `replay`
by the driver of `cargo xtask formal vectors`. The contract names the module as
the `replay` of the file, so the command compares its answers with the results
that the host tests write ([host
results](../../../formal-verification.md#host-results)).

### Coverage

Each error, in the order of the [error table](contract.md#errors), with the
witnesses, the specification tests and the vectors that give it; and then each
field or result that an entry leaves. The statement of every row of the first
table is `ErrorsAsListed`. The witnesses of the orders
([Witnesses](#witnesses)) give each of the errors again beside its neighbours
and stand in no row.

| Error | Witnesses | Tests | Vectors |
| --- | --- | --- | --- |
| `InvalidConfiguration` | `checkConfigInvalidConfiguration` | `ConfigurationsRejected` | None |
| `Alignment` | `reserveAlignment`, `commitAlignment`, `decommitAlignment`, `mprotectAlignment`, `releaseAlignment` | `RefusalsAccepted` | `vm-2`, `vm-authority-5` |
| `Length` | `reserveLength`, `commitLength`, `decommitLength`, `mprotectLength` | `CommitsRejected`, `RefusalsAccepted` | `vm-2`, `vm-authority-5` |
| `Window` | `reserveWindow`, `commitWindow`, `decommitWindow`, `mprotectWindow`, `releaseWindow` | `RegionsRejected` | `vm-2`, `vm-authority-5` |
| `Protection` | `mprotectProtection` | `ProtectionsRejected` | None |
| `WrongPool` | `poolTakeBadReference`, `reserveBadReference`, `commitBadReference`, `decommitBadReference`, `mprotectBadReference`, `releaseBadReference`, `acknowledgeBadReference`, `revokeStepBadReference` | None | None |
| `StaleReference` | `poolTakeBadReference`, `reserveBadReference`, `commitBadReference`, `decommitBadReference`, `mprotectBadReference`, `releaseBadReference`, `acknowledgeBadReference`, `revokeStepBadReference` | None | None |
| `NoRegion` | `commitNoRegion`, `decommitNoRegion`, `mprotectNoRegion`, `releaseNoRegion` | `FramesRejected` | None |
| `RegionBounds` | `commitRegionBounds`, `decommitRegionBounds`, `mprotectRegionBounds` | `DecommitsRejected`, `RefusalsAccepted` | None |
| `ExecuteDenied` | `mprotectExecuteDenied` | `ProtectionsRejected` | None |
| `Overlap` | `reserveOverlap` | `RegionsRejected`, `ReleasesRejected` | `vm-2` |
| `WindowFull` | `reserveWindowFull` | None | None |
| `Pending` | `commitPending`, `decommitPending`, `mprotectPending` | `ProtectionsRejected`, `ReleasesRejected` | `vm-failures-2` |
| `AlreadyCommitted` | `commitAlreadyCommitted` | `CommitsRejected`, `RefusalsAccepted` | None |
| `NotCommitted` | `decommitNotCommitted`, `mprotectNotCommitted` | `DecommitsRejected` | None |
| `QuotaExceeded` | `commitQuotaExceeded`, `usageAboveLimit` | `LimitsAccepted`, `LimitsRejected`, `RefusalsAccepted` | `vm-2` |
| `CommitLimit` | `commitCommitLimit` | `LimitsAccepted`, `LimitsRejected` | None |
| `OutOfTables` | `commitOutOfTables`, `tablesAtBound` | `LimitsAccepted`, `LimitsRejected` | None |
| `RegionTableFull` | `reserveRegionTableFull` | `RegionsRejected` | `vm-3` |
| `OutOfPages` | `poolTakeOutOfPages`, `commitOutOfPages`, `commitArmed` | `LimitsAccepted`, `RefusalsRejected` | `vm-3`, `vm-4` |
| `InvalidState` | `reserveInvalidState`, `commitInvalidState`, `decommitInvalidState`, `mprotectInvalidState`, `releaseInvalidState`, `acknowledgeInvalidState`, `revokeStepInvalidState` | `ReleasesRejected`, `RevocationsRejected` | `vm-failures-2` |
| `InjectedFault` of a test build | `commitArmed` | `RefusalsRejected` | None |

The errors of a reference have no specification test, since no requirement
speaks of a call that no composer makes; `WindowFull` has none because the
criterion of [VM-R01](#vm-r01) names the other rejections.

| Field or result | Statements | Witnesses | Tests | Vectors |
| --- | --- | --- | --- | --- |
| The values and the allocations of the `Config` | `ErrorsAsListed`; `FramesReturnZeroed`, for the state before the boot | `checkConfigOk` | `ConfigurationsAccepted` | None |
| The pool that `Pool::new` gives | `FramesReturnZeroed`, `InitOneHolder` | `poolNewOk` | `ConfigurationsAccepted` | `vm-1`, by the frames that its commits take |
| The number of `Pool::free`; the frame of `Pool::next` | `TakesMatchCreation`; `PrivatePagesInOrder` | `poolFreeOk`; `poolNextOk` | None | `vm-1`, for the number |
| The address that `Pool::take` gives, and the private pages to take | `FramesReturnZeroed` with `takenAs`, `TakesMatchCreation` | `poolTakeOk` | `RevocationsAccepted`, for the frame | None |
| The empty VM head | `LongOperationsComplete`, at a completion; `OthersWriteWithin`, for a new process | `regionsNewOk` | `RevocationsAccepted` | None |
| The start of a region, and its row | `ReservePlaces` | `reserveOk` | `RegionsAccepted` | `vm-1`, `vm-authority-5` |
| The count of a row | `State.CountsExact`; `CommitMapsZeroPages`, `RangesChangeAsAsked`, `LongOperationsComplete` | `commitOk`, `decommitOk`, `releaseOk` | `CommitsAccepted`, `DecommitsAccepted`, `ReleasesAccepted` | `vm-failures-2` |
| The phase and the progress of a row, and the end of the region | `LongOperationsComplete`, `WritesWithin`, `State.PendingSwept` | `releaseOk`, `pendingRegionsAlternate`, `emptyRegionReleases` | `ReleasesAccepted`, `ReleasesRejected` | `vm-failures-2`, `vm-failures-3` |
| The 2 MiB slots and the tables in use | `CommitMapsZeroPages`, `State.TablesCounted`, `WritesWithin`; `PlansApply`, `OthersKeepTables` | `commitOk`, `tablesAtBound` | `CommitsAccepted`, `LimitsAccepted` | None |
| The cursor | `State.CursorSettled`; the runs of `CommitMapsZeroPages`, `RangesChangeAsAsked` and `LongOperationsComplete`, whose second part is about the steps of a revocation; `FramesReturnZeroed` for a take | `acknowledgeOk`, `revokeStepOk` | `ReleasesRejected` | `vm-1`, `vm-failures-2` |
| The plans, `Again` and the result | The same runs; `PlansApply` | `acknowledgeOk` and the successes of the operations | `CommitsAccepted`, `DecommitsAccepted`, `ProtectionsAccepted`, `ReleasesAccepted`, `RevocationsAccepted` | `vm-1`, `vm-failures-4` |
| The leaves, with their kinds | `CommitMapsZeroPages`, `RangesChangeAsAsked`, `LongOperationsComplete`, `WritesWithin`; `LookupMatchesLeaves` | `commitOk`, `decommitOk`, `mprotectOk` | `CommitsAccepted`, `DecommitsAccepted`, `ProtectionsAccepted` | `vm-1` |
| The bytes of a frame | `State.FreeFramesZero`, `FramesReturnZeroed`, `CommitMapsZeroPages`, `RangesChangeAsAsked`, `WritesWithin` | `commitOk`, `decommitOk` | `DecommitsAccepted`, `FramesAccepted`, `RevocationsRejected` | `vm-1`, `vm-4`, `vm-failures-3`, `vm-failures-4` |
| The free stack and the chains | `FramesReturnZeroed`, `CommitMapsZeroPages`, `RangesChangeAsAsked`, `LongOperationsComplete`, `State.OneHolder` | `commitOk`, `decommitOk`, `revokeStepOk` | `CommitsAccepted`, `ReleasesAccepted`, `RevocationsAccepted` | `vm-1`, `vm-failures-4` |
| The usages of the two items, and the rest of the quota record | `CommitProjects`, `AcknowledgeProjects`, `OthersProject`; `State.UsageCounted`; `WritesWithin` with `countOf` | `commitOk`, `decommitOk`, `revokeStepOk` | `LimitsAccepted`, `ReleasesAccepted`, `RevocationsAccepted` | `vm-1`, `vm-4`, `vm-failures-2`, `vm-failures-3`, `vm-failures-4` |
| The fields of the other processes, and those of every process after a step of another component | `WritesWithin`; `OthersWriteWithin` | `otherProcessInterleaves`; `premisesDistinguish` | `RevocationsRejected`, `FramesAccepted` | `vm-1`, `vm-failures-4` |

## Contract correspondence

The rows of the [entry table](contract.md#entry-points) and the Lean
definitions that state them, of `Krepi.Spec.Vm`:

| Entry | Lean |
| --- | --- |
| `vm::VM_START`, `VM_END`, `MAX_REGIONS`, `MAX_CALL_PAGES`, `RELEASE_BATCH`, `MAX_POOL_PAGES`, `OWNER_PAGE_POOL` and `OWNER_PAGE_FRAMES` | The first six as the constants of the same names; the two owner identities have none ([Limits](#limits)) |
| `vm::check_config` with `vm::Config` | `checkConfig` with `Part.decode`, `Part.check2`, `Part.check3` and `metadataPages`; `Config` |
| `Pool::new` with `vm::Pool` | `Pool.new`; `Pool` |
| `Pool::free` and `Pool::take` | `Pool.free`; `State.take` with `Pool.take` |
| `Pool::next` | `Pool.next` with `Pool.frameAt` and `after` |
| `Regions::new` with `vm::Regions` | `Regions.new`; `Regions` |
| `vm::reserve` | `State.reserve` |
| `vm::commit` with `vm::Step` and `vm::FramePlan` | `State.commit` with `Pool.takeCommitted`; `Step`, `Plan` |
| `vm::decommit` | `State.decommit` |
| `vm::mprotect` | `State.mprotect` |
| `vm::release` | `State.release` with `State.endRelease` |
| `vm::acknowledge` | `State.acknowledge` with `State.afterMapped`, `State.returnFrame` and `State.returnPage` |
| `vm::revoke_step` | `State.revokeStep` |
| `krepi_arch::frames::apply` | None: it is the adapter that executes a frame plan, an [open obligation](contract.md#open-obligations) of the architecture crate |

The sections of the contract:

| Contract | Lean |
| --- | --- |
| [Terms](contract.md#terms) | VM window: `WINDOW`; region, row and region table: `Region`, `Regions`, `Phase`; committed page: `Space.committed`, `Leaf`; VM head: `Regions`, whose rows in use and first row are its list; page pool, frame and committed chain: `Pool`, `Holding`, `FrameKind`; plan and step: `Plan`, `Step`; cursor: `Cursor`, `Work`; composer: the premises of `State.Permits`; token: `TokenKey`, `Tokens` |
| [Entry points](contract.md#entry-points) | The table above; `EntryPoint`, `Call`, `State.call` |
| [Extractability](contract.md#extractability) | None: it governs the module `vm` of the core. That only the running thread of a live process calls the operations is the premise `State.Running` |
| [VM window and regions](contract.md#vm-window-and-regions) | `VM_START`, `VM_END`, `Window.holds`; `checkPlacement`, `Regions.checkIdle`, `Regions.place` with `Regions.lowest`, `State.checkRows`; `insertRegion`; `Space.leafAt` for the record of the pages; `State.RegionsDisjoint`, `ReservePlaces`, `WindowAboveImages`, `LookupMatchesLeaves`. The row number is not in the state |
| [Configuration and the page pool](contract.md#configuration-and-the-page-pool) | `Config.lean`; `Pool.lean`; `State.take`; `State.Initial` for the range that the boot carves; `State.OneHolder`, `State.FreeFramesZero`, `FramesReturnZeroed`, `TakesMatchCreation`, `PrivatePagesInOrder`, the clause of `check_config` in `ErrorsAsListed`. The defaults and the carving have no definition |
| [Commit](contract.md#commit) | `checkRange`, `Regions.checkRegion`, `Region.checkLive`, `Space.checkNoneCommitted`, `State.checkQuota`, `State.checkCap`, `Space.checkTables`, `Pool.checkFree`; `State.commit`; `State.afterMapped`; `CommitMapsZeroPages` |
| [Decommit](contract.md#decommit) | `Space.checkAllCommitted`, `State.decommit`, `Space.next`; `RangesChangeAsAsked` |
| [Protection and W^X](contract.md#protection-and-wx) | `protectionValid`, `protectionKind`, `checkProtection`, `checkExecute`, `State.mprotect`; `RangesChangeAsAsked`, `NeverExecutable`, `State.LeavesHeld` |
| [Two-phase release](contract.md#two-phase-release) | `checkStart`, `Regions.checkStarting`, `State.release`, `State.endRelease`; `LongOperationsComplete`, `State.PendingSwept`. The dispatch executes the call again |
| [Revocation at process destruction](contract.md#revocation-at-process-destruction) | `State.revokeStep`, the branch of a revocation in `State.acknowledge`; the premise `State.Reset`; `LongOperationsComplete` |
| [Acknowledgement and reclamation](contract.md#acknowledgement-and-reclamation) | `Cursor.plan`, `State.give`, `State.settle`, `State.acknowledge`, `State.returnFrame`, `State.returnPage`; `State.CursorSettled`, `FramesReturnZeroed`, `PlansApply`. The execution of a plan and the plan `Copy` are not in the entries |
| [Tables and extents](contract.md#tables-and-extents) | `slotOf`, `Regions.newSlots`, `Regions.newTables`, `TABLES_PER_SPACE`; `State.TablesCounted`, `PlansApply` with `toBuild`, `ChildKeepsTables`. The extents belong to the page ownership table |
| [Quotas](contract.md#quotas) | `State.count`, `FrameKind.item`, `State.checkQuota`, `State.checkCap`; `State.UsageCounted`, `CommitProjects`, `AcknowledgeProjects`, `OthersProject`; `State.admits` and `OthersWriteWithin` for the limit of the root |
| [Errors](contract.md#errors) | `Error`, `Error.name`, `Error.place`, `EntryPoint.errors`; `ErrorsAsListed`; the table below. The prototype's names have no definition |
| [Check and execute](contract.md#check-and-execute) | The checks before the write of each entry; the argument `armed`; `WritesWithin`. The items of a write set are not counted ([Limits](#limits)) |
| [Work bounds](contract.md#work-bounds) | `MAX_CALL_PAGES` and `RELEASE_BATCH` in `checkRange`, `State.release` and `State.revokeStep`; the numbers of calls of `LongOperationsComplete`, and `MOST_PLANS`. The numbers of steps of the code are not stated |
| [Determinism](contract.md#determinism) | Every definition is a function of the state and the arguments; `ReservePlaces` for the placement, `CommitMapsZeroPages` and `FramesReturnZeroed` for the order of the frames, `releasedAs` for that of the pages. The lowest free row is not in the state |
| [State fields](contract.md#state-fields) | The table below; `Tokens.lean`; `WritesWithin`, for what a call leaves alone, and `OthersWriteWithin`, for what a step of another component writes and leaves alone |
| [Testing obligations](contract.md#testing-obligations) | The replay of the vectors through `Krepi.SpecTests.Vm.Replay`; the host tests and the QEMU tests are those of the implementation |
| [Open obligations](contract.md#open-obligations) | None is stated as closed here |
| [Legacy test vectors](contract.md#legacy-test-vectors) | The vector file, its [notation](#vector-notation) and its [disposition](#vector-disposition); `Krepi.SpecTests.Vm.Builder` for the fixture |
| [Current deviations](contract.md#current-deviations), [References](contract.md#references) | None: they compare the contract with the prototype and name its sources |

The rows of the error table, with the constructor of `Error` that each is, its
place, and the check that gives it:

| Error of the contract | `Error` | Place | Given by |
| --- | --- | ---: | --- |
| `InvalidConfiguration` | `invalidConfiguration` | 0 | `checkConfig` |
| `Alignment` | `alignment` | 2 | `checkAlignment` |
| `Length` | `length` | 2 | `checkPlacement`, `checkRange` |
| `Window` | `window` | 2 | `checkPlacement`, `checkRange`, `checkStart` |
| `Protection` | `protection` | 2 | `checkProtection` |
| `WrongPool` of the objects component | `wrongPool` | 3 | `State.resolve` |
| `StaleReference` of the objects component | `staleReference` | 3 | `State.resolve` |
| `NoRegion` | `noRegion` | 3 | `Regions.checkRegion`, `Regions.checkStarting` |
| `RegionBounds` | `regionBounds` | 3 | `Regions.checkRegion` |
| `ExecuteDenied` | `executeDenied` | 4 | `checkExecute` |
| `Overlap` | `overlap` | 6 | `Regions.place` |
| `WindowFull` | `windowFull` | 6 | `Regions.place` |
| `Pending` | `pending` | 6 | `Region.checkLive` |
| `AlreadyCommitted` | `alreadyCommitted` | 6 | `Space.checkNoneCommitted` |
| `NotCommitted` | `notCommitted` | 6 | `Space.checkAllCommitted` |
| `QuotaExceeded` of the objects component | `quotaExceeded` | 7 | `State.checkQuota` |
| `CommitLimit` | `commitLimit` | 7 | `State.checkCap` |
| `OutOfTables` of the page-tables component | `outOfTables` | 7 | `Space.checkTables` |
| `RegionTableFull` | `regionTableFull` | 7 | `State.checkRows` |
| `OutOfPages` | `outOfPages` | 8 | `Pool.checkFree`; `State.take` |
| `InvalidState` | `invalidState` | 6 | `Regions.checkIdle`; `State.acknowledge` |
| `InjectedFault` of a test build | `injectedFault` | 9 | The argument `armed` of the five operations |

The [state fields](contract.md#state-fields):

| Field of the contract | Lean | Token |
| --- | --- | --- |
| The VM head of each process | `Space.head`, a `Regions`: `regions` for the rows in use and the first of them, `slots`, `cursor` | `TokenKey.process` |
| The rows of the region table of each process | The elements of `Regions.regions`, in address order, without their numbers | `TokenKey.process` |
| The page pool, with its free stack | `Pool.base`, `Pool.frames`, `Pool.stack`, whose length is the count of the free frames | `TokenKey.pool` |
| The metadata of each frame that a process holds, and the head of its committed chain | `Pool.chains`, one list of `Holding` for each process slot | `TokenKey.process`; `State.tokenKeys` has the token of the pool as well where a frame passes from one to the other |
| The `Config` | `State.config`; `publishConfig` | None: the boot CPU publishes it before any token exists, and it is read-only afterwards |

## Requirement correspondence

Each requirement, with one row for each of its sentences and for each part of
its criterion: what governs it, by the invariants, the properties and the
alignment; the witnesses, the specification tests and the vectors that give an
instance; and what this specification leaves, with who carries it. A
requirement of the behaviour of the whole system is met only with what the last
column names. The carriers are these:

- **The refinement**: the proof of the code of the module `vm` against this
  specification, the formal target [`vm`](proof.md#vm), under the premises of
  its proof path.
- **The execution of the plans**: the proof of contexts, user copies and the
  private VM, by release 0.2, which carries the adapter of the [open
  obligations](contract.md#open-obligations).
- **The composition**: the proof of object lifetimes, waits and sequential
  composition, by release 0.2, which composes these entries with the dispatch,
  the creation of a process and its destruction.
- **The lifecycle specification**: that of the
  [lifecycle](../../objects-capabilities/lifecycle/specification.md)
  component.
- **The boot wiring**: the code of the board crates, with the proof of the boot
  and board assembly, the kernel boot and initialization code and the unsafe
  sites, by release 0.2.
- **The host tests** and **the QEMU tests**: those of the [testing
  obligations](contract.md#testing-obligations), of which the host tests and the
  tests on QEMU virt exist and the runs on the Raspberry Pi 5 are planned.

"The orders" are the five witnesses `<entry>ErrorOrder`.

### VM-R01

[VM-R01](requirements.md#vm-r01), the window and its regions:

| Sentence | Governed by | Witnesses | Tests | Vectors | Carried elsewhere |
| --- | --- | --- | --- | --- | --- |
| 1. Every region of a process lies in its VM window, `[0x4040000000, 0x4080000000)` | `State.RegionsDisjoint` with its statements; `ReservePlaces` | `reserveOk`, `reserveWindow` | `RegionsAccepted`, `RegionsRejected` | `vm-2`, `vm-authority-5` | - |
| 2. The window is a 1 GiB slot of the EL0 window apart from the boot ranges and the image window | `WindowAboveImages`, for the image window | None | None | None | The boot ranges of the root and the EL0 window, relations of constants: the host tests |
| 3. The regions of one process never overlap | `State.RegionsDisjoint`; `ReservePlaces` | `reserveOverlap` | `RegionsRejected` | `vm-2` | - |
| 4. `reserve` establishes the region at the address given and, with the address 0, at the lowest at which the pages fit, and gives the start; a region is named by its start alone | `ReservePlaces`; the rows are keyed by the start | `reserveOk`, `reserveWindowFull` | `RegionsAccepted` | `vm-1`, `vm-authority-5` | That a new region takes the lowest free row, which no output shows: the refinement |
| 5. A process has at most the `vm_regions` rows, at most 256 | `State.RegionsDisjoint`; `ErrorsAsListed`; the bound of `vm_regions` in `State.WellFormed`, by the objects component | `reserveRegionTableFull` | `RegionsAccepted`, `RegionsRejected` | `vm-3` | - |
| 6. Criterion: reserves at the edges of the window and one page beyond, overlapping reserves, a reserve at 0 in a window with gaps, and a table filled to its last row and one beyond | `ErrorsAsListed`, `ReservePlaces` | `reserveOk`, `reserveWindow`, `reserveOverlap`, `reserveRegionTableFull` | `RegionsAccepted`, `RegionsRejected` | `vm-2`, `vm-3`, `vm-authority-5` | - |
| 7. Criterion: the frozen vectors of bounds and region capacity | None: they are cases | None | None | `vm-2`, `vm-3`, `vm-authority-5` | - |

### VM-R02

[VM-R02](requirements.md#vm-r02), commit gives zero pages:

| Sentence | Governed by | Witnesses | Tests | Vectors | Carried elsewhere |
| --- | --- | --- | --- | --- | --- |
| 1. `commit` maps every page of its range, writable and never executable, each with a frame of the pool that reads zero | `CommitMapsZeroPages`, `State.FreeFramesZero`, `NeverExecutable`; `PlansApply` for the tables | `commitOk` | `CommitsAccepted` | `vm-1` | That the plans write the tables, and that the frame then reads zero at EL0: the execution of the plans |
| 2. At most 512 pages in one region, or it refuses and changes nothing | `ErrorsAsListed`; the type of a result | `commitLength`, `commitRegionBounds`, `commitNoRegion`, whose last case has 512 pages | `CommitsRejected` | `vm-2`, `vm-4` | - |
| 3. The pages of one process never share a frame with another process | `State.OneHolder`, `State.LeavesHeld` | `otherProcessInterleaves` | `FramesAccepted` | `vm-1` | - |
| 4. Criterion: a committed page reads zero and takes a write | `CommitMapsZeroPages` | `commitOk`, `premisesDistinguish` for a store | `CommitsAccepted` | `vm-1` | The read and the write at EL0: the QEMU tests |
| 5. Criterion: two processes commit at the same addresses and get distinct frames | `CommitMapsZeroPages`, `State.OneHolder` | `otherProcessInterleaves` | `FramesAccepted` | `vm-1` | - |
| 6. Criterion: a commit of 512 pages succeeds and one of 513 is refused | `ErrorsAsListed`, by which no row of the form refuses 512; `CommitMapsZeroPages` for its run | `commitLength`, `commitNoRegion` | `CommitsAccepted`, `CommitsRejected`; a guard of the builder runs a commit of 512 pages to its result | `vm-2`, for the refusal | - |
| 7. Criterion: the frozen vector of isolated zeroed regions | None: it is a case | None | None | `vm-1` | - |

### VM-R03

[VM-R03](requirements.md#vm-r03), limits of commits:

| Sentence | Governed by | Witnesses | Tests | Vectors | Carried elsewhere |
| --- | --- | --- | --- | --- | --- |
| 1. A commit beyond the limit of its item, the cap, the tables of the caller or the free frames is refused before any write, in this order | `ErrorsAsListed` with `commitTable`; the type of a result; `State.UsageCounted`, `State.TablesCounted` | `commitQuotaExceeded`, `commitCommitLimit`, `commitOutOfTables`, `commitOutOfPages`, `commitErrorOrder`, `usageAboveLimit` | `LimitsAccepted`, `LimitsRejected` | `vm-2`, `vm-3`, `vm-4` | That the code checks before it writes: the refinement |
| 2. The limit of the root and the cap of each process come from the capacity record | `ErrorsAsListed`, the clause of `check_config`; `FramesReturnZeroed`, by which the state before the boot keeps that `Config`; `OthersWriteWithin` for the root | `checkConfigOk`, `fixtureReached`, `premisesRefuse` | `ConfigurationsAccepted`, `LimitsAccepted` | None | That the boot passes the `Config`: the boot wiring |
| 3. They are at least 1 MiB in the default record of every board | None | None | None | None | The host tests of the default records |
| 4. The limit of a child is its share | None here: the step `spawn` of the [objects specification](../../objects-capabilities/objects/specification.md#kernel) splits it | `fixtureReached`, by the shares of P and Q | `LimitsAccepted` | None | The shares of a creation: the creation specification, `CreationCharged` |
| 5. Criterion: commits at each limit succeed, and one page beyond each is refused with its error | `ErrorsAsListed` | `commitOk`, `tablesAtBound` | `LimitsAccepted` | `vm-2`, `vm-3`, `vm-4` | - |
| 6. Criterion: a commit that breaks two limits gets the error of the earlier | `ErrorsAsListed` | `commitErrorOrder` | `LimitsRejected` | None | - |
| 7. Criterion: the frozen vectors of quota and exhaustion | None: they are cases | None | None | `vm-2`, `vm-3`, `vm-4` | - |

### VM-R04

[VM-R04](requirements.md#vm-r04), decommit:

| Sentence | Governed by | Witnesses | Tests | Vectors | Carried elsewhere |
| --- | --- | --- | --- | --- | --- |
| 1. `decommit` returns the frames of committed pages of one region and keeps the region | `RangesChangeAsAsked`, `ErrorsAsListed` | `decommitOk`, `decommitRegionBounds`, `decommitNotCommitted` | `DecommitsAccepted`, `DecommitsRejected` | None | - |
| 2. Each page is unmapped, its translation invalidated, its frame zeroed and only then returned, with one page credited | `RangesChangeAsAsked`, `FramesReturnZeroed`, `AcknowledgeProjects`; `PlansApply` | `decommitOk`, `acknowledgeOk` | `DecommitsAccepted` | None | That the execution of the unmap plan completes the invalidation: the execution of the plans |
| 3. An access to the page afterwards takes a translation fault until it is committed again | `LookupMatchesLeaves`: the tables have no descriptor of the page | None | `DecommitsAccepted`, for a store that is no step | None | The fault: the QEMU tests |
| 4. Criterion: the frames are in the pool and read zero, and the usage is lower by the pages | `RangesChangeAsAsked` | `decommitOk` | `DecommitsAccepted` | None | - |
| 5. Criterion: the range can be committed again | `ErrorsAsListed`, since no page of it has a leaf; `State.TablesCounted` for its tables | None | `DecommitsAccepted` | None | - |
| 6. Criterion: the plans come in the order unmap, zero, return for each page | `RangesChangeAsAsked` | `decommitOk` | `DecommitsAccepted` | None | - |

### VM-R05

[VM-R05](requirements.md#vm-r05), protection and W^X:

| Sentence | Governed by | Witnesses | Tests | Vectors | Carried elsewhere |
| --- | --- | --- | --- | --- | --- |
| 1. `mprotect` changes committed pages of one region between read-only and read-write | `RangesChangeAsAsked`, `ErrorsAsListed`; `PlansApply` | `mprotectOk`, `mprotectRegionBounds`, `mprotectNotCommitted` | `ProtectionsAccepted` | None | The execution of the plans |
| 2. It refuses the execute bit with `ExecuteDenied` | `NeverExecutable`, `ErrorsAsListed` | `mprotectExecuteDenied` | `ProtectionsRejected` | None | - |
| 3. No frame of the pool is ever mapped executable, and none has more than one mapping at EL0 | `State.LeavesHeld`, `State.OneHolder`, `NeverExecutable`, on every reachable state by `ReachableHolds`; `LookupMatchesLeaves` | `commitOk`, `mprotectOk` | `ProtectionsAccepted` | None | The bits of a descriptor: the [page-tables specification](../page-tables/specification.md#descriptor) |
| 4. Criterion: a write to a page made read-only takes a permission fault, and one after it is made read-write again succeeds | `RangesChangeAsAsked` | `premisesDistinguish`, for a store to a read-write page | `ProtectionsAccepted`, as whether a store is a step | None | The fault and the store at EL0: the QEMU tests |
| 5. Criterion: an execution from a committed page takes a permission fault | `NeverExecutable` | None | None | None | The fault: the QEMU tests |
| 6. Criterion: the execute bit is refused | `NeverExecutable`, `ErrorsAsListed` | `mprotectExecuteDenied`, `mprotectErrorOrder` | `ProtectionsRejected` | None | - |
| 7. Criterion: no sequence of operations of the property test maps a frame executable or twice | `State.LeavesHeld`, `ReachableHolds` | None | None | None | The property test: the host tests |

### VM-R06

[VM-R06](requirements.md#vm-r06), two-phase release:

| Sentence | Governed by | Witnesses | Tests | Vectors | Carried elsewhere |
| --- | --- | --- | --- | --- | --- |
| 1. From the transaction that makes the region pending, `commit`, `decommit` and `mprotect` in it are `Pending`, and a `reserve` that meets it `Overlap` | `LongOperationsComplete`, for the write-back; `ErrorsAsListed` | `commitPending`, `decommitPending`, `mprotectPending`, `reserveOverlap` | `ReleasesRejected` | `vm-failures-2` | - |
| 2. A further `release` of it continues the release | `LongOperationsComplete`, from any progress | `releaseOk`, `pendingRegionsAlternate` | `ReleasesAccepted` | None | - |
| 3. While a plan of the release is in flight, that `reserve` and that `release` are `InvalidState` | `ErrorsAsListed` | `reserveInvalidState`, `releaseInvalidState` | `ReleasesRejected` | `vm-failures-2`, for the `reserve` | - |
| 4. Each frame returns to the pool, and its page to the quota, only after the unmap, the acknowledged invalidation and the zeroing | `FramesReturnZeroed`, `LongOperationsComplete`, `AcknowledgeProjects`; `PlansApply` | `releaseOk`, `acknowledgeOk` | `ReleasesAccepted`, `ReleasesRejected` | `vm-1`, `vm-failures-3` | That the execution of the unmap plan is the acknowledgement of its invalidation: the execution of the plans |
| 5. The release reports its completion after the last of them | `LongOperationsComplete`, `State.PendingSwept` | `releaseOk` | `ReleasesAccepted` | `vm-1` | - |
| 6. A release works in steps of at most 64 pages with a preemption point between two steps, and a call executed again continues from the stored progress | `LongOperationsComplete` with `releasedAs` | `releaseOk`, `pendingRegionsAlternate`, `emptyRegionReleases` | `ReleasesAccepted` | None | The preemption point and the execution again: the composition |
| 7. Criterion: a release that is preempted at each step completes with the same result as one without preemption | `LongOperationsComplete`, whose calls do not depend on what decides when each is made; `WritesWithin` for a call of another process in between | `pendingRegionsAlternate` | `ReleasesAccepted` | None | With the steps of other processes in between, for every sequence: the composition. The timer interrupt: the QEMU tests |
| 8. Criterion: the refusals between the steps | `ErrorsAsListed` | As sentence 1 | `ReleasesRejected` | `vm-failures-2`, for the `commit` | - |
| 9. Criterion: while a plan is held, the frame is off the pool and its page in the usage | `State.UsageCounted`, `State.OneHolder`, `State.CursorSettled`; `FramesReturnZeroed` | `releaseOk` | `ReleasesRejected` | `vm-failures-2`, `vm-failures-3` | - |

### VM-R07

[VM-R07](requirements.md#vm-r07), revocation at process destruction:

| Sentence | Governed by | Witnesses | Tests | Vectors | Carried elsewhere |
| --- | --- | --- | --- | --- | --- |
| 1. The destruction returns every frame that the process holds, committed and loaded, each zeroed first and without unmapping a page, in steps of at most 64 frames, and credits each page to the item of its kind | `LongOperationsComplete`, in every state of a step in flight as well; `FramesReturnZeroed`, `AcknowledgeProjects` | `revokeStepOk`, `acknowledgeOk` | `RevocationsAccepted` | `vm-failures-4` | - |
| 2. It does so after the invalidation of the ASID and the reset of the tables | The premise `State.Reset`; `State.LeavesHeld`, by which no page is mapped then; `OthersWriteWithin`, for what the reset writes | `premisesDistinguish`, `resetCountHolds` | None | None | The order of the steps, with the ASID, which is not in the state: the lifecycle specification |
| 3. Once it is complete, the process holds no frame, its two usages are 0 and its region table is empty | `LongOperationsComplete`; for the loaded pages with no page to take and none outside the pool ([Limits](#limits)) | `revokeStepOk` | `RevocationsAccepted` | `vm-1`, `vm-failures-4` | That the reaping comes after it: the lifecycle specification |
| 4. The frames of other processes are not touched | `WritesWithin` | `otherProcessInterleaves`, for a commit | `RevocationsRejected` | `vm-failures-4` | - |
| 5. Criterion: a process with committed and loaded frames and a pending release is revoked in the number of steps of the contract, while another process keeps its bytes | `LongOperationsComplete`, `WritesWithin` | `revokeStepOk` | `RevocationsAccepted`, `RevocationsRejected` | None | With the steps of other processes in between, for every sequence: the composition |
| 6. Criterion: the frozen vector of a faulted owner | None: it is a case | None | None | `vm-failures-4` | - |

### VM-R08

[VM-R08](requirements.md#vm-r08), configuration and the page pool:

| Sentence | Governed by | Witnesses | Tests | Vectors | Carried elsewhere |
| --- | --- | --- | --- | --- | --- |
| 1. The VM part, bytes 48 to 63, gives the limit of the root, the cap and the frames of the pool, and its reserved field is 0 | `ErrorsAsListed`, the clause of `check_config`; `FramesReturnZeroed`, for the state before the boot | `checkConfigOk`, `checkConfigInvalidConfiguration` | `ConfigurationsAccepted`, `ConfigurationsRejected` | None | - |
| 2. The boot checks it once, as untrusted input, and stops at the first check that fails; a record without the VM part is refused | `ErrorsAsListed`, for every record | `checkConfigInvalidConfiguration`, `configPublishedOnce` | `ConfigurationsRejected` | None | That the boot runs it once and stops: the boot wiring |
| 3. The boot carves the pool and its metadata as two holders of the page ownership table, zeroed, after the private pages of the root, and stops when no range is found | None: `State.Initial` takes the range as carved | `checkConfigOk`, for the pages of the two allocations | `ConfigurationsAccepted` | None | The boot wiring, with the slice of the metadata; the host tests of the pool. The page ownership table: the page-tables specification |
| 4. Every frame of the pool is zero whenever it is free | `State.FreeFramesZero` with its statements | `poolNewOk`, `decommitOk`, `revokeStepOk` | `ConfigurationsAccepted`, `FramesAccepted` | `vm-1` | That the boot has zeroed it: the boot wiring |
| 5. Criterion: each check at its limit passes and one beyond fails | `ErrorsAsListed` | `checkConfigOk`, `checkConfigInvalidConfiguration` | `ConfigurationsAccepted`, `ConfigurationsRejected` | None | - |
| 6. Criterion: the default record of each board passes, with at least 256 pages for the limit of the root and the cap | None | None | None | None | The host tests |
| 7. Criterion: the carving adds at most one extent for each of the two allocations | None | None | None | None | The host tests |

### VM-R09

[VM-R09](requirements.md#vm-r09), one holder for every frame:

| Sentence | Governed by | Witnesses | Tests | Vectors | Carried elsewhere |
| --- | --- | --- | --- | --- | --- |
| 1. Every frame has exactly one holder at any time, the pool or one process | `State.OneHolder` with its statements, `ReachableHolds` | `poolNewOk`, `commitOk`, `poolTakeOk` | `FramesAccepted` | `vm-1` | - |
| 2. A frame that a process holds is mapped at most once at EL0, by that process | `State.LeavesHeld`; `LookupMatchesLeaves`, `PlansApply` for the tables | `commitOk` | `FramesAccepted` | None | That the tables of the process are those of its segment: the composition |
| 3. It reaches another holder only after it has been unmapped or its tables reset, and zeroed | `FramesReturnZeroed` with `returnedAs`, `State.FreeFramesZero` | `decommitOk`, `releaseOk`, `revokeStepOk` | `FramesAccepted`, `RevocationsAccepted` | `vm-1`, `vm-failures-3` | The execution of the plans |
| 4. No operation of one process changes the pages or the frames of another | `WritesWithin`; `OthersWriteWithin`, for a step of another component | `otherProcessInterleaves` | `FramesAccepted`, `RevocationsRejected` | `vm-1`, `vm-failures-4` | - |
| 5. No operation of one process reads the pages or the frames of another | None: no statement speaks of a read. An operation computes its result from the resolution of its reference, the space, the chain and the quota record of its process, the capacities, the `Config` and the pool, of whose other frames it sees only whether enough are free (`OutOfPages`) | None | `FramesRejected`, by an address where the other alone has a region | None | That the code gives the result of these functions: the refinement |
| 6. Criterion: the property test finds, after every step, one holder and at most one mapping for every frame, every free frame zero, and the bytes of a process unchanged by the operations of another | `ReachableHolds`, `WritesWithin`, `OthersWriteWithin` | None | `FramesAccepted` | None | The property test: the host tests |
| 7. Criterion: the frozen vectors of isolation | None: they are cases | None | None | `vm-1`, `vm-4`, `vm-failures-4` | - |

### VM-R10

[VM-R10](requirements.md#vm-r10), no change on failure:

| Sentence | Governed by | Witnesses | Tests | Vectors | Carried elsewhere |
| --- | --- | --- | --- | --- | --- |
| 1. Every error leaves the kernel state as it was: a refused operation writes nothing, gives no plan, takes no frame, changes no table and is counted nowhere | The type of a result: an error comes without a state and without a plan | Every witness of an error | The rejected tests | The twelve cases `unchanged()` of `vm-2`, `vm-4` and `vm-authority-5` | That the code checks before its first write and discards the buffer: the refinement |
| 2. Outside a fault-injection point, an operation that has passed its checks cannot fail | The type of a step, which has no error | None | None | None | That `Step::Failed` of the code does not come: the refinement |
| 3. The errors follow the order of the security model | `ErrorsAsListed`; `Error.place` with `EntryPoint.errors` | The orders | `RefusalsAccepted`, `LimitsRejected`, `ProtectionsRejected` | None | The operation number, the version and the unused registers: the [dispatch specification](../../runtime-sdk/dispatch/specification.md) |
| 4. Criterion: for each error of the contract, a call that gives it leaves every field unchanged | `ErrorsAsListed`; the type of a result | The witnesses of the errors | The rejected tests | As sentence 1 | The comparison of every field of the code: the host tests |
| 5. Criterion: for each pair of consecutive checks whose errors differ and that one call can break together, the call gets the error of the earlier | `ErrorsAsListed` | The orders | `RefusalsAccepted`, `LimitsRejected` | None | - |
| 6. A fault-injection point of a test build leaves the state from before the call ([Check and execute](contract.md#check-and-execute)) | `ErrorsAsListed`, for one point of each operation | `commitArmed` | `RefusalsRejected` | None | Each point of the write phase: the host tests |
| 7. Criterion: the frozen vectors of refusals | None: they are cases | None | None | `vm-2`, `vm-3`, `vm-4`, `vm-authority-5` | - |

## Dependencies

- `Basic` imports the composed layer of the objects specification,
  `Krepi.Spec.Objects.Kernel`, and the descriptors of the page-tables
  specification, `Krepi.Spec.PageTables.Descriptor`, for the kinds of a leaf.
  No other module of the specification imports one of another component, and
  none is changed; none imports Mathlib, the Aeneas library, a generated module
  or a module of the properties.
- The properties import the invariants of the objects component. `Align` adds
  the specification and the properties of the loading component, `AlignPages`
  the mapping of the page-tables specification with its properties, and
  `AlignCreation` the commit and the plans of the creation specification. The
  specification tests take the builder of the tests of the objects component.
- The [creation
  specification](../../objects-capabilities/creation/specification.md) has the
  free frames as a number and the private pages as numbers in the order of the
  plans; `TakesMatchCreation` and `PrivatePagesInOrder` give the frames to
  both. The `Config` gives the limit of committed VM pages that the boot of the
  root there takes as an argument.
- The
  [lifecycle specification](../../objects-capabilities/lifecycle/specification.md)
  states the reset, the revocation and the reaping in the order of the
  destruction, on a state that holds the fields of this one. It calls the
  step `reset`, `revoke_step` and `acknowledge` here, and states that its
  reap and its releases keep the invariants of this component
  (`ReapLayersHold` and its like); that the transactions of a
  destruction are the steps `reset` and `kernel` here is to be stated with
  the composition, by release 0.2.
- The operation numbers, their registers and the values of the errors come from
  the ABI inventory, which holds these operations.
- The vectors come from the prototype tree at the commit of the contract's
  [legacy test vectors](contract.md#legacy-test-vectors).
