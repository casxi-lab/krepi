---
specifications:
  - Krepi.Spec.Creation.Basic
  - Krepi.Spec.Creation.FirstCaps
  - Krepi.Spec.Creation.Core
  - Krepi.Spec.Creation.Checks
  - Krepi.Spec.Creation.Create
  - Krepi.Spec.Creation.Staging
  - Krepi.Spec.Creation.Plans
  - Krepi.Spec.Creation.Commit
  - Krepi.Spec.Creation.Boot
  - Krepi.Spec.Creation.Tokens
  - Krepi.Spec.Creation.Witnesses.Fixture
  - Krepi.Spec.Creation.Witnesses.Create
  - Krepi.Spec.Creation.Witnesses.Staging
  - Krepi.Spec.Creation.Witnesses.Commit
  - Krepi.Spec.Creation.Witnesses.Boot
---

# Creation specification

The Lean specification of the `creation` component, written from its
[requirements](requirements.md) and [contract](contract.md) and never from an
implementation. It is an executable model: every definition is computable and
public (`@[expose]`), none is `noncomputable` or chooses with
`Classical.choice`, and none loops: every recursion and every fold is
structural, over a list of the state or of an argument, such as the slots of a
pool, the segments of a plan or the at most `SPAWN_GRANTS` = 4 grants of a
staging, or over the pages of a segment, of a mapping or of a stack. The
modules lie below
[`verification/Krepi/Spec/Creation/`](../../../../verification/Krepi/Spec/Creation/)
and compose the specifications of the [objects](../objects/specification.md),
[capabilities](../capabilities/specification.md),
[budget-ledger](../../scheduling/budget-ledger/specification.md),
[loading](../../runtime-sdk/dispatch/specification.md) and
[context](../../boot-platform/context/specification.md) components
([Dependencies](#dependencies)). The [proof path](proof.md) plans the proof of
the code against this specification, as the planned target `creation`. The
module `creation` of the core
holds the nine entries.

This page describes the modules of the state machine: the errors, their places
and the packed registers; the layer in which a creation fills the entries of
its first capabilities; the state of the component, with its local abstractions
of the state of other components; the checks that the entries share;
`create_endpoint` and `create_notification`; the staging of a child; the plans
of a creation; the commit and `acknowledge`; the boot of the root with the
reachable states; and the two shared rows of the [state
fields](contract.md#state-fields) as transactions that hold a token. The nine
functions of the [entry table](contract.md#entry-points) are stated in the four
modules `Create`, `Staging`, `Commit` and `Boot`, and its constants in `Basic`.

The invariants, the properties and the alignment are stated in
[`verification/Krepi/SpecProperties/Creation/`](../../../../verification/Krepi/SpecProperties/Creation/),
`FirstCaps`, `Invariants`, `Errors`, `Properties`, `Align` and `AlignIpc`, and
the specification tests in `Stp` below
[`verification/Krepi/SpecTests/Creation/`](../../../../verification/Krepi/SpecTests/Creation/),
all on the statement side. Each proposition that a theorem is to prove is a
definition there, registered in
[`verification/statements.json`](../../../../verification/statements.json), 145
in all: 108 of the invariants, 8 properties, 9 of the alignment and 20
specification tests. Its theorem below
[`verification/Krepi/Proofs/Creation/`](../../../../verification/Krepi/Proofs/Creation/)
has the name of the statement with a small first letter ([statements and
proofs](../../../formal-verification.md#statements-and-proofs)). The 115
witnesses that the specification is not vacuous are proved in the four modules
below `Witnesses` and, for the layer of the first capabilities and the tokens,
at the end of `FirstCaps` and `Tokens` ([Witnesses](#witnesses)).
[`Krepi.SpecTests.Creation.Replay`](../../../../verification/Krepi/SpecTests/Creation/Replay.lean)
replays the cases of the [vector
file](../../../../verification/vectors/objects-capabilities/creation.vectors)
through the specification ([vector notation](#vector-notation)).

## Widths and quantifiers

An entry takes the state and its arguments and gives an `Except Error` of the
state after it with its result. A failure is one error and nothing else: a
refused call gives no state and no plan, so its caller keeps the state from
before it, with every staging record. The entries act on the state as on the
copies of the write set of their caller; the write-set buffer, its staging, its
commit and its discard belong to the objects component and to the composing
operation. The entries, their results and what each writes, whose items `Key`
names ([Core](#core)):

| Entry | Lean | Result | Writes |
| --- | --- | --- | --- |
| `create_endpoint` | `State.createEndpoint` | The handle of the first capability | 4 items, `Core.createKeys` |
| `create_notification` | `State.createNotification` | The handle of the first capability | 4 items, `Core.createKeys` |
| `spawn_begin`, `spawn_segment`, `spawn_grant`, `spawn_abort` | `State.spawnBegin`, `State.spawnSegment`, `State.spawnGrant`, `State.spawnAbort` | None | The process slot of the caller, in it the staging record alone |
| `spawn_commit` | `State.spawnCommit` | The first plan | At most 31 items, `State.commitKeys`, which the contract writes in two write sets; the ASID, the address space and the free frames, which the contract writes after the write-back |
| `acknowledge` | `State.acknowledge` | The next plan, or the result | The process slot that holds the cursor; with the result also the thread slot of the new thread |
| `boot_root` | `State.bootRoot` | The first plan | 10 items, `State.bootKeys`; the ASID and the address space |

Each entry is stated for all of its inputs at their machine widths, on every
state:

| Value | Lean type | Range |
| --- | --- | --- |
| A handle, a slot, a mask, the rights of a grant, the index of an image, `entry`, a packed register, the time `now` | `UInt64` | $[0, 2^{64})$: also slots at and beyond `capability_slots`, unknown rights and set reserved bits |
| The amounts of a commit | `PerClass UInt64` | $[0, 2^{64})$ each |
| The caller, the creator, the thread of the creator, the process of an `acknowledge` | `ObjectRef` | Every value, also a stale or foreign one; the dispatch gives the caller, and the entries make no check of it |
| A segment | `Loader.Segment` | Five registers, $[0, 2^{64})$ each |
| The encoding of the classes | `ClassDecoding` | Every function from a field of 8 bits to a class or none: the numeric values belong to the ABI inventory |
| The plan of the root, its limit of committed pages | `RootPlan`, `UInt64` | Every value; `ErrorsAsListed` takes the premise that the private pages of the plan (`rootPages`) are within the limit of the loading part, and beyond that limit the boot gives an error and no state |
| Whether a fault-injection point is armed | `Bool` | Both |
| The number of an ASID, the free frames, the private pages, a step of a cursor, the address and the bytes of a plan | `Nat` | Exact |
| The capacities, the number of free frames, the directory and the limits of the state before the boot | The arguments of `Initial` | Every value that `ObjectTable::new`, `Tables::new`, `Ledger::new` and the step `Limits` of `loader::validate` accept |

Inside a definition arithmetic is on `Nat`, which does not wrap, and every rule
that compares with a power of two compares the exact value; a number that a
step of a lower layer takes as a machine word becomes one only after the check
that bounds it. The generation of an ASID is raised by one on `UInt64`, only
for an ASID whose generation is below $2^{64} - 1$. The functions are total, so
"for every input the entry returns" holds of the specification by construction.
The results that the contract fixes are those on states that the invariants
describe ([Invariants](#invariants)); each statement below names the premises
that it takes, and a statement that names none holds on every state.

## Model

### The two layers

The specification has two layers, and the state of the lower is a field of the
state of the upper:

- The **lower layer** is the namespace `Krepi.Spec.Creation.FirstCaps`. Its
  state is `Capabilities.Composed`, the state of the composed layer of the
  capabilities component: the object table with its quota records, the
  capability tables and the counts. That layer takes a creation as a step of
  the objects component alone, which charges the capability slots of the first
  capabilities without filling an entry, so there the usage of a process is
  only at least the number of its filled entries. In the lower layer here each
  creation also fills those entries, and the usage is exact (`SlotsExact`). It
  keeps every other transition of that composed layer, so its reachable states
  are those of the objects and the capabilities under creations, derivations,
  closes, revocations, transfers and teardowns in any order.
- The **upper layer** is the rest of `Krepi.Spec.Creation`. Its state, `State`,
  holds the state of the lower layer in `Core.caps`, the state of the composed
  layer of the budget-ledger component in `Core.ledger`, the local abstractions
  of other components, the staging records and two inputs. Its transitions are
  the nine entries, with their checks in the order of the contract, and nothing
  else.

The two are connected in both directions. Each of the four entries that create
objects changes `Core.caps` by exactly one transaction of the lower layer,
`createObject` for an endpoint or a notification, `spawnCommit` or `bootRoot`
([Alignment statements](#alignment-statements)), and no other entry changes it;
so the state in `Core.caps` of every reachable state of the upper layer is
reachable in the lower one (`ReachableHolds`), and whatever is stated of the
reachable states of the lower layer holds of it. And the statements about the
entries take the invariants of the lower layer as premises, with which the
charge of an entry that is installed never fails.

### Basic

[`Basic.lean`](../../../../verification/Krepi/Spec/Creation/Basic.lean): the
shared values. `SPAWN_GRANTS` = 4, `PROCESS_SLOT` = 0 and `THREAD_SLOT` = 1.
`Error`, the errors of the [error table](contract.md#errors) in its order, then
those of `loader::validate` for a segment and for a commit, which the entries
return as they are; `injectedFault`, of a fault-injection point; and two
carriers, `capability` and `ledger`, for an error that an entry of another
component gives in the write phase, after every check; the boot gives such an
error itself for private pages beyond the limit of the root ([boot](#boot)).
`ErrorsAsListed` states that no entry gives a carrier under its premises: the
invariants, the running thread of a commit and, for the boot, private pages
within that limit. Four names of the contract stand for two constructors each,
because the two stand for different rules or at different places ([Readings of
the contract](#readings-of-the-contract)); `Error.name` gives the name of the
contract.

`Error.place` is the place of an error in the order of the security model, as
the last column of the error table gives it, with 0 for `RootSlots` and 9 for a
fault and the carriers, `Error.first` the one of two errors that decides, and
`both` two checks of which both must pass, with that rule for the error.
`Error.ofObject` and `Error.ofCapability` map the errors of the objects and
capabilities components. `Request` holds what the packed registers of
`spawn_begin` name, `Request.ofRegisters` and `fieldsOnly` read them, and
`Grant` is a staged grant. `ClassDecoding` is the encoding of the classes, a
parameter; `classAndCeiling` decodes the register of the commit, and
`sampleClasses` is one encoding, for the witnesses and the vectors.

### FirstCaps

[`FirstCaps.lean`](../../../../verification/Krepi/Spec/Creation/FirstCaps.lean):
the lower layer, in the namespace `Krepi.Spec.Creation.FirstCaps`. A
transaction occupies the slots of the new objects and makes the charges and
splits of every item but the capability slots, in one write set of the objects
component (`occupyObject`, `occupyPair`, `occupyRoot`), and then installs each
first capability with `Tables::install` and copies each initial capability of a
child with `Tables::reserve` and `Tables::commit` (`give`), which charge one
capability slot for each entry that they fill. So a capability slot is charged
once, where its entry is filled; the steps `create`, `spawn` and `bootRoot` of
the objects component, which charge the number of the entries themselves, are
composed with no installation, and each transaction is aligned with one of them
([Alignment statements](#alignment-statements)).

- `createObject` is the transaction of `create_endpoint` and of
  `create_notification`: the lowest free slot of the ordinary range, owned by
  the caller, and its first capability with every right of its kind.
- `spawnCommit` is that of the commit, on a `Spawn`, what the staging fixed:
  the process slot and the thread slot, the five splits, the charges of the
  child process and of the private pages, the two first capabilities in the
  table of the creator, and then the initial capabilities in the order of
  `Spawn.initial`, the fixed slots whose mask is not 0 before the grants. It
  gives a `Spawned`, the two references and the two handles.
- `bootRoot` is that of the boot: the pair of the root in the control class for
  the kernel domain, its starting limits and private pages, and its two first
  capabilities in the fixed slots.

`Transition` names the five kinds of transitions, these four entries and
`other`, and `Action` a transition with its arguments. `apply` enables the boot
once, before every other transition, and takes from the composed layer of the
capabilities component every transition but the three creations of the objects
component alone, which `creates` names. `StepBy` is a successful transition of
one kind, and `Reachable` the states that successful transitions reach from a
successful `ObjectTable::new` and `Tables::new`. The transactions take what the
checks of the entries have fixed: an error here is one that a write entry gives
on a state or an argument that those checks exclude. The layer is no entry of
the kernel, and no code is to refine it.

### Core

[`Core.lean`](../../../../verification/Krepi/Spec/Creation/Core.lean): the
state `Core` without the staging records, and the items of the write sets.
Beside `caps` and `ledger` it holds one value for each slot of a pool, or for
each ASID, by number. Each is a **local abstraction**: as much of the state of
another component as the rules of this one read or write. The component named
here is to align it with its own state:

| Field | Abstracts | Written here by | Aligned by |
| --- | --- | --- | --- |
| `links` | The chain of the children of each process (`Links`) | The commit, `Core.linkChild`; the boot | The [lifecycle specification](../lifecycle/specification.md), which aligns its `init` with this link (`InitMatchesCreation`) and states the reap that unlinks a child |
| `alive` | Whether the state of a process is Alive (`Core.isAlive`) | The commit and the boot | The lifecycle specification, whose `init` writes it (`InitMatchesCreation`) and whose `is_alive` it is (`IsAliveMatchesCreation`) |
| `processOf` | The process of each thread (`Core.threadOf`) | The commit and the boot | The lifecycle specification, whose commit of a creation writes it as here (`InitMatchesCreation`) and which reads it to end the thread of a process |
| `bound` | The thread that each endpoint binds | `create_endpoint` | The statement `EndpointAligned` of this component, with `init_endpoint` of the [IPC specification](../../ipc-waits/ipc/specification.md) |
| `ready` | Whether a thread is in a run queue, without the order of the queues | The commit and the boot | The proof of object lifetimes, waits and sequential composition, by release 0.2: release 0.1 has no specification of the [scheduler](../../scheduling/scheduler/contract.md) component |
| `dispatch` | The current thread, the owner of its context and the start of its dispatch (`Dispatch`) | The commit, when it charges the dispatch | As `ready` |
| `asids`, `spaces` | The slots of the ASID allocator (`AsidSlot`) and the record of the address space of each process (`Space`), without the CPUs that it records | The commit and the boot | The proof of object lifetimes, waits and sequential composition, by release 0.2, with the entries of the [address-space](../../memory/address-space/contract.md#address-spaces-and-asids) component |
| `freeFrames` | The number of the free frames of the page pool, without the frames and their chains | The commit | The specification of the [VM](../../memory/vm/contract.md) component |
| `contexts` | The saved context of each thread | The last `acknowledge` | The proof of object lifetimes, waits and sequential composition, by release 0.2; the value itself is `Context.new` of the context specification |

The owner of a thread slot is the process of its creator, or the kernel domain
for the root's, and never the process of the thread, which `processOf` holds.
The VM head of a process, the descriptors of the tables of a process, the
watches of a CPU and the order of a run queue are not in the state. `Core.init`
is the state before the boot of the root.

`Key` names the items of a write set of this component, and `Key.capsKeys` and
`Key.ledgerKeys` the items of the two composed layers that they hold: the slot
of a process holds its quota record, its links, its state and its address
space, and that of a thread its process, its budget record, its scheduling
state and its context, and that of an endpoint its bound thread. Two items hold
nothing that the state has, `queueTail`, the last thread of a run queue, and
`vmHead`; they are counted all the same. `Core.SameOutside keys c c'` states
that `c'` equals `c` outside the items of `keys`. It does not compare what no
item of a write set holds: the ASIDs and the free frames, and the audit
counters and abstract counts of the layers.

### Checks

[`Checks.lean`](../../../../verification/Krepi/Spec/Creation/Checks.lean): the
checks that the entries share, each stated once. None writes: each gives an
error or what the write phase takes from it. In the order of the places:

- the form of the arguments: `Core.checkSlot`;
- the lookups: `Core.lookupCreate`, for a process with CREATE;
  `Core.lookupThread`, for a thread with CONTROL; and `Core.lookupSource`, for
  the source of a grant as a derivation makes it;
- object state: `checkOwn`, by the reference of the caller;
  `Core.checkThreadAlive`; and `Core.checkTarget`, a slot of the caller's table
  that is empty and has not retired, for a child both checks of the slot for
  the process before those of the slot for the thread (`Core.checkTargets`);
- the caller's quota: `Core.checkItem` for one object of an item;
  `Core.checkShares` for the five shares, that of child processes with 1 more
  for the child itself; `Core.checkClasses` for the class and the ceiling; and
  `Core.checkAmounts` for the amounts;
- shared capacity: `Core.choosePool`, `Core.chooseAsid`, the lowest ASID that
  is free and below its last generation, `Core.checkFrames` and
  `Core.checkDepth`.

No check reads the item of capability slots, as in the
[contract](contract.md#quotas-and-admission): its charge succeeds by
`SlotsExact` and `SlotLimits`.

### Create

[`Create.lean`](../../../../verification/Krepi/Spec/Creation/Create.lean):
`create_endpoint` and `create_notification`. `Core.createEndpointChecks` makes
the checks of [Endpoints](contract.md#endpoints) in their order: the form of
the slot; the two lookups, of which the error of the earlier place decides and
at the same place that of `create`; the process of `create`, whether the
process of the thread is alive, and the slot of the table; the quota; and the
pool. `Core.createEndpoint` then makes the transaction of the lower layer and
writes the thread that the lookup found as the bound thread.
`Core.createNotificationChecks` and `Core.createNotification` do the same
without a thread. A new notification has the word 0 and empty queues without a
write of this component: the fields that an earlier occupant of its slot left
read as cleared for the new reference
([waits](../../ipc-waits/waits/contract.md#notifications)), so no field of this
state stands for them. `Core.createKeys` is the write set, 4 items.

### Staging

[`Staging.lean`](../../../../verification/Krepi/Spec/Creation/Staging.lean):
the whole state, `State`, and the four operations that change only the staging
record of their caller. A `Record` is the staging record of a process slot. It
holds side by side, and not as alternatives:

- `staged`, a `Staged`: the fields of the registers, the plan of the image with
  the segments that the loading component has accepted, and the grants in the
  order in which they were staged;
- `cursor`, a `Cursor`: the child or the root whose creation is in progress,
  the entry of its thread, the number of the plan that has been given and not
  yet acknowledged, and for the boot the plan of the root (`RootPlan`).

`spawn_begin` fills the first; the commit adds the second and keeps the first,
from which the plans that follow and the result are read; the boot of the root
adds a cursor to a record that stages nothing; and the last `acknowledge`
empties both. `Record.staging` is what the operations of a child find: nothing
while the record holds a cursor. So, while a commit is in flight, `spawn_begin`
of its creator gives `Staged` and the other operations of a child give
`NotStaged`, although no call from EL0 meets such a state.

`State.spawnBegin` makes the checks of `State.spawnBeginChecks`, in which
`NoImage` stands with the lookup of `create` in handle resolution, after the
errors of handle resolution of the lookup and before its others.
`State.spawnSegment` passes the plan of the record, or none, to the step
`Segment` of `loader::validate`, `Loader.segmentStep`, and stages the plan that
it gives; `Error.ofSegment` names its errors. `State.spawnGrant` makes the
checks of `State.spawnGrantChecks` and appends the grant, and
`State.spawnAbort` empties the record without a lookup. The directory of the
boot bundle, a list of `DirectoryEntry` with the kinds of `EntryKind`, and the
limits of the loading part are inputs of the state that no entry writes;
`imagePlan` is the plan without a segment that an index of the directory gives.

### Plans

[`Plans.lean`](../../../../verification/Krepi/Spec/Creation/Plans.lean): the
plans of a creation, one list that is a function of what was staged and of the
limits, or of the plan of the root. A `Plan` is what it changes: the copy of
the lower kernel set, the mapping of one page with its address, source and
`Access`, or the copy of at most 4096 bytes of the boot bundle into a private
page. A private page is a number, counted from 0 in the order in which the
plans map the pages (`PageSource`): no frame and no physical address is in the
specification, and neither are the descriptors, steps and barriers of a write
plan, which the [page-tables](../../memory/page-tables/specification.md)
component states.

`commitPlans` gives the copy of the lower kernel set, the plans of the segments
in the order in which they were staged and of their pages in address order
(`segmentPlans`, `pagePlans`), the copy of a page for writing before its
mapping, and those of the initial stack (`stackPlans`). `RootPlan.plans` maps
each page of each mapping of the plan of the root and copies nothing, since the
boot wiring writes those pages. `Record.plans` is the list of the creation in
progress and `Record.next` the plan after the one in flight. `Step` is what the
commit, the boot and `acknowledge` give: a plan, the two handles of a commit,
or the end of the boot.

### Commit

[`Commit.lean`](../../../../verification/Krepi/Spec/Creation/Commit.lean):
`spawn_commit` and `acknowledge`. `State.spawnCommitChecks` makes the checks of
[the commit](contract.md#child-processes) in their five places. It calls the
step `Commit` of `loader::validate` once and lets each of its errors decide at
the place of its rule (`raise`): the multiple of 4 with the form of the
arguments, the segment and the RX segment of the entry after the staged
creation, and the limit of private pages after the shares. The lookups of the
sources, `Core.lookupSources`, stand with that of `create`, and at one place
that of `create` decides first.

`Core.makeChild` is the transaction on what the checks fixed (`Checked`): the
transaction of the lower layer; the charge of the dispatch up to `now`, when
the thread of the creator owns the context of the dispatch (`Core.requeue`);
the admission of the new thread, a step of the composed layer of the
budget-ledger component; the links of the child, last among the children of its
creator (`Core.linkChild`); and the state of the new process and its thread,
with the ASID at its next generation and its address space (`Core.start`); and
the frames. It is one abstract step. Whether the implementation occupies the
slots and admits the thread in one write set or in two is not a matter of this
specification: it fixes the state after the step and the items that may change,
`State.commitKeys`, and any order of writes that gives them is allowed.

`State.acknowledge` gives the next plan and advances the cursor or, after the
last plan, writes the initial context of the thread, empties the record and
gives the result, for a commit the handles of the two new capabilities of the
creator's table. A process that is not live or whose record holds no cursor is
refused with `InvalidState`. `ROOT_STACK_TOP` is the end of the stack of the
root.

### Boot

[`Boot.lean`](../../../../verification/Krepi/Spec/Creation/Boot.lean):
`boot_root`, and the entries as transitions. `State.bootRootChecks` makes its
two checks, that the table has the 2 fixed slots of this component
(`RootSlots`) and that no root has been admitted (`AdmissionRejected`).
`Core.makeRoot` refuses private pages beyond the limit of the root, which no
plan that the step `Limits` accepted has, and makes the transaction of the
lower layer, the admission of the root and the state of the new process, which
has no creator and is in no chain of children; the record of the root holds the
cursor with its plan and stages nothing. Four parts of the entry are left open
here, each in a way that a later statement can fill without a change of the
others:

| Part of the boot | How it is here | Who closes it |
| --- | --- | --- |
| The limits of the loading part, with the limit of the root's private pages | An input of the state, `State.limits`: any value that the step `Limits` of `loader::validate` accepts | The boot wiring, which makes that step once |
| `root_vm_pages` of the VM part, the root's limit of committed pages | The argument `committed`, any value | The specification of the [VM](../../memory/vm/contract.md#configuration-and-the-page-pool) component, whose configuration gives it |
| `lifecycle::init` of the root | Its effect on two fields, alive and without links; the other fields of a process are not in the state | The [lifecycle specification](../lifecycle/specification.md), whose `init` writes every field of the state of a process |
| The root's capability to the device directory (planned) | Not stated: the root has 2 capabilities | The device-authority rules. They add 1 to the bound of `RootSlots`, to the number of capabilities that `BootRootProjects` gives and to the table of the root in `CreationCharged` and `RootBootsAccepted` |

`EntryPoint` names the nine entries and `Call` a call with its arguments;
`State.apply` is the state after a call without a fault-injection point, and
`StepBy` a successful call of one entry. `Initial` holds of the states before
the boot of the root: `State.init` for an object table, capability tables and a
ledger as their own entries build them, any number of free frames, any
directory, and any limits that the step `Limits` accepts for the number of the
entries of that directory. `Reachable` holds of the states that successful
calls of the nine entries reach from them, and of no other.

### Tokens

[`Tokens.lean`](../../../../verification/Krepi/Spec/Creation/Tokens.lean): the
two shared rows of the [state fields](contract.md#state-fields) as transactions
that hold a token, in the way of the
[objects](../objects/specification.md#tokens) and
[capabilities](../capabilities/specification.md#tokens) specifications. A
`TokenKey` is the token of a process slot, for its links, or that of the thread
pool, for the processes of its threads. `Core.commitTokens` names those of a
commit: the slots of the creator, of the child and, when the creator has one,
of its former last child, and the thread pool. `State.spawnCommitUnder` and
`State.bootRootUnder` are the two entries that write a shared row; each gives
none when a token is not held. The staging records are per-process, and the
process of a thread is read-only after its creation, so no other entry takes a
token of this component. With one CPU the executing CPU holds every token,
`Tokens.executing`, so every transaction is the entry itself.

### Invariants

[`FirstCaps.lean`](../../../../verification/Krepi/SpecProperties/Creation/FirstCaps.lean)
and
[`Invariants.lean`](../../../../verification/Krepi/SpecProperties/Creation/Invariants.lean)
of the properties: the invariants of the two layers, and the statements of
their establishment and of their preservation. The definitions of the
invariants extend the namespaces of the specification, so that those of the
upper layer read as fields of its state; the statements are in
`Krepi.SpecProperties.Creation.FirstCaps` and `Krepi.SpecProperties.Creation`.
A structural invariant states the shape of the values that the entries write; a
functional invariant states what the state means. Every invariant quantifies
over the slots of the pools, the ASIDs or the records, so each is decidable in
the specification; `State.Holds` is evaluated one invariant at a time, since
the instance of the whole conjunction is beyond the default
`synthInstance.maxSize`. The column "Boot check" says whether the kernel can
check the invariant at boot on its own state. The four of the lower layer hold
of its state `c`, `Core.caps` of the upper:

| Invariant | Kind | States | Established by | Preserved by | Read by | Boot check |
| --- | --- | --- | --- | --- | --- | --- |
| `FirstCapsHold` | Structural and functional | The invariants of the composed layer of the capabilities component: the state is well-formed there, and the links, paths, attenuation, references, counts and marks hold | `ObjectTable::new` and `Tables::new` (`InitFirstCapsHold`) | The four transactions, which fill every entry through `install`, `reserve` and `commit` of that component; every other transition as that component states | The lookups, installations and copies of every entry | As the [capabilities specification](../capabilities/specification.md#invariants) states for each |
| `SlotsExact` | Functional | For every process slot, the ordinary usage of capability slots is the number of the filled entries of its table; both are 0 for a slot that no process occupies | `InitSlotsExact`: no usage, no filled entry | The four transactions, which charge one for each entry that they fill; every other transition, which charges or credits with the entry that it fills or empties | With `SlotLimits`, the charge of an installation (`ReachableChargeCovered`); with `OrdinaryOnly`, the reap of a process (`ReachableEmptyCountsNone`) | Yes, on the quota records and the tables |
| `SlotLimits` | Functional | For every process, the limit of capability slots is `capability_slots` of the capacity record, the size of its table | `InitSlotLimits`: no process | The boot and the commit, whose occupation sets it; every other transition, since no split, merge or start of the root changes it | With `SlotsExact`, the charge of an installation | Yes, on the quota records |
| `OrdinaryOnly` | Functional | The control usage of endpoints, of notifications and of capability slots is 0 in the record of the kernel domain and of each process | `InitOrdinaryOnly`: every usage is 0 | The four transactions, whose every charge is ordinary but that of the pair of the root, which is of child processes; the other transitions, among which no creation is, also none in the control class | With `SlotsExact`, the reap of a process | Yes, on the quota records |

The eight of the upper layer hold of its state `s`:

| Invariant | Kind | States | Established by | Preserved by | Read by | Boot check |
| --- | --- | --- | --- | --- | --- | --- |
| `State.WellFormed` | Structural | The object table and the state of the budget-ledger layer are well-formed for their components; each field of the process, thread and endpoint slots has one element for each slot of its pool, and there are one staging record and one ASID for each process slot; the limits of the loading part are compatible, and the directory has at most `bundle_entries` entries; and each staged creation has the shape that the staging operations write (`Staged.shaped`): slots inside the table, a mask of 5 and one of 4 bits, at most 4 grants with well-formed rights, and a plan of at most `MAX_SEGMENTS` segments of an accepted form | `ObjectTable::new`, `Tables::new`, `Ledger::new` and the step `Limits` of `loader::validate` | Every entry; none changes a capacity or a limit | Every entry that reads or writes a slot by its number; the commit, whose masks and rights a `reserve` takes | Yes, on the capacities, the limits and the directory |
| `State.StagingOfLive` | Functional | A process slot that holds no process has the empty record | The boot, which empties every record | `spawn_commit` and `boot_root`, which write a record of a live process; the staging operations, whose caller is one | `spawn_begin` of a new process, which finds nothing staged; the boot, which overwrites the record of the root | Yes |
| `State.GrantSlotsDistinct` | Functional | The slots that a staged creation names differ: the two of the creator's table; and in the table of the child the slots of the grants from each other and from the two fixed slots | `spawn_begin`, which refuses two equal slots and stages no grant | `spawn_grant`, which refuses a fixed slot and one that a staged grant has | The commit, whose installations and copies each find their slot empty | Yes: no record holds anything |
| `State.PlanWithin` | Functional | A staged plan is that of an entry of the directory of the kind image, with its offset and its bytes; no two of its segments share a page, each lies in the segment range below the guard and its bytes in the image, its sizes fit its access, and the number of the segments and the pages for writing are within the limits | `spawn_begin`, with a plan of no segment | `spawn_segment`, by the step of `loader::validate`; every entry that keeps the plan | The commit, whose private pages are the number that it charges; the plans that follow, which map pages of the image alone and none twice | Yes: no record holds anything |
| `State.CursorSettled` | Functional | The step of a cursor is that of a plan of its creation, and the thread of its process has no saved context yet. The cursor of the boot is in the record of the root, which stages nothing, and names the root; that of a commit is beside what was staged and names the last child of the process of the record, its entry is a multiple of 4 in an RX segment of the staged plan, and the two staged slots of the table hold capabilities to the child and to its thread. A thread without a saved context is that of the process of a cursor. The nine entries keep it; a step of another component between two plans, such as the close of one of the two capabilities, need not ([not proved](proof.md#not-proved)) | The boot, whose records hold no cursor and which has no thread | `spawn_commit` and `boot_root`, which write a cursor at step 0 for the process that they have made; `acknowledge`, which advances it within the plans or writes the context and empties the record | `acknowledge`, which finds a plan, or the thread and the two capabilities of its result | Yes: no record holds a cursor |
| `State.ChildrenLinked` | Functional | The children of a process by its links are the live processes that it owns, each once and linked in both directions, and no process is its own child; a slot without a process has no links, is not alive and has no address space | The boot, without a process | `boot_root`, whose process the kernel domain owns; `spawn_commit`, which links the child after the former last one; no other entry writes a link or an owner of a process | The commit, whose creator, child and former last child are three slots; the end of a process, whose walk of its children ends | Yes |
| `State.ThreadsPaired` | Functional | Every thread names a live process, that of no other thread, and both have one owner; every process has a thread; a slot without a thread names no process, is not ready and has no context; the thread of the dispatch and the owner of its context are live threads | The boot, without a thread or a dispatch | `spawn_commit` and `boot_root`, which occupy the two slots in one write set; the entries that write no thread slot | `create_endpoint`, which reads whether the process of a thread is alive; the charge of the dispatch in a commit; the last `acknowledge`, which writes the context of the thread | Yes |
| `State.PoolsAgree` | Functional | The layer of the budget ledger holds its own invariants and sees the thread pool of the object table, with the capacities and the first pool number; the root is booted in both layers or in neither, and before its boot nothing is allocated for a process; each process has an address space whose ASID is held at the generation of its token and is that of no other | The boot, which builds both layers from one object table | `spawn_commit` and `boot_root`, which occupy one thread slot in both and take a free ASID; the entries that write no thread slot and no ASID | The admission of a thread, whose slot the choice of the object table gives to the ledger; the charge of the dispatch; the boot, which finds free slots and the first ASID | Yes |

`Holds` of the lower layer and `State.Holds` of the upper are the conjunctions
of the four and of the eight. In `State.ChildrenLinked` and
`State.ThreadsPaired` a live process or thread is one whose slot holds it: that
the process of a thread is also Alive is no invariant, since a process that is
being destroyed keeps its thread until its reap.

The 108 statements of the invariants, each named by the invariant without
`State.`; `<Entry>` runs over `CreateEndpoint`, `CreateNotification`,
`SpawnBegin`, `SpawnSegment`, `SpawnGrant`, `SpawnCommit`, `SpawnAbort`,
`Acknowledge` and `BootRoot`, and `<Transition>` over `BootRoot`,
`CreateEndpoint`, `CreateNotification`, `SpawnCommit` and `Other`:

| Layer | Statements | Number | States |
| --- | --- | ---: | --- |
| Lower | `Init<Invariant>` | 4 | The state after any successful `ObjectTable::new` and `Tables::new` has the invariant |
| Lower | `<Transition><Invariant>` | 20 | A successful transition of the kind, with any arguments, on a state where the four hold gives a state with the invariant |
| Lower | `ReachableHolds` | 1 | The four hold on every reachable state of the lower layer |
| Lower | `ReachableChargeCovered` | 1 | On every reachable state, for a live process and a slot of its table that holds no capability and has not retired, the ordinary charge of one capability slot to its record succeeds |
| Lower | `ReachableEmptyCountsNone` | 1 | On every reachable state, a live process whose table holds no filled entry uses no capability slot, in either class |
| Upper | `Init<Invariant>` | 8 | Every state before the boot of the root has the invariant |
| Upper | `<Entry><Invariant>` | 72 | A successful call of the entry, with any arguments, on a state where the four and the eight hold gives a state with the invariant |
| Upper | `ReachableHolds` | 1 | On every reachable state of the upper layer the eight hold, and its state of the lower layer is reachable there |

No statement of preservation takes reachability as a premise. That at most one
record holds a cursor is no invariant: the kernel ends a commit in the
transition that began it, but the entries of this layer take any caller, so one
creator can commit while the plans of another are in flight, and
`State.CursorSettled` is stated of each record.

### Properties

[`Errors.lean`](../../../../verification/Krepi/SpecProperties/Creation/Errors.lean)
and
[`Properties.lean`](../../../../verification/Krepi/SpecProperties/Creation/Properties.lean):
eight properties of the entries. Each but `RefusalChangesNothing` takes a state
that keeps the invariants of both layers. For a commit, `ErrorsAsListed`,
`ChildStartsWithGiven`, `CreationCharged`, `CommitRechecks` and
`WritesWithinKeys` also take the thread to be the one that the dispatch gives,
`Core.CreatorRuns`: the live thread of the creator, and the current thread when
there is a dispatch. For the boot, `ErrorsAsListed` takes the private pages of
the plan of the root to be within the limit of the loading part, which the step
`Limits` of `loader::validate` checks; that a boot which succeeds is within it
is a conclusion of `BootRootProjects`. The expected values are written from the
contract and not by the functions of the specification: a right, an address and
a size as a number, and a handle as $65536 g + s$ for the generation $g$ and
the slot $s$.

- `ErrorsAsListed`: an entry called without an injected fault gives an error
  exactly when it is that of the first row of its table whose condition holds,
  so it succeeds exactly when no row holds. There are six tables,
  `createEndpointTable`, `createNotificationTable`, `spawnBeginTable`,
  `spawnSegmentTable`, `spawnGrantTable` and `spawnCommitTable`, each a list of
  conditions with their errors in the order of the contract, written on the
  state and the arguments; `spawn_abort` is refused exactly when nothing is
  staged, `acknowledge` exactly when its process is not live or its record
  holds no cursor, and `boot_root` for `RootSlots` and then
  `AdmissionRejected`. Of several lookups the errors of handle resolution of
  all come first, then those of rights, then those of object state, and at one
  place that of `create` first.
- `CreationNeedsOwnRight`: `create_endpoint`, `create_notification`,
  `spawn_begin` and `spawn_commit` succeed only with a usable capability of the
  caller to its own live process with CREATE (`OwnRight`); `create_endpoint`
  only with one also to the thread, with CONTROL; and `spawn_grant`, and the
  commit for each staged grant, only with a usable source that has GRANT and
  the rights of the grant. A usable capability is one at the generation of the
  handle, to a live object, that is not marked, below no marked ancestor and
  not the source of a move (`Usable`). The last is that its `moving` is none as
  the [contract](../capabilities/contract.md#terms) of the capabilities defines
  it and the lookup reads it, by the generation 0 alone (`EntryRef.isNone`).
  From a state that keeps the invariants, no step writes a reference of
  generation 0 other than `EntryRef.none`; but the invariants, which are the
  premises of the statement, bind no other field of a `moving` that is none in
  a filled entry.
- `ChildStartsWithGiven`: after a commit, slot 0 of the table of the child
  holds a copy of the creator's new capability to the child with the mask of
  the process, when that mask is not 0; slot 1 one of its new capability to the
  thread with the mask of the thread, when that is not 0; the slot of each
  grant a copy of its source with the rights of the grant; and every other slot
  is empty. A copy has the kind, the object and the badge of its source and the
  source as the first reference of its path (`Copied`). Every other entry of
  every table, but the two that the commit fills for the creator, keeps every
  field but the three links that a copy of it or of its parent changes: the
  first and the last of its children and its next sibling (`unlinked`). Each
  entry of the creator has the children that it had and after them its copies
  of this commit, in the order in which the commit makes them: that to the
  process, that to the thread, and the grants as they were staged
  (`initialSlots`). So each copy is a descendant of its source. The child has a
  usable capability to its own process with CREATE exactly when the mask of the
  process has bit 4. The child is alive and has no child, and its thread is
  ready. It comes last among the children of its creator, after the earlier
  ones in their order, and every other process has the children that it had, in
  their order.
- `CreationCharged`: the owner and the first capability of each new object, and
  the quota records field by field, every amount that is not named unchanged.
  An endpoint or a notification is owned by its caller and charges it one
  object and one capability slot, both ordinary (`ObjectCharged`). A commit
  lowers the five split limits of the creator by the shares and charges it one
  child process and two capability slots; the child has the shares as these
  limits and uses its private pages, one capability slot for each initial
  capability and its page-table pages; the free frames fall by the private
  pages; and the address space of the child holds the lowest ASID that is free
  and below its last generation, at its next generation. The boot charges the
  pair of the root to the control usage of child processes of the kernel domain
  and nothing else to it, and gives the root the ordinary capacities, for child
  processes the smaller of those of processes and of threads, `committed` and
  the root's private pages of the loading part as its limits, of which it uses
  its private pages, two capability slots and its page-table pages; the root is
  alive and its thread ready. A first capability has every right of its kind,
  no badge, no ancestor and no sibling.
- `CommitRechecks`: a commit succeeds exactly when every condition of its
  checks holds of the state in which it runs: the class, the ceiling and the
  amounts against the thread; the creation right; each source with GRANT and
  the rights of its grant, whose copy is at most 16 deep; a staged creation
  with an RX segment that holds the entry, a multiple of 4; its private pages
  within the limit of the loading part, within their share and free; the two
  slots of the creator's table; the five shares, each together with what the
  creator uses within its limit, that of child processes with the child itself;
  and a free process slot, thread slot and ASID. So nothing that held when the
  creation was staged decides, and after its checks a commit does not fail.
- `RefusalChangesNothing`: on every state, without a premise, each of the eight
  entries with a fault-injection point gives, when the point is armed, the
  injected fault exactly where the same call without it succeeds, and the same
  error everywhere else; no entry gives the injected fault without it, and
  `acknowledge` never. That a refused call gives no state and no plan is the
  type of its result, so the caller keeps the state and no plan is executed.
- `WritesWithinKeys`: a call that succeeds leaves every item outside its write
  set as it was. The creation of one object has 4 items, each once, and changes
  no field but those of the capabilities layer and, for an endpoint, the bound
  threads. A staging operation is stated whole: the state after it is the state
  before it with the record of the caller that stages what the call adds, or
  nothing. A commit has the items of `State.commitKeys`, each once and at most
  31, and of the fields that this component adds to its two layers it writes
  those of `committed`: the child is alive, its thread has the child as its
  process and is ready, and the address space of the child, the record of the
  creator, the links, the dispatch, the ASIDs and the free frames are those
  after the commit, of which other statements speak. The boot has the items of
  `State.bootKeys`, each once and 10, and takes ASID 1 at generation 1 and no
  frame of the pool; and `acknowledge` has the slot of its process, with the
  thread slot of the child or of the root when it gives the result.
- `PlansInOrder`: a commit and the boot give the copy of the lower kernel set,
  and the record then holds the cursor at step 0 beside what was staged, or
  nothing. While a live process holds a cursor at step `i`, every `acknowledge`
  but the last gives the plan `i + 1` of the list of the contract, `imagePlans`
  or `rootPlans`, and advances the step by 1 and changes nothing else. The one
  after the last plan gives the result, writes the initial context of the
  thread with the entry and the end of the initial stack, empties the record
  and changes nothing else, and the next is refused; the result of a commit is
  the handles of the creator's capabilities to the child and to its thread
  (`HandleTo`). The plans of a commit map no address twice, map the private
  pages each once in their order, as many as the commit charged, and never the
  guard.

### Alignment statements

[`Align.lean`](../../../../verification/Krepi/SpecProperties/Creation/Align.lean)
and
[`AlignIpc.lean`](../../../../verification/Krepi/SpecProperties/Creation/AlignIpc.lean):
the transactions projected to the composed layer of the [objects
specification](../objects/specification.md#kernel), to the [layer of the first
capabilities](#firstcaps) and to the composed layer of the [budget-ledger
specification](../../scheduling/budget-ledger/specification.md#composed), which
are fields of the state, and one local abstraction aligned with the [IPC
specification](../../ipc-waits/ipc/specification.md). Each statement is about a
call that succeeds, on a state that keeps the invariants unless it says
otherwise.

- `CreateEndpointProjects` and `CreateNotificationProjects`: the creation is
  one step `create` of the kind by its caller, in the ordinary class. With the
  tables and the counts it is the step of the layer of the first capabilities
  that fills the slot of the call.
- `SpawnCommitProjects`: the commit is one step `spawn` by the creator, with
  the staged shares, the private pages of the image and the number of the
  initial capabilities, one for each mask that is not 0 and one for each grant.
  With the tables and the counts it is the commit of the layer of the first
  capabilities, with the slots, the masks, the shares, the private pages and
  the grants that are staged.
- `BootRootProjects`: the boot is one step `bootRoot` with the limits of
  committed pages and of private pages, the private pages of the plan of the
  root, which are within that limit, and 2 capabilities. With the tables and
  the counts it is the boot of the layer of the first capabilities, with the
  same three amounts.
- `OthersProject`: the four staging operations and `acknowledge` leave the
  state of the objects component as it was, on every state: a staged creation
  holds no slot and charges nothing.
- `SpawnCommitProjectsLedger`: with the thread that the dispatch gives, the
  commit is the charge of the current thread to the owner of its context from
  the start of the dispatch to `now`, when the thread of the creator owns it,
  and then one step `spawn` by that thread, of a thread in the lowest free
  ordinary slot, owned by the creator, with the class, the amounts and the
  ceiling of the call. A dispatch that was charged goes on from `now`, and
  another stays as it was.
- `BootRootProjectsLedger`: the boot is one step `bootRoot` of the ledger for
  the thread slot that an allocation in the control class takes, at `now`, and
  leaves the dispatch as it was.
- `OthersProjectLedger`: `create_endpoint`, `create_notification`, the staging
  operations and `acknowledge` leave the ledger, the budget records and the
  dispatch as they were, on every state.
- `EndpointAligned`: for a `create_endpoint` that succeeds on any state, and
  every state of the IPC component with the object table, the tables and the
  counts of the state after it and a slot for each endpoint, `init_endpoint` of
  the new endpoint and the thread that the lookup of `thread` gives succeeds:
  the endpoint is bound to that thread, its queue is empty and it has no
  receiver; and the creation records the same thread in `Core.bound`, and
  changes no other.

So what the two composed layers state of their reachable states, the
conservation of limits, usages and holdings among it, holds of the states that
this component reaches. The four steps of the layer of the first capabilities
give its whole state after a call, with the capability counts of the objects
and the links between the entries, on every state that keeps the invariants. So
what its statements of preservation say of such a step holds of the call, also
on a state that no sequence of the nine entries reaches, such as one after a
derivation.

### Specification tests

[`Stp.lean`](../../../../verification/Krepi/SpecTests/Creation/Stp.lean)
states, for each of the ten requirements CREA-R01 to CREA-R10, one input that
the specification must accept, with its result, and one that it must reject,
with the errors: twenty propositions, each of which a theorem of
`Krepi.Proofs.Creation.Stp` proves. Each instantiates sentences of the
criterion of its requirement, which its docstring quotes. The state `F` of
[`Builder.lean`](../../../../verification/Krepi/SpecTests/Creation/Builder.lean)
is the fixture of the [contract](contract.md#legacy-test-vectors), made by the
entries: the root R with its thread RT, and its child P with the thread S, with
the capabilities `0@1` to `3@1` of R to R, RT, P and S. The later steps of a
rejected test show that the state is kept: the same call, or one without its
fault, still succeeds. The expected values are literals written from the
requirements and the contract; a state that only a long run of steps gives, or
none, is written by the test, as its docstring says.

| Test | Requirement | Input and result |
| --- | --- | --- |
| `CreationRightsAccepted` | CREA-R01 | R creates an endpoint, a notification and a child Q through `0@1`, each owned by R and charged to it; Q, whose mask has CREATE, creates an endpoint through its own `0@1`, owned by Q and charged to Q |
| `CreationRightsRejected` | CREA-R01 | For each of the four operations, a capability with CREATE to P is `NotOwnProcess`, and one with OBSERVE alone to R or to P `PermissionDenied`, after which the commit through `0@1` succeeds; a child without CREATE creates nothing, neither before nor after R grants its capability to that child to a third one, and nor does one with the mask 0 or after the revocation of the capability that gave it CREATE |
| `EndpointsAccepted` | CREA-R02 | An endpoint bound to S, the thread of another process, with SEND, RECEIVE, GRANT and REVOKE alone; also with a thread capability of CONTROL alone; P and S are then reaped and the endpoint stays |
| `EndpointsRejected` | CREA-R02 | A thread capability of OBSERVE alone, slot 16, an occupied slot, a thread whose process is no longer alive and one that has been reaped; of two lookups that fail the first decides; the creation then succeeds |
| `NotificationsAccepted` | CREA-R03 | A notification of R with SIGNAL, WAIT, GRANT and REVOKE, its count 1 and one of the 8 of R used; all the same when P is no longer alive |
| `NotificationsRejected` | CREA-R03 | The ninth notification of R, which succeeds once one has been released; a capability without CREATE, slot 16 and an occupied slot |
| `StagingsAccepted` | CREA-R04 | A child with one segment and four grants; a discarded staging that gives way to another, which the creation of a notification leaves as it is; and the commit of one staging after its cause is gone: a filled slot, a pending revocation of the source of a grant, and a creation right that has been closed, through another capability |
| `StagingsRejected` | CREA-R04 | A second `spawn_begin`, the other four calls without a staging, a commit without a segment and a fifth grant; four refusals that leave what is staged as it was; and a grant whose source a revocation has deleted, for which every commit fails until the creator begins again |
| `ImagesAccepted` | CREA-R05 | The plans of an image with a page of instructions and two pages for writing, in their order with the copy of 4096 and of 904 bytes, and that of the stack, with none for the guard; the initial context of the thread; and a refused segment that is no part of the plan |
| `ImagesRejected` | CREA-R05 | The index beyond the directory and those of the three other kinds, entries outside the RX segment or no multiple of 4, writable and executable flags, an overlap, an image whose only segment was refused, and a commit with too few free frames, which succeeds with enough |
| `InitialCapabilitiesAccepted` | CREA-R06 | The table of a child with both masks and four grants holds these six entries and no other, one with a badge; for each of the 32 masks of the process, with the 16 of the thread, it holds exactly those rights; one source granted twice, whose first and last child are the copies in the order of the grants; and the revocation of a source, which removes the capability of the child |
| `InitialCapabilitiesRejected` | CREA-R06 | A mask of the thread with bit 4, a grant into a fixed or a taken slot, from a source without GRANT or without a requested right, into slot 16, and a fifth; the child then has the one grant that was staged, and with the masks 0 and no grant an empty table |
| `QuotasAccepted` | CREA-R07 | The limits and usages of R and of a child Q after a commit, the class, the ceiling and the holdings of both threads, and creations at each limit: the shares that R has left, the amounts that its thread holds and the eighth endpoint |
| `QuotasRejected` | CREA-R07 | One beyond each limit: the ninth endpoint, a share, the private pages in their share, a class or a ceiling above that of the creator, an amount; a commit that breaks two gets the error of the earlier; and one that finds every ASID held |
| `NoChangeAccepted` | CREA-R08 | The whole state after an endpoint and after a notification, and what a child changes and does not change of the pools, the links, the ASIDs, the frames and the contexts |
| `NoChangeRejected` | CREA-R08 | An armed fault-injection point in a creation of each kind, after which the same calls succeed; and one call for each error of a table of 44 (`refusedCalls`), each of which gives that error, a result without a state |
| `IdentitiesAccepted` | CREA-R09 | A released slot, taken again at the next generation, the lowest first; an endpoint of the last generation, whose slot retires; and three rounds of 8 endpoints and 8 notifications, after which the pools and the usages are as at the start |
| `IdentitiesRejected` | CREA-R09 | The handle of a released endpoint, first `NoCapability` and then `StaleHandle`; a pool whose slots have all retired; and the ninth endpoint of a round |
| `RootBootsAccepted` | CREA-R10 | The root in the reserved slots with its limits and usages, its two capabilities, its class and holdings and its context; its 31 plans; and the boot with tables of 2 slots |
| `RootBootsRejected` | CREA-R10 | Tables of 1 slot are `RootSlots`; a second boot is `AdmissionRejected` and changes nothing; and a creation through the capability of the root to its thread is `WrongType` |

### Witnesses

The 115 theorems of the witnesses show on concrete states that no definition is
vacuous. The 108 of the entries are in the four modules below
[`Witnesses/`](../../../../verification/Krepi/Spec/Creation/Witnesses/), on the
literal states of
[`Fixture.lean`](../../../../verification/Krepi/Spec/Creation/Witnesses/Fixture.lean):
`booted`, after the boot of the root R, and `parent`, after R has created P
with the thread S. Every expected value is a literal worked out from the
contract, and each theorem is proved by evaluation. For each entry one theorem
gives a success with the whole state after it, others each of its errors, and
one or two each pair of consecutive errors that one call can break together,
with the error that decides; [Coverage](#coverage) lists the witnesses of each
error.

| Group | Theorems | States |
| --- | --- | --- |
| Successes | `createEndpointOk`, `createNotificationOk`, `spawnBeginOk`, `spawnSegmentOk`, `spawnGrantOk`, `spawnAbortOk`, `spawnCommitOk`, `acknowledgeOk`, `bootRootOk` | The result of each of the nine entries and the whole state after it, so that nothing else has changed; for the two creations of one object the state of the `Core`, which holds no staging record |
| Errors | The theorems of `Create`, `Staging`, `Commit` and `Boot` that name an entry and an error | Each error of the row of the entry, in every way in which the entry gives it; `createEndpointPending` and `spawnCommitPending` also that the call succeeds beside a `moving` that is none by its generation alone |
| Orders | `createEndpointOrder`, `createNotificationOrder`, `spawnBeginOrder`, `spawnSegmentOrder`, `spawnGrantOrder`, `spawnCommitOrderToRights`, `spawnCommitOrderFromState`, `bootRootOrder` | For each pair, that both are broken and which decides |
| Rechecks | `commitRecheckCreate`, `commitRecheckSlots`, `commitRecheckShares`, `commitRecheckGrantSource` | A commit that is refused after its cause has come and succeeds, on the same staging, after it has gone; for a deleted source of a grant only after the staging is discarded |
| Masks | `masksFilled`, `masksInShortTables` | The table and the counts of a child for its masks; and that no mask decides in a table of 1 or 2 slots |
| Usage | `createAndBootUsageFields`, `commitUsageFields` | The quota records after each creation, field by field |
| Plans | `commitPlansInOrder`, `bootPlansInOrder`, `cursorInFlight` | The plans one at a time up to the result; what the other calls find while a cursor is held; and that a commit leaves what the former last child of its creator has staged |
| Both answers | `notAlwaysRejecting`, `notAlwaysSucceeding`, `faultInjection` | Each of the nine entries accepts a call and refuses one; and an armed point fails where the call succeeds |
| Reachability | `fixtureReached` | The entries reach `booted` and `parent` from a state before the boot |

`FirstCaps` ends with five more, in `Krepi.Spec.Creation.FirstCapsWitnesses`:
`slotsExact`, that along six transitions the usage of the capability slots of
the root and of its child, their abstract count and the number of their filled
entries are the same numbers; `createsProject`, that the three creations are
one step each of the objects component; `maskZeroEmpty`, that a fixed slot of
the mask 0 is empty and charges nothing; `creationsRefused`, that the boot is
enabled once and before the creations, and a creation as a step of the objects
component alone never; and `reachableRevoked`, that the last state of the
sequence is reachable. `Tokens` ends with two, in
`Krepi.Spec.Creation.TokenWitnesses`: `executingEnables`, that with every token
each transaction is the entry, and `missingTokenDisables`, that without one of
its tokens it is not enabled.

## Design decisions

### Readings of the contract

Where the contract leaves a rule open, or two of its rules meet, the
specification takes the reading below. None changes what the contract requires.

| Reading | Contract | Basis |
| --- | --- | --- |
| Four names stand for two constructors of `Error` each. `Entry` of an entry that is no multiple of 4 is an error of the form (`entryAlignment`), and that of an entry outside every RX segment one of object state (`entrySegment`); `Capacity` of a commit without a segment is one of object state (`noSegment`), and that of a segment beyond the limit one of the caller's quota (`segmentsFull`); `AdmissionRejected` is that of a class or a ceiling (`classRejected`) or that of an amount (`amountRejected`); and `GenerationExhausted` is that of a slot of a table (`slotGenerationExhausted`) or that of the ASIDs (`asidGenerationExhausted`) | [Errors](contract.md#errors); [Child processes](contract.md#child-processes), The commit, Checks | The rules differ, and for the first two and the last also the places, so a statement of the order that used the name alone could not say which check decides |
| `loader::validate` checks a commit in one call, and each of its errors decides at the place of its rule: the multiple of 4 before the lookups, the segment and the RX segment after `NotStaged`, the limit of private pages after the shares | [Child processes](contract.md#child-processes), The commit, Checks, 1, 3 and 4 | The contract gives each rule its place, and `validate` writes nothing, so the place of the call is not observable |
| `RootSlots` has the place 0, before the eight of the security model | [Errors](contract.md#errors) | It stops the boot before any call exists |
| The shortest table with a commit has 3 slots. In a table of 1 slot the two slots of the creator's table are equal or one is not below it, and in one of 2 slots one of them holds the creation right that the call names. So the check of a fixed slot against `capability_slots`, which the specification keeps in its place, refuses no call | [Child processes](contract.md#child-processes), Staging, Checks, 1; [Initial capabilities](contract.md#initial-capabilities), Fixed slots | `masksInShortTables`; `masksFilled` commits in a table of 3. The contract says so of a table of 1 |
| The transaction of a commit holds also what the contract writes after the write-back and before the first plan: the take of the ASID, the record of the address space and the takes of the frames. It is one abstract step, and it leaves open whether the occupation and the admission share a write set: neither in a commit nor in the boot of the root do they | [Child processes](contract.md#child-processes), After the write-backs; [The boot of the root](contract.md#the-boot-of-the-root); [Check and execute](contract.md#check-and-execute) | The checks fix these writes and none can fail, and no other entry runs between them and the write-back, nor between the two write sets of a commit or of the boot |
| A private page is a number, in the order of the plans, and the cursor holds a step and no frame | [Child processes](contract.md#child-processes), The frame of a private page | The chain of frames belongs to the VM component, and the number names the frame in it |
| One armed fault-injection point for each entry, at the end of its write phase | [Check and execute](contract.md#check-and-execute) | A fault at any item discards the same buffer, so every point gives the same outcome; a test for each point belongs to the implementation |
| A cursor is a state that any call can meet, and at most one cursor at a time is not stated | [Child processes](contract.md#child-processes), The staging record | The contract gives the answers of every entry for such a record, and says that no call from EL0 meets one; that the kernel ends a commit in its transition is a matter of the dispatch |
| The reachable states of the upper layer are those of the nine entries alone. The steps of the other components on the fields that this layer adds to the lower one, the links, the states of the processes, the processes of the threads, the bound threads, the run queues, the dispatch, the ASIDs, the address spaces, the frames, the contexts and the staging records, are no transitions of it. That they preserve the eight invariants belongs to the proof of object lifetimes, waits and sequential composition, by release 0.2; the statements of preservation, which take no reachability, compose with it. One of the eight is not kept throughout: the destruction of a process releases its ASID in phase 6d, while its slot stays occupied until its reap, so in between `State.PoolsAgree` does not hold, and the statements that take it do not apply ([destruction](../lifecycle/contract.md#destruction)). A step between two plans that closes one of the two capabilities of the creator to the child and to its thread, or that saves the context of that thread, breaks `State.CursorSettled`; that none runs there is a matter of the dispatch | [Open obligations](contract.md#open-obligations) | Those steps are the entries of components without a specification, or act on fields that their own specifications hold. The four invariants of the lower layer are stated under the steps of the objects and capabilities components as well (`Other<Invariant>`) |
| The four staging entries and `acknowledge` give the state after them whole. The creations of one object and the commit give the items that may change and, for the fields that this component adds to its two layers, the state before the call with what they write; the boot gives the items that may change | [Check and execute](contract.md#check-and-execute) | The record is the only field that a staging changes. An item holds more fields than a call writes in it: a commit names the slot of the former last child for its links, and that slot holds also what this process has staged. The boot starts from a state without a process, and the other statements give the fields of the slots that it names |
| The charge of the dispatch in a commit is made only when the thread of the creator owns the context of the dispatch; when another thread lends its context, the commit charges nothing and the dispatch goes on | [Quotas and admission](contract.md#quotas-and-admission), Admission | The rule names the owner of the context; `spawnCommitOk` has both cases |

### Vector notation

The vector file holds the cases of
[legacy test vectors](contract.md#legacy-test-vectors) and those of `as-12`,
`as-16` and `cx-12` of the
[vectors of other pages](contract.md#vectors-of-other-pages): one line for
each step of a test and each value that its row asserts, with the output
that it asserts, in the order of the test. An input holds the whole test up
to the case, fields separated by single spaces:

| Field | Meaning |
| --- | --- |
| `fixture=` | A fixture of the builder, below |
| `do=` | The earlier steps of the test and what the test itself writes, `-` for none, joined by `;`, run in order, their outputs dropped; the reads of a test, which change nothing, are not among them |
| `call=` | The step of the case |

| Fixture | State |
| --- | --- |
| `child` | The fixture of the contract, after the boot of the root R and the creation of its child P with the thread S |
| `start` | The state before the boot, of the same capacity record |

The entries make the fixture; what the contract leaves to this notation is
fixed here. The number of the first pool is 1. The ledger has the epoch
1000, a period of 100 microseconds at 1,000,000 Hz, the caps 20, 50 and 20
of control, interactive and background and a margin of 10; every call is
made at the time 1000. The page pool has 32 free frames before the boot, and
`root_vm_pages` is 128. The window of an image has 512 pages, an image at
most 4 segments, 8 private pages and 1 page of stack, and the root at most
64 private pages; the boot bundle has 9 pages with 4 entries: the segments
of the root, 8192 bytes from byte 4096 on; the image of the children, entry
1, 16384 bytes from byte 12288 on; the capacity record; and the service
manifest. The root maps the page of the boot information at
`0x4000000000`, a page of instructions from the bundle at `0x4000001000`,
its entry, 3 pages for writing after it, 16 pages of stack below
`0x4000200000` and the bundle from there on. P is staged with these calls,
and committed at the entry `0x4020000000` with the class and the ceiling
interactive (`0x101`) and the amounts 0, 20 and 10:

| Call | Arguments |
| --- | --- |
| `spawn_begin` | `create` `0@1`; `slots_and_masks` `0x1ff00030002`, the slots 2 and 3 with the masks 31 and 15; `page_shares` `0x200000010`, 16 committed pages and 2 private pages of loaded images; `object_shares` 0, no child process, endpoint or notification; `image` 1 |
| `spawn_segment` | The page of the instructions: offset 0, 4096 bytes, address `0x4020000000`, 4096 bytes of memory, the flags 5 |
| `spawn_segment` | A page for writing: offset 4096, 100 bytes, address `0x4020001000`, 4096 bytes of memory, the flags 6 |

P thus takes 2 of the free frames, one for its page for writing and one for
its stack, which ends at `0x4020200000`.

A step is `<name>(<arguments>)`, the arguments joined by `,`. A reference is
one of the names R, P, S, E, the endpoint `3:0:1`, and N, the notification
`4:0:1`, or `<pool>:<slot>:<generation>`, with the pool numbers 1 to 4 of
the process, thread, endpoint and notification pools; a handle is
`<slot>@<generation>`; the rights of a kind are their names joined by `+`,
from the lowest bit on; a kind is `process`, `thread`, `endpoint` or
`notification`; and every other argument is a number, in decimal or in
hexadecimal after `0x`. Every entry is called by R with its thread:

| Step | Entry or composition |
| --- | --- |
| `create_endpoint(<handle>,<handle>,<slot>)`, `create_notification(<handle>,<slot>)` | `create_endpoint`, `create_notification` |
| `spawn_begin(<handle>,<slots_and_masks>,<page_shares>,<object_shares>,<image>)`, `spawn_segment(<offset>,<file_bytes>,<address>,<memory_bytes>,<flags>)` | `spawn_begin`, `spawn_segment` |
| `spawn_commit(<handle>,<entry>,<class_and_ceiling>,<control>,<interactive>,<background>)` | `spawn_commit`, and `acknowledge` until it gives the result |
| `boot_root()` | `boot_root` with the plan and the limits of the fixture, and `acknowledge` until it gives the result |
| `derive(<handle>,<rights>,<slot>)`, `close(<handle>)`, `lookup(<handle>,<kind>,<rights>)` | The entries of the capabilities component, `derive` without a badge |
| `call(R,<handle>)` | `ipc::call` with the words 0, no deadline and no transfer, `served` when the process of the bound thread is alive |
| `drain(<endpoint>)` | `ipc::drain_step` until it gives `drained` |
| `kill(<handle>)`, `reap(<handle>)` | `kill` of the lifecycle component, executed again until it gives its result, with the `acknowledge` of each plan, and its `reap`, on the state that the builder of the tests of that component composes from this one; what they write goes back into this one. A step whose states do not keep the premises there gives `unsound`, and none of the file does |
| `leave_alive(<process>)`, `set_generations(<kind>,<generation>)`, `set_free(<n>)` | What a test writes: that a process is not alive, the generation of every slot of one pool and the number of the free frames |

The reads of a test are `object(<kind>,<slot>)`, the state of a slot of the
object table; `endpoint(<slot>)`, `notification(<slot>)` and
`slot(R,<slot>)`; `count(<reference>)`; `usage(R,<item>)`, of `endpoints` or
`notifications`; `counts(<kind>)`, of a pool; `context(<thread>)`;
`unchanged()`, whether the whole state is that before the last of the
earlier steps; and `unchanged(<thread>)`, whether the slot of the thread is
as in the fixture.

The output of a step is `ok`, followed by its result, or `err=<error>`: a
handle for a creation and a derivation; the handles of the child and of its
thread for `spawn_commit`; and none for the others. `call` gives
`PeerClosed` when it ends at once with that outcome, and `drain`
`drained bound=<thread>`. The reads give `state=<state> generation=<n>`,
with `owner=<owner>` for an allocated slot;
`bound=<thread> queue=empty receiver=none`;
`word=<n> waiters=empty direct=empty`; `object=<reference> rights=<rights>`;
`count=<n>`; `usage=<n>`; `free=<n> allocated=<n> retired=<n>`;
`Context::new(<entry>,<sp>)`, for a context that is that of these arguments;
and `unchanged` or `changed`. An input of another form, one that names an
unknown fixture, step, reference, handle, kind or right, a read of a slot
beyond its pool or table or, for `endpoint`, `notification` and `context`, of
one that holds none, and `leave_alive`, `context` or `unchanged` of a reference
that is not that of a live object of its kind, at its generation, give
`malformed`. `count` takes every reference, and `drain` every one of the pool of
the endpoints, and each gives the error of its function.

The state of the specification holds the bound thread of an endpoint and no
other field of an endpoint or of a notification. The replay builds the state
of the IPC component from it by `init_endpoint`, for `endpoint`, `call` and
`drain`, or takes that of the composed state of `kill` and `reap` where
`init_endpoint` refuses a bound thread whose slot has a new thread since. It
takes the word and the queues of a notification from the value
`cleared` of the [waits specification](../../ipc-waits/waits/specification.md),
the fields of a new notification whatever its slot held before, since no step
of the file signals or waits.

Three readings of the rows. The kill of P is no case: in the cases before
the reap of P it is the write `leave_alive` of the test, and in those from
the reap on the step `kill`. A refused step gives no state, so an
`unchanged()` after it compares
the state that the caller keeps. And `cx-12` boots the root before it
creates the child, since no child exists before the boot.

### Vector disposition

Of the 21 vectors of [legacy test vectors](contract.md#legacy-test-vectors),
the vector file holds 14, in 154 cases, and names the 7 that have no case
with their reasons; it also holds the part of this page of 3 vectors of
other pages, in 16 cases, which the count of 21 leaves out: 170 cases in
all.

| Disposition | Vectors | Reason |
| --- | --- | --- |
| Replayed, 13 | `endpoints-admission-1` to `-4`; `endpoints-lifetime-1` and `-2`; `notifications-admission-1` to `-4` and `-6`; `notifications-lifetime-1` and `-2` | Every case is a line. Of `endpoints-lifetime-2` 7 cases and of `notifications-lifetime-2` 8 need the reaping of P: the replay answers them through the [lifecycle specification](../lifecycle/specification.md) |
| Replayed in part, 1 | `endpoints-admission-6` | 2 cases, `init_endpoint` with the thread of another table, are lines of the vector file of the IPC component, as `ipc-admission-7`. These cases keep their numbers |
| No case, 7 | `endpoints-admission-5`; `endpoints-lifetime-3` and `-4`; `notifications-admission-5` and `-7`; `notifications-lifetime-3` and `-4` | No count of references and no recipient of a notification exists, and the notification of an interrupt belongs to the device-authority rules |
| Of other pages, 3 | `as-12`, 4 cases; `as-16`, 8 cases; `cx-12`, 4 cases | Their rules of a creation are on this page. `as-14` has no case, and the cases of `ipc-admission-7` are in the vector file of the IPC component |

The comments of the vector file name the source of each vector and its number
of cases. The replay module checks one case of each of the 17 vectors in a
guard, in one more that a commit reaches the 31 items of its two [write
sets](contract.md#check-and-execute), and in a last one that inputs of another
form are refused; the whole file is replayed through the same `replay` by the
driver of `cargo xtask formal vectors`. The contract names the module as the
`replay` of the file, so the command compares its answers with the results that
the host tests write ([host
results](../../../formal-verification.md#host-results)).

### Coverage

Each error, in the order of the [error table](contract.md#errors) and then of
the loading component, with the witnesses, the specification tests and the
vectors that give it; and then each field or result that a creation leaves. The
statement of every row of the first table but the last is `ErrorsAsListed`. The
witnesses of the orders ([Witnesses](#witnesses)) give each of the errors again
beside its neighbours and stand in no row. That no entry gives a carrier
follows from `ErrorsAsListed` as well, whose tables have none.

| Error | Witnesses | Tests | Vectors |
| --- | --- | --- | --- |
| `RootSlots` | `bootRootRootSlots` | `RootBootsRejected` | None |
| `ReservedBits` | `spawnBeginReservedBits` | `NoChangeRejected` | None |
| `InvalidSlot` | `createEndpointInvalidSlot`, `createNotificationInvalidSlot`, `spawnBeginInvalidSlot`, `spawnGrantInvalidSlot`, `masksInShortTables` | `EndpointsRejected`, `NotificationsRejected`, `InitialCapabilitiesRejected`, `NoChangeRejected` | None |
| `SameSlot` | `spawnBeginSameSlot`, `masksInShortTables` | `NoChangeRejected` | None |
| `InvalidRights` | `spawnBeginInvalidRights`, `spawnGrantInvalidRights` | `InitialCapabilitiesRejected`, `NoChangeRejected` | None |
| `InvalidClass` | `spawnCommitInvalidClass` | `NoChangeRejected` | None |
| `InvalidConfiguration` | `spawnCommitInvalidConfiguration` | `QuotasRejected`, `NoChangeRejected` | None |
| `InvalidHandle` | `createEndpointHandles`, `createNotificationHandles`, `spawnBeginHandles`, `spawnGrantHandles`, `spawnCommitHandles` | `NoChangeRejected` | None |
| `NoCapability` | `createEndpointHandles`, `createNotificationHandles`, `spawnBeginHandles`, `spawnGrantHandles`, `spawnCommitHandles`, `commitRecheckCreate`, `commitRecheckGrantSource` | `CreationRightsRejected`, `EndpointsRejected`, `StagingsAccepted`, `StagingsRejected`, `NoChangeRejected`, `IdentitiesRejected` | `endpoints-lifetime-1`, `notifications-lifetime-1` |
| `StaleHandle` | `createEndpointHandles`, `createNotificationHandles`, `spawnBeginHandles`, `spawnGrantHandles`, `spawnCommitHandles` | `NoChangeRejected`, `IdentitiesRejected` | `endpoints-admission-3`, `notifications-admission-3` |
| `WrongType` | `createEndpointHandles`, `createNotificationHandles`, `spawnBeginHandles`, `spawnCommitHandles` | `NoChangeRejected`, `RootBootsRejected` | None |
| `StaleReference` | `createEndpointStaleReference`, `createNotificationStaleReference`, `spawnBeginStaleReference`, `spawnGrantStaleReference`, `spawnCommitStaleReference` | `EndpointsRejected`, `NoChangeRejected` | None |
| `NoImage` | `spawnBeginNoImage` | `ImagesRejected`, `NoChangeRejected` | None |
| `PermissionDenied` | `createEndpointPermissionDenied`, `createNotificationPermissionDenied`, `spawnBeginPermissionDenied`, `spawnGrantPermissionDenied`, `spawnCommitPermissionDenied` | `CreationRightsRejected`, `EndpointsRejected`, `NotificationsRejected`, `InitialCapabilitiesRejected`, `NoChangeRejected` | `endpoints-admission-2`, `endpoints-admission-6`, `notifications-admission-6` |
| `RevocationPending` | `createEndpointPending`, `createNotificationPending`, `spawnBeginPending`, `spawnGrantPending`, `spawnCommitPending`, `commitRecheckCreate`, `commitRecheckGrantSource` | `StagingsAccepted`, `NoChangeRejected` | None |
| `TransferPending` | `createEndpointPending`, `createNotificationPending`, `spawnBeginPending`, `spawnGrantPending`, `spawnCommitPending` | `NoChangeRejected` | None |
| `NotOwnProcess` | `createEndpointNotOwnProcess`, `createNotificationNotOwnProcess`, `spawnBeginNotOwnProcess`, `spawnCommitNotOwnProcess` | `CreationRightsRejected`, `NoChangeRejected` | None |
| `ProcessNotAlive` | `createEndpointProcessNotAlive` | `EndpointsRejected`, `NoChangeRejected` | `endpoints-admission-2` |
| `Staged` | `spawnBeginStaged`, `cursorInFlight` | `StagingsRejected`, `NoChangeRejected` | None |
| `NotStaged` | `spawnSegmentNotStaged`, `spawnGrantNotStaged`, `spawnAbortNotStaged`, `spawnCommitNotStaged`, `cursorInFlight` | `StagingsRejected`, `NoChangeRejected` | None |
| `SlotTaken` | `spawnGrantSlotTaken` | `InitialCapabilitiesRejected`, `NoChangeRejected` | None |
| `SlotOccupied` | `createEndpointTargetSlot`, `createNotificationTargetSlot`, `spawnBeginTargetSlots`, `masksInShortTables`, `spawnCommitTargetSlots`, `commitRecheckSlots` | `EndpointsRejected`, `NotificationsRejected`, `StagingsAccepted`, `NoChangeRejected` | None |
| `GenerationExhausted` of a slot | `createEndpointTargetSlot`, `createNotificationTargetSlot`, `spawnBeginTargetSlots`, `spawnCommitTargetSlots` | `NoChangeRejected` | None |
| `QuotaExceeded` | `createEndpointQuotaExceeded`, `createNotificationQuotaExceeded`, `spawnBeginQuotaExceeded`, `spawnCommitQuotaExceeded`, `commitRecheckShares` | `NotificationsRejected`, `QuotasRejected`, `NoChangeRejected`, `IdentitiesRejected` | `endpoints-admission-3`, `notifications-admission-3` |
| `ImageShare` | `spawnCommitImageShare` | `QuotasRejected`, `NoChangeRejected` | `as-16` |
| `AdmissionRejected` of the scheduler | `spawnCommitClassAboveCreator` | `QuotasRejected` | None |
| `AdmissionRejected` of the budget ledger | `spawnCommitAmountBeyondHolding`, `bootRootAdmissionRejected` | `QuotasRejected`, `NoChangeRejected`, `RootBootsRejected` | None |
| `GrantsFull` | `spawnGrantGrantsFull` | `StagingsRejected`, `InitialCapabilitiesRejected`, `NoChangeRejected` | None |
| `PoolExhausted` | `createEndpointPoolExhausted`, `createNotificationPoolExhausted`, `spawnCommitPoolExhausted` | `NoChangeRejected`, `IdentitiesRejected` | None |
| `Exhausted` of the ASIDs | `spawnCommitAsids` | `QuotasRejected`, `NoChangeRejected` | None |
| `GenerationExhausted` of the ASIDs | `spawnCommitAsids` | `NoChangeRejected` | None |
| `OutOfPages` | `spawnCommitOutOfPages` | `ImagesRejected`, `NoChangeRejected` | `as-12` |
| `DepthExceeded` | `spawnGrantDepthExceeded`, `spawnCommitDepthExceeded` | `NoChangeRejected` | None |
| `InvalidState` | `acknowledgeInvalidState` | `NoChangeRejected` | None |
| `Bounds` | `spawnSegmentBounds` | `NoChangeRejected` | `as-16` |
| `Alignment` | `spawnSegmentAlignment` | `NoChangeRejected` | `as-16` |
| `Overflow` | `spawnSegmentOverflow` | `NoChangeRejected` | `as-16` |
| `Permissions` | `spawnSegmentPermissions` | `ImagesRejected`, `NoChangeRejected` | None |
| `Truncated` | `spawnSegmentTruncated` | `NoChangeRejected` | None |
| `Overlap` | `spawnSegmentOverlap` | `ImagesRejected`, `NoChangeRejected` | None |
| `Capacity` of a segment | `spawnSegmentCapacity` | `NoChangeRejected` | None |
| `Capacity` of a commit | `spawnCommitCapacity` | `StagingsRejected`, `ImagesRejected`, `NoChangeRejected` | None |
| `Entry`, no multiple of 4 | `spawnCommitEntryForm` | `ImagesRejected`, `NoChangeRejected` | None |
| `Entry`, in no RX segment | `spawnCommitEntryState` | `ImagesRejected`, `NoChangeRejected` | None |
| `PrivatePages` | `spawnSegmentPrivatePages`, `spawnCommitPrivatePages` | `NoChangeRejected` | None |
| `InjectedFault` of a test build; `RefusalChangesNothing` | `faultInjection` | `NoChangeRejected` | None |

| Field or result | Statements | Witnesses | Tests | Vectors |
| --- | --- | --- | --- | --- |
| The slot, the generation and the owner of a new object | `CreationCharged`; `CreateEndpointProjects`, `CreateNotificationProjects`, `SpawnCommitProjects`, `BootRootProjects` | The successes of the four entries that create | `CreationRightsAccepted`, `IdentitiesAccepted`, `RootBootsAccepted` | `endpoints-admission-1`, `-3` and `-4`, `notifications-admission-1`, `-3` and `-4` |
| Its first capability and the handle | `CreationCharged`; `PlansInOrder`, for a commit | The same; `acknowledgeOk` | `CreationRightsAccepted`, `EndpointsAccepted`, `NotificationsAccepted`, `StagingsAccepted` | `endpoints-admission-1` and `-6`, `notifications-admission-1` and `-6`, `cx-12` |
| The quota records of the caller, the child, the root and the kernel domain | `CreationCharged`, `SlotsExact` | `createAndBootUsageFields`, `commitUsageFields` | `QuotasAccepted`, `RootBootsAccepted` | `endpoints-admission-1` and `-3`, `notifications-admission-1` and `-3` |
| The bound thread of an endpoint | `EndpointAligned`; `WritesWithinKeys` for every other endpoint | `createEndpointOk` | `EndpointsAccepted`, `NoChangeAccepted` | `endpoints-admission-1`, `endpoints-lifetime-2` |
| The table of a child, and the other entries of every table | `ChildStartsWithGiven` | `masksFilled`, `spawnCommitOk` | `InitialCapabilitiesAccepted`, `InitialCapabilitiesRejected` | None |
| The capability counts of the objects, and the links between the entries of the tables | `CreateEndpointProjects`, `CreateNotificationProjects`, `SpawnCommitProjects`, `BootRootProjects`; `ChildStartsWithGiven` for the order of the copies of a source | `createEndpointOk`, `createNotificationOk`, `spawnCommitOk`, `bootRootOk` | `NoChangeAccepted`, `InitialCapabilitiesAccepted` | `endpoints-admission-1`, `notifications-admission-1`, for the counts |
| The links of the children | `ChildStartsWithGiven`, with their order; the statements of `State.ChildrenLinked`; `WritesWithinKeys` for the other entries | `spawnCommitOk` | `NoChangeAccepted` | None |
| The state of a new process, and whether its thread is ready | `ChildStartsWithGiven`, `CreationCharged` for the root; `WritesWithinKeys` for every other process and thread | `spawnCommitOk`, `bootRootOk` | `NoChangeAccepted`, `RootBootsAccepted` | None |
| The process of a new thread | The statements of `State.ThreadsPaired`; `ChildStartsWithGiven`; `WritesWithinKeys` for every other thread | `spawnCommitOk`, `bootRootOk` | `NoChangeAccepted` | None |
| The class, the ceiling and the holdings of a thread; the ledger and the dispatch | `SpawnCommitProjectsLedger`, `BootRootProjectsLedger`, `OthersProjectLedger` | `spawnCommitOk`, `commitUsageFields`, `bootRootOk` | `QuotasAccepted`, `RootBootsAccepted` | None |
| The ASID, the address space and the free frames | `CreationCharged`; `WritesWithinKeys` for the boot | `spawnCommitOk`, `commitUsageFields`, `bootRootOk` | `ImagesAccepted`, `NoChangeAccepted` | None: `as-12` reaches the refusal alone |
| The staging record and its cursor | `WritesWithinKeys`, `PlansInOrder` | The successes of the four staging operations, `cursorInFlight` | `StagingsAccepted`, `StagingsRejected` | None |
| The plans and the result | `PlansInOrder` | `commitPlansInOrder`, `bootPlansInOrder` | `ImagesAccepted`, `RootBootsAccepted` | None: the replay drops the plans of `cx-12` |
| The initial context of a thread | `PlansInOrder` | `acknowledgeOk` | `ImagesAccepted`, `RootBootsAccepted` | `cx-12` |

## Contract correspondence

The rows of the [entry table](contract.md#entry-points) and the Lean
definitions that state them, of `Krepi.Spec.Creation`:

| Entry | Lean |
| --- | --- |
| `creation::SPAWN_GRANTS`, `PROCESS_SLOT`, `THREAD_SLOT` | The constants of the same names |
| `creation::create_endpoint` | `State.createEndpoint` with `Core.createEndpointChecks` and `Core.createEndpoint` |
| `creation::create_notification` | `State.createNotification` with `Core.createNotificationChecks` and `Core.createNotification` |
| `creation::spawn_begin` with `creation::Staging` | `State.spawnBegin` with `State.spawnBeginChecks`; `Record` with `Staged`, `Request`, `Grant` and `Cursor` |
| `creation::spawn_segment` | `State.spawnSegment` with `segmentStep` of `Krepi.Spec.Loader` |
| `creation::spawn_grant` | `State.spawnGrant` with `State.spawnGrantChecks` |
| `creation::spawn_commit` with `creation::Step` | `State.spawnCommit` with `State.spawnCommitChecks`, `Core.makeChild` and `CommitArguments`; `Step` |
| `creation::spawn_abort` | `State.spawnAbort` |
| `creation::acknowledge` | `State.acknowledge` with `Record.next` |
| `creation::boot_root` | `State.bootRoot` with `State.bootRootChecks` and `Core.makeRoot` |

The sections of the contract:

| Contract | Lean |
| --- | --- |
| [Terms](contract.md#terms) | Creation right: `Core.lookupCreate` with `checkOwn`; shares: `Request.shares`; fixed slots: `PROCESS_SLOT`, `THREAD_SLOT`; grant: `Grant`; staging record and cursor: `Record`, `Staged`, `Cursor`; plan and step: `Plan`, `Step`; private pages: `PageSource`, `RootPlan.privatePages`, `privatePages` of the alignment; token: `TokenKey`, `Tokens` |
| [Entry points](contract.md#entry-points) | The table above; `EntryPoint`, `Call`, `State.apply` |
| [Extractability](contract.md#extractability) | None: it governs the module `creation` of the core. The reads across layers are `Core.isAlive` and `Core.threadAlive` |
| [Rights](contract.md#rights) | `Core.lookupCreate`, `Core.lookupThread`, `Core.lookupSource`, `checkOwn`; the rights of the new capabilities in `createObject`, `spawnCommit` and `bootRoot` of `FirstCaps`; the masks in `Core.checkRequest` and `Spawn.initial`; `CreationNeedsOwnRight`, `ChildStartsWithGiven`, `CommitRechecks` |
| [Endpoints](contract.md#endpoints) | `Core.createEndpointChecks`, `Core.createEndpoint`, `Core.createKeys`; `EndpointAligned`, `CreateEndpointProjects` |
| [Notifications](contract.md#notifications) | `Core.createNotificationChecks`, `Core.createNotification`, `Core.createKeys`; `CreateNotificationProjects`. The initial state is a value of the waits component |
| [Child processes](contract.md#child-processes), The staging record | `Record`, `Staged`, `Record.staging`, `State.recordAt`, `State.setRecord`; `State.StagingOfLive`, `State.GrantSlotsDistinct` |
| Staging, Segments, Abort | `Request.ofRegisters`, `fieldsOnly`, `imagePlan`, `State.spawnBeginChecks`; `State.spawnSegment`; `State.spawnAbort`; `State.PlanWithin` |
| The commit, Checks and Fixed by the checks | `State.spawnCommitChecks`, `Checked`; `CommitRechecks`; the premises that the plans need, `State.PlanWithin` and `State.CursorSettled` |
| The commit, Write and After the write-backs | `Core.makeChild` with `Core.requeue`, `Core.linkChild` and `Core.start`; `commitPlans`, `segmentPlans`, `pagePlans`, `stackPlans`; `State.acknowledge` with `Core.setContext` |
| The frame of a private page, The round trip of plans, One transition, Rollback | `PageSource`; `Record.plans`, `Record.next`, `State.acknowledge`; `PlansInOrder`; `RefusalChangesNothing`. That no other entry runs between two plans is the dispatch's |
| Image authority, W^X, Code, The child at its result | `imagePlan`; the accesses that `pagePlans` gives, with `PlansInOrder`; `ChildStartsWithGiven`. The maintenance of the caches is not in the specification |
| [Initial capabilities](contract.md#initial-capabilities) | `State.spawnGrantChecks`, `Spawn.initial`, `give`; `ChildStartsWithGiven`. The start information is a convention of EL0 |
| [Quotas and admission](contract.md#quotas-and-admission) | `Core.checkItem`, `Core.checkShares`, `Core.checkClasses`, `Core.checkAmounts`; `occupyObject`, `occupyPair`, `occupyRoot`; `CreationCharged`, `SlotsExact`, `SlotLimits`, `ReachableChargeCovered` and the statements of the alignment |
| [Capabilities of new objects](contract.md#capabilities-of-new-objects) | `FirstCaps.createObject`, `FirstCaps.spawnCommit`; `Core.handleAt`; `CreationCharged` with `FirstCapability`, `PlansInOrder` with `HandleTo`; the four projections to the layer of the first capabilities for the counts; `WritesWithinKeys` for the absence of a count or a pin in the bound thread |
| [The boot of the root](contract.md#the-boot-of-the-root) | `State.bootRootChecks`, `Core.makeRoot`, `State.bootRoot`, `RootPlan`, `RootMapping`, `RootPlan.plans`, `ROOT_STACK_TOP`; `BootRootProjects`, `BootRootProjectsLedger`, `CreationCharged`, `PlansInOrder`. What the boot wiring does between two plans, steps 4 and 6, is not in the specification |
| [Errors](contract.md#errors) | `Error`, `Error.name`, `Error.place`, `Error.first`, `both`; `ErrorsAsListed`, `RefusalChangesNothing`; the table below. The prototype's names have no definition |
| [Check and execute](contract.md#check-and-execute) | `Key`, `Core.createKeys`, `State.commitKeys` with `Core.grantKeys`, `State.bootKeys`, `Core.SameOutside`, `State.SameOutside`; `WritesWithinKeys`, `RefusalChangesNothing` |
| [Work bounds](contract.md#work-bounds) | The bounds of the write sets in `WritesWithinKeys`, of the grants and segments in `State.WellFormed`, and of the plans, the list whose length `PlansInOrder` gives. The numbers of steps of the code are not stated |
| [Determinism](contract.md#determinism) | Every definition is a function of the state and the arguments; `Core.choosePool`, `Core.chooseAsid`; `Core.linkChild` for the order of the children, which `ChildStartsWithGiven` states. The order of a run queue and the frames are not in the state |
| [State fields](contract.md#state-fields) | The table below; `Tokens` |
| [Testing obligations](contract.md#testing-obligations) | The replay of the vectors through `Krepi.SpecTests.Creation.Replay`; the host tests and the QEMU tests are those of the implementation |
| [Open obligations](contract.md#open-obligations) | None is stated as closed here: `Core`, `Boot` and the readings above say what each leaves open |
| [Legacy test vectors](contract.md#legacy-test-vectors), with the vectors of other pages | The vector file, its [notation](#vector-notation) and its [disposition](#vector-disposition); `Krepi.SpecTests.Creation.Builder` for the fixture |
| [Current deviations](contract.md#current-deviations), [References](contract.md#references) | None: they compare the contract with the prototype and name its sources |

The rows of the error table, with the constructor of `Error` that each is, its
place, and the check that gives it:

| Error of the contract | `Error` | Place | Given by |
| --- | --- | ---: | --- |
| `RootSlots` | `rootSlots` | 0 | `State.bootRootChecks` |
| `ReservedBits` | `reservedBits` | 2 | `fieldsOnly` in `State.spawnBeginChecks` |
| `InvalidSlot` of the capabilities component | `invalidSlot` | 2 | `Core.checkSlot`, also in `Core.checkRequest` and `State.spawnGrantChecks` |
| `SameSlot` | `sameSlot` | 2 | `Core.checkRequest` |
| `InvalidRights` of the capabilities component | `invalidRights` | 2 | `Core.checkRequest`, `State.spawnGrantChecks` |
| `InvalidClass` | `invalidClass` | 2 | `classAndCeiling` in `State.spawnCommitChecks` |
| `InvalidConfiguration` of the budget-ledger component | `invalidConfiguration` | 2 | `BudgetLedger.amountsValid` in `State.spawnCommitChecks` |
| `InvalidHandle`, `NoCapability`, `StaleHandle`, `WrongType` of the capabilities component | `invalidHandle`, `noCapability`, `staleHandle`, `wrongType` | 3 | `Core.lookupCreate`, `Core.lookupThread`, `Core.lookupSource`, the last without `WrongType` |
| `StaleReference` of the objects component | `staleReference` | 3 | The same lookups |
| `NoImage` | `noImage` | 3 | `imagePlan` |
| `PermissionDenied` of the capabilities component | `permissionDenied` | 4 | The three lookups |
| `RevocationPending`, `TransferPending` of the capabilities component | `revocationPending`, `transferPending` | 6 | The three lookups |
| `NotOwnProcess` | `notOwnProcess` | 6 | `checkOwn` |
| `ProcessNotAlive` | `processNotAlive` | 6 | `Core.checkThreadAlive` |
| `Staged` | `staged` | 6 | `State.spawnBeginChecks` |
| `NotStaged` | `notStaged` | 6 | `Record.staging` in `State.spawnSegment`, `State.spawnGrantChecks`, `State.spawnCommitChecks` and `State.spawnAbort` |
| `SlotTaken` | `slotTaken` | 6 | `State.spawnGrantChecks` |
| `SlotOccupied`, `GenerationExhausted` of the capabilities component | `slotOccupied`, `slotGenerationExhausted` | 6 | `Core.checkTarget`, `Core.checkTargets` |
| `QuotaExceeded` of the objects component | `quotaExceeded`; for `boot_root`, in the carrier `capability` | 7; 9 for the carrier | `Core.checkItem`, `Core.checkShares`; `Core.makeRoot` |
| `ImageShare` | `imageShare` | 7 | `State.spawnCommitChecks` |
| `AdmissionRejected` of the scheduler | `classRejected` | 7 | `Core.checkClasses` |
| `AdmissionRejected` of the budget-ledger component | `amountRejected` | 7 | `Core.checkAmounts`, `State.bootRootChecks` |
| `GrantsFull` | `grantsFull` | 7 | `State.spawnGrantChecks` |
| `PoolExhausted` of the objects component | `poolExhausted`; for `boot_root`, in the carrier `capability` | 8; 9 for the carrier | `Core.choosePool`; `Core.makeRoot` |
| `Exhausted`, `GenerationExhausted` of the address-space component | `asidsExhausted`, `asidGenerationExhausted` | 8 | `Core.chooseAsid` |
| `OutOfPages` of the VM component | `outOfPages` | 8 | `Core.checkFrames` |
| `DepthExceeded` of the capabilities component | `depthExceeded` | 8 | `Core.checkDepth` |
| `InvalidState` | `invalidState` | 6 | `State.acknowledge` |
| `loader::validate` for a segment: `Bounds`, `Alignment`, `Overflow`, `Permissions`; `Truncated`, `Overlap`; `Capacity`, `PrivatePages` | `bounds`, `alignment`, `overflow`, `permissions`; `truncated`, `overlap`; `segmentsFull`, `privatePages` | 2; 6; 7 | `State.spawnSegment` with `Error.ofSegment` |
| `loader::validate` for a commit: `Entry`; `Capacity`, `Entry`; `PrivatePages` | `entryAlignment`; `noSegment`, `entrySegment`; `privatePages` | 2; 6; 7 | `State.spawnCommitChecks` with `Error.ofCommit` and `raise` |

The [state fields](contract.md#state-fields):

| Field of the contract | Lean | Token |
| --- | --- | --- |
| The staging record of each process, with the cursor | `State.records`, one `Record` for each process slot; `State.recordAt`, `State.setRecord` | None here: it is per-process, and its owner alone reads and writes it |
| The chain of the children of each process | `Core.links`, one `Links` for each process slot; `Core.linkChild`; `State.ChildrenLinked` | `TokenKey.process` of the creator, the child and the former last child: `Core.commitTokens` in `State.spawnCommitUnder` |
| The process of each thread | `Core.processOf`; `Core.start`, `Core.threadOf`; `State.ThreadsPaired` | `TokenKey.threads`, in `State.spawnCommitUnder` and `State.bootRootUnder`; a read takes none |

## Requirement correspondence

Each requirement, with one row for each of its sentences and for each part of
its criterion: what governs it, by the invariants, the properties and the
alignment; the witnesses, the specification tests and the vectors that give an
instance; and what this specification leaves, with who carries it. A
requirement of the behaviour of the whole system is met only with what the last
column names. The carriers are these:

- **The composition**: the proof of object lifetimes, waits and sequential
  composition, by release 0.2, which carries the [open
  obligations](contract.md#open-obligations) of the component.
- **The refinement**: the proof of the code of the module `creation` against
  this specification (planned).
- **The lifecycle specification** and **the VM specification**: those of
  the [lifecycle](../lifecycle/specification.md) and
  [VM](../../memory/vm/specification.md) components.
- **The host tests** and **the QEMU tests**: those of the [testing
  obligations](contract.md#testing-obligations): the host tests of the boot
  of the root, with the module, and the others with the operations.
- **The boot on QEMU virt** and **the run on the Pi 5**: the boot of the root
  by the boot wiring, in the test image `root-boot`, and its run on the 8 GB
  board (planned).

"The successes" are the witnesses `<entry>Ok` of the entries that a sentence
names, and "the orders" their witnesses `<entry>Order`.

### CREA-R01

[CREA-R01](requirements.md#crea-r01), the creation right:

| Sentence | Governed by | Witnesses | Tests | Vectors | Carried elsewhere |
| --- | --- | --- | --- | --- | --- |
| 1. A process creates only through a capability to its own process with CREATE, and owns and pays for what it creates | `CreationNeedsOwnRight`, `CreationCharged` with `ObjectCharged` | `createEndpointOk`, `createNotificationOk`, `spawnCommitOk` | `CreationRightsAccepted` | `endpoints-admission-1`, `notifications-admission-1` | That no other entry of the kernel creates an object: the composition |
| 2. CREATE on another process is `NotOwnProcess`, a capability without CREATE `PermissionDenied`, and each changes nothing | `CreationNeedsOwnRight`, `ErrorsAsListed`, `RefusalChangesNothing` | The four `...NotOwnProcess` and the four `...PermissionDenied` of the entries that take `create` | `CreationRightsRejected` | `endpoints-admission-2` | - |
| 3. A child starts with CREATE on itself exactly when its mask has it, and otherwise gets it through no operation of release 0.1 | `ChildStartsWithGiven`, for the start | `masksFilled` | `CreationRightsAccepted`, `CreationRightsRejected`, `InitialCapabilitiesAccepted` | None | That no later sequence of operations gives it: the composition |
| 4. The creator withdraws it by a revocation of the capability from which it was derived | `ChildStartsWithGiven`, by which the capability of the child is a descendant of the creator's | None | `CreationRightsRejected` | None | The step of the revocation: the [capabilities specification](../capabilities/specification.md#revoke). That no creation succeeds after it, for every sequence: the composition |
| 5. Criterion: a creation through the own capability succeeds and records the caller as the owner | `CommitRechecks`, `ErrorsAsListed`, `CreationCharged` | The successes | `CreationRightsAccepted` | `endpoints-admission-1`, `notifications-admission-1` | - |
| 6. Criterion: the two refusals, which change nothing | `ErrorsAsListed`, `RefusalChangesNothing` | As sentence 2 | `CreationRightsRejected` | `endpoints-admission-2` | - |
| 7. Criterion: a child without CREATE cannot create, and one with it creates within its shares until the revocation | `ChildStartsWithGiven`, `CreationNeedsOwnRight`, `CreationCharged` | `masksFilled` | `CreationRightsAccepted`, `CreationRightsRejected` | None | For every sequence of operations: the composition |

### CREA-R02

[CREA-R02](requirements.md#crea-r02), endpoints:

| Sentence | Governed by | Witnesses | Tests | Vectors | Carried elsewhere |
| --- | --- | --- | --- | --- | --- |
| 1. `create_endpoint` binds a thread that the caller names with CONTROL, also of another process, and puts the first capability, with its four rights, into the named slot | `CreationNeedsOwnRight`, `CreationCharged` with `FirstCapability`, `EndpointAligned` | `createEndpointOk` | `EndpointsAccepted` | `endpoints-admission-1`, `endpoints-lifetime-1` | - |
| 2. A thread whose process is not alive is `ProcessNotAlive`, and one that has been reaped `StaleReference` at the lookup | `ErrorsAsListed` | `createEndpointProcessNotAlive`, `createEndpointStaleReference` | `EndpointsRejected` | `endpoints-admission-2` | That `Core.alive` is the state of the process: the lifecycle specification |
| 3. The creation writes nothing into the bound thread, so the endpoint holds back no reclamation, and it is released at its last capability or with its owner | `WritesWithinKeys`, whose four items are none of the thread or its process, but for that of the caller; `CreateEndpointProjects` | `createEndpointOk` | `EndpointsAccepted`, `NoChangeAccepted` | `endpoints-admission-3`, `endpoints-lifetime-1` | The release at the last capability: `close` of the [capabilities specification](../capabilities/specification.md#close). The reclamation of the thread while the endpoint lives, and the release with the owner: the lifecycle specification and the composition |
| 4. Criterion: a thread capability with CONTROL alone is enough | `ErrorsAsListed` | `createEndpointOk` | `EndpointsAccepted` | None | - |
| 5. Criterion: OBSERVE alone, and a process that has left Alive, are refused and change nothing | `ErrorsAsListed`, `RefusalChangesNothing` | `createEndpointPermissionDenied`, `createEndpointProcessNotAlive` | `EndpointsRejected`, `NoChangeRejected` | `endpoints-admission-2` | - |
| 6. Criterion: the bound thread and its process are reaped while the endpoint lives | None: the reap is no transition of this component | None | `EndpointsAccepted`, one case with a reap that the test makes | None | The statement for every state: the lifecycle specification |
| 7. Criterion: the frozen vectors of endpoints | None: they are cases | None | None | The seven `endpoints-...` of the [disposition](#vector-disposition) | The cases of `endpoints-lifetime-2` that need the reap: the lifecycle specification |

### CREA-R03

[CREA-R03](requirements.md#crea-r03), notifications:

| Sentence | Governed by | Witnesses | Tests | Vectors | Carried elsewhere |
| --- | --- | --- | --- | --- | --- |
| 1. `create_notification` gives a notification with the word 0, no waiter and no recipient, and its first capability, with its four rights, in the named slot | `CreationCharged` with `FirstCapability`, `CreateNotificationProjects` | `createNotificationOk` | `NotificationsAccepted` | `notifications-admission-1` | The word and the queues, which are not in the state: the [waits specification](../../ipc-waits/waits/specification.md#state), and for every state the composition |
| 2. The state of no other process is a check, and the notification is released at its last capability or with its owner | `ErrorsAsListed`, whose table has no such row | `createNotificationOk` | `NotificationsAccepted` | `notifications-admission-2`, `notifications-lifetime-1` | The release at the last capability: `close` of the capabilities specification; with the owner: the lifecycle specification and the composition |
| 3. Criterion: the word is 0 and the queues are empty | None: as sentence 1 | None | None | `notifications-admission-1` | As sentence 1 |
| 4. Criterion: a creation after another process has left Alive succeeds | `ErrorsAsListed` | `createNotificationOk` | `NotificationsAccepted` | `notifications-admission-2` | - |
| 5. Criterion: the frozen vectors of notifications | None: they are cases | None | `NotificationsRejected`, the limit and the refusals | The seven `notifications-...` of the disposition | The cases of `notifications-lifetime-2` that need the reap: the lifecycle specification |

### CREA-R04

[CREA-R04](requirements.md#crea-r04), the staged creation of a child:

| Sentence | Governed by | Witnesses | Tests | Vectors | Carried elsewhere |
| --- | --- | --- | --- | --- | --- |
| 1. The sequence of `spawn_begin`, one to `image_segments` segments, at most four grants and `spawn_commit`, with `spawn_abort`, all in registers | `ErrorsAsListed`, `CommitRechecks`, `State.WellFormed` and `State.PlanWithin` for the bounds | The successes | `StagingsAccepted` | None | Which register holds which argument: the ABI inventory |
| 2. At most one creation is staged for a process, and it holds no slot, page or ASID | The type of `State.records`; `WritesWithinKeys`, `OthersProject`, `OthersProjectLedger`, `State.StagingOfLive` | `spawnBeginStaged` | `StagingsRejected` | None | - |
| 3. The commit makes again the checks whose outcome can have changed, and creates the child and its thread, admitted and alive, in one transition, of which no other entry sees a part | `CommitRechecks`; `SpawnCommitProjects`, `SpawnCommitProjectsLedger`; `ChildStartsWithGiven`, `State.ThreadsPaired`, `State.ChildrenLinked` | The four `commitRecheck...` | `StagingsAccepted`, `StagingsRejected` | None | That the two write sets of the code make one step: the refinement |
| 4. Criterion: a second `spawn_begin` is `Staged`, and every other call without a staging `NotStaged` | `ErrorsAsListed` | `spawnBeginStaged` and the four `...NotStaged` | `StagingsRejected` | None | - |
| 5. Criterion: a commit is refused, and keeps the staging, while a revocation is pending or after it, and after the shares or a slot have been used | `CommitRechecks`, `ErrorsAsListed`, `RefusalChangesNothing` | `spawnCommitPending`, `spawnCommitTargetSlots`, `spawnCommitQuotaExceeded`, the four `commitRecheck...` | `StagingsAccepted`, `StagingsRejected`, `QuotasRejected` | None | - |
| 6. Criterion: the same staging commits once the cause is gone, except with a grant whose source is gone | `CommitRechecks`, an equivalence on the state of the commit alone | The four `commitRecheck...` | `StagingsAccepted`, `StagingsRejected` | None | - |

### CREA-R05

[CREA-R05](requirements.md#crea-r05), the image of a child:

| Sentence | Governed by | Witnesses | Tests | Vectors | Carried elsewhere |
| --- | --- | --- | --- | --- | --- |
| 1. The commit maps the segments of the named image with their access and kind of page, and the stack above its guard, and the thread starts at the entry in an RX segment | `PlansInOrder` for the plans and the context, `State.PlanWithin`, `ErrorsAsListed` | `commitPlansInOrder`, `spawnBeginNoImage` | `ImagesAccepted`, `ImagesRejected` | `as-16`, `cx-12` | That the plans, once executed, give these mappings, the bytes of the frames and the zero beyond them, and that the context is the one with which the thread enters EL0: the composition, with the VM specification |
| 2. No page of a child is writable and executable | `PlansInOrder`: a page of the bundle is mapped for reading, or for reading and execution, and a private page for writing | `commitPlansInOrder` | `ImagesAccepted`, `ImagesRejected` | None | On the page tables: the composition |
| 3. Criterion: a refused segment is no part of the plan, and an image without an accepted segment creates no child | `RefusalChangesNothing`, `ErrorsAsListed`, `State.PlanWithin` | `spawnSegmentPermissions`, `spawnCommitCapacity` | `ImagesAccepted`, `ImagesRejected` | `as-16` | - |
| 4. Criterion: every page holds its bytes with its kind, the stack reads 0, and the child runs its entry on QEMU virt | `PlansInOrder`, for the plans | `commitPlansInOrder` | `ImagesAccepted`, for the plans | None | The bytes, the stack and the run: the host tests and the QEMU tests |

### CREA-R06

[CREA-R06](requirements.md#crea-r06), the initial capabilities:

| Sentence | Governed by | Witnesses | Tests | Vectors | Carried elsewhere |
| --- | --- | --- | --- | --- | --- |
| 1. A child starts with the capabilities of its masks and its grants, with their rights, badges and distinct slots, and no others | `ChildStartsWithGiven`, `State.GrantSlotsDistinct` | `masksFilled`, `spawnCommitOk` | `InitialCapabilitiesAccepted`, `InitialCapabilitiesRejected` | None | - |
| 2. Each is a descendant of the creator's capability that it came from, and a revocation of that or of an ancestor withdraws it | `ChildStartsWithGiven` with `Copied`: the path and the children of the source | `spawnCommitOk` | `InitialCapabilitiesAccepted` | None | The revocation: the capabilities specification; for every sequence of operations: the composition |
| 3. The kernel chooses no slot and returns no slot of the child | `ChildStartsWithGiven`, whose slots are those of the staging; `PlansInOrder`, whose result is two handles of the creator's table | `spawnCommitOk`, `acknowledgeOk` | `InitialCapabilitiesRejected`, `StagingsAccepted` | None | - |
| 4. Criterion: for each mask, exactly the requested rights or an empty slot | `ChildStartsWithGiven` | `masksFilled` | `InitialCapabilitiesAccepted`, all masks | None | - |
| 5. Criterion: four grants arrive with rights and badges, and a fifth is `GrantsFull` | `ChildStartsWithGiven`, `ErrorsAsListed` | `spawnCommitOk`, `spawnGrantGrantsFull` | `InitialCapabilitiesAccepted`, `InitialCapabilitiesRejected` | None | - |
| 6. Criterion: a revocation of each source removes the capability of the child | `ChildStartsWithGiven`, for the descent | None | `InitialCapabilitiesAccepted`, `CreationRightsRejected`, one source each | None | For every source and state: the composition |
| 7. Criterion: the child obtains its start information by calls on a granted endpoint | None: a convention of EL0 | None | None | None | The QEMU tests |

### CREA-R07

[CREA-R07](requirements.md#crea-r07), quotas and admission:

| Sentence | Governed by | Witnesses | Tests | Vectors | Carried elsewhere |
| --- | --- | --- | --- | --- | --- |
| 1. The caller's quota is checked before the shared capacity and before the first write | `ErrorsAsListed`, `RefusalChangesNothing` | The orders | `QuotasRejected`, `NotificationsRejected` | `endpoints-admission-3`, `notifications-admission-3` | That the code checks before it writes: the refinement |
| 2. An endpoint and a notification are charged to the caller; a child to its creator, with the split of the five shares and the charge of its private pages within its own | `CreationCharged`, `SpawnCommitProjects`, `SlotsExact`, `SlotLimits`, `ReachableChargeCovered` | `createAndBootUsageFields`, `commitUsageFields` | `QuotasAccepted` | `endpoints-admission-1`, `notifications-admission-1` | - |
| 3. The thread is admitted with the class, the ceiling and the amounts of its commit, from the creator's holdings, at the tail of the queue of its class | `SpawnCommitProjectsLedger`, `ErrorsAsListed` | `commitUsageFields`, `spawnCommitClassAboveCreator`, `spawnCommitAmountBeyondHolding` | `QuotasAccepted`, `QuotasRejected` | None | The tail of the queue: the composition, since the scheduler has no specification in release 0.1 |
| 4. The errors beyond a limit and beyond the shared capacity, in the order of the contract | `ErrorsAsListed` | `spawnCommitQuotaExceeded`, `spawnCommitPrivatePages`, `spawnCommitImageShare`, `spawnCommitPoolExhausted`, `spawnCommitAsids`, `spawnCommitOutOfPages`, `spawnSegmentPrivatePages` | `QuotasRejected`, `NoChangeRejected`, `ImagesRejected` | `as-12`, `as-16` | - |
| 5. Criterion: creations at each limit succeed and one beyond each is refused | `ErrorsAsListed`, `CommitRechecks` | `spawnBeginOk`, `createEndpointQuotaExceeded`, `createNotificationQuotaExceeded`, `spawnBeginQuotaExceeded` | `QuotasAccepted`, `QuotasRejected`, `NotificationsRejected` | `endpoints-admission-3`, `notifications-admission-3`, `as-12` | - |
| 6. Criterion: a creation that breaks two limits gets the error of the earlier | `ErrorsAsListed` | The orders | `QuotasRejected` | None | - |
| 7. Criterion: the limits and usages hold against an independent model over a tree of processes | `CreationCharged`, the projections to the objects component | `createAndBootUsageFields`, `commitUsageFields` | `QuotasAccepted` | None | The tree and the model: the host tests |
| 8. Criterion: the frozen vectors of capacity | None: they are cases | None | None | `endpoints-admission-3`, `notifications-admission-3`, `as-12` | - |

### CREA-R08

[CREA-R08](requirements.md#crea-r08), no change on failure:

| Sentence | Governed by | Witnesses | Tests | Vectors | Carried elsewhere |
| --- | --- | --- | --- | --- | --- |
| 1. Every check comes before the first write; a refused creation, a fault in the write phase and a refused call of a child leave every field as it was, take nothing and give no plan | The type of a result, `RefusalChangesNothing`, `ErrorsAsListed` | `faultInjection` | `NoChangeAccepted`, `NoChangeRejected` | `endpoints-admission-2`, `endpoints-admission-3`, `as-12`, `as-16` | That the code checks before it writes: the refinement. The tables and the frames: the composition |
| 2. Outside a fault, a commit that has passed its checks cannot fail, and neither can its mappings and copies | `CommitRechecks`, an equivalence; `PlansInOrder` | `commitPlansInOrder` | `NoChangeAccepted`, `StagingsAccepted` | None | That no mapping and no copy fails when it is executed: the composition |
| 3. Criterion: for each error, the call leaves every field unchanged | `RefusalChangesNothing`, `ErrorsAsListed` | The witnesses of the errors | `NoChangeRejected`, `StagingsRejected` | `endpoints-admission-2`, `endpoints-admission-3` | - |
| 4. Criterion: of two consecutive checks that one call breaks, the earlier decides | `ErrorsAsListed` | The orders, `spawnCommitOrderToRights` and `spawnCommitOrderFromState` for the commit | `EndpointsRejected`, `QuotasRejected`, `IdentitiesRejected` | `endpoints-admission-3`, `notifications-admission-3` | - |
| 5. Criterion: a creation of each kind that meets each fault-injection point leaves the state from before it | `RefusalChangesNothing`, for one point of each entry | `faultInjection` | `NoChangeRejected` | None | Each point of the write phase: the host tests |
| 6. Criterion: the frozen vectors of refusals | None: they are cases | None | None | `endpoints-admission-2`, `endpoints-admission-3`, `notifications-admission-3`, `as-12`, `as-16` | - |

### CREA-R09

[CREA-R09](requirements.md#crea-r09), the identities of new objects:

| Sentence | Governed by | Witnesses | Tests | Vectors | Carried elsewhere |
| --- | --- | --- | --- | --- | --- |
| 1. A new object takes the lowest free slot of its range at the generation of that slot, never one whose generation is exhausted; its first capability goes to the named slot, and the result is handles of the caller's own table | The four projections to the objects component, whose steps choose the slot; `CreationCharged` with `FirstCapability`; `PlansInOrder` with `HandleTo` | The successes | `IdentitiesAccepted`, `StagingsAccepted`, `RootBootsAccepted` | `endpoints-admission-3` and `-4`, `notifications-admission-3` and `-4` | The choice and the retirement of a slot: the [objects specification](../objects/specification.md#table) |
| 2. An endpoint or a notification whose last capability is deleted is released: its slot is free at the next generation, or retired after the last | `OrdinaryOnly`, by which every charge that a release credits is ordinary | None | `IdentitiesAccepted` | `endpoints-admission-3` and `-4`, `endpoints-lifetime-1`, `notifications-admission-3` and `-4`, `notifications-lifetime-1` | The release: `close` of the capabilities specification |
| 3. Criterion: the frozen vectors of slot reuse and of exhausted generations | None: they are cases | None | `IdentitiesAccepted`, `IdentitiesRejected` | `endpoints-admission-3` and `-4`, `notifications-admission-3` and `-4` | - |
| 4. Criterion: a handle of a released object goes stale | None: no entry of this component releases an object | None | `IdentitiesRejected` | `endpoints-admission-3`, `endpoints-lifetime-1`, `notifications-admission-3`, `notifications-lifetime-1` | The lookup: the [capabilities specification](../capabilities/specification.md#lookup) |
| 5. Criterion: three rounds of creations and deletions leave the counts and the usages as at the start | None: a run over two components | None | `IdentitiesAccepted`, `IdentitiesRejected` | None | For every number of rounds: the composition |

### CREA-R10

[CREA-R10](requirements.md#crea-r10), the boot of the root:

| Sentence | Governed by | Witnesses | Tests | Vectors | Carried elsewhere |
| --- | --- | --- | --- | --- | --- |
| 1. The boot creates the pair of the root once, in the control class of the kernel domain, with its limits, its two capabilities, the charge of its private pages and its admission in control, and maps its image, its stack, the boot information and the boot bundle | `CreationCharged`, `BootRootProjects`, `BootRootProjectsLedger`, `PlansInOrder`, `ErrorsAsListed` | `bootRootOk`, `createAndBootUsageFields`, `bootPlansInOrder`, `bootRootAdmissionRejected` | `RootBootsAccepted`, `RootBootsRejected` | `cx-12` | The contents of the boot information and of the bundle: the boot on QEMU virt. The mappings after the plans: the composition |
| 2. A table with fewer slots than the fixed slots of the root, or a limit of private pages below those that the root is charged, stops the boot | `ErrorsAsListed`; for the limit, `BootRootProjects`, by which a boot that succeeds is within it | `bootRootRootSlots` | `RootBootsRejected` | None | The fixed slot of the capability to the device directory: the device-authority rules (planned) |
| 3. Criterion: the record of the kernel domain, the limits and usages of the root, its capabilities `0@1` and `1@1`, `RootSlots` for a record of one slot, and `AdmissionRejected` for a second boot | `CreationCharged`, `BootRootProjects`, `ErrorsAsListed` | `bootRootOk`, `createAndBootUsageFields`, `bootRootRootSlots`, `bootRootAdmissionRejected` | `RootBootsAccepted`, `RootBootsRejected` | None | - |
| 4. Criterion: the root runs on QEMU virt and on the 8 GB Pi 5 | None: it is a run | None | None | None | The boot on QEMU virt, and the run on the Pi 5 |

## Dependencies

- `Basic` imports the `Basic` modules of the capabilities and budget-ledger
  specifications, and `FirstCaps` the composed layer of the capabilities
  specification, `Krepi.Spec.Capabilities.Composed`, with that of the objects
  specification below it. `Core` adds the composed layer of the budget-ledger
  specification and the initial context of the context specification, `Checks`
  the lookups and the derivation of the capabilities specification, `Staging`
  `Krepi.Spec.Loader.Validate`, and `Commit` the ledger. None of them is
  changed, and no module of the specification imports that of the IPC, waits or
  page-tables components.
- The properties import the invariants of the objects, capabilities,
  budget-ledger and loading components and the rules of the last. `AlignIpc`
  alone imports the specification of the IPC component,
  `Krepi.Spec.Ipc.Receive`, and the replay that, one module of the waits
  specification and the builder of the tests of the lifecycle component,
  which composes the state on which the kill and the reap of P run. The
  specification tests take the builders of the tests of the
  objects and capabilities components.
- The capabilities specification states an inequality, that a process uses at
  least as many capability slots as its table has filled entries, since a
  creation there charges the first capabilities without filling an entry. The
  lower layer here states the equality, on its own reachable states.
- The [lifecycle specification](../lifecycle/specification.md) states the
  reap, the state of a process and the chain of its children on a state of
  its own, and aligns its `init` and `is_alive` with the fields of this
  one; that its reap makes the same change on this state is to be stated
  with the composition, by release 0.2. The [VM
  specification](../../memory/vm/specification.md) states the page pool, with
  the frames that the commit takes, and the configuration that gives the limit
  of committed pages of the root. The composition of the entries with the
  scheduler, the address spaces and the dispatch belongs to the proof of
  object lifetimes, waits and sequential composition, by release 0.2.
- The numbers of the operations, their registers and the values of the classes
  come from the ABI inventory, which holds each operation, and the entries of
  the directory from the [boot
  bundle](../../memory/address-space/contract.md#boot-bundle-directory).
- The vectors come from the prototype tree at the commit of the contract's
  [legacy test vectors](contract.md#legacy-test-vectors).
