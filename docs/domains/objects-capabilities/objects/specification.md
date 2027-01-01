---
specifications:
  - Krepi.Spec.Objects.Basic
  - Krepi.Spec.Objects.Capacities
  - Krepi.Spec.Objects.Table
  - Krepi.Spec.Objects.Quota
  - Krepi.Spec.Objects.WriteSet
  - Krepi.Spec.Objects.Tokens
  - Krepi.Spec.Objects.Kernel
  - Krepi.Spec.Objects.Witnesses
---

# Objects specification

The Lean specification of the `objects` component, written from its
[requirements](requirements.md) and [contract](contract.md) and never from an
implementation. It is an executable model: every entry is a computable
definition whose body is public (`@[expose]`), none is `noncomputable` or
chooses with `Classical.choice`, and every loop is a fold or a search over a
list whose length the contract bounds. The modules lie below
[`verification/Krepi/Spec/Objects/`](../../../../verification/Krepi/Spec/Objects/)
and import Lean core and the earlier modules of the component alone. The
[proof path](proof.md) gives the proof of the code against this
specification, the formal target `objects`.

This page describes the modules of the state machine: the kinds, pools,
errors and quota items; the capacity record with its checks and the storage
carved at boot; the object table with resolution and choice; the quota
records; the write sets with the entries that change their copies; the
shared fields of the [state fields](contract.md#state-fields) as
transactions that hold a token; and the composed layer, the entries of the
kernel that [Conservation](contract.md#metadata-quotas) names, on which the
conservation of usages and limits is stated. The 19 functions of the
[entry table](contract.md#entry-points) are stated in the first five
modules. The invariants and the properties are stated in
[`verification/Krepi/SpecProperties/Objects/`](../../../../verification/Krepi/SpecProperties/Objects/),
`Invariants` and `Properties`, and the specification tests in `Stp` below
[`verification/Krepi/SpecTests/Objects/`](../../../../verification/Krepi/SpecTests/Objects/),
all on the statement side. Each proposition that a theorem is to prove is a
definition there, registered in
[`verification/statements.json`](../../../../verification/statements.json)
with its theorem below
[`verification/Krepi/Proofs/Objects/`](../../../../verification/Krepi/Proofs/Objects/),
which proves it
([statements and proofs](../../../formal-verification.md#statements-and-proofs)).
The witnesses that the specification is not vacuous are proved in
`Witnesses` and, for the composed layer, at the end of `Kernel`
([Witnesses](#witnesses)).
[`Krepi.SpecTests.Objects.Replay`](../../../../verification/Krepi/SpecTests/Objects/Replay.lean)
replays the cases of the
[vector file](../../../../verification/vectors/objects-capabilities/objects.vectors)
through the specification ([vector notation](#vector-notation)).

## Widths and quantifiers

The state of the component is an object table, the quota records that it
holds and the write-set buffer of the executing CPU. An entry that writes
returns, on success, the value that it changes, and a failure returns one
error and nothing else, since a result is an `Except ObjectError α`: a
refused call changes no slot, count, record or buffer, and no counter of
failures exists. The modification set of each entry:

| Entry | Writes |
| --- | --- |
| `ObjectTable.new` | The table, built: every slot of the five carved pools free at generation 1, their counts, the slot of the device directory allocated at generation 1 for the kernel domain, and the record of the kernel domain at 0 |
| `ObjectTable.occupy`, `ObjectTable.release` | The copies of the slot and of the counts of its pool in the buffer; for a process slot, the record in that copy |
| `QuotaRecord.charge`, `credit`, `startRoot` | One record, a copy of the caller |
| `QuotaRecord.split`, `merge` | Two records |
| `WriteSet.stage` | The buffer: one new key with the copy of its item |
| `WriteSet.commit` | The table, with every copy of the buffer written back, and the audit counters of the committing CPU; the buffer is empty afterwards |
| `WriteSet.discard` | The buffer, emptied |
| `validateCapacities`, `Capacities.allocations`, `Capacities.rootLimits`, `ObjectTable.resolve`, `choose`, `counts`, `QuotaRecord.check`, `usage` | Nothing |
| The transitions of `Kernel.lean` | The table, the audit counters and the abstract counts, through one write set each, and for the boot of the root whether the root has booted and its starting limits ([Kernel](#kernel)) |

Each entry is stated for all of its inputs at their machine widths:

| Value | Lean type | Range |
| --- | --- | --- |
| A pool number, a generation | `UInt64` | $[0, 2^{64})$ |
| A slot number | `UInt32` | $[0, 2^{32})$ |
| A reference | `ObjectRef`: pool number, slot number, generation | Every value, also one of a pool of no slot, of the largest slot number or of generation 0 |
| The bytes of a capacity record | `List UInt8` | Every list, also one shorter than 48 bytes |
| A field of the record | `UInt32` | $[0, 2^{32})$ |
| The free pages, the pages of one table pool, the number of CPUs, the pages for other holders | `UInt64` | $[0, 2^{64})$ |
| The sizes of the items and of a page | `Sizes`, nine `Nat` | Every value |
| The owner identities | `OwnerIds`, eight `UInt64` | Every value; the statements that need them take `OwnerIds.Valid`, nonzero and distinct |
| A limit, an ordinary or a control usage | `UInt64` | $[0, 2^{64})$ |
| A count of `n` of `check`, `charge`, `credit` and a share | `UInt64` | $[0, 2^{64})$ |
| An object table | `ObjectTable` | Every value, also one that no entry built |
| The counts of a pool | `Counts`, three `Nat` | Every value |
| A buffer | `WriteSet`, a list of keys with copies | Every list, also one of more than $W$ items or with a key twice |
| The audit counters | `Audit`, two `UInt64` for each pool | $[0, 2^{64})$; they wrap after $2^{64} - 1$ increases |
| An abstract count of the composed layer | `Nat` | Every natural number |

Inside a definition arithmetic is on `Nat`, which does not wrap, and every
rule that compares with a power of two compares the exact value: the five
successors of the first pool number against $2^{64}$ in `ObjectTable.new`;
the pages of check 5, whose sum is computed exactly and compared with the
free pages; the release at $2^{64} - 1$; the control usage of `charge`, the
child's limit of `split` and the parent's limits of `merge` against
$2^{64}$. An ordinary charge passes `check`, so its usage stays at most a
limit of 64 bits. The capacity of a pool comes from a 32-bit field, so a
slot number below it fits a reference.

The functions are total, so "for every input the entry returns" holds of the
specification by construction. A table that no entry built, such as one
whose generations a test set, is still an input of every entry: a pool whose
list holds fewer slots than its capacity has no slot at the missing numbers,
which no entry takes as free or allocated. The results that the contract
fixes are those on tables that `ObjectTable.new` built and the write entries
then changed, which the structural invariant states
([Invariants](#invariants)).

## Model

### Basic

[`Basic.lean`](../../../../verification/Krepi/Spec/Objects/Basic.lean): the
shared values. `Kind`, the eight kinds, and `Pool`, the six pools in the
order of their pool numbers, process, thread, endpoint, notification,
device directory and device grant, with `Kind.pool?`, none for a reply and
a VM region; `PerPool` and `PerItem`, a value for each pool and each item;
`ObjectError`, the nine errors in the order of the error table; `ObjectRef`,
`Owner`, the kernel domain or the reference of a process, and `AllocClass`;
`Item`, the seven quota items, and `SplitItem`, the five that a creator
splits, with `Limits`; `W` = 64, `MAX_CAPABILITY_SLOTS` = 65,536,
`MAX_REGIONS` = 256, the rows that a region number of the VM component
names, and `GENERATION_MAX` = $2^{64} - 1$. `OwnerIds` holds the eight owner
identities of the allocations, which the module defines as constants of
the core and the specification takes as a parameter with
`OwnerIds.Valid`.

### Capacities

[`Capacities.lean`](../../../../verification/Krepi/Spec/Objects/Capacities.lean):
row 1 of the entry table. `Record.decode` reads the twelve 32-bit
little-endian fields of the first 48 bytes, none for fewer; `Record.check2`,
`check3` and `check4` are checks 2 to 4; `Capacities` is the record that
passed them with the pages of one table pool and the number of CPUs, which
later entries read. `Sizes` gives the size of an item of each allocation and
of a page; `pagesOf` rounds up to whole pages, and
`Capacities.allocations` gives the eight allocations of
[Storage carved at boot](contract.md#storage-carved-at-boot) in their order
with their owner identities. `Capacities.check5` compares the pages of the
allocations, one table pool for each process slot and the pages for other
holders with the free pages. `validateCapacities sizes bytes free tablePool
cpus others` makes checks 2 to 5 in order: `InvalidConfiguration` for
checks 2 to 4, `InsufficientMemory` for check 5. `Capacities.rootLimits`
gives the root's starting limits: the smaller of the ordinary capacities of
the process and thread pools, the ordinary capacities of the endpoint and
notification pools, and the two page limits that its caller passes.

### Table

[`Table.lean`](../../../../verification/Krepi/Spec/Objects/Table.lean): rows
2 to 4 and 8, and the effect of row 5 on copies. A `Slot` is free,
allocated with its owner or retired, with its generation and the record of
its process, which is the record of 0 in other slots; a `PoolState` is the
list of its slots with its `Counts`; an `ObjectTable` holds its capacities,
its first pool number, its six pools and the record of the kernel domain.
`ObjectTable.new` checks the capacities again, the `Storage`, one size for
each carved pool, and the first pool number, each with
`InvalidConfiguration`, and builds the table. `ObjectTable.resolve` gives
the slot of a live reference to the pool of its kind, `WrongPool` for
another pool number and for a kind without a pool, `StaleReference` for a
slot number beyond the pool or a slot that is not allocated at the
generation. `ObjectTable.choose` searches the range of its class with
`lowestFree`: the ordinary range for the ordinary class, the reserved tail
and then the ordinary range for the control class, `WrongPool` for a number
of no pool and `PoolExhausted` for a range without a free slot.
`ObjectTable.counts` reads the counts of a pool. `occupyCopy` and
`releaseCopy` state the effect of `occupy` and `release` on the copy of one
slot and of its counts: the starting state of a process record
(`QuotaRecord.start`), the next generation or the retirement at
$2^{64} - 1$, and the records and owners cleared.

### Quota

[`Quota.lean`](../../../../verification/Krepi/Spec/Objects/Quota.lean): rows
6 and 8. A `QuotaRecord` holds an `ItemQuota`, a limit, an ordinary and a
control usage, for each item. `check` refuses an ordinary usage plus `n`
beyond the limit; `charge` adds `n` to the usage of the class, through
`check` for the ordinary class; `credit` takes it away, `InvalidState`
below 0; `split` moves a share of a split item from the parent's limit to
the child's; `merge` adds the child's five limits to the parent's and sets
them to 0, `InvalidState` while a usage of the child in a split item is
not 0; `startRoot` writes the five limits into a record whose five items
are 0; `usage` reads an item. The refusals of results beyond 64 bits are
those of [Readings of the contract](#readings-of-the-contract).

### WriteSet

[`WriteSet.lean`](../../../../verification/Krepi/Spec/Objects/WriteSet.lean):
row 7, and row 5 on the copies of a buffer. A `Key` names a slot, the counts
of a pool, the record of the kernel domain or an item of another component,
`Key.other`, which takes room in the buffer and holds no copy here; a
`Copy` is a slot, counts, a record or none. `WriteSet.stage` keeps the first
copy of a key that the buffer holds and refuses a new key in a buffer of
$W$ items with `WriteSetFull`. `ObjectTable.occupy` and
`ObjectTable.release` check the pool and the slot number, find the copies of
the slot and of the counts in the buffer, `InvalidState` without them, and
change them as `occupyCopy` and `releaseCopy` give. `WriteSet.withRecord`
and `withRecords` run a quota entry on the copy of one or two records.
`WriteSet.commit` writes the copies back in their order and increases the
audit counters (`Audit.count`) for each copy of an allocated slot over a
free one and each copy of a free or retired slot over an allocated one; at
an armed fault-injection point it is `InjectedFault` and writes nothing.
`WriteSet.discard` gives the empty buffer.

### Tokens

[`Tokens.lean`](../../../../verification/Krepi/Spec/Objects/Tokens.lean):
the five shared rows of the [state fields](contract.md#state-fields).
`Shared` holds the table, none until it is built, and the audit counters of
each CPU. `BootCpu` builds the table once with `Shared.build`, which
publishes the fields that are read-only after boot. `Tokens` holds the
pools whose slots and counts a transaction may read and change, the records
it may change, the record of the kernel domain or of a process slot, and
the CPU whose counters it increases; `Tokens.covers` says whether they
cover a key, and a process slot needs the token of its pool and of its
record. `Shared.read`, `Shared.stage` and `Shared.commit` run an entry only
when the tokens cover its keys and give none otherwise; with one CPU the
executing CPU holds every token, `Tokens.executing`, and is the boot CPU,
`BootCpu.boot`. The keys of `Shared.read` are the read set that its caller
names; they are not checked against what the entry reads, which for each
read entry is the pool or the record that its keys name. The write-set
buffer is per-CPU and an argument of the transactions. Three witnesses at
the end of `Witnesses.lean` show the transactions not vacuous
([Witnesses](#witnesses)).

### Kernel

[`Kernel.lean`](../../../../verification/Krepi/Spec/Objects/Kernel.lean):
the composed layer. The contract states Conservation after every write-back
of the entries of the kernel, `ObjectTable::new`, the boot of the root and
the operations that compose the entries of this component, and not of the
entries alone, since `occupy` and `release` charge nothing
([Conservation](contract.md#metadata-quotas)). The layer states the effect
of those operations on the state of this component, so that Conservation is
a statement on the states that they reach, without a premise. The state,
`Kernel`, holds the table, the audit counters of the executing CPU, an
abstract count for each process slot of the three items that other
components count (`Held`), whether the root has booted and the root's
starting limits. Each transition is one write set: its checks with
`resolve`, `choose` and `check`, `stage` of its keys, the write entries on
the copies and `commit`, and an error of any step is the error of the
transition with the state unchanged.

| Transition | Composes | Write set |
| --- | --- | --- |
| `Kernel.bootRoot` | The boot of the root ([the boot of the root](../creation/contract.md#the-boot-of-the-root)) | The root's process and thread in the control class, owned by the kernel domain; the charge of the pair to the control usage of the kernel domain; `startRoot` of `rootLimits`; the root's private pages and initial capability slots charged to the root |
| `Kernel.create` | The creation of an endpoint or a notification | The slot owned by the caller, charged to its item in the class of the call, and one capability slot charged to the caller |
| `Kernel.spawn` | The creation of a process and its thread | Both slots owned by the creator, one child process and two capability slots charged to it, the five shares split to the child, and the child's private pages and initial capability slots charged to the child |
| `Kernel.releaseObject` | The release of an endpoint or a notification, at its last capability or in a step of the destruction of its owner ([destruction](../lifecycle/contract.md#destruction)) | The slot released, its owner credited in the class of the call, and, with a holder, one capability slot credited to the process of the table of the deleted capability |
| `Kernel.reap` | The reap of a process ([reaping](../lifecycle/contract.md#reaping)) | `merge` of its limits into its owner's record before `release` clears its record, the release of its process and its thread, and one child process credited to the owner |
| `Kernel.count` | A step that changes only an item that another component counts: a capability entry filled or deleted, VM pages committed or returned, private pages of a loaded image charged or returned | One record, charged or credited by `n`, ordinary |

The three items that other components count, capability slots, committed VM
pages and private pages of loaded images, are represented by the abstract
counts, which each transition changes in the step that charges or credits
the item. On these items the first two statements of Conservation hold for
the abstract counts by construction; that the counts are what the
capabilities and VM components count, the creation component charging the
private pages of loaded images, is what the specifications of the composing
components align with these transitions: the
projection of each of their transactions on the state of this component is
a finite sequence of steps of the layer ([Dependencies](#dependencies)).
This divides the statement between the
specifications and does not weaken it: on the four items that this
component counts, the slots of its pools and the page-table pages, the
statements are about its own state alone. The page-table pages are the
starting state of each process record, which `occupy` writes and no
transition charges.

The layer states only the shape of these write sets on the state of this
component: rights, the states of the lifetime of a process, waits, address
spaces, ASIDs, tables and frames are not modelled, and the decisions of the
composing components enter as arguments, the caller, the class, the
shares, the pages, the thread of a process and the holder of a deleted
capability. The order of the errors of a transition is the order of its
checks as written here; the composing components fix the orders of their
own operations. The layer does not tell the checks of the composing
components from the refusals of its write phase: a charge, a credit, a
`merge` or a `release` on the copies may refuse after the checks of the
transition, where a composing component checks first, and either way the
transition gives the error with the state unchanged. The layer also admits
steps that the composing components never make, such as the reap of the
root or a reap with the thread of another process of the same owner; so
once the alignment holds, its reachable states include every state that
the kernel reaches on this component, and what holds of all of them holds
of each of those. `Kernel.apply` enables the boot of the root once, before
every other transition, and the others only after it; `Kernel.Step` is a
successful transition with any arguments, and `Kernel.Reachable` holds of
the state after any successful `ObjectTable.new` and of every state that a
step reaches from a reachable one. A failed transition adds no state. The
transitions are not entries of the target `objects`: no code refines them
here ([proof path](proof.md#objects)).

### Invariants

[`Invariants.lean`](../../../../verification/Krepi/SpecProperties/Objects/Invariants.lean):
the invariants of the state of the component and the statements of their
establishment and preservation. It imports `Kernel.lean`. A structural
invariant states the shape of the values that the entries write; a
functional invariant states what the state means. Every invariant is a
bounded quantification over the lists of a value, its pools, items, slots
and domains, with reducible definitions, so it is decidable in the
specification and `decide` decides it: no separate check function is
needed. The column "Boot check" says whether the kernel can check it at
boot on the state of this component alone, as the checks of the boot
invariants do: an invariant that reads the abstract counts, the root's
starting limits or the absence of device grants is decidable in the model
only. The live domains of a table (`ObjectTable.domains`) are the kernel
domain and the process of each allocated process slot.

| Invariant | Kind | States | Established by | Preserved by | Read by | Decidable | Boot check |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `ObjectTable.WellFormed` | Structural | Capacities that pass checks 2 to 4; a first pool number of at least 1 whose five successors fit 64 bits; each pool of exactly its capacity, with counts that tally its slots and slots of at least generation 1, retired only at $2^{64} - 1$, with a record of 0 unless they hold a process; the device directory with its one slot allocated at generation 1 for the kernel domain | `ObjectTable::new` (`NewWellFormed`) | `commit` of a buffer whose copies fit (`CommitWellFormed`) | Every entry that reads a slot by its number; `CountsAddUp`; the functional invariants | Yes | Yes, on the table |
| `WriteSet.WellFormed` | Structural, of a buffer over a table | At most $W$ items, each key once, each copy of the kind of its key | The empty buffer (`DiscardWellFormed`) | `stage`, `occupy`, `release` (`StageWellFormed`, `OccupyWellFormed`, `ReleaseWellFormed`) | `stage`, whose room it counts; `commit` | Yes | Yes, on the buffer of each CPU over the table |
| `WriteSet.Fits` | Structural, of a buffer over a table | The copies, written back, give a well-formed table | The empty buffer of a well-formed table (`DiscardWellFormed`) | `stage`, `occupy`, `release` (`StageFits`, `OccupyFits`, `ReleaseFits`) | `commit` (`CommitWellFormed`) | Yes | Yes, on the buffer of each CPU over the table |
| `QuotaRecord.WithinLimits` | Structural, of a record | Each ordinary usage at most its limit | The record of 0 and the starting state of `occupy` (`StartWithinLimits`) | `charge`, `credit`, `split`, `merge`, `startRoot` (`ChargeWithinLimits` to `StartRootWithinLimits`) | `check`, whose sum then fits 64 bits; `Kernel.RecordsWithinLimits` | Yes | Yes, on each record |
| `Kernel.WellFormed` | Structural, of the composed layer | A well-formed table, one abstract count for each process slot, and the root's starting limits 0 before the boot of the root | The state after `ObjectTable::new` (`InitWellFormed`) | Each transition (`BootRootWellFormed` to `CountWellFormed`) | The functional invariants and their preservation | Yes | Its table part, `ObjectTable.WellFormed`; the abstract counts and the root's starting limits are state of the composed layer, not of this component |
| `Kernel.OwnersLive` | Functional | The owner of every allocated slot is a live domain | The state after `ObjectTable::new` (`InitOwnersLive`) | Each transition (`BootRootOwnersLive` to `CountOwnersLive`) | Conservation, whose usages are those of live domains; `ObjectTable.NoDangling` | Yes | Yes, on the table |
| `Kernel.ThreadsMatchProcesses` | Functional | Each owner owns as many thread slots as process slots | The state after `ObjectTable::new` (`InitThreadsMatchProcesses`) | Each transition (`BootRootThreadsMatchProcesses` to `CountThreadsMatchProcesses`) | `reap`, which releases a pair | Yes | Yes, on the table |
| `Kernel.HeldOnlyLive` | Functional | A process slot that holds no process has the abstract counts of 0 | The state after `ObjectTable::new` (`InitHeldOnlyLive`) | Each transition (`BootRootHeldOnlyLive` to `CountHeldOnlyLive`) | Conservation of the counted items when a slot is occupied again | Yes | No: the abstract counts stand for counts of the capabilities and VM components |
| `Kernel.GrantsFree` | Functional | No device grant is allocated: the component that creates grants is not modelled | The state after `ObjectTable::new` (`InitGrantsFree`) | Each transition, none of which occupies a grant (`BootRootGrantsFree` to `CountGrantsFree`) | `ReapOwnersLive`, by which a reaped process owns no slot | Yes | No: it holds of the model alone, which has no grants, and not of a kernel whose root holds grants ([Dependencies](#dependencies)) |
| `Kernel.RecordsWithinLimits` | Functional | The record of every live domain keeps its limits | The state after `ObjectTable::new` (`InitRecordsWithinLimits`) | Each transition (`BootRootRecordsWithinLimits` to `CountRecordsWithinLimits`) | The quota checks of the transitions | Yes | Yes, on the table |
| `Kernel.UsagesOwned` | Functional: Conservation, statement 1 | For every live domain and item, its usage, ordinary and control together, is what it owns: its allocated process, endpoint and notification slots, its abstract counts, and for a process its table pool | The state after `ObjectTable::new` (`InitUsagesOwned`) | Each transition (`BootRootUsagesOwned` to `CountUsagesOwned`) | `ReachableUsagesOwned`; `reap` and `release`, whose credits it keeps within the usages | Yes | On the four items that this component counts; the three others need the counts of the capabilities and VM components |
| `Kernel.UsagesAllocated` | Functional: Conservation, statement 2 | For every item, the usages of all live domains add up to what is allocated for it | The state after `ObjectTable::new` (`InitUsagesAllocated`) | Each transition (`BootRootUsagesAllocated` to `CountUsagesAllocated`) | `ReachableUsagesAllocated` | Yes | On the four items that this component counts; the three others need the counts of the capabilities and VM components |
| `Kernel.LimitsConserved` | Functional: Conservation of limits | For each split item, the limits of the live domains add up to the root's starting limit, 0 before the boot of the root | The state after `ObjectTable::new` (`InitLimitsConserved`) | Each transition (`BootRootLimitsConserved` to `CountLimitsConserved`) | `ReachableLimitsConserved`; the ordinary capacities of the pools that the limits bound ([consequence](contract.md#metadata-quotas)) | Yes | With the root's starting limits, which `root_limits` gives from the capacities and the two page limits of the VM part of the record that the boot wiring passes |
| `ObjectTable.NoDangling` | Functional | The owner of every allocated slot is the kernel domain or a reference into the process pool whose generation is at most the current generation of its slot and, where they are equal, whose slot is allocated | With `Kernel.OwnersLive`, which implies it on a well-formed state (`NoDanglingOfOwnersLive`): an owner that is a live domain names an allocated slot at its own generation | With `Kernel.OwnersLive` and `NoDanglingOfOwnersLive`; `ReachableNoDangling` states it on every reachable state | `resolve` of an owner, which finds its record (`recordKey`) | Yes | Yes, on the table |

Statement 1 of Conservation, that the usages of different domains never
overlap, is stated as "each domain's usage is what it owns" together with
`Kernel.OwnersLive`: an owner is a field of each slot, so each slot that an
item counts is counted in the usage of exactly one domain. The references
that this component holds are the owners of its slots; the references in
capability entries are the capabilities component's, and the generations
of ASIDs are not those of this page.

`Kernel.Holds` is the conjunction of the eight functional invariants of the
composed layer, the hypothesis of the preservation of each. The 86
statements of the module are in five groups:

- **Establishment**, 11: `NewWellFormed`, `InitWellFormed`, one statement
  for each functional invariant of the state after `ObjectTable::new`,
  `Init<Invariant>`, and `StartWithinLimits`, that the record of 0 and the
  starting state of a process record keep their limits.
- **Write entries**, 15: `StageWellFormed`, `StageFits`, `OccupyWellFormed`,
  `OccupyFits`, `ReleaseWellFormed`, `ReleaseFits`, `DiscardWellFormed` and
  `CommitWellFormed` of the buffer and the table that it writes back;
  `ChargeWithinLimits`, `CreditWithinLimits`, `SplitWithinLimits`,
  `MergeWithinLimits` and `StartRootWithinLimits`, the well-formedness of
  the records; and `SplitKeepsLimits` and `MergeKeepsLimits`, the transfer of
  limits, which `LimitsConserved` needs. The read entries write nothing and
  have no statement; what each write entry changes is `QuotaEntriesExact`
  and `WritesAsListed` ([Properties](#properties)). The entries charge and
  credit nothing themselves, so a buffer that only occupies slots does not
  keep Conservation, and the entries have no statement of it.
- **Transitions**, 54: for each of `bootRoot`, `create`, `spawn`,
  `releaseObject`, `reap` and `count`, one lemma that it keeps
  `Kernel.WellFormed`, `<Transition>WellFormed`, and for each of the eight
  functional invariants one statement that it keeps that invariant on a
  well-formed state that keeps all eight, `<Transition><Invariant>`, such as
  `BootRootOwnersLive` or `ReapLimitsConserved`.
- **The derived invariant**, 1: `NoDanglingOfOwnersLive`, that a
  well-formed state whose owners are live holds no dangling reference, so
  that `ObjectTable.NoDangling` is established and preserved with
  `Kernel.OwnersLive`.
- **Reachable states**, 5: `ReachableWellFormed`,
  `ReachableUsagesOwned`, `ReachableUsagesAllocated`,
  `ReachableLimitsConserved` and `ReachableNoDangling`, with no premise but
  `Kernel.Reachable`: from the return of `ObjectTable::new` on and after
  every write-back, also while processes are destroyed.

### Properties

[`Properties.lean`](../../../../verification/Krepi/SpecProperties/Objects/Properties.lean):
the cross-cutting properties, each a registered statement.

| Property | States | Requirements | Contract |
| --- | --- | --- | --- |
| `CountsAddUp` | On a well-formed table, the free, allocated and retired slots of each pool add up to its capacity | [OBJ-R01](requirements.md#obj-r01), [OBJ-R02](requirements.md#obj-r02) | [Counts](contract.md#identities-and-generations) |
| `GenerationsGrow` | No step from a well-formed state lowers the current generation of a slot, a release raises it, and a reference below the current generation of its slot is not live after the step | [OBJ-R02](requirements.md#obj-r02), [OBJ-R03](requirements.md#obj-r03) | [Generations](contract.md#identities-and-generations) |
| `ResolveTotal` | `resolve` gives a slot exactly for a live reference of the pool of the kind, that slot; `WrongPool` exactly for a kind without a pool or a pool number of another pool; and `StaleReference` otherwise | [OBJ-R03](requirements.md#obj-r03) | [Resolution](contract.md#identities-and-generations) |
| `ChooseLowest` | `choose` gives the lowest free slot of the range of its class, the reserved tail first for the control class, and `PoolExhausted` only when the ranges searched have no free slot | [OBJ-R01](requirements.md#obj-r01), [OBJ-R04](requirements.md#obj-r04) | [Choice](contract.md#identities-and-generations), [Determinism](contract.md#determinism) |
| `QuotaEntriesExact` | `charge`, `credit`, `split`, `merge` and `startRoot` change exactly the limit or usage that their rule names | [OBJ-R07](requirements.md#obj-r07), [OBJ-R08](requirements.md#obj-r08) | [Metadata quotas](contract.md#metadata-quotas) |
| `WritesAsListed` | `occupy` and `release` change only the copies of their slot and counts, `stage` adds at most its key, `commit` changes only the items of the keys of its buffer and the counters of their pools, `discard` empties the buffer | [OBJ-R09](requirements.md#obj-r09) | The table of write sets in [Write-set transactions](contract.md#write-set-transactions) |
| `FaultInjection` | A failure changes nothing: `commit` fails only at an armed point and `stage` only with `WriteSetFull` for a new key in a full buffer; a transition with its point armed fails with `InjectedFault` exactly when it would succeed, and with the same error otherwise | [OBJ-R09](requirements.md#obj-r09), [OBJ-R10](requirements.md#obj-r10) | [Failures of the write phase](contract.md#write-set-transactions) |
| `NoFailureCounted` | On every reachable state, the occupied less the released slots of the audit counters of each carved pool are its allocated slots, modulo $2^{64}$ | [OBJ-R10](requirements.md#obj-r10) | [No failure counter](contract.md#write-set-transactions) |

`FaultInjection` is the property that a failure changes nothing, in three
layers. In the specification it holds by the type of a result: an entry
and a transition that fail return an error and no table, buffer, record or
counter, so their caller keeps the state that it had. The property states
what the type does not: that the write phase fails only where the contract
allows it, a transition at an armed fault-injection point exactly where it
would succeed and otherwise with the same error, so that a failure after
every check leaves the table and the records as before. In the code, that
a failing function writes nothing back is the part of the refinement
theorems of the target `objects` that a failure returns nothing else and
writes nothing ([obligations](proof.md#objects)). `NoFailureCounted` adds
that a failure is counted nowhere, and the specification test
`FailuresLeaveNoTrace` that six refusals also refuse on the states between
successful transitions, which then give the state of the successes
alone.

### Specification tests

[`Stp.lean`](../../../../verification/Krepi/SpecTests/Objects/Stp.lean): for
each requirement, one input that the specification must accept, with the
result that it must give, and one that it must reject, with the error or the
broken rule. Each test is a proposition, registered in `statements.json`
with its theorem in `Krepi.Proofs.Objects.Stp`, which proves it, and
quotes the words of the criterion of its requirement that it instantiates.
The expected results are literals written from the requirements and the
contract: counts and references of the rows of the frozen vectors, the
pages of the allocations for the sizes of the builder, and the limits and
usages of [Metadata quotas](contract.md#metadata-quotas). The tables are
made by [`Builder.lean`](../../../../verification/Krepi/SpecTests/Objects/Builder.lean)
as the [notation](contract.md#legacy-test-vectors) of the vectors writes
them, the composed states by its `after`, `runAll` and `statesOf`.

| Requirement | Test | Input | Result |
| --- | --- | --- | --- |
| [OBJ-R01](requirements.md#obj-r01) | Accepted: `NewBuildsPoolsOfRecord` | The record `processes=2 threads=3 endpoints=4 notifications=5 device_grants=6` | The capacities 2, 3, 4, 5, 1 and 6, every carved slot free, the device directory allocated, the pool numbers 1 to 6 |
| [OBJ-R01](requirements.md#obj-r01) | Rejected: `FullPoolRefuses` | `objects-4`: a second ordinary pair | `PoolExhausted` for the thread pool, process slot 1 free and the reserved thread slot left |
| [OBJ-R02](requirements.md#obj-r02) | Accepted: `RoundsTakeIncreasingGenerations` | `objects-10`: 128 rounds beside the root's pair | Generation $n$ in round $n$, the root's slots unchanged, 129 occupied and 128 released |
| [OBJ-R02](requirements.md#obj-r02) | Rejected: `RetiredSlotsRefused` | `objects-11`: every slot at $2^{64} - 1$ | The references `StaleReference` after the release, the slots retired, a third pair `PoolExhausted` |
| [OBJ-R03](requirements.md#obj-r03) | Accepted: `OwnerResolves` | The fixture of the owner vectors | `1:0:1` and `1:1:3` resolve to their slots |
| [OBJ-R03](requirements.md#obj-r03) | Rejected: `OwnerVectorsRefused` | The owner vectors and the record of a pool of no process slot | `StaleReference`, `WrongPool` or `InvalidConfiguration` as their rows give |
| [OBJ-R04](requirements.md#obj-r04) | Accepted: `ReservedTailTakesControl` | `objects-6` from the first pool number 13; `objects-1` | `13:0:1` and `14:0:1`; slots 0 and 1, then the reserved tails |
| [OBJ-R04](requirements.md#obj-r04) | Rejected: `AllReservedRefusesOrdinary` | `objects-6`: an ordinary pair | `PoolExhausted` before and after the root's pair |
| [OBJ-R05](requirements.md#obj-r05) | Accepted: `ChecksAcceptLimits` | The record at the limits, 65,536 capability slots, 256 regions and every reserve at its pool | Accepted with exactly 1,102 free pages, and with 10 pages for other holders with 1,112 |
| [OBJ-R05](requirements.md#obj-r05) | Rejected: `ChecksRefuseBeyond` | One beyond each limit; two broken checks; the records of `objects-2` | `InvalidConfiguration` or `InsufficientMemory`, the earlier of two |
| [OBJ-R06](requirements.md#obj-r06) | Accepted: `EightAllocations` | The record at the limits with 4 CPUs and the identities 11 to 18 | Eight allocations of 1, 1, 1, 1, 1, 1,024, 8 and 2 pages with the identities in order |
| [OBJ-R06](requirements.md#obj-r06) | Rejected: `StorageOfAnotherSize` | Storage one slot short in each carved pool | `InvalidConfiguration` |
| [OBJ-R07](requirements.md#obj-r07) | Accepted: `RootLimitsAndReturns` | `rootLimits` with reserves; the sequence `LIFE` | 7, 4 and 3 objects and the two page limits; the root's limits back at 3, 1, 2, 8 and 4 |
| [OBJ-R07](requirements.md#obj-r07) | Rejected: `QuotaChecksRefuse` | `objects-1`: `check` at a limit; a second endpoint; a share beyond the root's limit | `QuotaExceeded` |
| [OBJ-R08](requirements.md#obj-r08) | Accepted: `ConservationOnReachableStates` | `LIFE`: the boot of the root, a child `A` with shares, an endpoint of `A`, a child `B` of `A`, two committed pages, then the destruction of `A` with the reap of `B` | Every transition succeeds; the three statements of Conservation in every state; the root's pair alone at the end |
| [OBJ-R08](requirements.md#obj-r08) | Rejected: `OccupyAloneBreaksConservation` | A pair occupied without a charge, as the vectors do | Neither statement holds |
| [OBJ-R09](requirements.md#obj-r09) | Accepted: `FullWriteSetCommits` | A buffer of 64 items with an occupation; `objects-3` | The commit; `1:0:1` and `2:0:1` after eight injected faults |
| [OBJ-R09](requirements.md#obj-r09) | Rejected: `FaultLeavesState` | `objects-3`; a creation and a reap at an armed point; a 65th key | `InjectedFault` with the counts unchanged; `WriteSetFull` |
| [OBJ-R10](requirements.md#obj-r10) | Accepted: `OnlyCommitsCounted` | `objects-1` | 4 occupied and 3 released slots of each pool, the committed operations only |
| [OBJ-R10](requirements.md#obj-r10) | Rejected: `FailuresLeaveNoTrace` | Six failed transitions, each with another error, among charges and credits | The state of the successes alone, every field and counter included |

[`Drt.lean`](../../../../verification/Krepi/SpecTests/Objects/Drt.lean), the
driver of the
[differential random tests](../../../formal-verification.md#differential-random-tests),
runs the 19 entries of this specification on sequences of requests, with its
self-tests in `DrtTests.lean`; it states nothing.

### Witnesses

[`Witnesses.lean`](../../../../verification/Krepi/Spec/Objects/Witnesses.lean):
the 50 theorems that witness that the specification is not vacuous
([specifications](../../../formal-verification.md#specifications)), 47 of
the entries and 3 of the shared fields under tokens. For each
of the 19 functions of the entry table, one input on which it succeeds, with
the value that it gives (`<function>Ok`), and for each of the 20 errors that
the contract gives a function, one input on which it fails with that error
(`<function><Error>`); where an error has several rules, its witness is a
conjunction with one input for each. The inputs at the limits of the rules
are among them: records of 47 and 48 bytes, capacities of 0 and 1,
`capability_slots` of 65,536 and 65,537, as many threads as processes and
one fewer, a reserve equal to its pool and one more, check 5 met exactly and
missed by one page with and without pages for other holders, a first pool
number whose five successors just fit and one more, the largest slot
number, a release at $2^{64} - 1$, the 64th and the 65th key, an ordinary
allocation from a pool whose every slot is reserved and a control
allocation once its reserved tail is full. Six witnesses give the steps of
the error orders, an input that breaks the rule of a step and a later rule
(`priorityValidateStep1`, `priorityValidateStep2`, `priorityResolveStep1`,
`priorityChooseStep1`, `priorityOccupyStep1`, `priorityReleaseSteps`);
`notAlwaysRejecting` and `notAlwaysSucceeding` refute the two variants that
reject or accept every input. Every error is reached by an input, so no
branch needs a statement that it is never taken. The sizes of the items are
`SIZES`, 256 bytes for a process or thread slot, 128 for an endpoint, 64
for a notification, a device grant and a region row, 32 for a capability
entry, 2,048 for a buffer and pages of 4,096 bytes. The three witnesses of
the shared fields are not functions of the entry table:
`sharedBuildOnce`, that the boot CPU builds the table once;
`sharedEntriesExecuting`, that with one CPU the tokens of the executing CPU
let `counts`, `stage` and `commit` run and give the literals of their own
witnesses; and `sharedNotEnabled`, that a transaction is not enabled before
the table is built, without the token of a pool or of a record that a key
needs, or on a CPU without audit counters.

The 14 theorems at the end of `Kernel.lean`, in
`Krepi.Spec.Objects.KernelWitnesses`, witness the transitions: for each, a
state on which it succeeds with the fields that it changes and states on
which it fails, on the states `s0` to `s7` of one sequence from
`ObjectTable.new`; `bootRootOnce`, that the boot of the root is enabled
once and first; and `reachableReaped`, that the last state is reachable.
They are registered with the module, not with the target. Every witness is
proved by `decide +kernel` in its module, and its expected values are
literals worked out from the contract.

## Design decisions

### Readings of the contract

Where the contract leaves a rule open, the specification takes the reading
below. A row whose reading the contract now states names the section that
states it; the other rows remain readings of the specification.

| Reading | Contract | Basis |
| --- | --- | --- |
| The sizes of the items and of a page are parameters, and every statement holds for each; the pages of an allocation are computed exactly, and `pagesOf` of a page of 0 bytes is 0 | [Storage carved at boot](contract.md#storage-carved-at-boot) | "the sizes of the items are constants of the core that the types of their components give" |
| The fault-injection points are one argument of `commit` and of each transition, `armed`; a production build passes `false` | [Failures of the write phase](contract.md#write-set-transactions) | The points are named by the implementation; each stops the write phase before any write-back |
| A control charge, a split and a merge refuse a result beyond 64 bits: `QuotaExceeded` for the control usage and the child's limit, `InvalidState` for the parent's limit; the errors of each entry stay those of its row | Now stated in [Metadata quotas](contract.md#metadata-quotas) and [Errors](contract.md#errors) | The entries are stated for every pair of records, also those that no entry of the kernel reaches |
| `choose` and `occupy` take a pool number, `WrongPool` for a number of no pool; on the device directory `choose` gives `PoolExhausted` and `occupy` `InvalidState` | [Identities and generations](contract.md#identities-and-generations) | `choose(pool, class)` and `occupy(pool, slot, owner)` name a pool; the slot of the device directory is never free |
| A release of the slot of the device directory is `InvalidState` | Now stated in [Identities and generations](contract.md#identities-and-generations) and [Errors](contract.md#errors) | "never released" |
| A reply and a VM region have no pool, so `resolve` and `release` of them are `WrongPool` | [Object kinds and pools](contract.md#object-kinds-and-pools) | No pool number is that of their kind |
| `counts` takes a pool, not a number, and `usage` gives the limit and both usages of the item, so neither has an error | [Entry points](contract.md#entry-points), [Errors](contract.md#errors) | The error table gives them none |
| `Capacities` holds the pages of one table pool and the number of CPUs; `occupy` of a process slot writes `capability_slots` as its limit of capability slots and the table pool as the limit and ordinary usage of its page-table pages | [Metadata quotas](contract.md#metadata-quotas), Starting state | `validate_capacities` takes both values and later entries read them |
| `commit` counts an occupation for each copy of an allocated slot over a free one and a release for each copy of a free or retired slot over an allocated one; the counters are 64 bits and wrap | Now stated in [Write-set transactions](contract.md#write-set-transactions) | The table of write sets named only the buffer |
| A key of another component takes room in the buffer and holds no copy here; a slot beyond its pool is staged without a copy | [Write-set transactions](contract.md#write-set-transactions), Checks first | The write set holds "the queue links of other components" |
| An entry of a capability table is an item of another component as well: the representation of the refinement theorems maps the key of a table entry to `Key.other`, at $2^{64}$ or above, beside the 64-bit numbers of the other keys, and its copy to none, so the specification states nothing of the entries that the buffer writes back | [Write-set transactions](contract.md#write-set-transactions); [Storage carved at boot](contract.md#storage-carved-at-boot) | The fields of an entry are those of the [capabilities](../capabilities/contract.md#derivation-links) component |
| A process slot needs the token of its pool and the token of its record | [State fields](contract.md#state-fields) | The slot holds the record of its process |
| `occupy` and `release` without the copies of their slot and counts in the buffer are `InvalidState`; `release` checks the pool and the slot number before the copies and the generation on the copy | Now stated in [Identities and generations](contract.md#identities-and-generations) and Totality in [Errors](contract.md#errors) | They change only copies, and a call that staged no copy is one that the check phase did not prepare |
| `merge` leaves the child's five limits at 0 | Now stated in [Metadata quotas](contract.md#metadata-quotas), Returning limits | Its write set is "the two quota records", and the limits return to the parent |
| `split` and `merge` take a split item, so the two other items cannot be named | [Metadata quotas](contract.md#metadata-quotas) | Only five items are split |
| `ObjectTable::new` checks the capacities again, with `InvalidConfiguration`; its storage is the number of slots of each carved pool, the other tables being those of their components | [Check and execute](contract.md#check-and-execute) | "checks the capacities, the sizes of its storage and the first pool number" |
| The composed layer: the boot of the root charges the root's private pages and initial capability slots; a creation charges its capability ordinary and its object in the class of the call; a creation of a child and the steps of counted items are ordinary; a release names its class and, at a last capability, the holder of the table; a reap requires the thread's owner to be the process's, `InvalidState` otherwise, and merges before it releases | [Kernel](#kernel); [the boot of the root](../creation/contract.md#the-boot-of-the-root), [destruction](../lifecycle/contract.md#destruction), [reaping](../lifecycle/contract.md#reaping) | The write sets of the composing contracts on this component's state; their own rules are not modelled |
| `GrantsFree` is a functional invariant of the composed layer | [Kernel](#kernel) | Grants are created by the device component, which is not modelled; without it a reap could leave the owner of a grant dangling on a state that no step reaches |
| `vm::check_config` and check 2 give errors of two components, which the boot wiring reports with their component, so a record that breaks both gives the error of `check_config` | Now stated in [Capacity record](contract.md#capacity-record), Checks, a rule of the boot wiring, and [Testing obligations](contract.md#testing-obligations) | `check_config` runs before check 2, and the two errors share the name `InvalidConfiguration` |
| The feature document `krepi.kernel.object-table` covers the component; its statements and the refinement theorems of its target name it | [Requirements](requirements.md) | `features` lists the feature document, and the registry gives it as the `feature` of the target and of its specifications |

The vectors are read as the next sections state; three of their rows need a
reading. The "check of an item at its limit" of `objects-1` is `check` of
one child process of the record of the kernel domain, whose limit and usage
are 0. The "reserved process slot 2 left free" of `objects-1` is `choose`
of the process pool in the control class, slot 2, and the "process slot 1
stays free" of `objects-4` that of the ordinary class, slot 1. The second
case of `activation-legacy-2` builds a process pool of no slot with
`set_capacity` on the fixture. That every field of a table is unchanged
after a refused `resolve` holds by its type, which returns no table; that
every slot of `objects-3` is free is its counts on a well-formed table; and
the root's slots of each round of `objects-10` are stated by the test
`RoundsTakeIncreasingGenerations`, outside the line form of the row.

### Vector notation

The vector file holds the cases of
[legacy test vectors](contract.md#legacy-test-vectors), one line for each
call of an entry that a test makes with the output that it asserts, in the
order of the test. An input holds the whole test up to the case, fields
separated by single spaces:

| Field | Meaning |
| --- | --- |
| `table=` | The fields of the capacity record that the case sets, `<name>=<value>` joined by `,` with the names of the field table, or `-` for none: the other capacities 1 and the other reserves 0 |
| `first=` | The first pool number |
| `do=` | The earlier calls and writes of the test, `-` for none, joined by `;`, run in order, their outputs dropped |
| `call=` | The call of the case |

The table is `ObjectTable.new` of the record's capacities with a table pool
of 32 pages and one CPU at the first pool number; when `new` refuses there
is no table, and only `validate` and `new` run. `validate(<fields>)` is
`validate_capacities` of the 48 bytes of the record with $2^{64} - 1$ free
pages and no pages for other holders, so check 5 decides no vector. The
other calls are `new()`; `pair(<class>)` and `pair(<class>,fault)`, the
creation of a process and its thread of a test, owned by the kernel
domain, through `choose`, `stage`, `occupy` and `commit`, the second at an
armed point; `release_pair(<reference>,<reference>)`;
`choose(<pool>,<class>)`; `resolve(<reference>,<kind>)`; `counts(<pool>)`;
`check(kernel,<item>,<n>)`; `audit(<pool>)`; and `round()` and
`rounds(<n>)` of `objects-10`. The writes of a test are
`set_generation(<pool>,<slot>,<generation>)`, `set_generations(<generation>)`,
`set_free(<pool>,<slot>)` and `set_capacity(<pool>,<capacity>)`. The vectors
charge no record, as [owners and charges](contract.md#legacy-test-vectors)
states.

The output of a call is `ok` followed by its fields, or `err=<error>`:
`pair` gives `process=<reference> thread=<reference>`, `choose` `slot=<n>`,
`counts` `free=<n> allocated=<n> retired=<n>` and the others `ok` alone;
`audit` gives `occupied=<n> released=<n>` and `round` gives
`process=<reference> thread=<reference> stale=<output>`, `-` in the first
round, the forms of the lines of `objects-10`; a write gives `ok`. A call
followed by `.` and the name of a field gives that field alone. An input
that names an unknown call, pool, kind, class, item or field, or a call on
no table, gives `malformed`.

### Vector disposition

Of the 36 vectors of [legacy test vectors](contract.md#legacy-test-vectors),
the vector file holds 27, in 224 cases; 9 are not in it.

| Disposition | Vectors | Reason |
| --- | --- | --- |
| Replayed, 26 | `objects-1` to `objects-6`, `objects-10`, `objects-11`, `activation-legacy-1` to `-6` and `-8` to `-10`, `activation-parallel-1` to `-6` and `-8` to `-10` | Every case of an entry of this component is a line; the 129 lines of `objects-10` come from a model of its row that does not use the specification |
| Replayed in part, 1 | `objects-8` | The two `resolve` calls; the wait ticket is a case of the waits component |
| Other components, 4 | `objects-7`, `objects-9`, `objects-12`, `objects-13` | The capabilities component, the waits component and the scheduler |
| Not applicable, 5 | `activation-legacy-7`, `activation-parallel-7`, `smp-1` to `smp-3` | A slot keeps no copy of its slot number; no entry takes a CPU number |

The comments of the vector file name the vectors that it does not hold. The
replay module checks one case of each vector of the file in twelve guards,
the cases of `activation-legacy-<n>` and `activation-parallel-<n>` being the
same, and the whole file is replayed through the same `replay` by the
driver of `cargo xtask formal vectors`.

## Contract correspondence

Each row of the [entry table](contract.md#entry-points) and the Lean
definitions that state its entries, below `Krepi.Spec.Objects`:

| Row | Entries | Lean |
| ---: | --- | --- |
| 1 | `objects::validate_capacities`, `Capacities::allocations`, `Capacities::root_limits` | `validateCapacities` with `Record.decode`, `Record.check2`, `check3`, `check4` and `Capacities.check5`; `Capacities.allocations` with `pagesOf`; `Capacities.rootLimits` |
| 2 | `ObjectTable::new` | `ObjectTable.new` with `Capacities.valid`, `Storage.fits`, `PoolState.fresh` and `PoolState.directory` |
| 3 | `ObjectTable::resolve` | `ObjectTable.resolve` with `Kind.pool?` and `Slot.liveAt` |
| 4 | `ObjectTable::choose` | `ObjectTable.choose` with `ObjectTable.poolOf?` and `lowestFree` |
| 5 | `ObjectTable::occupy`, `ObjectTable::release` | `ObjectTable.occupy` and `ObjectTable.release` on the buffer, with `occupyCopy`, `releaseCopy` and `QuotaRecord.start` |
| 6 | `QuotaRecord::check`, `charge`, `credit`, `split`, `merge`, `start_root` | `QuotaRecord.check`, `charge`, `credit`, `split`, `merge`, `startRoot` |
| 7 | `WriteSet::stage`, `commit`, `discard` | `WriteSet.stage`, `WriteSet.commit` with `ObjectTable.writeBack` and `Audit.count`, `WriteSet.discard` |
| 8 | `ObjectTable::counts`, `QuotaRecord::usage` | `ObjectTable.counts`, `QuotaRecord.usage` |

The rules of the contract and the definitions that state them:

| Contract | Lean |
| --- | --- |
| [Terms](contract.md#terms): object, pool, pool number, slot, generation, reference, live reference, owner, allocation class, quota item, capacities, write set, token | `Kind`, `Pool`, `ObjectTable.number`, `Slot`, `Slot.current`, `ObjectRef`, `ObjectTable.live`, `Owner`, `AllocClass`, `Item`, `Capacities`, `WriteSet`, `Tokens` |
| [Object kinds and pools](contract.md#object-kinds-and-pools) | `Kind`, `Pool`, `Pool.carved`, `ObjectTable.new`, the pool numbers from the first one |
| [Storage carved at boot](contract.md#storage-carved-at-boot) | `Sizes`, `pagesOf`, `Allocation`, `Capacities.allocations`, `OwnerIds`; the carving and the extents are the boot wiring's |
| [Identities and generations](contract.md#identities-and-generations) | `Slot.liveAt`, `ObjectTable.resolve`, `choose`, `counts`, `occupyCopy`, `releaseCopy`; `ObjectTable.NoDangling` |
| [Capacity record](contract.md#capacity-record): checks 2 to 5 and the defaults | `Record`, `validateCapacities`; checks 1 and 6, `vm::check_config` and the default records are those of other components and of the board crates |
| [Metadata quotas](contract.md#metadata-quotas): records, items, order, charges, splits, returns, the root | `QuotaRecord`, `ItemQuota`, the entries of row 6, `Capacities.rootLimits`, `QuotaRecord.start` |
| [Metadata quotas](contract.md#metadata-quotas): Conservation and its consequence | The transitions of `Kernel.lean`; `Kernel.UsagesOwned`, `Kernel.UsagesAllocated`, `Kernel.LimitsConserved` on `Kernel.Reachable` |
| [Write-set transactions](contract.md#write-set-transactions) | `Key`, `Copy`, `WriteSet`, `W`, the entries of row 7, `WriteSet.withRecord`, `withRecords`; the transitions of `Kernel.lean` |
| [Errors](contract.md#errors) | `ObjectError`; the order of each entry is that of its definition |
| [Check and execute](contract.md#check-and-execute) | Each entry checks every rule before it returns a value; a failure returns only the error |
| [Work bounds](contract.md#work-bounds) | `choose` searches at most the slots of one pool; `stage` compares its key with the keys of the buffer; `commit` folds over at most $W$ items; `merge` and `startRoot` fold over five items |
| [Determinism](contract.md#determinism) | Every definition is a function; `choose` takes the lowest free slot; the keys of a buffer are distinct, so the order of the write-back does not change the table |
| [State fields](contract.md#state-fields) | `Shared` with the transactions of `Tokens.lean` |

## Requirement correspondence

Each requirement, the definitions that state it, its registered statements,
whose theorems are proved, its specification tests and its vectors. The
last row is the section of liveness, time and performance of the
requirements, which has no ID.

| Requirement | Stated by | Registered statements | Specification tests | Vectors | Not stated by the specification |
| --- | --- | --- | --- | --- | --- |
| [OBJ-R01](requirements.md#obj-r01) | `Kind`, `Pool`, `ObjectTable.new`, `choose`, `counts` | `NewWellFormed`, `CountsAddUp`, `ChooseLowest` | `NewBuildsPoolsOfRecord`, `FullPoolRefuses` | `objects-4`, `objects-5`, `objects-6` | The table built on the board's memory, which the QEMU boot shows |
| [OBJ-R02](requirements.md#obj-r02) | `releaseCopy`, `Slot.current`, `counts` | `GenerationsGrow`, `CountsAddUp`, `ReleaseFits` | `RoundsTakeIncreasingGenerations`, `RetiredSlotsRefused` | `objects-3`, `objects-10`, `objects-11` | - |
| [OBJ-R03](requirements.md#obj-r03) | `ObjectTable.resolve`, `validateCapacities` | `ResolveTotal`, `NoDanglingOfOwnersLive`, `ReachableNoDangling` | `OwnerResolves`, `OwnerVectorsRefused` | `activation-legacy-1` to `-6`, `-8` to `-10` and their parallel counterparts, `objects-8` | - |
| [OBJ-R04](requirements.md#obj-r04) | `ObjectTable.choose`, `lowestFree`, `occupyCopy` | `ChooseLowest`, `OccupyFits` | `ReservedTailTakesControl`, `AllReservedRefusesOrdinary` | `objects-1`, `objects-5`, `objects-6`, `objects-10` | - |
| [OBJ-R05](requirements.md#obj-r05) | `validateCapacities` with checks 2 to 5, `Capacities.allocations` | `NewWellFormed`, by which a table has the capacities that passed | `ChecksAcceptLimits`, `ChecksRefuseBeyond` | `objects-2`, `activation-legacy-2`, `activation-parallel-2` | Checks 1 and 6, of the address-space component, carried by the proof of contexts, user copies and private VM by release 0.2; `vm::check_config`, of the VM component, carried by its specification and target; the order of the checks in the boot wiring and the default records of the boards, carried by the proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites by release 0.2 |
| [OBJ-R06](requirements.md#obj-r06) | `Capacities.allocations`, `ObjectTable.new` with `Storage.fits` | `NewWellFormed` | `EightAllocations`, `StorageOfAnotherSize` | - | The carving, the extents and the forming of the slices by the boot wiring, an [open obligation](contract.md#open-obligations) carried by the proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites by release 0.2 |
| [OBJ-R07](requirements.md#obj-r07) | The entries of row 6, `Capacities.rootLimits`, the transitions of `Kernel.lean` | `StartWithinLimits`, `ChargeWithinLimits` to `MergeKeepsLimits`, `QuotaEntriesExact`, `ReachableLimitsConserved` | `RootLimitsAndReturns`, `QuotaChecksRefuse` | `objects-1` | The creation of objects through the ABI, the creation component's |
| [OBJ-R08](requirements.md#obj-r08) | `Kernel`, its transitions, `Kernel.Reachable` | The eight statements of the state after `ObjectTable::new`, `Init<Invariant>`, the 54 statements of the transitions, `ReachableUsagesOwned`, `ReachableUsagesAllocated`, `ReachableLimitsConserved` | `ConservationOnReachableStates`, `OccupyAloneBreaksConservation` | - | That the transactions of the composing components project to sequences of these transitions and that the abstract counts are what the capabilities and VM components count, carried by the specifications of the capabilities, creation, VM and lifecycle components by release 0.1; the device grants, which the device-authority rules create and the layer does not model ([Dependencies](#dependencies)) |
| [OBJ-R09](requirements.md#obj-r09) | `WriteSet.stage`, `commit`, `discard`, `ObjectTable.occupy`, `release` | `StageWellFormed` to `CommitWellFormed`, `WritesAsListed`, `FaultInjection` | `FullWriteSetCommits`, `FaultLeavesState` | `objects-3`, `objects-4`, `objects-11` | - |
| [OBJ-R10](requirements.md#obj-r10) | Every entry, whose failure returns its error alone | `FaultInjection`, `NoFailureCounted` | `OnlyCommitsCounted`, `FailuresLeaveNoTrace` | `objects-3`, `objects-4`, the owner and capacity vectors | - |
| [Liveness, time and performance](requirements.md#liveness-time-and-performance) | Every definition is total and ends by structural recursion: `choose` over the slots of one pool, `stage` over the keys of the buffer, `commit` over its items, `merge` and `startRoot` over five items, the transitions over the keys of their write sets | None: termination needs no statement | None | Every case returns | The time of an entry |

### OBJ-R01

[OBJ-R01](requirements.md#obj-r01), the kinds and pools, is `Kind` and
`Pool`, and `ObjectTable.new`, which builds one pool for each kind with a
pool of the capacity of its field and the device directory of one slot. A
full range refuses with `PoolExhausted` and the search of `choose` never
leaves its pool (`ChooseLowest`). `NewBuildsPoolsOfRecord` states the
capacities and pool numbers of one record; `FullPoolRefuses` the refusal of
`objects-4`.

### OBJ-R02

[OBJ-R02](requirements.md#obj-r02), generations and retirement, is
`releaseCopy`: the next generation below $2^{64} - 1$ and the retirement at
it, with `Slot.current` $2^{64}$ for a retired slot. `GenerationsGrow`
states that no step lowers a current generation and that a stale reference
never becomes live again; `CountsAddUp` that the counts add up.

### OBJ-R03

[OBJ-R03](requirements.md#obj-r03), total resolution, is
`ObjectTable.resolve`, total on every reference, and `validateCapacities`,
whose check 2 refuses a process capacity of 0. `ResolveTotal` states that
the errors are only `WrongPool` and `StaleReference`; the type of `resolve`,
which returns no table, keeps every field unchanged.

### OBJ-R04

[OBJ-R04](requirements.md#obj-r04), the choice of slots, is
`ObjectTable.choose` with the ranges of [Choice](contract.md#identities-and-generations);
a retired slot is not free, so it is never chosen. `ChooseLowest` states the
rule for every table; the tests take the pools of `objects-6` and
`objects-1`.

### OBJ-R05

[OBJ-R05](requirements.md#obj-r05), the capacity record, is
`validateCapacities`: checks 2 to 5 in their order, check 5 with the pages
for other holders. Checks 1 and 6 and the order of the boot are the boot
wiring's. The tests take each limit and one beyond it, and a record that
breaks checks 4 and 5.

### OBJ-R06

[OBJ-R06](requirements.md#obj-r06), the storage carved at boot, is
`Capacities.allocations`, the eight allocations with their pages and owner
identities, and `Storage.fits`, by which `ObjectTable.new` takes exactly
the storage of its capacities. That the boot takes them from the page
ownership table, and the extents that it adds, are the boot wiring's.

### OBJ-R07

[OBJ-R07](requirements.md#obj-r07), the metadata quotas, is
`QuotaRecord` with its entries and `Capacities.rootLimits`; the order of a
creation, the quota before the shared capacity, is that of `Kernel.create`
and `Kernel.spawn`. `QuotaEntriesExact` states the exact effect of each
entry, and the tests the root's limits, their return after `LIFE` and the
refusals.

### OBJ-R08

[OBJ-R08](requirements.md#obj-r08), conservation, is the composed layer:
the three statements hold on every reachable state, and each transition
keeps each of them with the other functional invariants
(`<Transition>UsagesOwned`, `<Transition>UsagesAllocated`,
`<Transition>LimitsConserved`). The rejecting test shows that the entries
alone do not keep them, as the contract says of the vectors.

### OBJ-R09

[OBJ-R09](requirements.md#obj-r09), write-set transactions, is
`WriteSet` with its entries and the copies of `occupy` and `release`: an
error of any step of a transition, a check or a write entry on the copies,
discards the buffer and leaves the state as it was, and `FaultInjection`
states the failures of the write phase and its fault-injection point. A
pair is one write set, so no failure leaves half of it.

### OBJ-R10

[OBJ-R10](requirements.md#obj-r10), no change on failure, holds by the
type of every result and `FaultInjection`; `NoFailureCounted` states that
the audit counters count only committed operations, and
`FailuresLeaveNoTrace` that six refusals also refuse on the states between
successful transitions, which then give every field and counter of the
successes alone.

## Dependencies

- Lean core. No module of the specification imports Mathlib, the Aeneas
  library, a generated module or the specification of another component.
  `Basic.lean` imports Lean core alone, `Capacities.lean` and `Quota.lean`
  `Basic.lean`, `Table.lean` both, `WriteSet.lean` `Table.lean`,
  `Tokens.lean` `WriteSet.lean`, and `Kernel.lean` and `Witnesses.lean`
  `Tokens.lean`.
- The composed layer is aligned with the specifications of the components
  that compose these entries: the creation of objects and the boot of the
  root with `create`, `spawn` and `bootRoot`, with the counts of capability
  slots and private pages, by the
  [creation specification](../creation/specification.md); the destruction
  and the reap of processes with `releaseObject`, `count` and `reap`, whose
  `merge` comes before the release that clears the record of the target, by
  the [lifecycle specification](../lifecycle/specification.md), whose
  statements are planned; the capability tables with `releaseObject` at the
  last capability and `count` of capability slots by the
  [capabilities specification](../capabilities/specification.md); and
  `count` of committed VM pages and private pages of loaded images by the
  [VM specification](../../memory/vm/specification.md). Each shows that the
  projection of each of its transactions on the state of this component is
  a finite sequence of steps of the composed layer, none for a transaction
  that changes no item of this component, from the projection of the state
  before the transaction to that of the state after its write-back, such as
  one `releaseObject` for each object whose last capability a step of a
  revocation deletes. The VM specification states that the abstract counts
  of `Held` of committed VM pages and of private pages are those of its
  state; for the capability slots, the capabilities specification states
  that the abstract count of `Held` is at least the filled entries of the
  table, and the creation and lifecycle specifications state that the usage
  of capability slots is exactly the number of these entries
  (`SlotsExact`). That the code composes the entries so is the proof of
  object lifetimes, waits and sequential composition, by release 0.2; until
  then, Conservation of the three counted items in the kernel rests on that
  composition.
- The device-authority rules of the devices and DMA domain, which are to
  create device grants, each owned by the root, and to release them. No
  transition of the layer occupies a grant, so `Kernel.GrantsFree` holds
  of every reachable state of the layer but not of a kernel whose root
  holds grants. When their specification is aligned, the layer is to get
  the transitions of grants, and `Kernel.GrantsFree` is to be replaced by
  an invariant that the kernel keeps, such as that the owner of every grant
  is the root and that a process that owns a grant is not reaped; the
  statements of the reap and of the reachable states are then stated again
  with it.
- The checks of the capacity record of the address-space and VM
  components, `vm::check_config` among them, which the boot wiring runs
  before and after `validate_capacities`, and the pages for other holders,
  which it counts from the root's segment entries that `Directory::parse`
  has checked and from the `Config` of `vm::check_config`.
