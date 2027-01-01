---
specifications:
  - Krepi.Spec.Capabilities.Basic
  - Krepi.Spec.Capabilities.Table
  - Krepi.Spec.Capabilities.Lookup
  - Krepi.Spec.Capabilities.Derive
  - Krepi.Spec.Capabilities.Close
  - Krepi.Spec.Capabilities.Revoke
  - Krepi.Spec.Capabilities.Transfer
  - Krepi.Spec.Capabilities.Teardown
  - Krepi.Spec.Capabilities.Tokens
  - Krepi.Spec.Capabilities.Composed
  - Krepi.Spec.Capabilities.Witnesses
---

# Capabilities specification

The Lean specification of the `capabilities` component, written from its
[requirements](requirements.md) and [contract](contract.md) and never from
an implementation. It is an executable model: every definition is
computable and public (`@[expose]`), none is `noncomputable` or chooses
with `Classical.choice`, and none loops: the recursions of the model, the
walk from a target down its first children, the leaves that a step of a
revocation removes and the slots of a step of a teardown, are structural
on `MAX_DEPTH`, `REVOKE_BATCH` and the list of the slots of a batch, and
every other walk is over a path of at most `MAX_DEPTH` references. The
modules lie below
[`verification/Krepi/Spec/Capabilities/`](../../../../verification/Krepi/Spec/Capabilities/)
and import Lean core, the object table, tokens and composed layer of the
objects specification and the earlier modules of the component alone
([Dependencies](#dependencies)). The [proof path](proof.md) gives the proof
of the code against this specification, the formal target `capabilities`.

This page describes the modules of the state machine: the rights, the
errors, the handles, the entry references and the bounds; the entries, the
tables, the counts and the state, with `Tables::new` and `Tables::count`;
the lookup of a handle; derivation, copy and installation; close and the
deletion of an entry that the other write entries share; revocation in two
phases; the table side of a transfer; the steps of the teardown of a table;
the fields of the [state fields](contract.md#state-fields) as transactions
that hold a token; and the composed layer, the transactions of the kernel
that compose these entries on the state of the composed layer of the
[objects specification](../objects/specification.md#kernel), on whose
reachable states the invariants of the derivation links and of the counts
are stated and each transaction is aligned with the steps of that layer.
The 12 functions of the 11 rows of lines 86 to 96 of the
[entry table](contract.md#entry-points) are stated in the eight modules
from `Table` to `Teardown`; its other rows, which this specification does
not cover, are `Tables::in_subtree`, whose rule the
[waits specification](../../ipc-waits/waits/specification.md#release) states,
and the two reads of the capabilities that the next step removes, an open
obligation of the dispatch contract.
The invariants and the properties are stated in
[`verification/Krepi/SpecProperties/Capabilities/`](../../../../verification/Krepi/SpecProperties/Capabilities/),
`Invariants` and `Properties`, and the specification tests in `Stp` below
[`verification/Krepi/SpecTests/Capabilities/`](../../../../verification/Krepi/SpecTests/Capabilities/),
all on the statement side. Each proposition that a theorem is to prove is
a definition there, registered in
[`verification/statements.json`](../../../../verification/statements.json)
with its theorem below
[`verification/Krepi/Proofs/Capabilities/`](../../../../verification/Krepi/Proofs/Capabilities/),
which proves it
([statements and proofs](../../../formal-verification.md#statements-and-proofs)).
The witnesses that the specification is not vacuous are proved in
`Witnesses` and, for the composed layer and the tokens, at the end of
`Composed` and `Tokens` ([Witnesses](#witnesses)).
[`Krepi.SpecTests.Capabilities.Replay`](../../../../verification/Krepi/SpecTests/Capabilities/Replay.lean)
replays the cases of the
[vector file](../../../../verification/vectors/objects-capabilities/capabilities.vectors)
through the specification ([vector notation](#vector-notation)).

## Widths and quantifiers

The state of the component, `State`, is the object table of the objects
specification, the capability table of each process slot, by slot number,
and the count of capabilities of each object slot, by pool and slot
number. The object slots of the objects specification hold no count, so
the counts are held here; its process slots hold the quota record of their
process, which the entries charge and credit with `QuotaRecord.charge` and
`QuotaRecord.credit` of that specification. An entry that writes returns,
on success, the state after it with its result, and a failure returns one
error and nothing else, since a result is an
`Except CapabilityError α`: a refused call changes no entry, count, object
slot or quota record, and no counter of failures exists. The entries act
on the state as on the copies of the write set of their caller; the
write-set buffer, its staging, its commit and its discard belong to the
objects component and to the composing operation
([Readings of the contract](#readings-of-the-contract)). The modification
set of each entry, whose keys `Key` names ([Table](#table)):

| Entry | Writes |
| --- | --- |
| `Tables.new` | Nothing but the tables that it returns |
| `State.lookup`, `State.count` | Nothing |
| `State.install` | The entry; the object slot of its reference with its count; the quota record of the process of the table (`installKeys`) |
| `State.derive`, `State.copy`, `State.reserve` | The new entry; the source, whose last child changes and, for a move, its `moving`; the former last child of the source; the object slot with its count; the quota record of the process of the table that receives (`deriveKeys`, `reserveKeys`) |
| `State.close` | The entry; its live previous and next siblings, first and last children and nearest live ancestor; the object slot with its count; the quota record of the process of the table; for the last capability of an endpoint or a notification, the counts of its pool and the quota record of its owner, or the record of the kernel domain (`closeKeys`) |
| `State.revoke` | The target for the pending transition; for a step, the items of the deletion of each removed capability and the target; nothing for a completion at once (`revokeKeys`) |
| `State.commit` | The reservation; for a move, the items of the deletion of the source (`commitKeys`) |
| `State.abort` | The items of the deletion of the reservation; nothing when it is gone (`abortKeys`) |
| `State.teardownStep` | The items of the deletions of the filled entries of its batch, or of one step of a revocation (`teardownKeys`) |
| The transitions of `Composed.lean` | The state of the component through the entries that they compose, and the state of the composed layer of the objects component through its steps ([Composed](#composed)) |

Each entry is stated for all of its inputs at their machine widths:

| Value | Lean type | Range |
| --- | --- | --- |
| A handle | `UInt64` | $[0, 2^{64})$: its slot number is the low 16 bits, also one beyond the table, and its generation the high 48 bits, also 0 |
| A rights mask, a target slot, a badge, the record of a reply and the progress of a teardown that an entry takes | `UInt64` | $[0, 2^{64})$: also the masks 0, 32 and $2^{64} - 1$, and slots and progress beyond the table |
| The rights of an entry | `UInt8` | $[0, 2^{8})$; the entries write only well-formed masks of bits of the kind |
| The generation of a table slot | `UInt64` | $[0, 2^{64})$; the entries write at most $2^{48} - 1$, and a test may set any generation |
| The epoch of an entry | `UInt64` | $[0, 2^{64})$, the generation of a process or 0 |
| An entry reference | `EntryRef`: `UInt32`, `UInt64`, `UInt16`, `UInt64` | Every value, none and the references of entries of other processes among them |
| An object reference, a process that an entry names | `ObjectRef` of the objects specification | Every value, also one of another pool, of a slot beyond the pool or of another generation |
| A kind | `Kind` of the objects specification | The eight kinds, the VM region among them, which defines no right |
| A mode | `TransferMode` | Copy and move |
| The tables | `List (List Entry)`, by process slot | Every list, also one shorter or longer than the process pool, with tables of any length |
| The counts | `PerPool (List Nat)` | Every list; a count beyond its list is 0 |
| The object table | `ObjectTable` | Every value, also one that no entry built |
| The state of the composed layer | `Composed`: the `Kernel` of the objects specification, the tables and the counts | Every value |

Inside a definition arithmetic is on `Nat`, which does not wrap, and every
rule that compares with a power of two compares the exact value: the slot
and generation of a handle as the remainder and the quotient of its value
by $2^{16}$, the largest generation $2^{48} - 1$ and a well-formed mask
below 32. A count is a `Nat`; a generation written back is the exact value
plus one, below $2^{48}$, as `UInt64.ofNat`. The functions are total, so
"for every input the entry returns" holds of the specification by
construction. The results that the contract fixes are those on states that
the invariants describe ([Invariants](#invariants)), which the statements
take as hypotheses.

## Model

### Basic

[`Basic.lean`](../../../../verification/Krepi/Spec/Capabilities/Basic.lean):
the shared values. The bits of a rights mask by their names for each kind,
from OBSERVE to CREATE; `kindRights`, the bits that each kind defines, 31
for a process, 15 for a thread, an endpoint, a notification and a device
grant, 3 for the device directory, 1 for a reply and none for a VM region,
which no capability names; `objectKind`, the kind with which the reference
of an entry resolves, the thread for a reply; `Rights.holds` and
`Rights.wellFormed`, a mask that is not 0 and below 32. `CapabilityError`,
the seventeen errors of the [error table](contract.md#errors) in its
order, `InvalidConfiguration`, `WrongPool` and `StaleReference` of the
objects component among them, and `object`, which carries any other error
of an entry of the objects component that an entry meets in its write
phase, with `CapabilityError.name` and `ofObject`. `Handle.slot`,
`Handle.generation` and `Handle.make`, $g \cdot 2^{16} + s$; `EntryRef`,
the four fields of an entry reference, and `EntryRef.none`, at table
generation 0; `MAX_DEPTH` = 16, `REVOKE_BATCH` = 4, `WRITE_SET_ITEMS` =
37 and `TABLE_GENERATION_MAX` = $2^{48} - 1$; and `TransferMode`,
`RevokeResult`, with `again` and `complete`, `AbortResult`, with `aborted`
and `gone`, and `TeardownResult`, with the next progress or `complete`.

### Table

[`Table.lean`](../../../../verification/Krepi/Spec/Capabilities/Table.lean):
the entries, the state and rows 1 and 11. `EntryState` holds the five
states of an entry and `RevocationMark` the mark; an `Entry` holds the
fields of [Derivation links](contract.md#derivation-links) in their order,
its path as the list of the references that the array holds, nearest
first, without the unused ones. `Entry.cleared` keeps a state, a generation
and an epoch alone; `Entry.fresh` is empty at generation 1 with the epoch
0; `Entry.deleted` empties an entry at its next generation, or retires it
at $2^{48} - 1$, with its epoch. `State.view` gives the entry of a slot as
a process sees it: the entry when its epoch is the generation of the
process, empty at generation 1 when it is another, and retired where the
table holds no entry ([Handles](contract.md#handles), Generations).
`refAt` and `Entry.ref` give entry references; `State.live`, that a
reference is not none and its entry is filled with both of its
generations; `State.reservedAt`, that it names a reservation so;
`State.update` changes the entry of a live reference and nothing else;
`State.nearest`, the first live reference of a path; and
`State.markedAncestor`, that a live reference of a path names a marked
entry. `State.countAt`, `setCount` and `addCount` read and change the
counts, a reply counting for no object; `State.charge` and `credit` charge
and credit one capability slot of the ordinary class to the quota record
of a process slot, with the errors of the objects component.
`Key` names the items of [Check and execute](contract.md#check-and-execute),
an entry, an object slot with its count, the counts of a pool, the quota
record of a process and the record of the kernel domain, and
`State.SameOutside` says that a state equals another outside the items of
a list of keys. `Tables.new` refuses storage of another size than the
process capacity times `capability_slots` entries with
`InvalidConfiguration` and gives one table of `capability_slots` fresh
entries for each process slot; `State.init` adds the counts 0 of every
slot of every pool. `State.count` gives the count of a live reference, or
`WrongPool` when no pool has its pool number and the error of `resolve`
for the kind of that pool otherwise.

### Lookup

[`Lookup.lean`](../../../../verification/Krepi/Spec/Capabilities/Lookup.lean):
row 2 and the resolution of a handle that every entry which takes one
makes. `Checks` holds what an operation checks: the kind of check 4, or
none; whether it makes check 5; the rights of check 6; and whether it is a
`revoke`, which check 7 lets continue on its own mark.
`State.resolveHandle` makes the eight checks of
[Lookup](contract.md#lookup) in their order, each with its error, and
gives the slot and the entry; it writes nothing. `Checks.lookup` makes all
eight; `Checks.source` takes any kind and GRANT with the requested rights,
for `derive`, `copy` and `reserve`; `Checks.close` makes checks 1 to 3, 7
and 8; and `Checks.revoke` checks 1 to 3 and 6 to 8 with REVOKE.
`State.lookup` gives a `Found`, the entry reference, the object and the
badge, and `State.resolveKeys` the items that a resolution reads: the
entry, the entries of the live references of its path and its object
slot, at most 17 entries and one slot. `Use` lists the operations of
other components that look up a handle, with the kind (`Use.kind`) and the
right (`Use.right`) that each needs, CONTROL for the forced kill, the reap
and the binding of a thread and OBSERVE for the queries and the
subscription of a process ([Rights](contract.md#rights)), and
`State.lookupFor` looks up a handle for one of them.

### Derive

[`Derive.lean`](../../../../verification/Krepi/Spec/Capabilities/Derive.lean):
rows 3, 4 and 7. `State.place` fills a slot with a `Capability`, its
state, kind, rights, object, badge and path, as the last child of a
parent, none for a root entry: the entry at the generation that the slot
has for the process, with the generation of the process as its epoch; the
former last child of the parent, which becomes its previous sibling; the
last child of the parent and, when it had none, its first child; the count
of the object; and the charge of one capability slot. `State.childPath` is
the reference of the source followed by the live references of its path;
`State.newPath` refuses a path longer than `MAX_DEPTH` with
`DepthExceeded`; and `State.checkTarget` refuses a target slot that holds a
capability (`SlotOccupied`) or has retired (`GenerationExhausted`).
`State.derive` checks its rights mask (`InvalidRights`) and the range of
its target slot (`InvalidSlot`), resolves its source with GRANT and the
requested rights, checks the badge (`InvalidBadge`), the target and the
depth, and places a child with the requested rights and the badge, or the
badge of the source for the badge 0. `State.copy` checks in the same
order without a mask and a badge and gives the child the rights and the
badge of the source. `State.install` checks its mask, which holds only
bits of the kind (`InvalidRights`), the range of its slot, its reference
with `resolve` for `objectKind` of the kind, a record of 0 for every kind
but a reply (`InvalidBadge`) and the target, and places a root entry with
the record of a reply in its `badge` field. Each gives the handle of the
new capability. `placeKeys`, `deriveKeys` and `installKeys` are the items
of their write sets.

### Close

[`Close.lean`](../../../../verification/Krepi/Spec/Capabilities/Close.lean):
row 5 and the deletion of a filled entry. `State.unlink` takes an entry
out of its sibling chain with its children in its place, in their order:
the previous sibling, or the nearest live ancestor as the end of the
chain, then points to the first child, and the last child to the next
sibling; it changes links alone, so the liveness of every reference
stays. `State.release` is the release of an object at its last capability:
the effect of `release` of the objects component on its slot and the
counts of its pool, written back, and the credit of one endpoint or
notification, ordinary, to its owner, the kernel domain or a live process.
`State.dropCount` takes one from the count of the object of a deleted
entry that is not a reply and whose reference is live, and releases an
endpoint or a notification whose count that makes 0. `State.remove`
deletes the filled entry of a slot: unlinked, the `moving` of the source of
a reservation for a move cleared while that source is live with this
reservation in it, emptied or retired, one capability slot credited to the
process of the table, and `dropCount`. `State.close` makes the checks of
`Checks.close` and then `remove`; `removeKeys` and `releaseKeys` are the
items of the deletion, at most 10.

### Revoke

[`Revoke.lean`](../../../../verification/Krepi/Spec/Capabilities/Revoke.lean):
row 6. `State.leafFrom` follows live first children from a reference, at
most `MAX_DEPTH` times; `State.hasChild`, that the entry has a live first
child; `State.removeLeaves` removes at most $n$ leaves below a target, one
after the other, each by `remove`, with the keys of their deletions; and
`State.revokeStepKeyed` is one step: at most `REVOKE_BATCH` leaves, then,
when the target has no child left, the mark cleared and `complete`, and
`again` otherwise. `State.revoke` makes the checks of `Checks.revoke` and
then completes at once for an unmarked target without a child, sets the
mark of an unmarked target with a child and gives `again`, the pending
transition, or makes one step for a marked target. A call makes one
transaction and reads no interrupt
([Readings of the contract](#readings-of-the-contract)). `revokeKeys` is
the target for the pending transition and the keys of a step.

### Transfer

[`Transfer.lean`](../../../../verification/Krepi/Spec/Capabilities/Transfer.lean):
rows 8 and 9. `State.reserve` checks its mask and the range of the receive
slot, resolves the source of the sender's table with GRANT and the
requested rights, checks the receive slot of the receiver's table and the
depth, and places a child of the source in the receiver's table, reserved
for a copy or a move, with the requested rights and the badge of the
source; for a move it records the reservation in the `moving` of the
source. It gives the entry reference of the reservation.
`State.checkCommit` refuses a reservation that is not reserved at both of
its generations, or one for a move whose source is not live with it in its
`moving` (`TransferGone`), and then one with a marked live ancestor
(`RevocationPending`); `State.commit` makes the reservation usable and, for
a move, removes the source, and gives the receiver's handle. `State.abort`
removes a reservation still reserved at both of its generations and gives
`aborted`, or `gone` with nothing written. `reserveKeys`, `commitKeys` and
`abortKeys` are the items of their write sets.

### Teardown

[`Teardown.lean`](../../../../verification/Krepi/Spec/Capabilities/Teardown.lean):
row 10. `State.batch` is the slots from the progress up to
`REVOKE_BATCH` more, within the table; `State.pendingTarget?` the lowest
slot of the batch whose entry, as the dying process sees it, is usable and
marked; and `State.closeBatch` removes the filled entries of a batch in
ascending order. `State.teardownStep` refuses a progress that is not below
`capability_slots` (`InvalidSlot`); when the batch holds a pending target
it makes one step of the revocation of the lowest one and gives the same
progress, and otherwise it closes the batch and gives the progress
`REVOKE_BATCH` higher, or `complete` from the last batch. `teardownKeys`
is the items of its write set.

### Tokens

[`Tokens.lean`](../../../../verification/Krepi/Spec/Capabilities/Tokens.lean):
the rows of the [state fields](contract.md#state-fields). `Tokens` says
which tables, pools and quota records a transaction holds;
`Tokens.covers` that they cover a key: an entry needs the token of its
table, an object slot and the counts of a pool the token of the pool, the
quota record of a process the tokens of the process pool and of the
record, and the record of the kernel domain its token; and `Tokens.hold`
gives the result of an entry when the tokens cover every key that it reads
and writes, and none otherwise. Each entry but `Tables::new` has a
transaction `<entry>Under` whose keys are those that its resolution reads
and its write set names, among them the tables of the ancestors that a
lookup reads and of a receiver. `Tables.newOnBoot` runs `Tables::new` on
the boot CPU before any token exists. With one CPU the executing CPU holds
every token, `Tokens.executing`, and every transaction is the entry
itself. Two witnesses at the end of the module show the transactions not
vacuous ([Witnesses](#witnesses)).

### Composed

[`Composed.lean`](../../../../verification/Krepi/Spec/Capabilities/Composed.lean):
the composed layer. The invariants of the derivation links and the counts
do not hold of the entries alone on any state: an entry trusts the state
that the entries before it left, and the processes that it names are
checked by its composer. The layer states the effect of the transactions
that compose these entries on the state of this component and on the state
of the composed layer of the objects component, so that the invariants are
statements on the states that they reach, without a premise. Its state,
`Composed`, holds the `Kernel` of the objects specification, whose table
is the object table on which the entries act, with the tables and the
counts. A transaction of a write entry checks that each process that it
names resolves, with `WrongPool` or `StaleReference`, as its composer does
(`Composed.run`), and then runs the entry; `Composed.after` writes back the
object table, adds the slots that it released to the audit counters and
changes the abstract count of capability slots of each process, `Held`, by
the filled entries of its table that it added or deleted.

| Transition | Composes | Projection to the objects layer |
| --- | --- | --- |
| `install` | The installation of the first capability of an object, of the root's first capabilities, of a reply capability and of a device grant | One `count` of one capability slot charged to the process of the table |
| `derive`, `copy` | The operations `derive` and `copy` | One `count` charged to the caller |
| `reserve` | The reservation of a capability that a message carries, or of an initial capability of a child | One `count` charged to the receiver |
| `commit` | The commit point of a message, or the commit of an initial capability | None for a copy; the deletion of the source for a move |
| `abort` | The end of a transfer without its commit | The deletion of the reservation; none when it is gone |
| `close` | The operation `close`, and the close of a reply capability once its reply is sent | The deletion of the entry |
| `revoke` | A call of the operation `revoke` | None for the pending transition and a completion at once; the deletions of a step |
| `teardownStep` | A step of the destruction of a process | The deletions of the batch, or of a step of a revocation |
| `kernel` | A step of the composed layer of the objects component that this layer admits | The step itself |

The deletion of an entry projects to one `count` of one capability slot
credited to the process of its table, and the deletion of the last
capability of an endpoint or a notification to one `releaseObject` of the
ordinary class with that process as the holder, which releases the object,
credits its owner and credits the holder one capability slot; a step of a
revocation or of a teardown deletes up to four entries and so projects to
up to four steps. `Composed.admits` enables a step of the objects layer
that is not the projection of such a transaction: not a `count` of
capability slots nor a `releaseObject` with a holder, and a reap only of a
process whose table holds no filled entry, since the destruction of a
process closes its table first; a `releaseObject` without a holder, in a
step of the destruction of the owner of the object, clears the count of
its slot (`State.clearReleased`). `Composed.apply` enables the
transactions of the write entries once the root has booted;
`Composed.Step` is a successful transition with any arguments; and
`Composed.Reachable`, with the two constructors `init` and `step`, holds
of `Composed.init` for any successful `ObjectTable.new` and `Tables.new`
and of every state that a step reaches from a reachable one. A failed
transition adds no state.

**Projection and alignment.** The projection of a state, `Composed.project`,
is its `Kernel`. `ObjectStep` is a step `count` of one capability slot,
charged or credited, or a step `releaseObject` of the ordinary class with
a holder; `ObjectSteps` is a finite sequence of them, none included; and
`Composed.Projects c c'` says that the projection of `c'` follows from that
of `c` by such a sequence. The statement `ReachableProjects` states that
each transaction of a write entry from a reachable state projects so
([Invariants](#invariants)): the effect of the transactions of this
component on the object table, the quota records and the abstract counts of
capability slots equals the steps `count` and `releaseObject` of the
objects layer, from the projection of the state before the transaction to
that of the state after its write-back. The layer is wider than the
kernel: it takes the processes, slots and rights of each entry as
arguments and admits sequences that the composers never make; the boot of
the root, a creation and a spawn charge capability slots for the first
capabilities of their objects without filling an entry here. The lower
layer of the
[creation specification](../creation/specification.md#the-two-layers)
replaces these three by transactions that fill the entries with `install`,
`reserve` and `commit`, and keeps every other transition of this layer. It
states of its reachable states, and proves, that the usage of capability slots
is the number of the filled entries (`SlotsExact`), that the charge of an entry
into an empty slot succeeds (`ReachableChargeCovered`), and that a process
whose table is empty counts no capability slot
(`ReachableEmptyCountsNone`). In this layer alone the
usage of capability slots of a process can exceed its filled entries: the
charge of an entry into an empty slot can fail with `QuotaExceeded`; the
last step of a teardown can leave the process counting capability slots;
and the reap of such a process then fails with `InvalidState` of the
objects component, whose release of a process slot takes only a quota
record that counts no usage but its page-table pages, while this layer
admits no step of capability slots that credits them, so the layer never
reclaims the process slot. The layer also admits the creation of an
endpoint or a notification in the control class, which no contract makes:
the creation component allocates them in the ordinary class
([endpoints](../creation/contract.md#endpoints),
[notifications](../creation/contract.md#notifications)), and its
specification states that nothing is charged to their control usage
(`OrdinaryOnly`). A deletion credits the owner of such an object at its last
capability in the ordinary class all the same, as the contract states, so
the deletion fails with `InvalidState` of the objects component when the
owner's ordinary usage of the item is 0, and otherwise credits the ordinary
class for an object of the control class. Rights, the states
of the lifetime of a process, waits, IPC and the drains of device grants
are not modelled. The transitions are not entries of the target
`capabilities`: no code refines them here
([proof path](proof.md#not-proved)).

### Invariants

[`Invariants.lean`](../../../../verification/Krepi/SpecProperties/Capabilities/Invariants.lean):
the invariants of the state of the component and of the composed layer and
the statements of their establishment and preservation. It imports
`Composed.lean`. A structural invariant states the shape of the values
that the entries write; a functional invariant states what the state means.
Every invariant is a bounded quantification over the lists of a value, its
tables, entries, pools and slots, so it is decidable in the specification.
The column "Boot check" says whether the kernel can check the invariant at
boot, or at any time, on the state of this component and the object table
alone.

| Invariant | Kind | States | Established by | Preserved by | Read by | Decidable | Boot check |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `State.WellFormed` | Structural, of the state | At most $2^{16}$ slots in a table; one table of `capability_slots` entries for each process slot; one count for each slot of each pool; every entry shaped (`Entry.shaped`): a generation from 1 to $2^{48} - 1$, the largest when retired; an entry that is not filled keeps only its state, generation and epoch; a filled one has rights that are not 0 and that its kind defines, a path of at most 16 references, and a badge of 0 unless it names an endpoint or is a reply | `Tables::new` and the state after it (`NewWellFormed`, `InitWellFormed`) | Each write entry (`InstallWellFormed` to `TeardownStepWellFormed`); each transition; `ReachableWellFormed` | Every entry that reads an entry by its slot numbers; the 16-bit slots of handles and entry references; the functional invariants | Yes | Yes, on the tables and the counts |
| `Composed.WellFormed` | Structural, of the composed layer | A well-formed state and one abstract count for each process slot | `ComposedInitHolds` | Each transition (`ComposedInstallKeeps` to `ComposedCountKeeps`); `ReachableWellFormed` | `Composed.HeldCovers` | Yes | Its state part, `State.WellFormed`; the abstract counts are state of the composed layer of the objects component |
| `State.EpochsMatch` | Functional | Every entry's epoch is at most the generation of its process slot, below it when the slot is free; a filled entry's epoch is the generation of the process that occupies the slot | `InitEpochsMatch` | Each write entry, with the processes that it names live (`<Entry>EpochsMatch`); each transition, a reap only of a process whose table holds no filled entry | `State.view`, by which a process sees only its own entries; `RefsFresh` under a fill; `GenerationsGrow` | Yes | Yes, on the tables and the process slots |
| `State.ObjectsFresh` | Functional | Every filled entry names a slot of the pool of the kind of its object, at a generation at most that of the slot, below it when the slot is free | `InitObjectsFresh` | Each write entry; each transition, a creation allocating only a free slot | `State.Counted` after a creation; `CountIsHolders` | Yes | Yes, on the tables and the object slots |
| `State.RefsFresh` | Functional | Every reference that a filled entry holds, its `moving`, links and path, names the entry at its generations or an earlier state of the slot | `InitRefsFresh` | Each write entry | `LinksMatch`, `ChildrenListed` and `PathsMatch` under a fill: a new entry makes no reference that an entry holds live | Yes | Yes, on the tables |
| `State.LinksMatch` | Functional: derivation links | The links of every filled entry are none or live and match in both directions: sibling chains with the same nearest live ancestor, first and last children with it as their ancestor, and the ends of a chain as the first and last child of that ancestor; and every chain has two ends, also one whose entries have no live ancestor: the siblings after an entry, as many as the filled entries, do not come back to it | `InitLinksMatch` | Each write entry | The deletion of an entry, whose children take its place between its two neighbours, neither of them the entry itself; the filling as the last child; the walk of a step of a revocation | Yes | Yes, on the tables, quadratic in the entries |
| `State.ChildrenListed` | Functional: derivation links | The siblings from the first child of every filled entry end at its last child before they repeat and are exactly the filled entries whose nearest live ancestor it is | `InitChildrenListed` | Each write entry | `RevokeEmptiesSubtree`; the post-order walk of a revocation, which reaches every descendant | Yes | Yes, on the tables, quadratic in the entries |
| `State.PathsMatch` | Functional: paths | After each live reference of the path of a filled entry, its live references are those of the path of the entry that it names | `InitPathsMatch` | Each write entry | The check of the depth, which counts the live ancestors; the nearest ancestor after a deletion; no entry in its own path | Yes | Yes, on the tables |
| `State.Attenuated` | Functional: attenuation | Every filled entry has the kind and object of its nearest live ancestor, no right that it lacks, and its badge unless that is 0 | `InitAttenuated` | Each write entry | `RightsNeverGrow`; the property test of [CAPS-R04](requirements.md#caps-r04) | Yes | Yes, on the tables |
| `State.Counted` | Functional: counts | The count of every slot of every pool is the number of filled entries other than replies of the kind of the pool that name it at its current generation | `InitCounted` | Each write entry; each transition, a release clearing the count of its slot | `Tables::count`; the release at the last capability; `CountIsHolders` | Yes | Yes, on the tables, the counts and the object slots |
| `State.UsageCovers` | Functional: capability slots | The usage of capability slots of each process slot's record in the ordinary class, in which the entries and the steps of the objects layer charge and credit them, is at least the filled entries of its table, and a table of a slot without a record holds none | `InitUsageCovers` | Each write entry; each transition | The credit of the capability slot of a deletion, by `close`, a step of a revocation or of a teardown, `abort` or the commit of a move, which then does not fail | Yes | Yes, on the tables and the records |
| `State.MarksShaped` | Functional: marks | An entry is marked only while it is usable and not the source of a move | `InitMarksShaped` | Each write entry | Check 7 and the continuation of `revoke`; the pending target of a step of a teardown | Yes | Yes, on the tables |
| `State.MovesMatch` | Functional: moves | A source's `moving` names a reservation of a move at both generations whose path starts with the source, which is usable; a reservation of a move whose source is live is that source's `moving` | `InitMovesMatch` | Each write entry | The checks of `commit` (`TransferGone`); the deletion of a reservation, which clears the `moving` of its source | Yes | Yes, on the tables |
| `Composed.HeldCovers` | Functional, of the composed layer | The abstract count of capability slots of each process slot is at least the filled entries of its table | `ComposedInitHolds` | Each transition; `ReachableHolds` | `ReachableProjects`, whose credits of capability slots do not exceed the abstract counts | Yes | No: the abstract counts are state of the composed layer of the objects component |

`State.Holds` is the conjunction of the eleven functional invariants of
the state, the hypothesis of their preservation by the entries, and
`Composed.Holds` adds `Composed.HeldCovers`. `State.Step` is a successful
call of a write entry with any arguments whose processes resolve, the
check of its composer; `commit` and `abort` name no process. The 142
statements of the module are in five groups:

- **Establishment**, 13: `NewWellFormed` and `InitWellFormed`, that
  `Tables::new` and the state after `ObjectTable::new` and `Tables::new`
  are well-formed, and one statement for each functional invariant of that
  state, `Init<Invariant>`.
- **Write entries**, 108: for each of the nine write entries, `install`,
  `derive`, `copy`, `close`, `revoke`, `reserve`, `commit`, `abort` and
  `teardownStep`, one lemma that it keeps the state well-formed,
  `<Entry>WellFormed`, and one statement for each functional invariant that
  it keeps that invariant on a well-formed state where all of them hold,
  `<Entry><Invariant>`, such as `CloseLinksMatch`.
- **Termination**, 2: `RevokeTerminates`, that a call of `revoke` that
  ends with `again` lowers twice the filled entries and the mark of the
  target (`State.revokeMeasure`), and `TeardownTerminates`, that a step of
  a teardown completes only from the last batch and otherwise gives a
  progress within the table above its own, or equal to it with a lower
  measure (`State.revocationMeasure`) when it makes a step of a revocation
  pending in its batch. Neither needs that no other call runs between two
  steps.
- **The composed layer**, 16: `ComposedInitHolds`, that the state after
  `ObjectTable::new` and `Tables::new` is well-formed with its invariants,
  and for each of the fifteen transitions, the nine transactions and the
  steps `bootRoot`, `create`, `spawn`, `releaseObject`, `reap` and `count`
  of the objects layer, one statement that it keeps them,
  `Composed<Transition>Keeps`.
- **Reachable states**, 3: `ReachableWellFormed`, `ReachableHolds` and
  `ReachableProjects`, with no premise but `Composed.Reachable`.

### Properties

[`Properties.lean`](../../../../verification/Krepi/SpecProperties/Capabilities/Properties.lean):
the cross-cutting properties, each a registered statement. The module
imports `Composed.lean` and not `Invariants`, so a property that needs an
invariant is stated on the reachable states of the composed layer, where
the invariants hold.

| Property | States | Requirements | Contract |
| --- | --- | --- | --- |
| `RightsNeverGrow` | `derive`, `copy` and `reserve` give a capability of the kind and the object of its source with no right that the source lacks; `copy` keeps its rights and badge, `derive` the badge of a source that has one and `reserve` the badge | [CAPS-R02](requirements.md#caps-r02), [CAPS-R04](requirements.md#caps-r04) | [Derivation and badges](contract.md#derivation-and-badges), Only attenuation and Badges |
| `RevokeEmptiesSubtree` | On a reachable state, a call of `revoke` that reports completion leaves its target live with its mark clear, and no filled entry has the target in its path | [CAPS-R07](requirements.md#caps-r07) | [Revocation](contract.md#revocation), Subtree and Completion |
| `WritesWithinKeys` | On a reachable state, each write entry that succeeds leaves every item outside the keys of its write set as it was | [CAPS-R11](requirements.md#caps-r11) | [Check and execute](contract.md#check-and-execute) |
| `ClosedHandleRefused` | After `close` of a handle, every lookup of it fails, and its slot is empty at a higher generation or retired | [CAPS-R01](requirements.md#caps-r01), [CAPS-R06](requirements.md#caps-r06) | [Handles](contract.md#handles), Generations; [Close](contract.md#close) |
| `GenerationsGrow` | On a reachable state, no transition lowers the generation of a slot of the table of a process that is live after it, as that process sees it | [CAPS-R01](requirements.md#caps-r01) | [Handles](contract.md#handles), Generations |
| `DeletionsBounded` | A call of `revoke` and a step of a teardown fill no entry and delete at most `REVOKE_BATCH` filled entries | [CAPS-R07](requirements.md#caps-r07), [CAPS-R09](requirements.md#caps-r09) | [Work bounds](contract.md#work-bounds) |
| `TeardownClearsBatch` | A step of a teardown whose batch holds no pending target leaves no capability in any slot of its batch | [CAPS-R09](requirements.md#caps-r09) | [Teardown of a table](contract.md#teardown-of-a-table) |
| `CountIsHolders` | On a reachable state, the count that `Tables::count` gives for a live object is the number of filled entries other than replies that name it | [CAPS-R10](requirements.md#caps-r10) | [Capability counts](contract.md#capability-counts) |

`WritesWithinKeys` is stated on the reachable states: the release of an
object writes its slot as `release` of the objects component does, which
clears the quota record of the slot, and that record is already clear for
a slot of an endpoint or a notification only by an invariant of the
objects layer, so the write leaves the record as it was on the reachable
states alone. That a failure changes nothing holds in the
specification by the type of a result: an entry that fails returns an
error and no state, and `lookup` and `count` return values and no state,
so the caller keeps the state that it had. In the code, the refinement
theorems of the target `capabilities` state it for each entry
([obligations](proof.md#capabilities)): a failure leaves the changed counts
as they were, and the buffer keeps every key that it held with its copy and
gains at most the keys that the call stages, whose copies are those of the
object table; a key that names no item has no copy that the specification
reads.

### Specification tests

[`Stp.lean`](../../../../verification/Krepi/SpecTests/Capabilities/Stp.lean):
for each requirement, one input that the specification must accept, with
the result that it must give, and one that it must reject, with the error
or the outcome that it rules out. Each test is a proposition, registered in
`statements.json` with its theorem in `Krepi.Proofs.Capabilities.Stp`, and
quotes the words of the criterion of its requirement that it instantiates.
The expected results are literals written from the requirements and the
contract; none is computed by the specification. A case runs its steps on
a fixture of
[`Builder.lean`](../../../../verification/Krepi/SpecTests/Capabilities/Builder.lean):
`F`, of `processes=3 threads=3 endpoints=1 notifications=1
capability_slots=8 reserved_processes=1 reserved_threads=1`, or `F18`,
the same with 18 capability slots for the deep chains; the root's pair is
in the reserved tails, and A and B, with their threads TA and TB, in
process and thread slots 0 and 1. The objects that a case creates are
owned by A. The criteria of CAPS-R07 and CAPS-R11 name interrupts and
fault injection: the specification reads no interrupt, so an interrupted
revocation is the same sequence of calls as one that is not, and the
errors of the write phase that fault injection gives are not modelled;
their tests instantiate the rest of the criterion.

| Requirement | Test | Input | Result |
| --- | --- | --- | --- |
| [CAPS-R01](requirements.md#caps-r01) | Accepted: `HandlesAccepted` | A capability in A[0], closed and filled again; a slot closed at $2^{48} - 1$; the teardown and release of A and a new process in its slot | `0@1`, then `0@2`; the slot retires; the new process gets `0@1` |
| [CAPS-R01](requirements.md#caps-r01) | Rejected: `HandlesRejected` | The handle `0@1` after the reuse of slot 0; the handle 0; the retired slot; A's handle in B's table | `StaleHandle`, `StaleHandle`, `GenerationExhausted`; `NoCapability` in B's table |
| [CAPS-R02](requirements.md#caps-r02) | Accepted: `RightsAccepted` | Every mask of the bits of a process, a thread, an endpoint and a notification derived from a capability with all of them; a reply looked up with REPLY | Exactly the requested rights; the reply found |
| [CAPS-R02](requirements.md#caps-r02) | Rejected: `RightsRejected` | The masks 0, 32 and $2^{64} - 1$; CREATE on a thread; RECEIVE from SEND and GRANT; a derivation from a reply; an installation with a bit that the kind lacks; the forced kill with OBSERVE alone | `InvalidRights`, `PermissionDenied` |
| [CAPS-R03](requirements.md#caps-r03) | Accepted: `LookupAccepted` | A lookup of A[1], derived from E with SEND and GRANT and the badge 7 | The entry of A[1], E and the badge 7 |
| [CAPS-R03](requirements.md#caps-r03) | Rejected: `LookupRejected` | For each pair of consecutive checks with different errors, a handle that breaks both | The error of the earlier check, from `InvalidHandle` to `RevocationPending` |
| [CAPS-R04](requirements.md#caps-r04) | Accepted: `AttenuationAccepted` | The badge 7 set on a send capability from E, then a copy, a derivation with the badge 0 and a transfer to B | The badge 7 and the rights SEND and GRANT kept by each |
| [CAPS-R04](requirements.md#caps-r04) | Rejected: `AttenuationRejected` | A derivation or a reservation with RECEIVE from A[1]; a badge on a capability that has one or on a thread capability | `PermissionDenied`; `InvalidBadge` |
| [CAPS-R05](requirements.md#caps-r05) | Accepted: `DepthAccepted` | A chain of 16 copies below A[0] in `F18`; the close of A[8] and a copy of A[16] | A path of 16 references; the copy succeeds |
| [CAPS-R05](requirements.md#caps-r05) | Rejected: `DepthRejected` | A copy, a derivation or a reservation from A[16] | `DepthExceeded` |
| [CAPS-R06](requirements.md#caps-r06) | Accepted: `CloseAccepted` | The close of A[0] with A[1] below it; the close of A[1] after the release of E | `0@2` for the slot; A[1] looked up with SEND; the close succeeds |
| [CAPS-R06](requirements.md#caps-r06) | Rejected: `CloseRejected` | The closed handle; a capability whose object has been released | `NoCapability`; `StaleReference` until it is closed |
| [CAPS-R07](requirements.md#caps-r07) | Accepted: `RevokeAccepted` | Three calls of `revoke` of A[0] with a chain of eight copies below it in `F18` | `again` with the mark set; `again` with A[8] to A[5] removed; completion with A[4] to A[1] removed and A[0] usable and unmarked |
| [CAPS-R07](requirements.md#caps-r07) | Rejected: `RevokeRejected` | After the first call, a lookup, a derivation, a close and a revocation of A[3] and a derivation from A[0] | `RevocationPending` |
| [CAPS-R08](requirements.md#caps-r08) | Accepted: `TransferAccepted` | A copy committed, a move committed and a move aborted from A[0] to B | B's `0@1` with A[0] kept; B's `0@1` with A[0] deleted; A[0] usable with its rights |
| [CAPS-R08](requirements.md#caps-r08) | Rejected: `TransferRejected` | A lookup of the reservation by B; the commit of a move under a pending revocation, after its completion and after the teardown of B; an abort after the commit | `NoCapability`; `RevocationPending`; `TransferGone`; `gone` |
| [CAPS-R09](requirements.md#caps-r09) | Accepted: `TeardownAccepted` | A chain of twelve capabilities across A and B; the teardown of A | Two steps, from 0 to 4 and to completion; A empty with no capability slot counted; B[5] looked up with E; the count of E 6 |
| [CAPS-R09](requirements.md#caps-r09) | Rejected: `TeardownRejected` | A step whose batch holds the target of a pending revocation; a progress at the end of the table | The progress unchanged with the target not closed; `InvalidSlot` |
| [CAPS-R10](requirements.md#caps-r10) | Accepted: `CountsAccepted` | E with three capabilities and a reply for TA; the close of the three | The count 3 of E and none for TA; E released, its count `StaleReference` and A's usage of endpoints 0 |
| [CAPS-R10](requirements.md#caps-r10) | Rejected: `CountsRejected` | The close of two of the three; the release of E with its capabilities in their slots | The count 1 and E not released; no count holds back the release |
| [CAPS-R11](requirements.md#caps-r11) | Accepted: `NoChangeAccepted` | Refused calls between the steps of a case | A's usage of 2 capability slots, the handle `1@1` and the count 2 of E as without them |
| [CAPS-R11](requirements.md#caps-r11) | Rejected: `NoChangeRejected` | One refused call for each of `InvalidRights`, `InvalidSlot`, `SlotOccupied`, `NoCapability`, `TransferGone`, `WrongPool` and `InvalidSlot` of a teardown | Each error with no state |

### Witnesses

[`Witnesses.lean`](../../../../verification/Krepi/Spec/Capabilities/Witnesses.lean):
the 98 theorems that witness that the specification is not vacuous
([specifications](../../../formal-verification.md#specifications)). For
each of the 12 functions of lines 86 to 96 of the entry table, one input
on which it succeeds, with the values that it gives (`<function>Ok`), and
the result `gone` of `abort` (`abortGone`); and for each of the 68 errors
that the contract gives a function, one input on which it fails with that
error (`<function><Error>`). The inputs at the limits of the rules are among
them: the mask 0 and a mask with a bit that the kind does not define, a
slot and a progress at the end of the table, a slot retired at
$2^{48} - 1$ and a path of sixteen references. Thirteen witnesses give the
order of the errors: for each of
the seven pairs of consecutive checks of `lookup` whose errors differ, and
for the six pairs of consecutive errors of `derive` in the order of the
[error table](contract.md#errors), an input that breaks both, with the
error of the earlier, such as `lookupInvalidHandleBeforeNoCapability` and
`deriveGenerationExhaustedBeforeDepthExceeded`; `SlotOccupied` and
`GenerationExhausted` cannot hold together, since a filled slot is not
retired. `revokeNoChildrenOk` and `revokePendingOk` give the two other
forms of the success of `revoke`, the completion at once and the pending
transition, and `notAlwaysRejecting` and `notAlwaysSucceeding` refute the
two variants that reject or accept every input. The inputs are the states
of the composed witnesses and states that change one of them, among them a
path of sixteen references that no sequence of entries makes but that the
entries take.

The 12 theorems at the end of `Composed.lean`, in
`Krepi.Spec.Capabilities.ComposedWitnesses`, witness the transitions on the
table of a record with `processes=3 threads=3 endpoints=1 notifications=1
device_grants=1 capability_slots=8` and its reserves, on the states `s0` to
`s11` of one sequence: the boot of the root, the creations of A and B and
of the endpoint E of the root, the installation of E into A[0], a
derivation into A[1] with the badge 7, a move of A[1] into B[0] and its
commit, the pending transition and the one step of a revocation of A[0],
and the close of A[0], the last capability of E. For each transaction a
state on which it succeeds with the fields that it changes, and refusals:
an installation before the boot of the root, into a filled slot and for a
stale process; a step of capability slots and a reap of a process whose
table holds an entry, which the layer does not admit; `installProjects` and
`closeProjects`, the projections of an installation to one `count` and of
the close of the last capability of E to one `releaseObject`; and
`reachableClosed`, that the last state is reachable. The 2 theorems at the
end of `Tokens.lean`, in `Krepi.Spec.Capabilities.TokenWitnesses`, show
that with the tokens of the executing CPU `close` and `derive` are the
entries, and without them are not enabled. They are registered with their
modules, not with the target. Every witness is proved in its module, by
`decide +kernel` or, for the tokens, by `rfl` and its cases, and its
expected values are literals worked out from the contract.

## Design decisions

### Readings of the contract

Where the contract leaves a rule open, the specification takes the reading
below. A row whose reading the contract now states names the section that
states it; the other rows remain readings of the specification.

| Reading | Contract | Basis |
| --- | --- | --- |
| An entry is one structure of its eight fields, its five link fields and its mark; its `rights` hold the mask in 8 bits, its generation is held in 64 bits and the entries write at most $2^{48} - 1$, its path is the list of the references of its array without the unused ones, and an empty or retired entry has the first kind, which no entry reads | [Derivation links](contract.md#derivation-links) | The widths of the field table; an empty or retired entry "keeps only its `state`, `generation` and `epoch`" |
| A slot whose entry has another epoch than the generation of the process reads as empty at generation 1 for that process, without a write, and a slot beyond the list of a table reads as retired | [Handles](contract.md#handles), Generations | "is empty at generation 1 for that process, whatever it held for an earlier one" |
| The entries do not resolve the processes that they take: the caller is the process of the running thread, and the composing operation names a live process for the others; the composed layer checks each, with `WrongPool` or `StaleReference` | [Terms](contract.md#terms), Caller; [Errors](contract.md#errors) | The error table gives no error of a process argument |
| The errors of an entry of the objects component that an entry meets in its write phase are returned as they are, `QuotaExceeded` and `InvalidState` in `object`; `WriteSetFull` and the fault-injection points are not modelled, and the item counts of the write sets are the bounds that the tests of the implementation reach | [Check and execute](contract.md#check-and-execute) | The write phase of the contract allows `WriteSetFull`, `QuotaExceeded` of the charge of a capability slot, `InvalidState` of a credit beyond the usage or of an item without a copy, and the fault-injection points. The contract has the charge of a capability slot never fail, since the table and the limit have the same size and the target slot is empty; the invariants bound the usage of capability slots from below only, and the composed layer charges the first capabilities without filling an entry, so `QuotaExceeded` of the charge remains, on the reachable states of that layer too, and is excluded on those of the lower layer of the [creation specification](../creation/specification.md#the-two-layers) ([CAPS-R10](#caps-r10)). The invariants exclude `InvalidState` of the credit of a capability slot. The states of the kernel exclude that of a release, by the [conservation](../objects/contract.md#metadata-quotas) of the objects component and the creation of endpoints and notifications in the ordinary class; the composed layer, which is wider, does not ([Composed](#composed)) |
| The write set of an entry is the list of the keys of its items, and an entry changes nothing outside them (`State.SameOutside`) | [Check and execute](contract.md#check-and-execute) | The write-set table by the items of the objects contract |
| `TransferPending` holds exactly when the `moving` of the entry is not none; `commit` checks `TransferGone` before `RevocationPending`; the deletion of a reservation of a move, by `abort`, a step of a revocation or a step of a teardown, clears the `moving` of its source only while that source is live with this reservation in it | [Transfer](contract.md#transfer); [Errors](contract.md#errors) | The places of the two errors in the order of errors; "for a move whose source is live" of Abort; the frozen vectors `caps-quota-4` and `caps-transfer-6` |
| A deletion that leaves the count of an endpoint or a notification 0 releases it in its write set and credits its owner one item of the ordinary class; the deletion of an entry whose reference is stale, or of a reply, changes no count | Now stated in [Capability counts](contract.md#capability-counts), Release at the last capability | The creation component allocates these objects in the ordinary class; the [objects contract](../objects/contract.md#terms) keeps the control class for named paths of the kernel. The composed layer admits a creation in either class, where the credit of the ordinary class does not fit an object of the control class ([Composed](#composed)) |
| The charge of a capability slot to the process of a table, `State.charge`, and its credit at a deletion, `State.credit`, are of the ordinary class | [Derivation and badges](contract.md#derivation-and-badges); the deletions from [Close](contract.md#close) to [Teardown of a table](contract.md#teardown-of-a-table) | The contract names `QuotaRecord::charge` and the credit without a class; the [objects contract](../objects/contract.md#terms) passes the control class only on the paths of the kernel that their contracts name, and the steps of the objects layer charge and credit capability slots in the ordinary class ([Kernel](../objects/specification.md#kernel)). `State.UsageCovers` bounds the filled entries of a table by this usage |
| A call of `revoke` makes one transaction and reads no interrupt: the pending transition and every step that leaves a capability in the subtree end the call with `Again`; the step that removes the last capability of the subtree, or finds the subtree empty, clears the mark and reports completion; a target without a child completes at once without a mark | Now stated in [Revocation](contract.md#revocation), Continuation and progress | The [dispatch](../../runtime-sdk/dispatch/contract.md#execution-again) reads the preemption points so; the lifecycle contract's kill and the VM contract's release end their steps alike |
| A step of a teardown whose batch holds the target of a pending revocation makes one step of the revocation of the lowest such slot and gives the same progress; otherwise it deletes the filled entries of the batch in ascending order, without the refusals of `close` | [Teardown of a table](contract.md#teardown-of-a-table) | "the step instead makes one step of the revocation of the lowest such slot and returns `next` unchanged" |
| The composed layer charges the first capability slots of the boot of the root, a creation and a spawn without filling an entry, which the lower layer of the [creation specification](../creation/specification.md#the-two-layers) fills; it admits no step of capability slots and no release with a holder from the objects layer alone, a release without a holder clears the count of its slot, and a reap takes only a process whose table holds no filled entry | [Teardown of a table](contract.md#teardown-of-a-table), End; [Capability counts](contract.md#capability-counts), Counts | The destruction of a process closes its table before the release of its process slot; a release clears the count with the other fields of the slot |
| The alignment of a transaction is a finite sequence of steps of the objects layer, none included, from the projection of the state before it to that of the state after its write-back; the deletion of the last capability of an endpoint or a notification is one `releaseObject` with the process of the table as the holder | [Capability counts](contract.md#capability-counts) | The steps `count` and `releaseObject` of the objects layer ([Kernel](../objects/specification.md#kernel)); a step of a revocation or of a teardown deletes up to four entries |
| The quota record of a process, in its process slot, is written under the tokens of the process pool and of the record; `Tables::new` runs before any token exists | [State fields](contract.md#state-fields) | The objects contract's tokens of a slot and of a record |
| The rights that the operations of other components need are the constants of `Use`, which are not entries; the entries that this specification states remain the twelve functions of lines 86 to 96 of the entry table | [Rights](contract.md#rights), Rights of an operation | "a constant of the operation and never an argument" |
| The feature document `krepi.kernel.capabilities` covers the component, and the statements name it | [Requirements](requirements.md) | The key `features` of the page |

### Vector notation

The vector file holds the cases of
[legacy test vectors](contract.md#legacy-test-vectors), with the lines of
`objects-7` of the
[objects contract](../objects/contract.md#legacy-test-vectors): one line
for each call of an entry that a test makes and each value that its row
asserts, with the output that it asserts, in the order of the test. An
input holds the whole test up to the case, fields separated by single
spaces:

| Field | Meaning |
| --- | --- |
| `table=` | The fields of the capacity record that the fixture sets, `<name>=<value>` joined by `,`, with the names of the objects contract's field table: the table that `ObjectTable::new` builds for them at the first pool number 1, the tables of `Tables::new`, the root's pair in the reserved tails and the processes A, B, C and D with their threads in process and thread slots 0 to 3, as far as the pools hold them |
| `do=` | The earlier calls of the test, `-` for none, joined by `;`, run in order, their outputs dropped |
| `call=` | The call of the case |

A call is `<name>(<arguments>)`, the arguments joined by `,`. A process is
`A`, `B`, `C` or `D`, or a reference; a reference is
`<pool>:<slot>:<generation>`, with the pool numbers 1 to 6 of the process,
thread, endpoint, notification, device-directory and device-grant pools,
so that T, the thread of C, is `2:2:1`; a handle is `<slot>@<generation>`;
a rights mask is `all`, a decimal value or names of rights joined by `+`,
such as `send+grant`. The entries are
`install(X,<slot>,<reference>,<kind>,<rights>)`, with `,<record>` for a
reply; `derive(X,<handle>,<rights>,<slot>)`, with
`,<badge>` for a badge; `copy(X,<handle>,<slot>)`; `close(X,<handle>)`;
`lookup(X,<handle>,<kind>,<rights>)`; `count(<reference>)`;
`reserve(X,<handle>,<rights>,<mode>,Y,<slot>)`; `commit(Y,<reservation>)`
and `abort(Y,<reservation>)`, the reservation named by its slot and
generation in the table of Y; `send(X,<handle>,<rights>,Y,<slot>)` and
`move(...)`, a reservation of a copy or a move and its commit;
`revoke(X,<handle>)`, the calls of `revoke` until one reports completion;
`teardown_step(X,<next>)`, one step; and `teardown(X)`, the steps from
progress 0 to completion. The reads of a test are `usage(X)`, the usage of
capability slots of X; `slot(X,<slot>)`, a slot of the table of X as X
sees it; `object(<pool>,<slot>)`, the state, generation and count of a
slot of the object table; and `validate(<fields>)`,
`validate_capacities` of the objects component for a record of those
fields. The writes of the other components that a test makes are
`create(X,endpoint)` and `create(X,notification)`, an object owned by X and
charged to its item; `release(<reference>)`, the release of the slot of an
object, which clears its count; `release_pair(<process>,<thread>)`;
`pair()`; and `set_generation(X,<slot>,<generation>)`, a generation that a
test sets.

The output of a call is `ok`, followed by its fields, or `err=<error>`:
`install`, `derive` and `copy` give `handle=<handle>`; `reserve` gives
`reservation=<slot>@<generation>`; `commit`, `send` and `move` give
`received=<handle>`; `lookup` gives `object=<reference> badge=<n>`; `count`
gives `count=<n>`; `revoke` and `teardown` give `ok` once complete;
`teardown_step` gives `next=<n>` or `complete`; `usage` gives `usage=<n>`;
`slot` gives `state=<state> generation=<n>`; `object` gives
`state=<state> generation=<n> count=<n>`; `create` gives
`object=<reference>` and `pair` gives `process=<reference>
thread=<reference>`; the others give `ok` alone. `abort` gives `aborted` or
`gone`, without `ok`. A call followed by `.` and the name of a field of its
output gives that field alone. An input whose fixture cannot be built, or
that names an unknown call, process, kind, mode, pool or field, gives
`malformed`. A row that asserts the count of an object after its release
reads it from the slot of the object, `object(<pool>,<slot>)`, whose count
the release clears, since `count` of the released reference gives
`StaleReference`. The replay writes each output in this canonical form, so
that the driver compares it with the expected output as text.

### Vector disposition

Of the 38 vectors of [legacy test vectors](contract.md#legacy-test-vectors)
and `objects-7` of the objects contract, the vector file holds all 39, in
389 cases, with no vector that does not apply.

| Disposition | Vectors | Reason |
| --- | --- | --- |
| Replayed, 37 | `caps-admission-1` to `-8`; `caps-endpoint-admission-1`, `-2`, `-4` and `-5`; `caps-endpoint-lifetime-1` to `-5`; `caps-lifetime-1` to `-9`; `caps-quota-1` to `-4`; `caps-transfer-1` to `-7` | Every case of an entry of this component is a line |
| Replayed in part, 2 | `caps-endpoint-admission-3`; `objects-7` | The first: the installation of an endpoint of another table, `WrongPool`, which the fixture of one table does not hold; its stale endpoint is a line. The second: the creation of a thread, the terminations, the wait and the retention, operations of other components, and that the one process stays allocated and alive, which the objects and lifecycle components keep and the fixture holds; the installations, lookups and derivations with OBSERVE are lines |

The comments of the vector file name the source of each vector, its number
of cases and the part that a vector replayed in part leaves out. The
replay module checks one case of each of the 39 vectors in a guard, and
the whole file is replayed through the same `replay` by the driver of
`cargo xtask formal vectors`.

## Contract correspondence

Each row of lines 86 to 96 of the [entry table](contract.md#entry-points)
and the Lean definitions that state its functions, below
`Krepi.Spec.Capabilities`:

| Line | Entry | Lean |
| ---: | --- | --- |
| 86 | `Tables::new` | `Tables.new` with `Entry.fresh`; `State.init` with `zeroCounts` |
| 87 | `Tables::lookup` | `State.lookup` with `State.resolveHandle`, `Checks.lookup` and `Found` |
| 88 | `Tables::derive` | `State.derive` with `State.newPath`, `State.checkTarget` and `State.place` |
| 89 | `Tables::copy` | `State.copy`, as `derive` |
| 90 | `Tables::close` | `State.close` with `State.remove`, `State.unlink`, `State.dropCount` and `State.release` |
| 91 | `Tables::revoke` | `State.revoke` with `State.revokeStepKeyed`, `State.removeLeaves` and `State.leafFrom` |
| 92 | `Tables::install` | `State.install` with `State.place` |
| 93 | `Tables::reserve` | `State.reserve` with `State.place` |
| 94 | `Tables::commit` and `Tables::abort` | `State.commit` with `State.checkCommit`; `State.abort` |
| 95 | `Tables::teardown_step` | `State.teardownStep` with `State.batch`, `State.pendingTarget?` and `State.closeBatch` |
| 96 | `Tables::count` | `State.count` |

The rules of the contract and the definitions that state them:

| Contract | Lean |
| --- | --- |
| [Terms](contract.md#terms): table, entry, capability, kind, handle, entry reference, caller, derivation tree, nearest live ancestor, subtree, reservation, step, count | `State.tables`, `Entry`, `Capability`, `Kind`, `Handle.slot` and `Handle.generation`, `EntryRef` with `State.live`, the caller of each entry, the links and path of `Entry`, `State.nearest`, the descendants that `State.removeLeaves` reaches, `EntryState.reservedCopy` and `reservedMove`, `State.revokeStep` and `State.teardownStep`, `State.countAt` |
| [Handles](contract.md#handles) | `Handle.make`, `State.view`, `Entry.deleted`, `State.place`; `State.EpochsMatch`, `ClosedHandleRefused`, `GenerationsGrow` |
| [Rights](contract.md#rights) | The bits, `kindRights`, `Rights.holds`, `Rights.wellFormed`, `Use` with `Use.kind` and `Use.right` |
| [Lookup](contract.md#lookup) | `State.resolveHandle` with the four `Checks`; `State.lookup` |
| [Derivation links](contract.md#derivation-links) | The fields of `Entry`; `State.childPath`, `State.nearest`, `State.place`, `State.unlink`; `State.LinksMatch`, `State.ChildrenListed`, `State.PathsMatch` |
| [Derivation and badges](contract.md#derivation-and-badges) | `State.derive`, `State.copy`, `State.install`; `State.Attenuated`, `RightsNeverGrow` |
| [Close](contract.md#close) | `State.close`, `State.remove`, `State.unlink`; `ClosedHandleRefused` |
| [Revocation](contract.md#revocation) | `State.revoke` and the step of `Revoke.lean`; `State.MarksShaped`, `RevokeTerminates`, `RevokeEmptiesSubtree`, `DeletionsBounded`; the drains and the settlement of waits are not stated ([Requirement correspondence](#requirement-correspondence)) |
| [Transfer](contract.md#transfer) | `State.reserve`, `State.checkCommit`, `State.commit`, `State.abort`; `State.MovesMatch` |
| [Teardown of a table](contract.md#teardown-of-a-table) | `State.teardownStep`; `TeardownTerminates`, `TeardownClearsBatch`, `DeletionsBounded` |
| [Capability counts](contract.md#capability-counts) | `State.addCount`, `State.dropCount`, `State.release`, `State.count`; `State.Counted`, `CountIsHolders`; the composed layer and `ReachableProjects` |
| [Errors](contract.md#errors) | `CapabilityError` with `ofObject`; the order of each entry is that of its definition; the order witnesses |
| [Check and execute](contract.md#check-and-execute) | Each entry checks every rule before it returns a state; `Key`, the key lists of the entries and `State.SameOutside`; `WritesWithinKeys` |
| [Work bounds](contract.md#work-bounds) | `MAX_DEPTH`, `REVOKE_BATCH` and `WRITE_SET_ITEMS`; the walks bounded by them; `DeletionsBounded` |
| [Determinism](contract.md#determinism) | Every definition is a function of its arguments, the slots and badges among them; the order of removal of `State.removeLeaves` and `State.closeBatch` |
| [State fields](contract.md#state-fields) | The transactions of `Tokens.lean` |

## Requirement correspondence

Each requirement, the definitions that state it, its registered statements,
its specification tests and its vectors. The last row is the section of
liveness, time and performance of the requirements, which has no ID.

| Requirement | Stated by | Registered statements | Specification tests | Vectors | Not stated by the specification |
| --- | --- | --- | --- | --- | --- |
| [CAPS-R01](requirements.md#caps-r01) | `Handle.slot`, `Handle.generation`, `State.view`, `Entry.deleted`, `State.place` | `State.EpochsMatch` and its statements, `ClosedHandleRefused`, `GenerationsGrow` | `HandlesAccepted`, `HandlesRejected` | `caps-admission-2` and `-7`, `caps-lifetime-5`, `caps-endpoint-lifetime-5` | - |
| [CAPS-R02](requirements.md#caps-r02) | The bits, `kindRights`, `Rights.wellFormed`, `Checks`, `Use`, `State.derive`, `State.install` | `Entry.shaped` in `State.WellFormed`, `RightsNeverGrow` | `RightsAccepted`, `RightsRejected` | `caps-admission-1`, `-3` and `-4`; `objects-7` | That CONTROL authorizes the forced kill and the reaping by the owner of a process and OBSERVE its queries and the subscription to its death notification: the operations are the lifecycle component's, carried by the proof of object lifetimes, waits and sequential composition by release 0.2; `Use` fixes the right that each needs |
| [CAPS-R03](requirements.md#caps-r03) | `State.resolveHandle`, `State.lookup` | `WritesWithinKeys` | `LookupAccepted`, `LookupRejected` | `caps-admission-2`, `caps-endpoint-admission-1`, `caps-lifetime-5`, `caps-transfer-1` | - |
| [CAPS-R04](requirements.md#caps-r04) | `State.derive`, `State.copy`, `State.reserve`, `State.childPath` | `State.Attenuated` and its statements, `RightsNeverGrow` | `AttenuationAccepted`, `AttenuationRejected` | `caps-admission-4` and `-5`, `caps-endpoint-admission-2`, `caps-transfer-5` | - |
| [CAPS-R05](requirements.md#caps-r05) | `MAX_DEPTH`, `State.newPath`, `State.childPath` | `State.PathsMatch` and its statements | `DepthAccepted`, `DepthRejected` | `caps-lifetime-6` | - |
| [CAPS-R06](requirements.md#caps-r06) | `State.close`, `State.remove`, `State.unlink` | `CloseLinksMatch`, `CloseChildrenListed` and the other statements of `close`, `ClosedHandleRefused` | `CloseAccepted`, `CloseRejected` | `caps-admission-6`, `caps-lifetime-1`, `caps-endpoint-lifetime-1` | - |
| [CAPS-R07](requirements.md#caps-r07) | `State.revoke`, `State.revokeStepKeyed`, `State.removeLeaves`, `State.markedAncestor` | The statements of `revoke`, `RevokeTerminates`, `RevokeEmptiesSubtree`, `DeletionsBounded` | `RevokeAccepted`, `RevokeRejected` | `caps-lifetime-1` and `-7`, `caps-endpoint-lifetime-1`, `caps-transfer-4` | That every call that waits through the subtree settles as revoked, and that every mapping derived from it has been removed with its TLB invalidation completed: the waits, IPC and device-authority components', carried by the proof of object lifetimes, waits and sequential composition by release 0.2, the completion of a TLB invalidation on other CPUs by the proof of the SMP primitives and of the concurrency backend |
| [CAPS-R08](requirements.md#caps-r08) | `State.reserve`, `State.commit`, `State.abort` | The statements of the three, `State.MovesMatch` | `TransferAccepted`, `TransferRejected` | `caps-quota-1` to `-4`, `caps-transfer-1` to `-7` | That the capability and its message become visible together, the IPC component's |
| [CAPS-R09](requirements.md#caps-r09) | `State.teardownStep` | The statements of `teardownStep`, `TeardownTerminates`, `TeardownClearsBatch`, `DeletionsBounded` | `TeardownAccepted`, `TeardownRejected` | `caps-lifetime-4` and `-6`, `caps-endpoint-lifetime-5`, `caps-transfer-6` | The order of the teardown among the steps of a destruction, the lifecycle component's; and that after the last step the table holds no capability and the process counts no capability slot, carried by the proof of object lifetimes, waits and sequential composition by release 0.2: the steps state the former four slots at a time, resting on the composers filling no entry of a dying table, and the latter follows from it by `ReachableEmptyCountsNone` of the [creation specification](../creation/specification.md#invariants) ([Dependencies](#dependencies)) |
| [CAPS-R10](requirements.md#caps-r10) | `State.addCount`, `State.dropCount`, `State.release`, `State.count`; the composed layer | `State.Counted` and its statements, `State.UsageCovers`, `CountIsHolders`, `ReachableProjects` | `CountsAccepted`, `CountsRejected` | `caps-endpoint-admission-1` and `-4`, `caps-endpoint-lifetime-3` and `-4` | That no count holds back the reclamation of a process, a thread or a device grant, which the lifecycle component and the device-authority rules reclaim, carried by the proof of object lifetimes, waits and sequential composition by release 0.2; and that the charge of a capability slot never fails: the invariants bound the usage of capability slots from below only, and `ReachableChargeCovered` of the [creation specification](../creation/specification.md#invariants) states it on the layer in which a creation fills its entries ([Dependencies](#dependencies)) |
| [CAPS-R11](requirements.md#caps-r11) | Every entry, whose failure returns its error alone | `WritesWithinKeys` | `NoChangeAccepted`, `NoChangeRejected` | `caps-admission-4` and `-5`, `caps-endpoint-admission-2`, `caps-transfer-5` | The discard of the buffer and the fault-injection points, those of the objects component's [write-set transactions](../objects/contract.md#write-set-transactions) |
| [Liveness, time and performance](requirements.md#liveness-time-and-performance) | Every definition is total and no entry loops; a revocation and a teardown are calls and steps of bounded work | `RevokeTerminates`, `TeardownTerminates`, `DeletionsBounded` | None | Every case returns | The time of an entry and the time between two calls of a long operation |

### CAPS-R01

[CAPS-R01](requirements.md#caps-r01), handles, is the encoding of a handle
in `Handle.slot` and `Handle.generation`, the view of a table for the
process that occupies its process slot and the generation that a deletion
gives. `ClosedHandleRefused` and `GenerationsGrow` state that a stale
handle never names a capability again while its process lives, for every
generation, $2^{48} - 1$ among them, which the host tests reach only by a
generation that a test sets.

### CAPS-R02

[CAPS-R02](requirements.md#caps-r02), rights, is the bits that each kind
defines, the well-formed masks, the rights of each operation in `Use` and
the checks of `derive` and `install`. The tests derive every mask of a
process, a thread, an endpoint and a notification, and look up a reply
capability, which cannot be derived. The operations that CONTROL and
OBSERVE authorize are those of the
lifecycle component; the specification fixes the right that each needs.

### CAPS-R03

[CAPS-R03](requirements.md#caps-r03), lookup, is `State.resolveHandle`, the
eight checks in their order, which writes nothing; the order witnesses and
`LookupRejected` take each pair of consecutive checks with different
errors.

### CAPS-R04

[CAPS-R04](requirements.md#caps-r04), attenuation and badges, is the child
that `derive`, `copy` and `reserve` place below their source, with no right
that the source lacks and its badge set once. `State.Attenuated` states it
of every filled entry against its nearest live ancestor on every reachable
state, which the property test of the contract only samples.

### CAPS-R05

[CAPS-R05](requirements.md#caps-r05), derivation depth, is `State.newPath`
with `MAX_DEPTH` = 16 over the live references of the path of the source,
so a closed ancestor does not count; `State.PathsMatch` keeps the paths of
the descendants consistent with those of their live ancestors.

### CAPS-R06

[CAPS-R06](requirements.md#caps-r06), close, is `State.remove`: the slot
free at once at its next generation, the children of the entry in its
place with their paths and rights, and a capability whose object has gone
refused with `StaleReference` until its holder closes it.

### CAPS-R07

[CAPS-R07](requirements.md#caps-r07), revocation in two phases, is
`State.revoke`: the mark of the pending transition, the refusals of check 7
for the subtree and for the target but a continuing `revoke`, the steps of
at most four capabilities in post-order and the completion that clears the
mark. Each call that does not complete ends with `again` and reads no
interrupt, so an interrupted revocation is the same sequence of calls as an
uninterrupted one; `RevokeTerminates` gives its measure. The settlement of
the waits and the drains are parts of the composing operations.

### CAPS-R08

[CAPS-R08](requirements.md#caps-r08), transfer, is the reservation in the
receiver's table, invisible to every lookup, its commit and its abort, and
`State.MovesMatch`, by which the source of a move and its reservation name
each other while both live. A revocation and a teardown remove a
reservation as `abort` does, and a deleted source is never restored.

### CAPS-R09

[CAPS-R09](requirements.md#caps-r09), the teardown of a table, is
`State.teardownStep`, with its progress an argument and its result:
`TeardownClearsBatch` and `TeardownTerminates` state that a step with no
pending target among its slots clears them and that the steps end, so the
steps empty the table while no composer fills an entry of it, and the
capabilities that the dying process gave keep their rights and their
ancestors in other tables, since a deletion moves the children into its
place. That the process then counts no capability slot is not stated here,
where the first capabilities of a process are charged without filling an
entry: `SlotsExact` and `ReachableEmptyCountsNone` of the [creation
specification](../creation/specification.md#invariants) state it of a
process whose table is empty, and are proved. The proof of
object lifetimes, waits and sequential composition carries by release 0.2
that the table is empty after the last step ([not
proved](proof.md#not-proved)).

### CAPS-R10

[CAPS-R10](requirements.md#caps-r10), counts and the last capability, is
`State.Counted` with the release of an endpoint or a notification in the
write set of the deletion that makes its count 0, and the alignment of
each transaction with the steps `count` and `releaseObject` of the objects
layer (`ReachableProjects`), by which the capability slots charged and
credited here are the abstract counts of that layer. `State.UsageCovers`
keeps the ordinary usage of capability slots at least the filled entries,
so a credit of a deletion does not fail. That the charge never fails is not
stated here, where the usage can exceed the filled entries while the first
capabilities of a process are charged without an entry. The lower layer of
the [creation specification](../creation/specification.md#invariants)
states it: there every entry that a creation charges is filled, the usage
is the number of the filled entries (`SlotsExact`) and the limit the size
of the table (`SlotLimits`), so the charge of an entry into an empty slot
succeeds (`ReachableChargeCovered`). These are proved there, not here ([not
proved](proof.md#not-proved)).

### CAPS-R11

[CAPS-R11](requirements.md#caps-r11), no change on failure, holds by the
type of every result; `WritesWithinKeys` states that a success changes only
its write set. The tests refuse each kind of error and show that refused
calls leave the later results as they are.

## Dependencies

- Lean core and the objects specification. `Basic.lean` imports
  `Krepi.Spec.Objects.Table`, and through it the objects modules `Basic`,
  `Capacities` and `Quota`; `Table.lean` imports `Basic.lean`,
  `Lookup.lean` `Table.lean`, `Derive.lean` `Lookup.lean`, `Close.lean`
  `Derive.lean`, `Revoke.lean` and `Transfer.lean` `Close.lean`,
  `Teardown.lean` `Revoke.lean`, since a step of a teardown makes a step of
  a pending revocation, `Tokens.lean` `Teardown.lean`, `Transfer.lean` and
  `Krepi.Spec.Objects.Tokens`, `Composed.lean` `Tokens.lean` and
  `Krepi.Spec.Objects.Kernel`, the seven modules of the objects
  specification, and `Witnesses.lean` `Composed.lean`. No module imports
  Mathlib, the Aeneas library, a generated module or the specification of
  a component other than objects. A change of the objects specification
  changes the meaning of the references, the resolution, the quota records
  and the composed layer of this one.
- The composed layer aligns the transactions of this component with the
  steps `count` of capability slots and `releaseObject` with a holder of
  the composed layer of the objects component, which that specification
  leaves to the capability tables
  ([dependencies](../objects/specification.md#dependencies)). The first
  capabilities that the boot of the root, a creation and a spawn charge are
  filled by the lower layer of the [creation
  specification](../creation/specification.md#firstcaps), which composes
  the occupation of the slots with `install`, `reserve` and `commit` in
  place of those three steps; that specification aligns each entry that
  creates an object with one of them. The reap of a process is aligned by
  the [lifecycle specification](../lifecycle/specification.md), in the
  statement `ReapProjects`. A destruction tears down the table of the
  process before its reap, and by the invariant `Swept` of that
  specification, a process past the teardown holds no filled entry; that
  the last step of a teardown leaves an empty table rests on these
  statements, which are proved.
- The composing operations: the dispatch, which composes `derive`, `copy`,
  `close` and `revoke` with the settlement of waits and the drains of a
  revocation; the IPC component, which composes `install` of a reply,
  `close` of a reply, `reserve`, `commit` and `abort` with its messages;
  the creation component, with `install`, `reserve` and `commit`; and the
  lifecycle component, which orders the steps of a teardown among the steps
  of a destruction and stores their progress
  ([open obligations](contract.md#open-obligations)).
- The objects component for the object table, the quota records and the
  write sets in which the composers stage the items of these entries.
