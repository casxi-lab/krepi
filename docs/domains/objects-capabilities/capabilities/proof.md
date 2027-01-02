---
targets:
  - capabilities
planned: []
---

# Capabilities proof path

The proof path of the `capabilities` component: the target that refines
the [specification](specification.md) of the [contract](contract.md), the
premises of its theorems with the guards that keep them, the code shapes
that the implementation adopts so that the tools translate it into code a
proof can rely on, its trusted boundary, its mutants and what no theorem
states. The target is registered in `verification/targets.json` as a
formal target, with its roots, the functions that it proves and reaches,
its obligations, its proof modules and its mutants in one part
([proof targets](../../../formal-verification.md#proof-targets)), and the
gate verifies it.

The statements of the specification itself, its invariants, its properties
and its specification tests, among them those of its composed layer, are
registered in
[`verification/statements.json`](../../../../verification/statements.json)
and proved below
[`verification/Krepi/Proofs/Capabilities/`](../../../../verification/Krepi/Proofs/Capabilities/)
([statements and proofs](../../../formal-verification.md#statements-and-proofs)).
They are not obligations of the target: the refinement theorems of the
target take the invariants that they need as hypotheses
([premises](#premises)). The 12 refinement statements of the roots are
registered there as well, each with the refinement theorem that proves it,
which is the first theorem of the obligation of its root. The composed
layer of the specification, on whose reachable states the invariants hold
and each transaction is aligned with the steps of the objects layer
([Composed](specification.md#composed)), is not a target: no function of
this component implements its transitions, which the composing components
implement, so it has no root, no mutant and no refinement here.

## Targets

### capabilities

| Field | Value |
| --- | --- |
| Name | `capabilities`, formal |
| Module | `Capabilities`, the namespace of the generated definitions |
| Feature | `krepi.kernel.capabilities`, [capabilities](../../../features/kernel/capabilities.md), whose `theorems` are the refinement theorems of the roots |
| Entries | The 11 rows of the [entry table](contract.md#entry-points), lines 86 to 96 of the contract: one target, not split, since the rows are at most 12; none is excluded, since the module has no `unsafe` code, assembly or MMIO, and the effects of its operations on other components are not parts of its entries; that of line 97, `Tables::in_subtree`, is outside the target ([open obligations](contract.md#open-obligations)) |
| Roots | The 12 functions that these 11 rows name, below |
| Budget | One part, with a budget of 1,500 s ([cluster and budget](#cluster-and-budget)) |

The roots are the full paths of the functions that these 11 rows of the
entry table name, in the crate `krepi_kernel` of the root package and its
module `capabilities` ([extractability](contract.md#extractability)): its
`start_from`. The value types `Tables`, `Entry`, `Handle`, `EntryRef`,
`Rights` and `CapabilityError` and the constants `MAX_DEPTH` and
`REVOKE_BATCH` are not roots: the extraction reaches them through the
functions that use them. `Tables::commit` and `Tables::abort` are two
functions of one row.

| Line | Functions | Roots |
| ---: | ---: | --- |
| 86 | 1 | `krepi_kernel::capabilities::Tables::new` |
| 87 | 1 | `krepi_kernel::capabilities::Tables::lookup` |
| 88 | 1 | `krepi_kernel::capabilities::Tables::derive` |
| 89 | 1 | `krepi_kernel::capabilities::Tables::copy` |
| 90 | 1 | `krepi_kernel::capabilities::Tables::close` |
| 91 | 1 | `krepi_kernel::capabilities::Tables::revoke` |
| 92 | 1 | `krepi_kernel::capabilities::Tables::install` |
| 93 | 1 | `krepi_kernel::capabilities::Tables::reserve` |
| 94 | 2 | `krepi_kernel::capabilities::Tables::commit`, `krepi_kernel::capabilities::Tables::abort` |
| 95 | 1 | `krepi_kernel::capabilities::Tables::teardown_step` |
| 96 | 1 | `krepi_kernel::capabilities::Tables::count` |

**Obligations.** One for each root: its refinement theorem states that, for
every input of its machine widths
([widths and quantifiers](specification.md#widths-and-quantifiers)) and
under the premises below that its inputs need, the function returns the
value that its specification gives, or fails with the error that its
specification gives in the same order. `Tables::new` writes every entry of
its storage, or fails and leaves the storage as it was, and `lookup` and
`count` write nothing. A write entry that succeeds leaves in the copies of
the buffer and in the changed counts of `Tables` the state of its
specification, related to them by the representation of the values
(`StateRepr`). One that fails leaves the changed counts as they were and
every key and copy that the buffer held, and the buffer still stands, with
the tables, for the state before the call. In both outcomes the call adds
to the buffer exactly the keys that it stages and that the buffer did not
hold (`Wrote`): the keys of its write set when it succeeds, and also when
the charge of a capability slot fails, which comes after its checks; and
the process slot of its table alone when a check refuses it or when it has
nothing to change. The composer discards the buffer and the changed counts
with a failed operation. `revoke` refines `State.revoke` call by call, the
pending transition, a step or the completion at once, and `teardown_step`
refines `State.teardownStep` step by step; that a revocation or a teardown
ends is the statements `RevokeTerminates` and `TeardownTerminates` of the
specification, not of the target. Every loop of a function is bounded by
the [work bounds](contract.md#work-bounds) of its entry, so each refinement
theorem shows that the function returns.

The refinement theorems lie below
`Krepi.Proofs.Capabilities.Refinement`, in four modules, `Tables`,
`Derivation`, `Transfer` and `Deletion`, that restate theorems about the
generated functions that other modules there prove, so that the build of a
mutant fails in those modules, and the modules that import a module that
fails are not built. The obligations hold the public theorems of these
modules that name a definition that Aeneas generated for a function or a
constant, directly or through a definition of the statements or of the
proof modules, 289 in all, each in the first obligation, in the order of
the roots, whose root reaches every generated definition that the theorem
names. Each of the 205 functions that the extraction reaches, 161 of the
module and 44 of the objects component, has a theorem of its own among
them, which states its result on every path, under premises on its
arguments where the function needs them. For most functions it is an
equation, whose right side is often a definition of the proof modules that
follows the code. It covers the paths as well that no root reaches under
its premises: a full buffer (`stage_eq`), a buffer without the copy that a
write needs (`set_entry_eq`, `set_record_eq`), a full array of changed
counts (`change_eq`), a filling or a deletion that fails after its first
write (`fill_eq`, `apply_eq`, `finish_eq`), the refusals of a release
(`release_copies_spec`) and words that no entry has (`decode_eq`). The 22
modules that import the generated definitions are the proof modules of the
target. The other seven modules below
`Krepi.Proofs.Capabilities.Refinement` state lemmas about the
specification alone, and the other modules below
`Krepi.Proofs.Capabilities` prove the statements of the specification;
none of them imports the generated definitions.

### Premises

The refinement theorems take these hypotheses where a function needs them.
Each is an invariant of the specification
([invariants](specification.md#invariants)), a rule that a caller keeps,
a representation of a value of the code, or the platform of the
extraction. The translation does not show which module may build a value,
so the [compile-time guards](#compile-time-guards) make each premise of a
value true of every value that another module holds. The last column names
the roots whose theorems take the premise; that of `Tables::new` takes the
platform alone.

| Premise | Established by | Preserved by | Consumed by |
| --- | --- | --- | --- |
| The tables and the object table belong together: `Tables` holds the number of slots of the capacities, and the storage holds `capability_slots` entries for each process slot | `Tables::new`, which checks the size of its storage, and the boot wiring, which passes the slice of the capability tables to `Tables::new` and then, in its storage, to `ObjectTable::new`, with the same capacities, without a theorem; that `ObjectTable::new` takes the storage as it is, is [not proved](#not-proved) either | No entry changes the capacities or the slice | Every entry but `Tables::new`, through `Stored` and `StateRepr`: it finds an entry by its slot numbers and the number of slots that `Tables` holds |
| The 92 words of each entry stand for an entry of the specification (`EntryRepr`): each word holds the numbers of its fields in their places, the bits that a field leaves unused are 0, and the unused references of the path, none, come last | `Tables::new`, which writes every entry of the storage that `ObjectTable::new` then takes, which is [not proved](#not-proved) to leave it as it is; with guards 1 to 3 and the [test of the sources](#compile-time-guards), every entry of the object table is one that `Tables::new` or the entries of the module wrote | Each write entry, whose theorem gives the relation for the copies that it leaves in the buffer; the write-back of the copies to the object table and their discard are [not proved](#not-proved) | Every entry but `Tables::new`. A write entry reads the copy that the buffer holds under the key of the entry, and the words of the object table where it holds none (`StateRepr`); `lookup` and `count` take the object table alone, as the last write-back left it (`Stored`) |
| The object slots, the quota records and the counts of capabilities stand for those of the state | `ObjectTable::new`, whose counts of capabilities are 0, and `Tables::new`, without a changed count, on the starting state | Each write entry, as above; the write-back and the discard of a write set are [not proved](#not-proved) | Every entry but `Tables::new`. A write entry reads a slot and a record through the copies of the buffer, and a count from the changed counts of `Tables` where they hold one (`StateRepr`); `lookup` and `count` read the object table alone (`Stored`) |
| The buffer that a write entry receives stands for one of the objects specification (`WriteSetRepr`) and is well-formed over the object table (`WriteSet.WellFormed`): at most $W$ = `WRITE_SET_CAPACITY` = 64 keys, no two the same, each with a copy of its kind | The empty buffer of the [objects](../objects/proof.md#premises) component | `stage`, `occupy`, `release`, `commit` and `discard` of that component; each write entry of this one, whose theorem gives it for the buffer that it leaves | The nine write entries, through `StateRepr`: they read and replace the first copy of a key, while the write-back writes every copy in its order |
| The changed counts in `Tables` keep their shape (`ChangesShaped`): at most `WRITE_SET_CAPACITY` of them, each of another object slot, whose key the buffer holds | `Tables::new`, with none; guard 1, so no other module changes them | Each write entry; `Tables::write_counts` and `Tables::drop_counts`, which the composers call with the commit and the discard of their buffers and which leave none: that each does is a theorem of the target [`ipc`](../../ipc-waits/ipc/proof.md#cluster-and-budget); the composers also release a slot whose count changed in the same write set only when the changed count is 0 ([capability counts](contract.md#capability-counts)) | The nine write entries, through `StateRepr`: the count of a slot whose key the buffer holds then always finds a place among them. That there are none between two write sets is no premise: each theorem holds for a write set in progress |
| The write-set buffer has room for the call (`Room`): the keys that it holds, and those of the write set of the call that it does not hold, each once, are at most $W$. A process slot and its quota record have one key, and a call with nothing to change needs that of the process slot of its table | The composers, which keep the parts of other components within the 27 items that remain of $W$ beside the largest write set of 37 ([Check and execute](contract.md#check-and-execute)). No registered statement gives this premise yet: the host tests of the contract bound the write sets. For the calls that the entries of `ipc` make, the proofs of the target `ipc` give it from the [premise on its own buffer](../../ipc-waits/ipc/proof.md#premises); for the other composers, whose own rows the proof of object lifetimes, waits and sequential composition carries by release 0.2, that proof is to give it | - | The nine write entries, whose `stage` then never gives `WriteSetFull`. A call that a check refuses stages one key, that of the process slot of its table. The premise asks no more of it where the specification gives a refused call no write set, as for `commit`, `revoke` and `teardown_step`, and for `derive`, `copy` and `reserve` when the checks of the source with GRANT alone refuse it; for the other refused calls, as one whose source lacks another requested right and every one of `install`, it asks for the room of the write set that the specification names |
| The object table of the state, with the copies of the buffer in it, keeps `ObjectTable.WellFormed` of the objects specification | `ObjectTable::new` (`NewWellFormed` of that component); on every state between two operations, the reachable states of its composed layer (`ReachableWellFormed`), to whose steps the transactions of this component project (`ReachableProjects`) | `stage`, `occupy` and `release` on the copies, and `commit` of copies that fit (`StageFits`, `OccupyFits`, `ReleaseFits`, `CommitWellFormed`). An operation that calls several entries in one write set, as `ipc` calls `commit` after `reserve`, calls `commit` on a state in the middle of the operation, of which no registered statement gives it yet; the proof of object lifetimes, waits and sequential composition carries that, by release 0.2 | The five entries that delete: `close`, `abort`, `commit`, `revoke` and `teardown_step`. Every deletion calls `ObjectTable::release`, and one that releases no object passes a reference of the pool number 0, which names no object because the first pool number is not 0. `close`, `abort` and `teardown_step` also release an object, and the counts of its pool, which tally its slots, then leave room for one more free slot. In the `objects` target the theorems of `ObjectTable::occupy`, `ObjectTable::release` and `WriteSet::commit` take the same premise, as `WriteSet.Fits`; none there takes a well-formed table without the copies of a buffer |
| The tables keep `State.WellFormed`: at most $2^{16}$ slots in a table, one table of `capability_slots` entries for each process slot, one count for each slot of each pool, and every entry shaped | The state after `ObjectTable::new`, which checks the capacities, and `Tables::new` (`NewWellFormed`, `InitWellFormed`); on every reachable state of the composed layer (`ReachableWellFormed`); with guards 1 to 3 and the [test of the sources](#compile-time-guards), every entry of the object table is one that `Tables::new` or the entries of the module wrote | Each write entry (`InstallWellFormed` to `TeardownStepWellFormed`) | The nine write entries: a slot number then fits the 16 bits of an entry reference, a filled entry has a generation other than 0, by which the code tells a reference from none, and the next generation of a deletion fits 48 bits. `lookup` and `count` do not take it |
| The tables keep the functional invariants, together `State.Holds`: the epochs, the references to objects, the references to entries, the links, the children, the paths, attenuation, the counts, the usage of capability slots, the marks and the moves | The state after `ObjectTable::new` and `Tables::new` (`Init<Invariant>`); on every reachable state of the composed layer (`ReachableHolds`) | Each write entry (`<Entry><Invariant>`) | `revoke` and `teardown_step`, all of them together: they choose every entry that the call deletes, with its nearest live ancestor, on the state before the call, while the specification chooses each on the state that the deletion before it left, and the two agree when every state between two deletions keeps the invariants. The other write entries take these alone: `install`, `derive`, `copy` and `reserve` the counts (`State.Counted`), so that a count is at most the entries of all tables and one more fits 64 bits; `derive`, `copy` and `reserve` the epochs (`State.EpochsMatch`), so that no entry of an earlier process in the target slot is one that the source names; `close`, `commit` and `abort` the links (`State.LinksMatch`), so that the first and the last child of the deleted entry are both none or both live, and the usage of capability slots (`State.UsageCovers`), so that the credit of the slot does not fail; and `commit` also the paths (`State.PathsMatch`), since it takes the nearest live ancestor of the source from the path of the reservation, and the counts and attenuation (`State.Attenuated`), by which the received capability still counts for the object and the deletion of the source releases nothing. `commit` checks the `moving` of the source itself and takes no invariant of the moves (`State.MovesMatch`). `lookup` and `count` take none |
| The ordinary usage of the kernel domain and of each live process for endpoints and for notifications is at least the number of them that it owns (`ReleaseCovers`) | The [creation](../creation/contract.md#endpoints) component, which is to create endpoints and notifications in the ordinary class alone, with the conservation of the objects component, which counts the ordinary and the control usage together (`ReachableUsagesOwned`). That the control usage of both items is 0 is `OrdinaryOnly` of the [creation specification](../creation/specification.md#invariants), a statement that is proved there; no registered statement puts the two together yet, and the proof of object lifetimes, waits and sequential composition carries that, by release 0.2 | A release, which credits the owner one object of the ordinary class | `close`, `abort` and `teardown_step`, which credit the owner of a released object after their first write: without the premise that credit could fail and leave changed copies |
| The owner of each allocated endpoint and notification is the kernel domain or a live process (`OwnersLive`) | On every reachable state of the composed layer of the objects component (`ReachableUsagesOwned`, which states `Kernel.OwnersLive` of every object, on the well-formed tables of `ReachableWellFormed` there), to whose steps the transactions of this component project (`ReachableProjects`) | Each step of that layer (`BootRootOwnersLive` to `CountOwnersLive`) | `teardown_step` alone: a deletion of a step whose release would credit a process that is not live fails, that of the first slot of the step with the key of its entry staged where the statement names that of the process slot, and a later one, when another deletion precedes it, after the writes of the deletions before it. `close` and `abort` make one deletion and fail then before their first write, which their theorems state |
| The receiver of `reserve` is a live process (`State.alive`) | The composers, which check the processes that they name: the contract gives an entry a live process, the caller being the process of the running thread ([Terms](contract.md#terms), Caller) | - | `reserve` alone: to a process that occupied the slot earlier the entries of the present one read as empty, so its reservation could take the slot of its own source. No other theorem takes that a process of its call is live: a source that the checks find gives it of the caller of `derive` and `copy` and of the sender of `reserve`, by the epochs; `install` writes no link; and for a process that is not live `close`, `revoke` and `teardown_step` give what their specifications give |
| Each field of the [state fields](contract.md#state-fields) is written under its token, held by one CPU at a time from the first check of a transaction to its write-back; with one CPU, the executing CPU | The caller | - | Every write entry, whose refinement is sequential; no theorem has it as a hypothesis. The transactions of `Krepi.Spec.Capabilities.Tokens` state it |
| A `usize` has 64 bits (`Usize64`, `System.Platform.numBits = 64`), the first premise of every refinement theorem | The extraction triple, `aarch64-unknown-none`, and the 64-bit platforms that the contract describes | - | The 12 roots: it does not restrict the inputs, it names the platform of the contract and of the extraction; the code computes the index of an entry in the storage in `usize` |

The premises of the composition, that the composers check the processes
that an entry names, compose the drains, the settlement of waits and the
parts of other components with its entries, and order the steps of a
teardown, are not premises of the refinement theorems beyond the liveness
of the receiver of `reserve`: the entries do not need them to give the
values of their specifications. They are the conditions of the transitions
of the composed layer, and that the composing components keep them is what
their specifications are to align with ([not proved](#not-proved)).

### Compile-time guards

Premises that the translation does not show are fixed when the code
compiles ([rule 6](../../../conventions/provable-subset.md#6-compile-time-guards)),
each with a compile-fail case that the `subset` step runs
([mechanical checks](../../../conventions/provable-subset.md#mechanical-checks))
below `kernel/compile-fail/`:

1. **Private fields of `Tables`.** `Tables` keeps its fields private to
   the module, so that only `Tables::new` builds the tables, with the
   number of slots that it checked against the storage, and only the
   functions of the module change the counts of the write set in progress.
   The case writes a struct literal of `Tables` in another module and
   expects `E0451`.
2. **No duplication of `Tables`.** `Tables` implements neither `Clone` nor
   `Copy`, by the assertion of rule 6: the tables have a single owner,
   which lends them by `&mut` for one entry, so a copy would let the
   changed counts of two write sets diverge, and a count stop being the
   number of filled entries that name its object. The case derives `Clone`
   for `Tables` and expects `E0283`.
3. **Private fields of `Entry`.** `Entry` keeps its fields private to the
   module, so that only the entries of the module write an entry, its
   rights, links, path, mark and `moving` among them, and no other module
   forges a link, a path or a right that the invariants exclude; other
   modules read an entry through `lookup`, which gives its reference, its
   object and its badge. The case writes a struct literal of `Entry` in
   another module and expects `E0451`.

The entries themselves are words that the object table and the copies of a
write set hold. The functions of the objects component that give or replace
them, a count or the copy of a quota record are `pub(crate)`, so no guard
refuses their call in a third module of the core. The host test
`only_objects_and_capabilities_reach_the_words_and_the_counts` of the
module refuses part of them: it reads the sources of the core as text and
fails when a module other than `objects` and `capabilities` names one of
the functions that replace an entry, a count or the copy of a quota record,
the function `ObjectTable::entries`, the field `words` of an entry or the
type `CapabilityEntry`, but for `creation`, `lifecycle` and `vm`, which replace
the copy of a quota record by a method call, renames `WriteSet` or `ObjectTable`
or reaches one of these functions by a path through any type, or when
a source declares a macro or holds a nested comment, a raw
literal or a raw identifier, which it does not read. It does not look for
the other functions, which give an entry, a count or a record without
replacing it. It guards against a slip, not against a detour such as a new
function of the two modules or production code in a file named `tests`.

The guards of the handle type that rule 6 names are those of `Tables`,
the value on which the premises of the target rest. `Handle` and
`EntryRef` carry no premise: every entry that takes a handle checks it
against the entry of its slot ([Lookup](contract.md#lookup)), and every
entry that takes an entry reference checks both of its generations
([Transfer](contract.md#transfer)), so a forged, stale or copied value
gives an error, and none can stand for a right that its table does not
hold. A handle is a register value of EL0 and an entry reference a value
that the IPC component keeps with its message, so both are `Copy` with
public constructors. `Rights` is a mask that every entry checks, and
`CapabilityError` and the other enumerations of the module are values
whose every variant the specification describes. The `subset` step also
checks the module for `static mut`, interior mutability and `cfg` outside
its allowlist
([rules 7 and 8](../../../conventions/provable-subset.md#8-no-interior-mutability)),
so the state comes in by the arguments of an entry alone, the tables and
the buffer of a write entry by `&mut`, and the module has no `unsafe` code
and no assembly
([extractability](contract.md#extractability)).

### Cluster and budget

The target cuts no function. It reaches the entries of the
[objects](../objects/proof.md) component that its rules name:
`Capacities::processes` and `capability_slots`, the size of the tables;
`ObjectTable::entries` and `capability_count`, with which it reads the
entries and the counts; `ObjectTable::resolve`, with which it resolves the
references of its objects; `WriteSet::stage`, with which it stages the
copies of its write set; `WriteSet::slot`, `entry`, `set_entry`, `record`
and `set_record`, with which it reads and replaces them;
`ObjectTable::release`, for an endpoint or a notification at its last
capability; and `QuotaRecord::charge` and `credit`, for capability slots
and for the item of a released object. Its `proves` lists as well the
functions of the objects component that these reach in turn, such as
`resolve_in`, `WriteSet::stage_in` and `release_copies`, 44 in all, since
every local function that the extraction reaches is in `proves`,
`unclosed` or `derived`
([proof targets](../../../formal-verification.md#proof-targets)) and its
`unclosed` is empty ([unclosed dependencies](#unclosed-dependencies)). It
proves these functions again, on its own generated types, as the
budget-ledger target does for those that it reaches, so it depends on no
theorem of the `objects` target; 14 of them, such as
`ObjectTable::capability_count` and `WriteSet::set_entry`, that target
does not reach. Its proof modules import modules of the objects proof side
as well, only those that do not import the generated definitions of that
target and so state lemmas about the objects specification alone.

Some premises of the refinement theorems are about values of the objects
component: the representation of the object table and of the buffer, the
well-formed table that the five entries that delete take, and the usage
and the owners that a release takes ([premises](#premises)). They are
hypotheses of the theorems of this target itself. Three refinement
theorems of the `objects` target, those of `ObjectTable::occupy`,
`ObjectTable::release` and `WriteSet::commit`, take the well-formed table
too, as `WriteSet.Fits`, and none takes a premise on the owners of
objects. None of these premises restates a theorem of that target about a
function that this one leaves unproved: the target cuts no function, so it
has no premise of another target to register
([premises](../../../formal-verification.md#premises)). The targets of the
[IPC](../../ipc-waits/ipc/proof.md#cluster-and-budget) and
[waits](../../ipc-waits/waits/proof.md#cluster-and-budget) components prove
again the functions of this module that their entries reach. A
Lean module can import the generated definitions of this target and of the
`objects` target, but not two declarations of one external item
([R6](../../../conventions/provable-subset.md#r6-enumeration-names-across-targets));
the extraction of neither has one.

Its proofs and its budget:

- The statements of the specification: 142 statements of invariants, 8
  properties and 22 specification tests, 172 in all. Those of the entries
  follow the deletion of an entry through the derivation links, its
  children spliced into its place, and the walk of a step of a revocation
  down first children, by induction on the chains and the paths, with the
  counts as sums over the tables; those of the composed layer, 19, follow
  the transitions and the steps of the objects layer, with the lemmas of
  its proof side. `RevokeEmptiesSubtree`, `RevokeTerminates` and
  `TeardownTerminates` take no premise that the process is live: the
  entries read a table by the slot number and generation of the process
  alone, and `State.EpochsMatch` leaves a process that does not occupy its
  slot at that generation no filled entry, so its calls fail in the lookup
  or delete nothing; a reference whose pool is not the process pool but
  whose slot and generation are those of a live process runs the entry as
  that process, for which the three hold as for any live one. Their proofs
  take both cases. The specification tests are closed terms that
  `decide +kernel` evaluates, in under 2 s in all on a Darwin host, and
  the witnesses are proved in the specification.
- The refinement: the 289 theorems of the [obligations](#capabilities) in
  21 of the 22 proof modules of the target; `RunLemmas` holds definitions
  alone. An entry reads its facts, takes its plan from functions that do
  not take the object table, stages the keys of the plan and changes the
  copies, and the proof follows it: the plan is that of the specification,
  and each write is the change of one item of the state. The code writes
  the items of a filling and of a deletion in another order than the
  specification, and it chooses the deletions of a step of a revocation and
  of a teardown on the state before the call, where the specification
  chooses each on the state that the one before it left; the seven modules
  without generated definitions prove that the two agree under the
  premises.
- The gate: the gate runs the 26 registered mutants of the target in one
  part, in the order of the roots above, a job with its own budget
  ([shards and merge](../../../formal-verification.md#shards-and-merge)),
  which extracts the target, builds its proofs and runs its mutants. The
  budget of a part is 1.5 times the most seconds that the part took in
  three runs on the standard runner, rounded up to a minute, at most
  1,800 s and at least 1.25 times those seconds, and the parts of a target
  have at most 7,200 s in all. The number of parts is the least for which
  no part takes more than 1,440 s. Here the three runs were three runs of
  the gate by hand at one commit, in which the part took 575 s, 964 s and
  574 s, so it has a budget of 1,500 s. The lane `capabilities` holds the
  modules of the statement side of the component and of its proofs, those of
  the refinement among them, with the default budget of 2,400 s; in the same
  runs it took 701 s, 724 s and 716 s. The replay of the 389 cases of the
  vector file takes a few seconds on a Darwin host, a separate run of
  `cargo xtask formal vectors`.

## Trusted boundary

The target relies on these rows of the
[trusted boundary](../../../formal-verification.md#trusted-boundary): the
Lean kernel and the three standard axioms; Mathlib and the Aeneas Lean
library; Charon, the Rust nightly and Aeneas; and the compiler, which no
proof covers. It relies on no assembly, `unsafe` code, atomics, IRQ path or
hardware: the module has none. The storage of the tables comes from the
board, an open obligation, and the write-set buffer from the first composer
of a write entry, which lends it; neither is a trusted item
([unclosed dependencies](#unclosed-dependencies)).

The target adds no trusted item to the boundary:

- **Cut points.** None, and no `opaque` entry: no function of the module
  reads hardware or global state.
- **Models and trusted axioms.** None: no item of `models.json` or
  `tcb.json`, and no `trusted_axioms`. The witnesses of the specification
  and the proofs of its tests use `decide +kernel` or `rfl`, which the
  kernel checks, and the proofs use no native decision and no axiom of the
  Aeneas library that `tcb.json` would have to admit.
- **Derived methods.** The module calls no method that a `#[derive(..)]`
  defines, such as a derived `eq` of entry references, kinds or states,
  which would stay unverified: it compares entry references and object
  references field by field and kinds, states and marks with `match`. The
  extraction translates the `clone` that `#[derive(Clone)]` defines for
  `Change`, `Deletion`, `EntryRef`, `WriteKey` and `ItemQuota`, which the
  repeats that fill arrays of these types reach through their `Clone` bound
  and which no function of the module calls; the generated repeats copy the
  value without them. The target lists the five in `derived`, and they stay
  unverified.
- **Unconstrained items.** None while the module keeps the
  [code shapes](#code-shapes), and the target lists none. Each library item
  below would otherwise be reached as an external declaration without a
  model
  ([R2](../../../conventions/provable-subset.md#r2-iteratorany)).

| Library item | Where the module would reach it | Shape that avoids it |
| --- | --- | --- |
| The provided methods of `Iterator` and the `IntoIterator::into_iter` of a `for` loop | The live references of a path, the leaves of a step of a revocation and the slots of a step of a teardown | Code shape 4 |
| `Option` and `Result` combinators that take closures | The links, the `moving` of an entry and the resolution of a reference | Code shape 5 |
| `core::cmp::min`, `saturating_sub` | The end of the batch of a step of a teardown | Code shape 3 |
| `Vec` and the other collections of `alloc` | The tables, the paths and the leaves of a step | Code shape 5 |

## Unclosed dependencies

The target leaves open what the contract lists in
[open obligations](contract.md#open-obligations): the storage of the tables
that the board's forming of slices gives, a row of the
[open obligations of the objects contract](../objects/contract.md#open-obligations);
and the effects of the operations of this component on other components,
the drains and the settlement of waits of a revocation, the parts of the
IPC and waits components in the release at the last capability and the
part of the IPC component in the close of a reply capability, which the
dispatch and the destruction of a process compose with the entries of this
page, rows `kernel/src/dispatch.rs#entry` of the
[dispatch contract](../../runtime-sdk/dispatch/contract.md#open-obligations)
and `kernel/src/lifecycle.rs#destroy_step` of the
[lifecycle contract](../lifecycle/contract.md#open-obligations).

No root reaches twelve functions of the module. Eight of them the target
[`ipc`](../../ipc-waits/ipc/proof.md#cluster-and-budget) proves, whose
entries reach them, so no row of the contract covers them:

- `Tables::write_counts`, which the composers call right after the commit
  of their buffer, and the function `write` of `counts.rs`, which only it
  calls;
- `Tables::check_source`, `Tables::check_depth` and `Tables::check_slot`,
  the checks of a reservation made apart, and the functions
  `check_source` of `lookup.rs` and `check_depth` and `check_slot` of
  `placing.rs`, which only they call.

Three more the target
[`waits`](../../ipc-waits/waits/proof.md#cluster-and-budget) proves, whose
entry `waits::revoked` reaches them, so no row covers these either:
`Tables::in_subtree`, which that entry calls, and the functions `in_subtree`
and `holds` of `reads.rs`, which only it reaches. The last one,
`Tables::drop_counts`, which the composers call when they discard their buffer,
the target [`ipc`](../../ipc-waits/ipc/proof.md#cluster-and-budget) proves, by
its root `IpcCopies::finish`.

The `unclosed` of the target is empty: it proves every function
that it reaches, those of the objects component among them ([cluster and
budget](#cluster-and-budget)), and it cuts no function.

The composed layer of the specification is refined by no target of this
component. The sequential composition of its transitions by the composing
components, the dispatch, IPC, creation and lifecycle, is the proof of
object lifetimes, waits and sequential composition, by release 0.2, and
the specifications of those components align with it
([dependencies](specification.md#dependencies)).

## Mutants

The target registers 26 source mutants, 1 to 3 for each row of lines 86 to
96 of the entry table, among them the defects that the rules exclude: a
right that grows on derivation (`derive-rights-unchecked`), a handle whose
generation is not checked (`lookup-ignores-generation`), a mark of a live
ancestor that a lookup ignores (`lookup-ignores-ancestors`), a step of a
revocation that removes another number of capabilities than
`REVOKE_BATCH` while its subtree holds more (`revoke-batch-three`) and an
object released before its last capability (`close-release-early`). The
composed layer has no mutant. Each mutant is registered with its file, the
text that it finds and replaces, the part that runs it
([cluster and budget](#cluster-and-budget)) and the theorems of which one
must fail: the refinement theorem of the function that it names and the
theorem of the function whose body the edit changes
([obligations](#capabilities)), such as `named_eq` for an edit of the
function `named` of `lookup.rs`, whose checks every lookup of a handle
shares. The text that each finds occurs once in its file.

Each edit changes the result of the function that it names on an input that
the premises admit, so none is equivalent to the source. No mutant makes a
step remove five capabilities: a plan holds `REVOKE_BATCH` deletions, which
the step carries out one by one, so no edit of one place adds a fifth;
`revoke-batch-three` makes the plan stop at three, and
`teardown-batch-five` moves the progress of a teardown by five slots. The
build of `close-drops-children` fails only because the proof of `unlink_eq`
uses up its heartbeats, which shows that the proof does not finish, not that
the theorem is false; the edit changes the result of the close of an entry
that has a child and a live ancestor or a sibling, which then does not lead
to that child. The table describes the edits.

| Name | Line | Source change | Must fail |
| --- | ---: | --- | --- |
| `new-size-unchecked` | 86 | `Tables::new` accepts storage of more entries than the process capacity times `capability_slots` | Refinement of `Tables::new` |
| `new-generation-zero` | 86 | `Tables::new` writes each entry at generation 0 | Refinement of `Tables::new` |
| `lookup-bound-inclusive` | 87 | Check 1 accepts the slot number `capability_slots` | Refinement of `Tables::lookup` |
| `lookup-ignores-generation` | 87 | Check 3 is skipped | Refinement of `Tables::lookup` |
| `lookup-ignores-ancestors` | 87 | Check 7 refuses for the mark of the entry alone and ignores those of its live ancestors | Refinement of `Tables::lookup` |
| `derive-rights-unchecked` | 88 | The source needs GRANT alone, not the requested rights | Refinement of `Tables::derive` |
| `derive-badge-twice` | 88 | A nonzero badge is accepted on a source that has a badge | Refinement of `Tables::derive` |
| `derive-depth-seventeen` | 88 | The bound of a new path is 17 references instead of `MAX_DEPTH` = 16, of which the path keeps the 16 nearest | Refinement of `Tables::derive` |
| `copy-without-grant` | 89 | `copy` checks a copy of the source to which GRANT has been added, so it does not require GRANT on the source | Refinement of `Tables::copy` |
| `copy-drops-badge` | 89 | `copy` gives the new capability the badge 0 | Refinement of `Tables::copy` |
| `close-drops-children` | 90 | The deletion unlinks the closed entry without putting its children into its place | Refinement of `Tables::close` |
| `close-same-generation` | 90 | The deletion empties the slot at its generation instead of the next | Refinement of `Tables::close` |
| `close-release-early` | 90 | An endpoint or a notification is released also when its count after the deletion is 1 | Refinement of `Tables::close` |
| `revoke-batch-three` | 91 | A step removes at most 3 capabilities instead of `REVOKE_BATCH` = 4 | Refinement of `Tables::revoke` |
| `revoke-removes-target` | 91 | The step that completes a revocation deletes its target, in the last place of its plan, instead of clearing the mark | Refinement of `Tables::revoke` |
| `revoke-pre-order` | 91 | A step removes the entry from which it descends, at first the first child of the target, instead of the leaf below it | Refinement of `Tables::revoke` |
| `install-any-bit` | 92 | `install` accepts a well-formed mask with a bit that the kind does not define | Refinement of `Tables::install` |
| `install-uncounted` | 92 | A filling without a parent, which `install` alone makes, does not add one to the count of the object | Refinement of `Tables::install` |
| `reserve-visible` | 93 | The entry that a copy reserves is usable before its commit | Refinement of `Tables::reserve` |
| `reserve-move-unmarked` | 93 | A reservation of a move is not recorded in the `moving` of its source | Refinement of `Tables::reserve` |
| `commit-ignores-mark` | 94 | `commit` does not refuse a reservation with a marked live ancestor | Refinement of `Tables::commit` |
| `commit-move-keeps-source` | 94 | A commit of a move makes its checks and does not delete its source | Refinement of `Tables::commit` |
| `abort-gone-deletes` | 94 | `abort` deletes the entry of the slot of a reservation that is no longer reserved at both of its generations | Refinement of `Tables::abort` |
| `teardown-ignores-pending` | 95 | A step deletes the target of a pending revocation instead of making a step of that revocation | Refinement of `Tables::teardown_step` |
| `teardown-batch-five` | 95 | A step still takes `REVOKE_BATCH` = 4 slots, and its progress moves on by 5, so the next step leaves one slot out | Refinement of `Tables::teardown_step` |
| `count-ignores-generation` | 96 | `count` gives the count of the slot of a stale reference, such as one of an earlier generation | Refinement of `Tables::count` |

Of the source mutants that `cargo xtask formal mutants` generates from the
functions of the target with all nine operators
([source mutants and survivors](../../../formal-verification.md#source-mutants-and-survivors)),
464 in all, 463 are killed, one is untranslated and none survives
([`verification/mutants/capabilities.json`](../../../../verification/mutants/capabilities.json)).
The untranslated one makes `Tables::delete` read an eleventh of the ten keys
of a deletion, which the compiler refuses.

A mutant is killed when an error of its build falls in a theorem of the
obligations, whatever the error
([judging the build of a mutant](../../../formal-verification.md#judging-the-build-of-a-mutant)).
For 437 of the 463 a proof fails with an error of its own, such as a goal
that it leaves open. The other 26 do not show that a theorem excludes the
change:

- 18 fail only because a function is gone. They replace a condition by
  `true` or by `false`, nine conditions in all, each with the only call of a
  function, so the extraction no longer gives that function or those that it
  alone calls, and a proof that names one of them fails.
- Eight fail only because a proof uses up its heartbeats, which shows that
  the proof does not finish, not that its theorem is false. Five of them
  change what a deletion writes or stages on a state that keeps the
  invariants. The other three do not:
  - One is equivalent to the source: `encode` of `entry.rs` starts from an
    array of ones instead of zeros, and then writes each of its 92 words.
  - One starts the depth of `lowest` of `revocation.rs` at 1 instead of 0,
    so the search for the next leaf follows at most 15 first children
    instead of 16. It starts below the target of the revocation, and an
    entry has at most 16 live ancestors, so the entry that 15 first children
    lead to has no child, and no root gives another result under its
    premises.
  - One makes `Tables::delete` stage the key of the counts in the place of
    that of the process slot of the table. The two sides differ only for an
    entry that has both siblings, children and a live ancestor and whose
    deletion releases its object. A child counts for the same object, so the
    invariants exclude that state; the premises of `Tables::close` and
    `Tables::abort` do not, since the match of the counts is not one of
    them.

### Specification mutations

Two changes of the specification check that the refinement theorems bind
it, by hand, until a tool makes such changes. Each makes the specification
stronger than the contract, so that the implementation no longer refines
it, and is expected to make the refinement theorem of its function fail;
when that theorem still holds, the specification is weaker than the
implementation where the change lies, and that is recorded as a finding.
The lemma that a row names is one of the refinement that fails once the
proofs of the specification side follow the change.

| Change | Expected outcome |
| --- | --- |
| The frame of `State.remove`: the close also removes the reference of the closed entry from the path of each of its children | The refinement theorem of `Tables::close` fails, by way of the lemma `remove_order`, on the close of an entry with a child, whose path the implementation leaves as it was ([Close](contract.md#close), Descendants stay) |
| The bound of `State.newPath`: a new path of exactly `MAX_DEPTH` references is refused too | The refinement theorem of `Tables::derive` fails, by way of the lemma `childPlan_bind`, on a derivation at the depth 16, which the implementation accepts; so does the specification test `DepthAccepted` |

## Qualification

The implementation adopts these code shapes, so that the pinned tools
translate every root into code that a proof can rely on. Each cites the
[provable Rust subset](../../../conventions/provable-subset.md) or the
qualification cases that record the outcome of the shape in
`verification/qualification/cases.json`.

### Code shapes

1. **Entries at the roots.** The functions are defined at the paths of the
   roots, with the arguments of their rules: `Tables::new` takes the
   capacities and the slice of the entries of the carved storage; every
   other entry takes the tables, by `&mut` for a write entry and by `&` for
   a read entry, and the object table by `&`, not the kernel root, which by
   [rule 3](../../../conventions/provable-subset.md#3-flat-relations-and-one-kernel-root)
   only a composer receives; the write entries also take the
   write-set buffer by `&mut`
   ([rule 8](../../../conventions/provable-subset.md#8-no-interior-mutability));
   a handle is a `Handle`, the rights of a lookup are a `Rights`, a mask, a
   slot, a badge, a record and a progress are `u64` arguments, a process a
   reference of the objects component and a reservation an `EntryRef`. An
   entry that takes the object table holds no branch and no loop
   (`shared-table-read`, `shared-table-join`, `shared-table-loop`): it
   passes the slice of the entries with the number of slots of a table, a
   `Copy` structure, and the results of `resolve` to a function that makes
   the checks and gives a plan or the error; stages the keys of the plan,
   which for an error and for a plan that changes nothing are one key; and
   passes the plan, the results of `stage` and the buffer to functions that
   return the first error or change the copies (`staged-plan-results`). Each
   deletion of an entry has this shape in one method, which `close` and
   `abort` call once and `commit` after the state of its reservation; a step
   of a revocation or of a teardown calls it once for each of the
   `REVOKE_BATCH` places of its plan, written out one after another in place
   of a loop, and the result of each goes by value into the next
   (`chained-plan-steps`).
2. **Checks first, one error type.** Each entry makes its checks in the
   order of its rule before its first write and returns `Result` with one
   error enumeration, `CapabilityError`, of the names of the contract; an
   error of `resolve` is matched to `WrongPool` or `StaleReference` without
   a conversion (`error-conversion`).
3. **Exact arithmetic.** The slot and the generation of a handle are its
   low 16 bits and its value shifted right by 16; the next generation of a
   deletion is compared with $2^{48} - 1$ before it is written; the end of
   a batch and a count less one are written with `if` and `-` after a
   comparison, not with a function of the library (`arithmetic`); a count
   plus one stays below $2^{64}$, since a count is at most the entries of
   all tables ([capability counts](contract.md#capability-counts)).
4. **Index loops, bounded.** The references of a path, the first children
   of a walk, the leaves of a step and the slots of a batch are walked by
   index loops with a counter, not by iterator adapters or `for` loops
   (R2, `index-loop`, `checks-before-loop`), each bounded by its work
   bound: `MAX_DEPTH` references, `MAX_DEPTH` first children,
   `REVOKE_BATCH` leaves and `REVOKE_BATCH` slots
   ([rule 4](../../../conventions/provable-subset.md#4-bounded-work-per-entry));
   the other loops are over every entry in `Tables::new`, over the at most
   10 results of `stage`, over the at most `WRITE_SET_CAPACITY` changed
   counts and over the six pools in `count`, which takes their results by
   value in one array (`result-array-by-value`). A walk through several
   tables holds the shared slice of their entries
   (`link-walk-through-tables`). A step of a revocation determines each
   leaf, its walk and its nearest live ancestor before its write, as the
   contract states, in a loop over the places of its plan
   (`plan-loop-descent`).
5. **No closures, no allocation.** `match` takes the place of combinators
   with closures, and no function takes a callback
   ([R4](../../../conventions/provable-subset.md#r4-closures-as-callbacks),
   `option-combinators`). A path is an array of `MAX_DEPTH` entry
   references with none for the unused ones, and the entries lie in the
   carved storage that `Tables::new` writes, each an array of 92 words that
   the module decodes and encodes with shifts and `as` conversions
   ([rule 2](../../../conventions/provable-subset.md#2-no-allocation-at-run-time),
   `const-array-repeat`, `nested-array-index`, `record-in-words`).
6. **One shape for every board.** The capacities and the slots of a table
   are values, not a `cfg`
   ([rule 7](../../../conventions/provable-subset.md#7-no-shape-changing-cfg),
   `cfg-shape`); the only `cfg` is that of the module of the host tests, and
   the module has no interior mutability
   ([rule 8](../../../conventions/provable-subset.md#8-no-interior-mutability)).
7. **Visibility.** The items are `pub(crate)` except `Tables::new` with the
   value types that it takes and returns, as
   [extractability](contract.md#extractability) states.

The qualification cases cover these shapes. Seven of them record shapes of
this module: `link-walk-through-tables`, the walk of the links between
entries of several tables, which a function makes on the shared slice of
the entries that an entry of the module takes from the object table;
`shared-table-loop`, a loop that holds the table itself by `&`, which the
tools reject; `staged-plan-results`, the plan and the results of `stage` in
the place of branches; `record-in-words`, an entry in its words;
`chained-plan-steps`, the deletions of a step, one call for each place of
its plan; `result-array-by-value`, the results of the resolutions of a
reference in every pool, given by value in one array to the loop of
`count`; and `plan-loop-descent`, the loop that makes the plan of a step of
a revocation, whose state is the plan and the place where the descent goes
on, and which looks up the items of the plan so far, as the loop of a step
of a teardown does. A shape of the implementation that no case records gets
a case of its own before the code that has it merges.

## Not proved

- **The effects on other components.** The drains of a revocation, the
  settlement of the waits through its subtree in its pending transition,
  the parts of the IPC and waits components in the release of an endpoint
  or a notification at its last capability, and the part of the IPC
  component in the close of a reply capability are composed by the
  dispatch and by the destruction of a process with the entries of this
  component, not by an entry of it. The specification leaves them
  unconstrained: no definition of it states them, and the target does not
  reach them, so they are neither among its `proves` nor among its
  `unclosed`. They stay unclosed as the rows `kernel/src/dispatch.rs#entry`
  and `kernel/src/lifecycle.rs#destroy_step` of the composing contracts
  ([open obligations](contract.md#open-obligations)), carried by the proof
  of object lifetimes, waits and sequential composition by release 0.2.
- **The storage, the write-back and the discard.** The theorem of
  `Tables::new` holds for every object table of its capacities that holds
  the storage as it left it and counts of 0; that `ObjectTable::new` takes
  the storage as it is, no theorem states. The theorems of the write
  entries end at the copies of the buffer and the changed counts. That
  `WriteSet::commit` writes the copies of the entries and
  `Tables::write_counts` the changed counts into the object table, so that
  it then stands for the state that the last entry left, and that
  `WriteSet::discard` with `Tables::drop_counts` leaves the state from
  before the operation, no theorem of this target states
  ([not proved](../objects/proof.md#not-proved) of the objects component).
  The target `ipc` states the first for the write-backs that `ipc::receive`
  makes itself, one for each queued call that it refuses, and both for the
  end of a write set of its entries (`Finish`,
  [composition](../../ipc-waits/ipc/proof.md#composition)); for the other
  composers the proof of object lifetimes, waits and sequential composition
  carries them by release 0.2 ([unclosed
  dependencies](#unclosed-dependencies)).
- **Calls that the premises exclude.** No refinement theorem of a root
  states what a step of a teardown does when one of its deletions, the
  first or a later one, would release an object whose owner is not live,
  nor what a call does on a buffer without room for its write set, a call
  that a check refuses included. A refused call may stage a key that names
  no item, such as the process slot of a reference beyond the process pool;
  the theorems state that such a key has no copy that the specification
  reads, not which value the buffer holds for it.
- **Rights of other operations.** That CONTROL on a process authorizes its
  forced kill and its reaping by its owner, and OBSERVE its queries and the
  subscription to its death notification
  ([CAPS-R02](requirements.md#caps-r02)): the specification fixes the right
  that each operation needs, and the operations are the lifecycle
  component's, carried by the same proof by release 0.2.
- **The rest of a revocation.** That every call that waits through the
  subtree settles as revoked, and that every mapping derived from the
  subtree has been removed with its TLB invalidation completed before the
  revocation reports completion ([CAPS-R07](requirements.md#caps-r07)):
  the waits, IPC and device-authority components', carried by the same
  proof by release 0.2; the completion of a TLB invalidation on other CPUs
  by the proof of the SMP primitives and of the concurrency backend.
- **The usage of capability slots.** That the charge of a capability slot
  never fails ([CAPS-R10](requirements.md#caps-r10)), and that after the
  last step of a teardown the table holds no capability and the process
  counts no capability slot ([CAPS-R09](requirements.md#caps-r09)): the
  invariants bound the usage of capability slots from below only, the
  composed layer charges the first capabilities of the boot of the root, a
  creation and a spawn without filling an entry, and the steps of a
  teardown clear the table four slots at a time while no composer fills an
  entry of it. The lower layer of the [creation
  specification](../creation/specification.md#the-two-layers) fills those
  entries, and there the first (`ReachableChargeCovered`), and that a
  process whose table is empty counts no capability slot
  (`ReachableEmptyCountsNone`), are proved. That the
  table is empty after the last step, and that the entries run on the
  states of that layer, is carried by the proof of object lifetimes, waits
  and sequential composition by release 0.2, which composes the steps by
  the destruction of a process
  ([dependencies](specification.md#dependencies)).
- **The reclamation of other kinds.** That no count holds back the
  reclamation of a process, a thread or a device grant
  ([CAPS-R10](requirements.md#caps-r10)): the lifecycle component and the
  device-authority rules reclaim them, carried by the same proof by release
  0.2; the specification states the release of an endpoint or a
  notification at its last capability.
- **The composition.** The refinement theorems relate each entry to its
  specification; the invariants of the derivation links and the counts are
  statements of the composed layer, and that the composing components make
  the transactions of its transitions, checking the processes that they
  name, the boot of the root, creations and spawns installing and
  reserving the first capabilities that they charge, as the transitions of
  the lower layer of the [creation
  specification](../creation/specification.md#the-two-layers) do, and the
  destruction of a process tearing down its table before its reap, is the
  proof of sequential composition
  ([unclosed dependencies](#unclosed-dependencies)).
- **Steps.** The [work bounds](contract.md#work-bounds) bound the steps of
  each entry; the refinement theorems show that each function returns, and
  no theorem states the number of its steps or its time, nor the time
  between two calls of a revocation or two steps of a teardown.
- **Concurrency.** The tokens of the tables, pools and records are held by
  one CPU at a time, and with one CPU by the executing CPU; the
  transactions of `Krepi.Spec.Capabilities.Tokens` are sequential, and no
  theorem states the order in which several CPUs take the tokens of the
  same tables and object slots.
- **Write sets and faults.** The number of items of each write set, within
  $W$, and the fault-injection points of test builds are the host tests of
  the contract; the specification states the keys of each write set and
  that nothing outside them changes. No theorem states that a composer
  leaves room in its buffer for each call ([premises](#premises)).
