---
targets:
  - capabilities
planned: []
---

# Capabilities proof path

The proof path of the `capabilities` component: the target that is to
refine the [specification](specification.md) of the
[contract](contract.md), the premises of its theorems with the guards that
keep them, the code shapes that the implementation adopts so that the tools
translate it into code a proof can rely on, its trusted boundary, its
mutants and what no theorem states. The target is registered in
`verification/targets.json` in the state `planned`, with its name, module,
description and roots alone
([proof targets](../../../formal-verification.md#proof-targets)). Its
obligations, its mutants and the lists of the functions that it proves and
reaches are registered with its refinement proof, as this page plans them;
until then the target is extracted and type-checked only when a run names
it, and a run that names it fails, since 5 of its 12 roots do not exist:
the module `capabilities` has no `revoke`, `reserve`, `commit`, `abort` and
`teardown_step` yet.

The statements of the specification itself, its invariants, its properties
and its specification tests, among them those of its composed layer, are
registered in
[`verification/statements.json`](../../../../verification/statements.json)
with their theorems, which proof pull requests prove below
[`verification/Krepi/Proofs/Capabilities/`](../../../../verification/Krepi/Proofs/Capabilities/)
([statements and proofs](../../../formal-verification.md#statements-and-proofs)).
They are not obligations of the target: the refinement theorems of the
target take the invariants that they need as hypotheses
([premises](#premises)). The composed layer of the specification, on whose
reachable states the invariants hold and each transaction is aligned with
the steps of the objects layer ([Composed](specification.md#composed)), is
not a target: no function of this component implements its transitions,
which the composing components implement, so it has no root, no mutant
and no refinement here.

## Targets

### capabilities

| Field | Value |
| --- | --- |
| Name | `capabilities`, in the state `planned` |
| Module | `Capabilities`, the namespace of the generated definitions |
| Feature | `krepi.kernel.capabilities`, the [feature document](../../../features/kernel/capabilities.md) that the requirements list; `verification/targets.json` names it once the target is registered as formal |
| Entries | The 11 rows of the [entry table](contract.md#entry-points), lines 86 to 96 of the contract: one target, not split, since the rows are at most 12; none is excluded, since the module has no `unsafe` code, assembly or MMIO, and the effects of its operations on other components are not parts of its entries ([open obligations](contract.md#open-obligations)) |
| Roots | The 12 functions that the rows name, below |
| Budget | The default of 1,800 s, one part ([cluster and budget](#cluster-and-budget)) |

The roots are the full paths of the functions that the rows of the entry
table name, in the crate `krepi_kernel` of the root package and its module
`capabilities` ([extractability](contract.md#extractability)): its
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
value that its specification gives, for a write entry the entries, counts,
object slots and quota records of the copies after it, related to them by
the representation of the value types, or fails with the error that its
specification gives in the same order, and that a failure returns nothing
else and writes nothing. `revoke` refines `State.revoke` call by call, the
pending transition, a step or the completion at once, and `teardown_step`
refines `State.teardownStep` step by step; that a revocation or a teardown
ends is the statements `RevokeTerminates` and `TeardownTerminates` of the
specification, not of the target. Every loop of a function is bounded by
the [work bounds](contract.md#work-bounds) of its entry, so each refinement
theorem shows that the function returns. The mutants below name the
theorem that each must fail as the refinement theorem of a function; the
registration gives each theorem its Lean name.

### Premises

The refinement theorems take these hypotheses where a function needs them.
Each is an invariant of the specification
([invariants](specification.md#invariants)), a rule that a caller keeps,
or a representation of a value of the code. The translation does not show
which module may build a value, so the
[compile-time guards](#compile-time-guards) make each premise of a value
true of every value that another module holds.

| Premise | Established by | Preserved by | Consumed by |
| --- | --- | --- | --- |
| The object table keeps `ObjectTable.WellFormed` of the objects specification | `ObjectTable::new`, a premise of the [objects](../objects/proof.md#premises) target | The entries of the objects component that this target reaches, under the premises of that proof path | `resolve`, `stage`, `release`, `charge` and `credit` of the objects component, which this target reaches ([cluster and budget](#cluster-and-budget)) |
| The tables keep `State.WellFormed`: one table of `capability_slots` entries for each process slot, every entry shaped, and one count for each slot of each pool | `Tables::new` (`NewWellFormed`, `InitWellFormed`); with guards 1 to 3 and the [test of the sources](#compile-time-guards), every entry of the object table is one that `Tables::new` or the entries of the module wrote | Each write entry (`InstallWellFormed` to `TeardownStepWellFormed`) | Every entry that reads an entry by its slot numbers, whose index then lies within its table; the deletion, whose next generation then fits 48 bits |
| The tables keep the functional invariants, `State.Holds`: the epochs, the references, the links, the children, the paths, attenuation, the counts, the usage of capability slots, the marks and the moves | The state after `ObjectTable::new` and `Tables::new` (`Init<Invariant>`); on every reachable state of the composed layer (`ReachableHolds`) | Each write entry (`<Entry><Invariant>`) | The deletion of an entry, whose neighbours, children and nearest live ancestor are then live and listed, and whose chain of siblings has two ends, so that its children take its place between neighbours other than itself; the walk of a step of a revocation, which then reaches a leaf within `MAX_DEPTH` first children; the credit of a capability slot, which then does not fail, since the ordinary usage covers the filled entries; the release at the last capability, which does not fail either where the owner's ordinary usage of the item counts the object, as the conservation of the objects component and the creation of endpoints and notifications in the ordinary class give on the states of the kernel; `commit`, whose source of a move then names its reservation |
| The processes that an entry names are live: the caller is the process of the running thread, and the composer names a live process as the receiver of `reserve`, the process of `install` and the dying process of `teardown_step` | The caller and the composers ([Terms](contract.md#terms), Caller) | - | Every entry that takes a process, whose table and quota record it then writes for that process (`State.EpochsMatch`) |
| Each field of the [state fields](contract.md#state-fields) is written under its token, held by one CPU at a time from the first check of a transaction to its write-back; with one CPU, the executing CPU | The caller | - | Every write entry, whose refinement is sequential; the transactions of `Krepi.Spec.Capabilities.Tokens` |
| The tables and the object table belong together: `Tables::new` made the tables on the entries that the object table holds, from the same capacities | The boot wiring, which passes the slice of the capability tables to `Tables::new` and then, in its storage, to `ObjectTable::new` | No entry changes the capacities or the slice | Every entry, which finds an entry by its slot numbers and the number of slots that `Tables` holds |
| The changed counts in `Tables` keep their shape: at most `WRITE_SET_CAPACITY` of them, each of another object slot whose key the buffer holds, and none between two write sets | `Tables::new`, with none; guard 1, so no other module changes them | Each write entry; `Tables::write_counts` and `Tables::drop_counts`, which the composers call with the commit and the discard of their buffers; the composers also release a slot whose count changed in the same write set only when the changed count is 0 ([capability counts](contract.md#capability-counts)) | The write entries, which read a count through them and never meet a full array; the representation of the counts in the refinement theorems, those of the object table with the changed ones over them |
| The write-set buffer has room for the items of the entry: the composer keeps the parts of other components within the 27 items that remain of $W$ = 64 beside the largest write set of 37 | The composers ([Check and execute](contract.md#check-and-execute)) | - | `stage`, whose `WriteSetFull` the entries then never meet |

The premises of the composition, that the composers check the processes
that an entry names, compose the drains, the settlement of waits and the
parts of other components with its entries, and order the steps of a
teardown, are not premises of the refinement theorems beyond the liveness
of the processes: the entries do not need them to give the values of their
specifications. They are the conditions of the transitions of the composed
layer, and that the composing components keep them is what their
specifications are to align with ([not proved](#not-proved)).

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
type `CapabilityEntry`, or when a source holds a nested comment, a raw
literal or a raw identifier, which it does not read. It does not look for
the other functions, which give an entry, a count or a record without
replacing it. It guards against a slip, not against a detour such as a type
alias.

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
and for the item of a released object. It proves them again, on its own
generated types and for every input under the premises of the objects
proof path, and lists them in its `proves`, as the budget-ledger target
plans for `resolve`, so it depends on no theorem of the `objects` target.
Its `proves` lists as well the functions of the objects component that
these reach in turn, such as `QuotaRecord::check`, `resolve_in`,
`WriteSet::stage_in` and `release_copies`, since every local function that
the extraction reaches is in `proves`, `unclosed` or `derived`
([proof targets](../../../formal-verification.md#proof-targets)) and its
`unclosed` is to be empty ([unclosed dependencies](#unclosed-dependencies));
its proof modules may import the lemmas of the objects proof side that
state these entries on the objects specification, its `*Lemmas` modules,
which hold no registered theorem. It reads and writes the object table,
whose `ObjectTable.WellFormed` is a premise of the `objects` target, so the
two targets form a cluster connected by premises; the proofs of the
composition by the dispatch, IPC, creation and lifecycle components, which
are to rely on the theorems of this target, join it. The gate does not
check premises yet, so `cargo xtask formal check` refuses them
([proof targets](../../../formal-verification.md#proof-targets)), and the
targets are registered without them until it does. A Lean module never
imports the generated definitions of both targets: their external
declarations would clash, and the names of their enumerations are unique
among all the targets
([R6](../../../conventions/provable-subset.md#r6-enumeration-names-across-targets)).

Estimates for the budget:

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
- The gate: the target keeps the default budget of 1,800 s for its
  extraction, the type check of its generated definitions, the build of its
  proofs and its mutants, one part; its part, which proves again the
  functions of the objects component that the target reaches, is measured
  against that budget when its obligations are registered. The lane
  `capabilities` holds the modules of the statement side of the component,
  the seven modules of the objects specification that
  `Krepi.Spec.Objects.Kernel` imports among them, 2,203 lines, and its
  proof modules, with the budget of 2,400 s; the statement
  side builds in seconds, and the replay of the 389 cases of the vector
  file takes a few seconds on a Darwin host, a separate run of
  `cargo xtask formal vectors`.

## Trusted boundary

The target relies on these rows of the
[trusted boundary](../../../formal-verification.md#trusted-boundary): the
Lean kernel and the three standard axioms; Mathlib and the Aeneas Lean
library; Charon, the Rust nightly and Aeneas; and the compiler, which no
proof covers. It relies on no assembly, `unsafe` code, atomics, IRQ path or
hardware: the module has none. The write-set buffer of the executing CPU
and the storage of the tables come from the objects component and the
board, open obligations, not trusted items
([unclosed dependencies](#unclosed-dependencies)).

The target is to add no item to the boundary:

- **Cut points.** None, and no `opaque` entry: no function of the module
  reads hardware or global state.
- **Models and trusted axioms.** None: no item of `models.json` or
  `tcb.json`, and no `trusted_axioms`. The witnesses use `decide +kernel`
  or `rfl`, which the kernel checks, and no native decision.
- **Derived methods.** The module calls no method that a `#[derive(..)]`
  defines, such as a derived `eq` of entry references, kinds or states,
  which would stay unverified: it compares entry references and object
  references field by field and kinds, states and marks with `match`. The
  extraction translates the `clone` that `#[derive(Clone)]` defines for
  `Change`, `EntryRef`, `WriteKey` and `ItemQuota`, which the repeats that
  fill arrays of these types reach through their `Clone` bound and which no
  function of the module calls; the generated repeats copy the value without
  them. The target is to list them in `derived`, and they stay unverified.
- **Unconstrained items.** None when the module keeps the
  [code shapes](#code-shapes). Each library item below would otherwise be
  reached as an external declaration without a model
  ([R2](../../../conventions/provable-subset.md#r2-iteratorany)).

| Library item | Where the module would reach it | Shape that avoids it |
| --- | --- | --- |
| The provided methods of `Iterator` and the `IntoIterator::into_iter` of a `for` loop | The live references of a path, the leaves of a step of a revocation and the slots of a step of a teardown | Code shape 4 |
| `Option` and `Result` combinators that take closures | The links, the `moving` of an entry and the resolution of a reference | Code shape 5 |
| `core::cmp::min`, `saturating_sub` | The end of the batch of a step of a teardown | Code shape 3 |
| `Vec` and the other collections of `alloc` | The tables, the paths and the leaves of a step | Code shape 5 |

## Unclosed dependencies

The target leaves open what the contract lists in
[open obligations](contract.md#open-obligations): the write-set buffer that
the adapter of the objects component lends and the storage of the tables
that the board's forming of slices gives, rows of the
[open obligations of the objects contract](../objects/contract.md#open-obligations);
and the effects of the operations of this component on other components,
the drains and the settlement of waits of a revocation, the parts of the
IPC and waits components in the release at the last capability and the
part of the IPC component in the close of a reply capability, which the
dispatch and the destruction of a process compose with the entries of this
page, rows `kernel/src/dispatch.rs#entry` of the
[dispatch contract](../../runtime-sdk/dispatch/contract.md#open-obligations)
and `kernel/src/lifecycle.rs#destroy_step` of the
[lifecycle contract](../lifecycle/contract.md#open-obligations). Its
`unclosed` is to be empty: it is to prove every function that it reaches,
it cuts no function, and it reaches no function of a component other than
objects ([cluster and budget](#cluster-and-budget)).

The composed layer of the specification is refined by no target of this
component. The sequential composition of its transitions by the composing
components, the dispatch, IPC, creation and lifecycle, is the proof of
object lifetimes, waits and sequential composition, by release 0.2, and
the specifications of those components align with it
([dependencies](specification.md#dependencies)).

## Mutants

The target is to register 26 source mutants, 1 to 3 for each row of the
entry table, among them the defects that the rules exclude: a right that
grows on derivation (`derive-rights-unchecked`), a handle whose generation
is not checked (`lookup-ignores-generation`), a mark of a live ancestor
that a lookup does not read (`lookup-ignores-ancestors`), a step of a
revocation that removes more than `REVOKE_BATCH` capabilities
(`revoke-batch-five`) and an object released before its last capability
(`close-release-early`). Each mutant is to be registered with its file,
the text that it finds and replaces and the theorems that must fail once
the code exists; the table describes the edit, and the final list follows
the classes that the implementation finds applicable. The composed layer
has no mutant.

| Name | Line | Source change | Must fail |
| --- | ---: | --- | --- |
| `new-size-unchecked` | 86 | `Tables::new` accepts storage of another size than the process capacity times `capability_slots` entries | Refinement of `Tables::new` |
| `new-generation-zero` | 86 | `Tables::new` writes each entry at generation 0 | Refinement of `Tables::new` |
| `lookup-bound-inclusive` | 87 | Check 1 accepts the slot number `capability_slots` | Refinement of `Tables::lookup` |
| `lookup-ignores-generation` | 87 | Check 3 is skipped | Refinement of `Tables::lookup` |
| `lookup-ignores-ancestors` | 87 | Check 7 reads the mark of the entry alone, not those of its live ancestors | Refinement of `Tables::lookup` |
| `derive-rights-unchecked` | 88 | The source needs GRANT alone, not the requested rights | Refinement of `Tables::derive` |
| `derive-badge-twice` | 88 | A nonzero badge is accepted on a source that has a badge | Refinement of `Tables::derive` |
| `derive-depth-seventeen` | 88 | The bound of a new path is 17 references instead of `MAX_DEPTH` = 16 | Refinement of `Tables::derive` |
| `copy-without-grant` | 89 | `copy` does not require GRANT on the source | Refinement of `Tables::copy` |
| `copy-drops-badge` | 89 | `copy` gives the new capability the badge 0 | Refinement of `Tables::copy` |
| `close-drops-children` | 90 | The deletion unlinks the closed entry without putting its children into its place | Refinement of `Tables::close` |
| `close-same-generation` | 90 | The deletion empties the slot at its generation instead of the next | Refinement of `Tables::close` |
| `close-release-early` | 90 | An endpoint or a notification is released when its count before the deletion is 2 | Refinement of `Tables::close` |
| `revoke-batch-five` | 91 | A step removes 5 capabilities instead of `REVOKE_BATCH` = 4 | Refinement of `Tables::revoke` |
| `revoke-removes-target` | 91 | The step that completes a revocation also deletes its target | Refinement of `Tables::revoke` |
| `revoke-pre-order` | 91 | A step removes the first child of the target instead of the leaf below it | Refinement of `Tables::revoke` |
| `install-any-bit` | 92 | `install` accepts a well-formed mask with a bit that the kind does not define | Refinement of `Tables::install` |
| `install-uncounted` | 92 | `install` does not add one to the count of the object | Refinement of `Tables::install` |
| `reserve-visible` | 93 | The reserved entry is usable before its commit | Refinement of `Tables::reserve` |
| `reserve-move-unmarked` | 93 | A reservation of a move is not recorded in the `moving` of its source | Refinement of `Tables::reserve` |
| `commit-ignores-mark` | 94 | `commit` does not refuse a reservation with a marked live ancestor | Refinement of `Tables::commit` |
| `commit-move-keeps-source` | 94 | A commit of a move does not delete its source | Refinement of `Tables::commit` |
| `abort-gone-deletes` | 94 | `abort` deletes the entry of the slot of a reservation that is no longer reserved at both of its generations | Refinement of `Tables::abort` |
| `teardown-ignores-pending` | 95 | A step deletes the target of a pending revocation instead of making a step of that revocation | Refinement of `Tables::teardown_step` |
| `teardown-batch-five` | 95 | A step takes 5 slots instead of `REVOKE_BATCH` = 4 | Refinement of `Tables::teardown_step` |
| `count-ignores-generation` | 96 | `count` gives the count of the slot of a reference of an earlier generation | Refinement of `Tables::count` |

### Specification mutations

Two changes of the specification check that the refinement theorems bind
it, by hand, until a tool makes such changes. Each makes the specification
stronger than the contract, so that the implementation no longer refines
it, and is expected to make the refinement theorem of its function fail;
when that theorem still holds, the specification is weaker than the
implementation where the change lies, and that is recorded as a finding.

| Change | Expected outcome |
| --- | --- |
| The frame of `State.remove`: the close also removes the reference of the closed entry from the path of each of its children | The refinement theorem of `Tables::close` fails on the close of an entry with a child, whose path the implementation leaves as it was ([Close](contract.md#close), Descendants stay) |
| The bound of `State.newPath`: a new path of exactly `MAX_DEPTH` references is refused too | The refinement theorem of `Tables::derive` fails on a derivation at the depth 16, which the implementation accepts; so does the specification test `DepthAccepted` |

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
   a read entry, and the object table by `&`, in place of the kernel root of
   [rule 3](../../../conventions/provable-subset.md#3-flat-relations-and-one-kernel-root),
   which the core does not have yet; the write entries also take the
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
   of a loop, and the result of each goes by value into the next.
2. **Checks first, one error type.** Each entry makes its checks in the
   order of its rule before its first write and returns `Result` with one
   error enumeration, `CapabilityError`, of the names of the contract; an
   error of `resolve` is matched to `WrongPool` or `StaleReference` without
   a conversion (`error-conversion`). The name of every enumeration that
   the extraction reaches is unique among the enumerations of all the
   targets, so the states of an entry, the mark, the mode and the results
   take names that no other target has, such as `EntryState` beside the
   `SlotState` of the objects component
   ([R6](../../../conventions/provable-subset.md#r6-enumeration-names-across-targets),
   `r6-same-enum-name`).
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
   counts and over the six pools in `count`. A walk through several tables
   holds the shared slice of their entries (`link-walk-through-tables`).
   A step of a revocation determines each leaf, its walk and its nearest
   live ancestor before its write, as the contract states.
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
   `cfg-shape`); the only `cfg` is the test module of the compile-fail
   cases, and the module has no interior mutability
   ([rule 8](../../../conventions/provable-subset.md#8-no-interior-mutability)).
7. **Visibility.** The items are `pub(crate)` except `Tables::new` with the
   value types that it takes and returns, as
   [extractability](contract.md#extractability) states.

The qualification cases cover these shapes. Four of them record shapes of
this module: `link-walk-through-tables`, the walk of the links between
entries of several tables, which a function makes on the shared slice of
the entries that an entry of the module takes from the object table;
`shared-table-loop`, a loop that holds the table itself by `&`, which the
tools reject; `staged-plan-results`, the plan and the results of `stage` in
the place of branches; and `record-in-words`, an entry in its words. Each
further shape of the implementation that no case records gets a case of its
own before the target is registered as formal.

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
  entry of it. All three are carried by the proof of object lifetimes,
  waits and sequential composition by release 0.2, which composes the
  steps by the destruction of a process and takes as its premise the
  alignment of the first capabilities by the specification of the creation
  component ([dependencies](specification.md#dependencies)).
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
  reserving the first capabilities that they charge, and the destruction of
  a process tearing down its table before its reap, is the proof of
  sequential composition ([unclosed dependencies](#unclosed-dependencies)).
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
  that nothing outside them changes.
