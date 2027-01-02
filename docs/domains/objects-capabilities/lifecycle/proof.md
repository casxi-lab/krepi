---
targets:
  - lifecycle
planned: []
---

# Lifecycle proof path

The proof path of the `lifecycle` component: the target that is to refine the
[specification](specification.md) of the [contract](contract.md), the premises
of its theorems with the guards that keep them, the plan of the proofs of the
statements, the code shapes that the implementation adopts so that the tools
translate it into code a proof can rely on, its trusted boundary, its mutants
and what no theorem states. The module `lifecycle` holds the ten roots. The
target is registered in `verification/targets.json` in the state `planned`,
with its name, module, description and roots alone
([proof targets](../../../formal-verification.md#proof-targets)). Its
obligations, its mutants and the lists of the functions that it proves and
reaches are registered with its proofs, as this page plans them; until
then the target is extracted and type-checked only when a run names it.

The statements of the specification itself, its invariants, its properties, its
alignment with the components that it composes and its specification tests, 162
in all, are registered in
[`verification/statements.json`](../../../../verification/statements.json) as
proved, with their theorems in seven modules below
[`verification/Krepi/Proofs/Lifecycle/`](../../../../verification/Krepi/Proofs/Lifecycle/)
([statements and proofs](../../../formal-verification.md#statements-and-proofs)),
and [Statements of the specification](#statements-of-the-specification)
describes them module by module. They are not obligations of the target: its
refinement theorems take the invariants that they need as hypotheses
([premises](#premises)).

## Targets

### lifecycle

| Field | Value |
| --- | --- |
| Name | `lifecycle`, in the state `planned` |
| Module | `Lifecycle`, the namespace of the generated definitions |
| Feature | `krepi.kernel.process-lifecycle`, [process lifecycle](../../../features/kernel/process-lifecycle.md) |
| Entries | The 10 rows of functions of the [entry table](contract.md#entry-points), lines 150 to 159 of the contract, with the constants of line 149: one target, not split, since the rows are at most 12; none of them is excluded, since the module has no `unsafe` code, assembly or MMIO. The row of `refused`, line 160, is no root: its body is that of `fault`, and it is an [open obligation](contract.md#open-obligations) |
| Roots | The 10 functions that the rows name, below |
| Budget | The default of 1,800 s, one part ([cluster and budget](#cluster-and-budget)) |

The roots are the full paths of the functions that these rows of the entry table
name, in the crate `krepi_kernel` of the root package and its module
`lifecycle` ([extractability](contract.md#extractability)): its `start_from`.
The constants `WATCH_SLOTS` and `SCAN_BATCH` and the value types `FaultRecord`,
`Step` and `Status` are not roots: the extraction reaches them through the
functions that use them.

| Line | Functions | Roots |
| ---: | ---: | --- |
| 150 | 1 | `krepi_kernel::lifecycle::init` |
| 151 | 1 | `krepi_kernel::lifecycle::is_alive` |
| 152 | 1 | `krepi_kernel::lifecycle::exit` |
| 153 | 1 | `krepi_kernel::lifecycle::fault` |
| 154 | 1 | `krepi_kernel::lifecycle::kill` |
| 155 | 1 | `krepi_kernel::lifecycle::destroy_step` |
| 156 | 1 | `krepi_kernel::lifecycle::acknowledge` |
| 157 | 1 | `krepi_kernel::lifecycle::reap` |
| 158 | 1 | `krepi_kernel::lifecycle::query` |
| 159 | 1 | `krepi_kernel::lifecycle::watch` |

**Obligations.** One for each root: its refinement theorem states that, for
every input of its machine widths
([widths and quantifiers](specification.md#widths-and-quantifiers)) and under
the premises below that its inputs need, the function returns the value that
its specification gives, with the state after it related to that of the
specification by the representation of the value types, or fails with the error
that its specification gives in the same order, and that a failure writes
nothing, signals nothing and gives no plan. Every loop of a function is bounded
by the [work bounds](contract.md#work-bounds) of its entry, so each refinement
theorem shows that the function returns. The mutants below name the theorem
that each must fail as the refinement theorem of a function; the registration
gives each theorem its Lean name. The parts of the relation that this component
settles:

- **The process slot.** The fields of this component in a process slot
  represent a `Record`: the state, the reason, the code, the fault record as a
  class, the class bits and an address, four positions for the registrations,
  and the four links as numbers of process slots with one value for none. The
  progress of the code holds its phase, a cursor or `next`, and the sub-step
  with whether its plan has been given; it represents the `Progress` of the
  specification, which has the phases 1 to 7 and no phase 8.
- **The thread of a process.** The code reads the process that each thread slot
  records, a field of the creation component, and `homes` of the specification
  stands for it. The relation is that they agree at every thread slot. No
  function of the module reads the owner of a thread slot for its process.
- **The state of the other components.** The specification holds one copy of
  the fields that the entries compose, with the wait record in two parts, that
  of the IPC view and that of the waits view. The code has one record of a
  wait, which stands for both. The relation of each part is that of the target
  of its component.
- **What follows a write-back.** The specification makes a call of an entry one
  step. The code signals the registrations after the write-back of phase 0,
  each in a transaction of its own; it makes the calls of `waits::drain` and
  then the release of phase 2 or 4 in one transaction after another; it writes
  the fields of this component, and clears the rows of a reaped process and of
  its thread, after the write-back, since no copy of a write set holds them; and
  it takes the ASID, the tables and the frames outside write sets
  ([check and execute](contract.md#check-and-execute)). So the refinement
  theorems relate the state after the last of these writes, and before the plan
  of the step is executed, to the state after the step.
- **The plans.** `Plan.release` stands for the release plan that
  `Asids::release_plan` gives for the address space of the working process,
  `Plan.reset` for the write plan of `Tables::reset` of its table set, with one
  `Zero` for each table in use, and `Plan.zero` for the frame plan of the frame
  that it names. That `Asids::release` takes in 6d the plan that `release_plan`
  gives again is part of the refinement of `destroy_step`.
- **The order of the wake-ups.** The state of the specification has no run
  queue, so a thread that a call wakes is ready and no more
  ([limits](specification.md#limits)). The refinement theorems of the entries
  that wake threads state the order of the calls of `scheduler::enqueue`
  themselves, that of the positions of the registrations and that in which
  `ipc::drain_step`, `waits::drain` and `waits::unpause` give the threads
  ([determinism](contract.md#determinism)).
- **The items of a write set.** That a transaction stages at most the numbers
  of [check and execute](contract.md#check-and-execute), 54 at most, and that a
  refused call stages nothing that is written back, are stated by the
  refinement theorems, since the specification has no write set.
- **What the code does not hold.** Whether the tables of a process have been
  reset, the private pages that it has still to take and the bytes of the
  frames are values of the specification alone, as those of the VM component.
  The relation leaves them open, and a premise that reads one of them is a rule
  that the composer keeps.
- **The injected fault.** The theorems are of the image without fault-injection
  points, so of the entries of the specification with none armed. A fault is an
  error of the specification like the others (`ErrorsAsListed`), which leaves
  no state, and is tested of the code at each point.

### Premises

The refinement theorems take these hypotheses where a function needs them. Each
is an invariant of the specification
([invariants](specification.md#invariants)), a premise of the proof path of a
component that the target reaches, a rule that a caller keeps, or a
representation of a value of the code. The translation does not show which
module may build a value, so the [compile-time guards](#compile-time-guards)
make each premise of a value true of every value that another module holds. In
the first column an invariant stands for the statements of its establishment,
`Boot<Invariant>`, and of its preservation, `<Entry><Invariant>` and
`Other<Invariant>`, which the specification names by it.

| Premise | Established by | Preserved by | Consumed by |
| --- | --- | --- | --- |
| `State.WellFormed`: every list has one element for each slot of its pool; a record has four positions, a cursor at most the capacity of its pool, or in phase 5 a slot of its table, and links that name process slots; and a slot without a process or without a notification holds the cleared fields | `ObjectTable::new` and the boot of the root; `init` for a new process | Every entry; guards 1 and 2 | Every entry: a slot, a link, a cursor and a position lie within their arrays |
| `State.ReasonMatches`: the state, the reason, the code, the fault record and the progress of a process fit together | `init` | Every entry; guard 1 | `query`, whose results are then those of the state; `kill`, `destroy_step` and `acknowledge`, which find a progress exactly at a dying process |
| `State.ThreadsPaired`: each live process has one thread, whose creator is the thread of the owner, and the object table and the ledger hold one thread pool | The boot; the creation component, which occupies the two slots in one write set | `reap` and phase 7, which release the two slots in both layers; every other entry | Every entry that looks for the thread of a process, a loop that then finds exactly one; `reap`, whose `ledger::release` returns the holdings to the thread of the owner |
| `State.ChildrenLinked` and `State.OwnersAcyclic`: the chains hold the children, and the walk along the owners ends at the root | The boot; `init`, which links the child last | `reap` and phase 7, which take a dead child out; every other entry | `kill`, `destroy_step` and `acknowledge`, whose descent then ends within the process capacity; `init` and `reap`, whose write sets have the neighbours of the process as items |
| `State.ThreadsRemoved` and `State.Swept`: the thread of a process that is not alive is in no structure, and what the phases have passed is gone | Phase 0; the steps of a destruction | Every entry; for the steps of other components the requirements on them ([the steps of other components](specification.md#the-steps-of-other-components)) | `destroy_step`, for the address space of 6a, which no CPU has loaded, and for the usages at phase 8; `reap`, whose `merge`, `credit` and `ledger::release` then do not fail |
| `State.SpacesMatch` and `State.PlansSettled`: the ASID is held until 6d is over, the tables are reset from 6c on, and the VM head holds a cursor in 6c alone | The creation of the process | The steps of 6a to 6d and `acknowledge` | `destroy_step`, for `Asids::release_plan`, `Tables::reset`, `vm::revoke_step` and `Asids::release`, none of which then fails; `acknowledge`, for `vm::acknowledge` |
| `State.RootAlive`, and `State.WatchesDistinct` | The boot | Every entry | `reap`, whose owner is live, and `exit`, `fault` and `kill`, which halt for the root alone; phase 0, which signals each registered notification once |
| `State.LayersHold`: the invariants of the capability tables, of the object table with its quota records, of the ledger and of the VM component | The boot of the root, by the entries of these components | Every entry, each of whose transactions is a sequence of steps of the four layers; the steps of other components (`State.OtherStepSound`) | Every entry that looks up a handle; the teardown of a table and the releases, whose credits do not fail; the revocation of the frames |
| `State.PartsHold`: the invariants of the IPC and waits components, on the processes of the threads | `BootPartsHold` at the boot of the root | No statement ([the premises](specification.md#the-premises)): the proof of object lifetimes, waits and sequential composition, by release 0.2 | `exit`, `fault`, `kill`, `destroy_step` and `watch`, which end waits, drain and signal through functions of the two components |
| `State.Running` and `State.Quiet`: the caller of the operation is the running thread of an alive process, and no plan is in flight | The dispatch, which passes the running thread of the call and executes each plan before the next call; the creation component, for `init` | - | The entries that `State.Permits` names; `kill` and `reap`, which charge or requeue the dispatch of the caller |
| The plan in flight has been executed when `acknowledge` is called, and no other entry has written the tables, the VM head or the ASID of the working process since it was given | `krepi_arch::el0::invalidate_asid`, `krepi_arch::mmu::apply` and `krepi_arch::frames::apply`; the [round trip of plans](../../runtime-sdk/dispatch/contract.md#the-round-trip-of-plans) of the dispatch | - | `acknowledge`, whose next plan and whose return of a frame rest on it |
| The table set of the process stands for its space at the base of its segment, as the relation of the [VM proof path](../../memory/vm/proof.md#vm) says | The creation of the process, with the plans of its image | The entries of the VM component; the plan of 6b, after which the set is that of a new process | `destroy_step` in 6b, whose plan holds one `Zero` for each table in use |
| The representations of the states of the objects, capabilities, budget-ledger, IPC, waits and VM components, with the premises of their proof paths | The boot, as those pages state | The entries of those components; for the fields of this one, the entries here | Every entry, through the functions that it calls |
| The slot of a new process has just been occupied by the caller of `init`, and its owner is the process that creates it or the kernel domain | `creation::spawn_commit` and `creation::boot_root`, after the write-back of the write set that holds `ObjectTable::occupy`, in the same transition | - | `init`, which checks nothing |
| The time `now` does not decrease and stays below $2^{63}$, with the premises of the [budget-ledger proof path](../../scheduling/budget-ledger/proof.md#premises) | The architecture crate, which reads the counter once on entry; that proof path | The entries of that component | `exit`, `fault`, `kill`, `destroy_step` and `reap`, whose removals, withdrawals and requeue charge up to `now` |
| Each field that an entry reads or writes is under its token, held by one CPU at a time from the first check of a transaction to its last write: that of the process slot, those of the slots on the path of the descent for a step of a destruction, and those of the components that it composes; with one CPU, the executing CPU | The caller | - | Every write entry, whose refinement is sequential; the transactions of `Krepi.Spec.Lifecycle.Tokens` |
| The write-set buffer has room for the items of each transaction, at most 54, within $W$ = 64 | The caller, which lends an empty buffer ([check and execute](contract.md#check-and-execute)) | Each transaction, which ends with its commit or its discard | Every `stage`, whose `WriteSetFull` the entries then never meet |
| A `usize` has 64 bits | The extraction triple `aarch64-unknown-none` | - | Every refinement theorem, for the platform that it is about; it restricts no input |

The arguments of a call are no premises. The theorems hold for every handle,
code, selector and word of bits, and for every reference of `is_alive`,
`destroy_step` and `acknowledge`. The fault record of `fault` is a value of its
type, whose cause `address_space::classify` gives; the theorem of `fault`
holds for each. The refinement theorems of `is_alive` and `query` take of the
rows above only those of the values that they read, and neither takes
`State.PartsHold`, `State.Running` or `State.Quiet`.

The functions of components without a specification give no premise that
another target proves. The refinement theorems of the roots that reach them
take as a hypothesis that each acts on the projection of its state as the local
abstraction of the specification does
([unclosed dependencies](#unclosed-dependencies)). Such a hypothesis is one of
the statement, for a person to review, and no premise of the registry.

### Compile-time guards

Premises that the translation does not show are fixed when the code compiles
([rule 6](../../../conventions/provable-subset.md#6-compile-time-guards)), each
with a compile-fail case below `kernel/compile-fail/` that the `subset` step
runs
([mechanical checks](../../../conventions/provable-subset.md#mechanical-checks)):

1. **Private fields of the lifecycle part of a process slot.** The state, the
   reason, the code, the fault record, the registrations and the progress are
   private to the module, so that a process is alive, dying or dead only as the
   entries wrote it: `init` writes the part of a new process. The links are
   private as well, and `init` and the reap of this module write them; the
   creation component stages the slots of `init` and no value of theirs. The
   case writes a
   struct literal of the type in another module and expects `E0451`.
2. **Private fields of the progress.** A progress is one that phase 0, a step
   or `acknowledge` wrote, so a cursor is within its pool and a sub-step
   follows the one before it. The case writes a struct literal of the type in
   another module and expects `E0451`.
3. **No duplication of the lifecycle part.** The type is not `Copy` or `Clone`:
   a copy put back would let a process return to Alive or take a step twice.
   The case derives `Clone` for the type and expects the assertion of rule 6 to
   fail the build with `E0283`. The kernel root, which holds the slots, has its
   own guard, that of the
   [creation proof path](../creation/proof.md#compile-time-guards).

A `Step` needs no guard: no entry takes one back, so no theorem rests on where
one came from. A `Status` and a `FaultRecord` are values whose every variant
the specification describes.

Rules that the guards do not keep stay with their callers. That no other
component gives a process that has left Alive an object, a capability, a page,
a child or a wait, wakes its thread, or clears its rows, is a requirement on
the steps of other components, of which the composition is to show that the
code keeps it. That a plan is executed once and before the next `acknowledge`
is a rule of the round trip of plans. And the guards of the components below
hold here as they do there: a quota record comes from the module `objects`, an
entry of a capability table from `capabilities`, a table set from
`page_tables`, a frame from `vm`, and a release plan, which `Asids::release`
uses up, from `address_space`. The `subset` step also checks the module for
`static mut`, interior mutability and `cfg` outside its allowlist
([rules 7 and 8](../../../conventions/provable-subset.md#8-no-interior-mutability)).

### Cluster and budget

The target reaches the functions of nine other modules, since a destruction
composes the components below it:

| Component | Functions | Proved by |
| --- | --- | --- |
| [Objects](../objects/proof.md) | `ObjectTable::resolve`, `release`, `counts` and `occupant`; `QuotaRecord::merge`, `credit` and `usage`; `WriteSet::stage`, `commit`, `discard`, `record` and `set_record` | The formal target `objects`, and `capabilities` for the last two; but for `occupant`, which no target proves yet |
| [Capabilities](../capabilities/proof.md) | `Tables::lookup`, `teardown_step` and `teardown_removals` | The formal target `capabilities`, but for `teardown_removals`, which no target proves yet |
| [Budget ledger](../../scheduling/budget-ledger/proof.md) | `ledger::release`, `available` and `cpu_time`; the charges that `scheduler::remove` and `scheduler::requeue` make | The formal target `budget-ledger` for the entries and for `charge` |
| [Page tables](../../memory/page-tables/proof.md) | `Tables::reset` | The formal target `page-tables` |
| [Waits](../../ipc-waits/waits/proof.md) | `waits::cancel`, `drain`, `signal` and `unpause` | The formal target `waits` |
| [IPC](../../ipc-waits/ipc/proof.md) | `ipc::settle`, `drain_step`, `reply_deleted` and `bound_thread` | The formal target `ipc`, under its assumptions on the functions of the scheduler, but for `bound_thread`, which no target proves yet |
| [VM](../../memory/vm/proof.md#vm) | `vm::revoke_step` and `vm::acknowledge` | The formal target `vm` |
| [Address space](../../memory/address-space/contract.md#open-obligations) | `Asids::release_plan` and `Asids::release`; `TablePool::segment` | None: its target is planned, without a specification ([unclosed dependencies](#unclosed-dependencies)) |
| [Scheduler](../../scheduling/scheduler/contract.md#open-obligations) | `scheduler::remove`, `requeue`, `enqueue` and `running` | None: it has no specification ([unclosed dependencies](#unclosed-dependencies)) |

The target is registered without any premise of another one
([premises](../../../formal-verification.md#premises)). A function of the table
that a formal target proves is proved again here, on the generated types of
this target and for every input under the premises of that proof path, and is
then listed in its `proves` with the functions that it reaches in turn; or it
is cut, with a premise that restates the registered theorem of its target over
these types. The functions of `ipc`, of `waits` and of `capabilities` reach
several hundred functions below them, so this choice decides the size of the
proof. It is made for each function when the obligations are registered, with
which lemmas of the proof sides of the components the proof modules may import,
the `*Lemmas` modules that hold no registered theorem.

In the other direction the planned target
[`creation`](../creation/proof.md#cluster-and-budget) reaches `init` and
`is_alive`, which it is to prove again, and `chain_end`, which no root of this
target reaches. No root reaches `fault_record` either, which the dispatch is to
call before `fault` ([entry points](contract.md#entry-points)). The entries of
the dispatch component, which have no target, are to rely on the refinement of
the others.

**External items.** With the code shapes below the target is to reach no
external item without a model, so its `unconstrained` is to be empty and no
function is `opaque`: the module reads no hardware and no global state, handles
no string and takes the time as an argument.

Estimates for the budget:

- The gate: the target keeps the default budget of 1,800 s for its extraction,
  the type check of its generated definitions, the build of its proofs and its
  mutants, one part, measured against that budget when its obligations are
  registered, and split into parts if it exceeds it. It is expected to reach
  more functions than any registered target, so a split is likely:
  `destroy_step` and `kill`, which reach the most, in a part of their own,
  `acknowledge` with them, and the other seven in another.
- The lane `lifecycle` holds the modules of the component, 25 modules of the
  statement side, of about 8,970 lines, and its 63 proof modules, with the
  budget of 2,400 s. Its proof modules import lemma modules of the objects,
  capabilities, budget-ledger, IPC, waits, VM and creation proofs. Its modules
  import the specifications of the capabilities, budget-ledger, IPC, waits, VM
  and creation components, with their objects and context parts, the statement
  modules of the creation, budget-ledger, VM and waits components and the
  composition of the IPC component, and the builder of the tests of the objects
  component. The replay of the 244 cases of the vector file is a separate run
  of `cargo xtask formal vectors`, once the contract names it beside the file.

### Statements of the specification

The 162 statements are proved in the lane, apart from the target. No proof
module imports one that holds a registered theorem; what several of them share
is in `*Lemmas` modules beside them.

| Module | Statements | Proof |
| --- | ---: | --- |
| `Invariants` | 121 | Two relations say what a step leaves. By the first it writes the record of one process and keeps the links of that record, the other records, the owners and the threads; by the second, waits, calls and loans only end. For each entry that is such a step, nine of the twelve follow from the first and from what the step does to that process, with the address spaces and the four layers as they are after the step, and need no premise on the parts; `WellFormed`, `ThreadsRemoved` and `Swept` need the second too, and for the five entries that end waits `State.PartsHold`. The phases of a destruction are proved in groups, 1 to 4, 5, 6a to 6d and 8, and put together for `kill` and `destroy_step`, with the end and the reap of a child in phase 7. More than that is needed above all in phase 5, that no thread waits on an object that the step releases, for these three, and that the thread of the process serves no call, for `Swept`; for the creation and the reap, which fill or free slots and are no such steps; and for `LayersHold`, the preservation of the four layers, from the proofs of their components. The steps of other components follow from the requirements on them, clause by clause, and `ReachableHolds` by induction |
| `Errors` | 1 | Entry by entry: the checks in their order against the rows of the table, one check at a time; and that the rest of an entry gives no error, from the invariants, and for the five entries that end waits also from `State.PartsHold` |
| `Properties` | 7 | `FirstCauseDecides` reads the record of the process through phase 0 and shows that no later call changes its cause, and `DeathSignalledOnce` compares an end with the end of the same process without registrations; `ReapAtDead` takes its sums from the steps of the ledger and of the quota records; `ReclaimInOrder` and `WritesWithin` go phase by phase, `WritesWithin` with a lemma for each of the parts that it names; `ChildrenInOrder` follows from the links that a step keeps and from the descent; and `DestructionCompletes` is an induction on the steps left, whose fall each phase shows |
| `Align` | 7 | By unfolding each entry into the transactions of the objects and budget-ledger layers that it calls, with a case split on the process that a step reaches and on its phase. In phase 5 each deletion of a batch is one step, in the order of the slots; with a pending revocation each capability that the step removes is one credit of a slot, and these credits commute |
| `AlignParts` | 2 | `HomesMatchPools` from `ThreadsPaired` and the release; `PartsKeepCaps` function by function, each of which leaves the capabilities by its definition, but for the credit of the page that an acknowledgement returns |
| `AlignCreation` | 2 | `InitMatchesCreation` by unfolding the commit and the boot of both components, field by field; `IsAliveMatchesCreation` from the abstraction of the records |
| `Stp` | 22 | Closed terms: one decision of the kernel (`decide +kernel`) evaluates each test, without a raised heartbeat limit |

The 58 witnesses of the specification are proved already, in the specification
([witnesses](specification.md#witnesses)).

## Trusted boundary

The target relies on these rows of the
[trusted boundary](../../../formal-verification.md#trusted-boundary): the Lean
kernel and the three standard axioms; Mathlib and the Aeneas Lean library;
Charon, the Rust nightly and Aeneas; and the compiler, which no proof covers.
It relies on no assembly, `unsafe` code, atomics, IRQ path or hardware: the
module has none ([open obligations](contract.md#open-obligations)). The
execution of the plans that it gives is outside it, in
`krepi_arch::el0::invalidate_asid`, `krepi_arch::mmu::apply` and
`krepi_arch::frames::apply`, and so is the halt, in the fatal path of the boot
component.

The target is to add no item to the boundary:

- **Cut points.** None that reads hardware or global state, and no `opaque`
  entry. A function of another component that is cut with a premise
  ([cluster and budget](#cluster-and-budget)) is listed here when the
  obligations are registered.
- **Models and trusted axioms.** None: no item of `models.json` or `tcb.json`,
  and no `trusted_axioms`. The witnesses use `decide +kernel`, which the kernel
  checks, and no native decision.
- **Derived methods.** The module calls no method that a `#[derive(..)]`
  defines, such as a derived `eq` of references, states or steps, which would
  stay unverified: it compares references field by field, and states, phases
  and steps with `match`.
- **Unconstrained items.** None when the module keeps the
  [code shapes](#code-shapes). Each library item below would otherwise be
  reached as an external declaration without a model
  ([R2](../../../conventions/provable-subset.md#r2-iteratorany)).

| Library item | Where the module would reach it | Shape that avoids it |
| --- | --- | --- |
| The provided methods of `Iterator` and the `IntoIterator::into_iter` of a `for` loop | The search for the thread of a process, the scan of a pool, the descent, the registrations | Code shape 5 |
| `Option::clone`, through a repeat expression of an `Option` | The four positions of a new process | Code shape 6 |
| `Option` and `Result` combinators that take closures, and `From` through `?` | The lookups and the errors of eight components | Code shape 3 |
| `From` and `TryFrom` between integers | The exit code, the selector, the numbers of slots | Code shape 4 |

## Unclosed dependencies

The rows of the contract's [open obligations](contract.md#open-obligations) for
`exit`, `fault`, `kill`, `destroy_step`, `acknowledge`, `reap` and `watch` stay
open beside the target: it proves each of them against this specification, in
which the states of the components below are copies, and what the entries do to
those states together is the proof of object lifetimes, waits and sequential
composition, by release 0.2.

The `unclosed` of the target is to list the functions that it reaches and does
not prove, those of components without a specification:

| Functions | Component | Local abstraction |
| --- | --- | --- |
| `scheduler::remove`, `scheduler::requeue` and `scheduler::enqueue` | [Scheduler](../../scheduling/scheduler/contract.md#open-obligations); no specification in release 0.1 | `State.remove`, `State.requeueOwner` and `State.wake`, on the state of each thread and the one dispatch; the charges are steps of the budget-ledger layer |
| `Asids::release_plan`, `Asids::release` and `TablePool::segment` | [Address space](../../memory/address-space/contract.md#open-obligations); its target is planned, without a specification | `State.asids` and `State.addressSpaces`; the segment is that of the process slot |

They are functions of the crate, not external items, so they are never
`unconstrained`: the extraction translates them, and the refinement theorems of
the roots take as a hypothesis that each acts on the projection of its state as
the local abstraction does. When one of these components has a specification
before this target is registered, the target proves its functions again instead
and the row goes.

The adapter that finds the per-CPU record of the executing CPU and masks its
interrupts is a row of the open obligations of the
[objects](../objects/contract.md#open-obligations) contract, and those that
lend its scheduler record and its ledger rows of the
[scheduler](../../scheduling/scheduler/contract.md#open-obligations) and
[budget-ledger](../../scheduling/budget-ledger/contract.md#open-obligations)
contracts; the write-set buffer comes to the entries as an argument.

## Mutants

The target is to register 29 source mutants, 1 to 3 for each row of the entry
table, among them the defects that the rules exclude: a later cause that
overwrites the first (`fault-replaces-cause`), a frame that returns before the
reset of the tables that map it (`step-frames-before-reset`), a reap of a
process whose destruction is not over (`reap-of-dying`), and an observer that
takes the position of the owner (`watch-owner-position-taken`). Each mutant is
to be registered with its file, the text that it finds and replaces and the
theorems that must fail once the proofs exist; the table describes the edit, and
the final list follows the classes that the implementation finds applicable.

The last column names statements of the
[specification](specification.md#invariants) that exclude the same change
there: with the specification so changed, they are false. So the code cannot
make the change against the specification, and the specification cannot follow
it against the statements, which are written from the contract.

| Name | Line | Source change | Must fail | Excluded by |
| --- | ---: | --- | --- | --- |
| `positions-three` | 149 | `watch` searches the positions 1 and 2 alone for an observer | Refinement of `watch` | `ErrorsAsListed` |
| `scan-of-128` | 149 | `SCAN_BATCH` is 128 | Refinement of `kill` and `destroy_step` | `ReclaimInOrder` |
| `init-child-unlinked` | 150 | `init` does not link the child into the chain of its owner | Refinement of `init` | `InitChildrenLinked`, `InitMatchesCreation` |
| `init-last-child-kept` | 150 | `init` leaves the last child of the owner as it was | Refinement of `init` | `InitChildrenLinked`, `InitMatchesCreation` |
| `is-alive-until-dead` | 151 | `is_alive` is true of a dying process | Refinement of `is_alive` | `IsAliveMatchesCreation` |
| `is-alive-by-slot` | 151 | `is_alive` does not compare the generation of the reference | Refinement of `is_alive` | `IsAliveMatchesCreation` |
| `exit-code-cut` | 152 | `exit` takes the low 32 bits of the code and does not refuse a greater one | Refinement of `exit` | `ErrorsAsListed` |
| `exit-of-root` | 152 | `exit` makes the root dying | Refinement of `exit` | `ErrorsAsListed`, `ExitRootAlive` |
| `exit-thread-kept` | 152 | Phase 0 does not call `scheduler::remove` | Refinement of `exit`, `fault`, `kill` and `destroy_step` | `ExitThreadsRemoved`, `LeaveProjectsLedger` |
| `fault-replaces-cause` | 153 | A fault of a process that is not alive writes its reason and its record | Refinement of `fault` | `FirstCauseDecides` |
| `fault-record-dropped` | 153 | `fault` writes the reason and leaves the record empty | Refinement of `fault` | `FirstCauseDecides`, `FaultReasonMatches` |
| `kill-by-observer` | 154 | `kill` looks its target up without a right | Refinement of `kill` | `ErrorsAsListed` |
| `kill-ends-each-step` | 154 | `kill` gives its result after every step of a destruction that gives no plan | Refinement of `kill` | `FirstCauseDecides` |
| `kill-signals-backwards` | 154 | The registrations are signalled from position 3 to position 0 | Refinement of `kill`, `exit`, `fault` and `destroy_step` | `DeathSignalledOnce` |
| `step-last-child` | 155 | The descent follows the last child of a process | Refinement of `kill`, `destroy_step` and `acknowledge` | `ChildrenInOrder`, `WritesWithin` |
| `step-highest-endpoint` | 155 | Phase 2 takes the highest slot of the scan that holds an endpoint of the process | Refinement of `destroy_step` | `ReclaimInOrder` |
| `step-frames-before-reset` | 155 | The step of 6b goes to 6c without waiting for the acknowledgement of the reset | Refinement of `destroy_step` | `DestroyStepPlansSettled`, `ReclaimInOrder`, `DestructionCompletes` |
| `acknowledge-of-target` | 156 | `acknowledge` reads the progress of the target and not that of the working process | Refinement of `acknowledge` | `ErrorsAsListed` |
| `acknowledge-unasked` | 156 | `acknowledge` does not check that a plan is in flight | Refinement of `acknowledge` | `ErrorsAsListed` |
| `acknowledge-ends-kill` | 156 | `acknowledge` of the release plan ends the kill and not its step | Refinement of `acknowledge` | `WritesWithin` |
| `reap-of-dying` | 157 | `reap` refuses an alive process alone | Refinement of `reap` | `ErrorsAsListed` |
| `reap-state-before-owner` | 157 | `reap` checks the state of the target before its owner | Refinement of `reap` | `ErrorsAsListed` |
| `reap-keeps-link` | 157 | `reap` leaves the process in the chain of its owner | Refinement of `reap` | `ReapChildrenLinked`, `ReapAtDead`, `ChildrenInOrder` |
| `query-any-selector` | 158 | `query` gives the fault record for every selector but 0 | Refinement of `query` | `ErrorsAsListed` |
| `query-by-controller` | 158 | `query` looks its target up with CONTROL in place of OBSERVE | Refinement of `query` | `ErrorsAsListed` |
| `query-time-of-caller` | 158 | `query` gives the CPU time of the current thread | Refinement of `query` | `ErrorsAsListed` |
| `watch-owner-position-taken` | 159 | An observer that is not the owner may take position 0 | Refinement of `watch` | `WritesWithin`, `ErrorsAsListed` |
| `watch-refusal-hidden` | 159 | `watch` succeeds without a registration when no position is free | Refinement of `watch` | `ErrorsAsListed` |
| `watch-after-death-unsignalled` | 159 | `watch` of a process that is not alive does nothing | Refinement of `watch` | `DeathSignalledOnce` |

### Specification mutations

Two changes of the specification check that the refinement theorems bind it, by
hand, until a tool makes such changes. Each breaks a rule that the contract
writes, and is expected to make the refinement theorem of its function fail;
when that theorem still holds, the specification is weaker than the
implementation where the change lies, and that is recorded as a finding.

| Change | Expected outcome |
| --- | --- |
| `State.register` replaces the bits of a registration with the same notification and does not join them | The refinement theorem of `watch` fails for a second registration, whose bits the implementation joins to the first ones ([death notifications](contract.md#death-notifications)); so do the statement `WritesWithin` and the specification test `WatchesAccepted` |
| `State.reap` leaves out the requeue of the current thread when it runs on the context of the owner | The refinement theorem of `reap` fails for that dispatch, which the implementation charges up to the time of the call ([reaping](contract.md#reaping), The effect); so does the statement `ReapProjectsLedger` |

## Qualification

The implementation adopts these code shapes, so that the pinned tools translate
every root into code that a proof can rely on. Each cites the
[provable Rust subset](../../../conventions/provable-subset.md) or the
qualification cases that record the outcome of the shape in
`verification/qualification/cases.json`.

### Code shapes

1. **Entries at the roots.** The functions are defined at the paths of the
   roots, with the arguments of their rules. They compose several components,
   so they receive the kernel root by `&mut`
   ([rule 3](../../../conventions/provable-subset.md#3-flat-relations-and-one-kernel-root)),
   and beside it the ledger, the run queues, the write-set buffer and the copies
   of the IPC and waits components by `&mut`, with the codes of the outcomes and
   the bounds of user addresses
   ([rule 8](../../../conventions/provable-subset.md#8-no-interior-mutability));
   `kill`, `destroy_step` and `acknowledge` also take the table segments, and
   the first two share the function of a step, so neither calls the other.
   `init`, `is_alive` and `refused`, which are called below an entry that has
   lent the root in parts, take the parts that they use.
   An entry lends the parts of the kernel root apart, once and in one call, to
   the function that holds its body (`root-lent-in-parts`). A function that
   branches takes the object table by `&mut`, also where it only reads it
   (`mut-table-lent-shared`), since the tools do not translate a branch or a
   loop that joins over a table taken by `&` (`shared-table-read`,
   `shared-table-join`, `shared-table-loop`).
2. **The checks of an entry in a function of their own.** Every check of an
   entry is in one function that gives a value that holds what the checks have
   fixed, the slot of the target, the thread that the search found, the working
   process and its phase, or the error; the write phase takes that value
   ([rule 1](../../../conventions/provable-subset.md#1-check-then-execute)).
   `destroy_step` has no such function for the whole step: after the descent,
   the checks of a phase stand in its function, before its first write. A
   check that is a loop, the search for a thread and the descent, comes before
   the branches on its result (`checks-before-loop`), and no loop stands in one
   arm of a branch (`loop-in-branch`).
3. **One error type.** An entry returns `Result` with one error enumeration of
   the names of the [contract](contract.md#errors), and the error of an entry
   below is matched to it without a conversion through `From`
   (`error-conversion`, `option-combinators`). An error of the write phase,
   which the premises exclude, is not dropped: the entry discards the write set
   in progress and returns it, or, after its first write-back or from the first
   `waits::drain` of a step on, and in `fault`,
   gives it as `Step::Failed` ([errors](contract.md#errors), Totality), and the
   theorem shows that none comes.
4. **Exact arithmetic.** The exit code and the selector are compared as
   registers of 64 bits before a cast with `as` narrows them
   (`integer-conversions`). A cursor that moves by a batch is a sum of numbers
   that the capacity of a pool bounds, compared with the capacity
   (`arithmetic`).
5. **Index loops, bounded.** The search for the thread of a process, the scan
   of a pool, the descent, the calls of `waits::drain` and the registrations
   are loops with a counter, each in a helper function with one loop, not
   iterator adapters or `for` loops (R2, `index-loop`, `single-loop`), bounded
   by the thread capacity, `SCAN_BATCH`, the process capacity, the thread
   capacity plus one and `WATCH_SLOTS`, in this order
   ([rule 4](../../../conventions/provable-subset.md#4-bounded-work-per-entry)).
   The descent carries the number of the slot and a count of the processes
   passed, so that it ends without the premise that the chains do not turn back
   (`link-walk-through-tables`).
6. **Fields of fixed size.** The four positions of a registration are an array
   of a structure of integers, a reference with the pool number 0 for a free
   position, and not an array of `Option`. The links are numbers, the slot plus
   1, with 0 for none. The state and the reason are enumerations, the progress
   is a structure with one private field that holds its enumeration, and the
   fault record of a slot is held in integers, which a `match` makes from the
   value type `FaultRecord`, without a cast with `as`; a function takes each by
   value after it has read the slot
   (`element-enum-match`, `element-enum-by-value`, `nested-enum-payload`). The
   record of a slot without a process has every byte 0. The
   module allocates nothing
   ([rule 2](../../../conventions/provable-subset.md#2-no-allocation-at-run-time)).
7. **One function for each phase.** `destroy_step` finds the working process,
   matches on its progress by value, and calls one function for the phase,
   which makes the transactions of its step and gives a `Step`. Phase 0 is one
   function, which `exit`, `fault`, `kill` and phase 7 call with their cause.
8. **Several transactions in one call.** Each transaction ends with the
   write-back or the discard of its write set before the next one begins, in a
   function of its own, so that a theorem of each speaks of a buffer at rest.
   The death notifications, the calls of `waits::drain` and the release are
   such functions. Each gives a `Result`, whose error the premises exclude and
   the entry gives as `Step::Failed`.
9. **Neighbours of a chain.** `init` and the reap change the links of the owner
   and of the siblings after the write-back, one after another
   (`write-by-link`), each read again from the table, since the
   owner, the previous and the next sibling may be the same slots as those of
   another item; the write set holds the keys of their slots.
10. **Plans as values.** The release plan, the write plan of a reset and the
    zero plan of a frame are values that borrow nothing, so a `Step` has no
    lifetime; `acknowledge` takes no plan and works out what
    follows from the progress and the VM head alone.
11. **One shape for every board.** The capacities are values, not a `cfg`
    ([rule 7](../../../conventions/provable-subset.md#7-no-shape-changing-cfg),
    `cfg-shape`), and a fault-injection point is the armed point of the
    write-set buffer, whose test configuration the objects component keeps
    apart from the image that is proved.
12. **Visibility.** The items are `pub(crate)`, as
    [extractability](contract.md#extractability) states: the architecture crate
    and the board crates call none of them.

The qualification cases cover these shapes one by one. A shape of the
implementation that no case records gets a case of its own before the target is
registered as formal.

## Not proved

- **The invariants of the other components.** That the steps of this component
  and of the others keep `State.PartsHold`, the invariants of the IPC and waits
  components on the states between two transitions, is no statement here.
  `ReachableHolds` is conditional on it. The proof of object lifetimes, waits
  and sequential composition carries it, by release 0.2.
- **The steps of the other components.** That the dispatch, the creation of a
  process and the operations of the other components make the steps that
  `State.OtherStepSound` admits, call the entries under their premises and
  execute one plan before the next ([LIFE-R01](requirements.md#life-r01),
  [LIFE-R05](requirements.md#life-r05)): the same proof. The statements of
  preservation take no reachability, so they compose with it.
- **A destruction among others.** That a destruction ends with the same state
  when the steps of other processes come between its calls
  ([LIFE-R05](requirements.md#life-r05), [LIFE-R06](requirements.md#life-r06))
  is not one statement: `DestructionCompletes` is about the calls of one kill
  alone, and about the steps left after a step of another component. The same
  proof composes it. Whether a call that ended with `Again` is made again is of
  the dispatch, and no statement bounds the time until it is.
- **The execution of the plans.** That the release plan invalidates the ASID on
  every CPU, that the reset plan leaves no entry in the tables and that a zero
  plan writes 0 into the frame ([LIFE-R05](requirements.md#life-r05)): the
  proof of the cache and TLB primitives and that of contexts, user copies and
  the private VM, by release 0.2, and the case `process-faults` of the QEMU
  boot suite.
- **Device grants.** The drains of phase 1
  ([LIFE-R05](requirements.md#life-r05)): the device-authority rules of the
  devices and DMA domain, with the proof of device grants and interrupt
  routing, by release 0.2. The statements are of a state in which no device
  grant is in use.
- **The fault record.** That the class, the bits and the address of a record
  are those of the exception ([LIFE-R03](requirements.md#life-r03)): the
  address-space component, whose `classify` gives the cause, with the host
  tests of `fault_record` of this module, which makes the record of it, and the
  QEMU tests.
- **The run queues.** That a removed thread is in no run queue and that the
  woken threads join in the order of the contract: the scheduler has no
  specification in release 0.1. The refinement theorems state the calls and
  take the hypotheses on its functions.
- **The end of the root.** The fatal path, its record on the serial port and
  the halt ([LIFE-R10](requirements.md#life-r10)): the boot component, carried
  by the proof of the boot and board assembly, the kernel boot and
  initialization code and the unsafe sites, by release 0.2, and the QEMU tests.
- **Results at EL0.** The numbers of the operations and of the errors and the
  registers of the results belong to the ABI inventory, and their
  write to the dispatch ([LIFE-R02](requirements.md#life-r02),
  [LIFE-R08](requirements.md#life-r08)).
- **Reads.** That an entry reads nothing of a process that it does not name is
  no theorem of its own: the refinement theorem gives the result as the
  function of the specification.
- **Faults.** The outcome of each fault-injection point of a test build
  ([LIFE-R11](requirements.md#life-r11)) is a host test; the specification
  states one armed point for each entry that has one.
- **Steps.** The [work bounds](contract.md#work-bounds) bound the steps of each
  entry; the refinement theorems show that each function returns, and no
  theorem states the number of its steps or the time of a release with the
  drains before it, the longest work of this component without a preemption
  point.
- **Concurrency.** The tokens of the process slots are held by one CPU at a
  time, and with one CPU by the executing CPU; the transactions of
  `Krepi.Spec.Lifecycle.Tokens` are sequential, and no theorem states the order
  in which several CPUs take them. That a call needs its tokens is shown by the
  witnesses `recordTakesToken`, `watchesTakeToken` and `progressTakesToken`, by
  no registered statement, and those of the ancestors by none
  ([limits](specification.md#limits)).
