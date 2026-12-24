---
targets:
  - ipc
planned: []
---

# IPC proof path

The proof path of the `ipc` component: the target that is to refine the
[specification](specification.md) of the [contract](contract.md), the
premises of its theorems with the guards that keep them, the code shapes
that the implementation adopts so that the tools translate it into code a
proof can rely on, its trusted boundary, its mutants and what no theorem
states. The module `ipc` holds every root, and no refinement theorem is
stated yet, so the target is registered in `verification/targets.json` in
the state `planned`, with its name, module, description and roots alone
([proof targets](../../../formal-verification.md#proof-targets)). Its
obligations, its mutants and the lists of the functions that it proves and
reaches are registered with its refinement proof, as this page plans them;
until then the target is extracted and type-checked only when a run names
it.

The statements of the specification itself, its invariants, its properties
and its specification tests, among them the projections to the composed
layer of the budget ledger, are registered in
[`verification/statements.json`](../../../../verification/statements.json)
with their theorems, which proof pull requests prove below
[`verification/Krepi/Proofs/Ipc/`](../../../../verification/Krepi/Proofs/Ipc/)
([statements and proofs](../../../formal-verification.md#statements-and-proofs)).
They are not obligations of the target: the refinement theorems of the
target take the invariants that they need as hypotheses
([premises](#premises)). No proof module imports one of the four that hold
these theorems, `Invariants`, `Properties`, `Composed` and `Stp`; the lemmas
that they rest on are in the `*Lemmas` modules beside them. The composed
layer of the specification, by which each transaction is aligned with the
steps of the composed layer of the budget-ledger specification
([Composed](specification.md#composed)), is not a target: no function of
this component implements those transitions, which the composing components
make, so it has no root, no mutant and no refinement here.

## Targets

### ipc

| Field | Value |
| --- | --- |
| Name | `ipc`, in the state `planned` |
| Module | `Ipc`, the namespace of the generated definitions |
| Feature | `krepi.kernel.ipc`, the [feature document](../../../features/kernel/ipc.md) that the requirements list; the registry names the feature once the obligations are registered |
| Entries | The 9 rows of the [entry table](contract.md#entry-points), lines 111 to 119 of the contract: one target, not split, since the rows are at most 12; none is excluded, since the module has no `unsafe` code, assembly or MMIO, and the effects of its operations on other components are not parts of its entries; the rows of lines 120 to 124, the functions of the test composition `ipc_rig`, are outside the target ([open obligations](contract.md#open-obligations)) |
| Roots | The 9 functions that the rows name, below |
| Budget | The default of 1,800 s, one part ([cluster and budget](#cluster-and-budget)) |

The roots are the full paths of the functions that the rows of the entry
table name, in the crate `krepi_kernel` of the root package and its module
`ipc` ([extractability](contract.md#extractability)): its `start_from`.
The value types, the reply record, the fields of an endpoint, the state
`Ipc` and its copies, the outcomes and `IpcError`, and the constant
`MESSAGE_WORDS` are not roots: the extraction reaches them through the
functions that use them.

| Line | Functions | Roots |
| ---: | ---: | --- |
| 111 | 1 | `krepi_kernel::ipc::init_endpoint` |
| 112 | 1 | `krepi_kernel::ipc::call` |
| 113 | 1 | `krepi_kernel::ipc::receive` |
| 114 | 1 | `krepi_kernel::ipc::reply` |
| 115 | 1 | `krepi_kernel::ipc::settle` |
| 116 | 1 | `krepi_kernel::ipc::reply_deleted` |
| 117 | 1 | `krepi_kernel::ipc::drain_step` |
| 118 | 1 | `krepi_kernel::ipc::check_receiver` |
| 119 | 1 | `krepi_kernel::ipc::has_call` |

**Obligations.** One for each root: its refinement theorem states that, for
every input of its machine widths
([widths and quantifiers](specification.md#widths-and-quantifiers)) and
under the premises below that its inputs need, the function returns the
value that its specification gives, for a write entry the endpoint fields,
reply records, capability entries, budget records and loans of the copies
after it with the projection of the waits and scheduler states, related to
them by the representation of the value types, or fails with the error
that its specification gives in the same order, and that a failure returns
nothing else and writes nothing. `receive` refines `State.receive` with
the end of each queued call whose delivery it refuses, a transaction of its
own within the call; `drain_step` refines `State.drainStep` step by step,
and that a drain ends is the statement `DrainTerminates` of the
specification, not of the target. Every loop of a function is bounded by
the [work bounds](contract.md#work-bounds) of its entry, so each
refinement theorem shows that the function returns. The mutants below name
the theorem that each must fail as the refinement theorem of a function;
the registration gives each theorem its Lean name.

### Premises

The refinement theorems take these hypotheses where a function needs them.
Each is an invariant of the specification
([invariants](specification.md#invariants)), a premise of the proof path
of a component that the target reaches, a rule that a caller keeps, or a
representation of a value of the code. The translation does not show which
module may build a value, so the
[compile-time guards](#compile-time-guards) make each premise of a value
true of every value that another module holds.

| Premise | Established by | Preserved by | Consumed by |
| --- | --- | --- | --- |
| The object table keeps `ObjectTable.WellFormed`, the capability tables the invariants of the [capabilities proof path](../../objects-capabilities/capabilities/proof.md#premises), and the ledger with its records those of the [budget-ledger proof path](../../scheduling/budget-ledger/proof.md#premises), the premises of time among them | The premises of those proof paths | Their entries, which this target reaches under those premises | The resolution of the references of threads and endpoints; the lookups, the installation of a reply capability, the reservation and commit of a transfer and the close of a reply capability; `lend`, `withdraw` and the charges of `block` and `requeue`. The parts of `WritesWithinKeys` for `call` and `receive` state the premise of the capability tables and the object table as one of the specification: the capabilities are those of a reachable state of the composed layer of the capabilities component |
| The state keeps `State.WellFormed`: at most $2^{16}$ slots in a capability table, one endpoint slot for each slot of the endpoint pool, one thread slot, budget record, creator and loan for each slot of the thread pool, every endpoint slot and thread slot shaped, a reply generation of at least 1 and the thread slot numbers that a slot holds, the first and last call of a queue, the receiver, the served call and the links of a queue, below the thread capacity, while the thread that an endpoint is bound to is not bounded; and the current thread a thread slot | The boot (`BootWellFormed`); with guards 1 to 4, every reply record and endpoint record that the state of the module holds is one that the boot or the entries of the module wrote | Each write entry (`InitEndpointWellFormed` to `DrainStepWellFormed`) | Every entry that reads a slot by a number that the object table resolves or that this premise bounds, whose index then lies within its pool: the slot of the thread of a party too, since `State.PartyRuns` makes that thread live, but not that of the thread that an endpoint is bound to, which this premise does not bound; the delivery, whose reservation of a transfer then names the slot that it reserves; the end of a delivered call, whose raised generation then stays at least 1 |
| The state keeps the functional invariants, `State.Holds`: the root booted, the owners distinct, the queues linked, the receivers waiting, the calls with their waits, the waits blocked, the serving matched, the loans along the calls, the calls acyclic and the replies held | The boot (`Boot<Invariant>`); for `State.OwnersDistinct`, also the creation and lifecycle components, as its own row below gives. `State.ReceiversWait` and `State.RepliesHeld` read the owner of a thread slot too, that of the receiver and that of the server of a delivered call: on the states that the creation component produces, the first fails once a thread waits in a receive and the second once a call is delivered, until the specifications of the creation and lifecycle components align the reading ([invariants](specification.md#invariants)), and the refinement theorems take neither of the conjuncts that read it (below) | Each write entry (`<Entry><Invariant>`) | `call`, whose walk ends within its bound and whose delivery at once finds the receiver's slots and process; `receive`, which takes the first call of a linked queue; `reply`, whose replier is the server and whose generation check rests on the replies held; `settle` and `drain_step`, which end the call that the reply record names; the withdrawal, which starts at the server and follows the loans |
| The party of `call`, `receive` and `reply` runs, `State.PartyRuns`: its thread is live, the current thread and running, and its process owns it | The dispatch, which passes the running thread of the system call and its process, under the reading of the owner of a thread slot as the process of the thread itself. The objects and creation contracts make the creator the owner of a thread, so on the states that the creation component produces the dispatch does not give the last conjunct until the specifications of the creation and lifecycle components align the reading ([invariants](specification.md#invariants)) | - | The three entries, whose caller, receiver or replier is then the thread that the dispatch charges and blocks |
| The endpoint slot of `init_endpoint` is unused, `State.EndpointUnused`: no thread has a call or a receive on it | The creation component, which calls `init_endpoint` in the write set that occupies a free slot | - | `init_endpoint`, which writes an empty queue and no receiver and so keeps `State.QueuesLinked` and `State.ReceiversWait` |
| The threads of distinct thread slots belong to processes in distinct process slots, `State.OwnersDistinct` | The boot, where no thread slot holds a thread of a process; under the reading of the owner of a thread slot as the process of the thread itself, the creation and lifecycle components, which create one thread for each process and reap it before its process slot is used again. The objects and creation contracts make the creator the owner of a thread, so on the states that the creation component produces the invariant fails once a creator has two live children, until the specifications of the creation and lifecycle components align the reading ([invariants](specification.md#invariants)) | Each write entry, none of which writes an object slot; the transitions of those components | `reply`, whose replier, a thread of the process whose table holds the reply capability, is then the server of the call |
| The functions of the waits and scheduler components that the entries call act on the projection of their states as the functions of the [local abstraction](specification.md#local-abstraction) do | The specifications of those components, open ([unclosed dependencies](#unclosed-dependencies)) | - | Every write entry that begins, delivers or completes a wait, blocks, enqueues or requeues a thread, or completes a bound thread with `source_ready` |
| Each field of the [state fields](contract.md#state-fields) is written under its token, held by one CPU at a time from the first check of a transaction to its write-back; with one CPU, the executing CPU | The caller | - | Every write entry, whose refinement is sequential; the transactions of `Krepi.Spec.Ipc.Tokens` |
| The write-set buffer has room for the items of the entry, at most 25 of this page with those of the entries that it composes, within $W$ = 64 | The composers ([Check and execute](contract.md#check-and-execute)) | - | `stage`, whose `WriteSetFull` the entries then never meet |
| The endpoint pool and the thread pool have at most `RECORDS` = 256 slots | The boot wiring, a premise of the composition ([extractability](contract.md#extractability)) | - | Every entry: at a slot at or beyond the tables a read gives a cleared record and a write changes nothing |
| The buffer and the copies are empty when `receive` begins | The composers ([extractability](contract.md#extractability)) | - | `receive`, which writes the end of each queued call that it refuses back, and with it whatever the buffer and the copies hold |

No function of the specification reads the owner of a thread slot; only
the invariants read it, through `State.ownerOf`. So the refinement theorems
take no conjunct that reads it: neither the last conjunct of
`State.PartyRuns`, that the process of the party owns its thread, nor
`State.OwnersDistinct`, nor, of `State.Holds`, the conjunct of
`State.ReceiversWait` that a receiver waits through an entry of the table
of its owner and the conjunct of `State.RepliesHeld` that the current
reply capability of a delivered call lies in the table of the owner of its
server. On the states that the creation component produces under the
objects and creation contracts, the first fails for the thread of a child
with its own process and for the root's thread, the second once a creator
has two live children, the third once a thread waits in a receive and the
fourth once a call is delivered; a refinement theorem that took them would
not apply to the calls of the kernel.

Whether an endpoint is served is not a premise: it is an argument that the
composer passes, and the refinement theorems hold for both of its values.
The premises of the composition, that the composers settle an expired
wait before the operation of its transition, order the events of one
transition, settle the waits through a revocation in its pending
transition and order the steps of the destruction of a process, are not
premises of the refinement theorems: the entries do not need them to give
the values of their specifications. They are the conditions under which
the transactions of the components compose, and that the composing
components keep them is what their specifications are to align with
([not proved](#not-proved)).

### Compile-time guards

Premises that the translation does not show are fixed when the code
compiles ([rule 6](../../../conventions/provable-subset.md#6-compile-time-guards)),
each with a compile-fail case that the `subset` step runs
([mechanical checks](../../../conventions/provable-subset.md#mechanical-checks)),
the files `ipc-*.toml` below `kernel/compile-fail/`:

1. **Private fields of `ReplyRecord`.** `ipc::ReplyRecord` keeps its fields
   private to the module, so that only the entries of the module write the
   generation of a reply record, the state of its call, its slots and its
   `serving`; no other module forges a generation that would let an old
   reply capability complete a later call, or a delivered call that no
   server serves. The case writes a struct literal of `ReplyRecord` in
   another module and expects `E0451`.
2. **No duplication of `ReplyRecord`.** `ReplyRecord` implements neither
   `Clone` nor `Copy`, by the assertion of rule 6: the table of `Ipc` holds
   the one reply record of each thread slot, so a copy would let two records
   of one thread diverge, the generation of one raised by the end of a call
   while the other still matches the badge of its reply capability. The case
   derives `Clone` for `ReplyRecord` and expects the assertion to fail the
   build with `E0283`.
3. **Private fields of `EndpointRecord`.** `ipc::EndpointRecord`, the fields
   of this page of an endpoint, keeps them private to the module, so that
   only `init_endpoint` writes `bound` and only the entries of the module
   change the queue and the receiver; no other module binds another thread
   or links a queue that the invariants exclude. The case writes a struct
   literal of `EndpointRecord` in another module and expects `E0451`.
4. **No duplication of `EndpointRecord`.** `EndpointRecord` implements
   neither `Clone` nor `Copy`, by the same assertion: the table of `Ipc`
   holds the one record of each endpoint slot, so a copy would let two
   queues of one endpoint diverge. The case derives `Clone` for it and
   expects the assertion to fail the build with `E0283`.

`Ipc` and `IpcCopies`, which hold these records, keep their fields private
as well, and the same assertion covers both.

A reply capability is an entry of the capability tables, which the guards
of the [capabilities proof path](../../objects-capabilities/capabilities/proof.md#compile-time-guards)
keep: no other module forges an entry or duplicates the tables. The
handle of a reply capability, its badge and the generations that the
entries take are register values or values that a composer passes, each
checked by its entry against the reply record or the object table, so a
forged, stale or copied value gives an error and stands for no call; they
carry no premise and are `Copy`. `IpcError` and the other enumerations of
the module are values whose every variant the specification describes.
The `subset` step also checks the module for `static mut`, interior
mutability and `cfg` outside its allowlist
([rules 7 and 8](../../../conventions/provable-subset.md#8-no-interior-mutability)),
so the state and the buffer come in by `&mut` alone, and the module has no
`unsafe` code and no assembly ([extractability](contract.md#extractability)).

### Cluster and budget

The target cuts no function of its own module. It reaches the entries of
three components whose specifications this one imports: of the
[objects](../../objects-capabilities/objects/proof.md) component,
`ObjectTable::resolve`, `ObjectTable::counts`, for the bounds of its loops,
and `WriteSet::stage`; of the
[capabilities](../../objects-capabilities/capabilities/proof.md)
component, `Tables::lookup`, `Tables::install`, `Tables::reserve`,
`Tables::commit` and `Tables::close`, and the checks of a reservation made
apart, `Tables::check_source`, `Tables::check_depth` and
`Tables::check_slot`; and of the
[budget-ledger](../../scheduling/budget-ledger/proof.md) component,
`ledger::lend`, `ledger::withdraw`, `ledger::check_loan_depth` and, through
the scheduler, `ledger::available` and `ledger::charge_if`. `receive`, which
writes back the end of each queued call that it refuses, reaches the
write-backs of the three as well: `WriteSet::commit`,
`Tables::write_counts` and `Ledger::commit`. It proves them on its own
generated types and for every input under the premises of their proof paths,
and lists them in its `proves`, with the functions that they reach in turn,
as the capabilities and budget-ledger targets do for the functions of the
objects component that they reach, so it depends on no theorem of those
targets. It proves them again but for the four checks,
`charge_if`, `write_counts` and `Ledger::commit`, which no root of those
targets reaches and which the contracts of the two components list for this
one
([capabilities](../../objects-capabilities/capabilities/contract.md#open-obligations),
[budget ledger](../../scheduling/budget-ledger/contract.md#open-obligations)).
Which lemmas of their proof sides its proof modules may import, the
`*Lemmas` modules that hold no registered theorem, is settled when its
proofs are written. It reaches as well the functions of the waits and
scheduler components that the entries call, of which it proves only those of
the module `waits` that read a wait and its queue links, write these links
and write back the copies, and `RunQueues::commit`, which writes the copies
of the scheduler back ([unclosed dependencies](#unclosed-dependencies)).

It reads and writes the object table, the capability tables and the ledger
with its records, whose invariants the `objects`, `capabilities` and
`budget-ledger` targets rely on too: they are part of the specifications
that these targets import, and no premises of the registry
([premises](../../../formal-verification.md#premises)). What the entries
assume of the functions of the waits and scheduler components, which the
target leaves unproved, is to be a premise of the registry once a formal
target proves its statement and a target of the kernel may take one. The tie
with the target `budget-ledger` runs both ways and is listed apart: the two
rules of the IPC component on which `lend` and `release` rely
([premises of the composition](../../scheduling/budget-ledger/contract.md#lending)),
that a lender has lent its context to no other thread and that the loans
downstream of a thread are withdrawn before the reap of its process, are
kept by this component, `State.LoansFollowCalls` and `State.WaitsBlock`
with the withdrawal at the end of every delivered call, while the theorems
of this target rest on the premises of that one. A Lean module can import
the generated definitions of several of these targets, but not two
declarations of one external item
([R6](../../../conventions/provable-subset.md#r6-enumeration-names-across-targets)).

Estimates for the budget:

- The statements of the specification: 105 statements of invariants, 7
  properties and 22 specification tests, 134 in all. Those of the entries
  follow the queue of an endpoint along its links, the walk of the call
  graph along the live calls and the chain of a withdrawal along the loans,
  by induction on the fuel of each, with the capability tables through the
  lemmas of the capabilities proof side; those of the composed layer, 9,
  follow the boot of the root and the steps `deliver`, `finish` and
  `account` of the budget-ledger layer with the lemmas of its proof side.
  The specification tests are closed terms that `decide +kernel` proves
  under the default `maxHeartbeats`, which the kernel enforces too: it
  stops a check that counts more than about 585,000 heartbeats, as some
  tests do from the fixtures as built. Each test therefore starts from
  literal states, the fixtures and the states after the endpoints and
  links of some cases, each checked against the specification by a
  decision of its own; on a Darwin host the kernel checks the 22 and
  these states in about 1.3 s, measured against the budget of the
  lane. The witnesses are proved in the
  specification.
- The functions of the other components: the target proves again those of
  the objects, capabilities and budget-ledger components that it reaches,
  among them the loops of the walks of the capability tables and of
  `WriteSet::position`, and their termination.
- The gate: the target keeps the default budget of 1,800 s for its
  extraction, the type check of its generated definitions, the build of its
  proofs and its mutants, one part; its part, which proves again the
  functions of three components, is measured against that budget when its
  obligations are registered, and split into parts if it exceeds it.
  Unless the registration cuts them, the functions of the waits and
  scheduler components that the entries call bring their own callees, the
  deadline table and the run queues among them, into the extraction and
  the type check of the target, which that measure includes. The lane
  `ipc` holds the modules of the statement side of the component, 15
  modules of 5,533 lines, and its 32 proof modules, with the budget of
  2,400 s; it imports the objects, capabilities and budget-ledger
  specifications and lemma modules of their proofs. The statement side
  builds in seconds, and the replay of the 345 cases of the vector file
  takes a few seconds on a Darwin host, a separate run of `cargo xtask
  formal vectors`.

## Trusted boundary

The target relies on these rows of the
[trusted boundary](../../../formal-verification.md#trusted-boundary): the
Lean kernel and the three standard axioms; Mathlib and the Aeneas Lean
library; Charon, the Rust nightly and Aeneas; and the compiler, which no
proof covers. It relies on no assembly, `unsafe` code, atomics, IRQ path or
hardware: the module has none. The scheduler record and the ledger of the
executing CPU come from adapters that other contracts list, open
obligations, and the write-set buffer from the first composer of a write
entry, which lends it; none of them is a trusted item
([unclosed dependencies](#unclosed-dependencies)).

The target is to add no item to the boundary:

- **Cut points.** None planned, and no `opaque` entry of its own module: no
  function of the module reads hardware or global state, and the time and
  whether an endpoint is served are arguments. The functions of the waits
  and scheduler components that it reaches and does not prove are unclosed,
  not trusted: a function without a proof is never trusted by a proof
  ([unclosed dependencies](#unclosed-dependencies)).
- **Models and trusted axioms.** None: no item of `models.json` or
  `tcb.json`, and no `trusted_axioms`. The witnesses use `decide +kernel`
  or `rfl`, which the kernel checks, and no native decision.
- **Derived methods.** The module calls no method that a `#[derive(..)]`
  defines, such as a derived `eq` of references, states or outcomes, which
  would stay unverified: it compares references field by field and
  states, kinds and outcomes with `match`.
- **Unconstrained items.** None when the module keeps the
  [code shapes](#code-shapes). Each library item below would otherwise be
  reached as an external declaration without a model
  ([R2](../../../conventions/provable-subset.md#r2-iteratorany)).

| Library item | Where the module would reach it | Shape that avoids it |
| --- | --- | --- |
| The provided methods of `Iterator` and the `IntoIterator::into_iter` of a `for` loop | The walk of the call graph, the calls that a receive takes and the chain of a withdrawal | Code shape 4 |
| `Option` and `Result` combinators that take closures | The links of a queue, the receiver, `serving` and the resolution of a reference | Code shape 5 |
| `checked_add`, `saturating_sub` | The raise of a generation and the depth of a loan | Code shape 3 |
| `Vec` and the other collections of `alloc` | The queue of an endpoint and the threads of a walk | Code shape 5 |

## Unclosed dependencies

The target leaves open the rows of the contract's
[open obligations](contract.md#open-obligations) that the composition
carries: the end of a composer's write set, `IpcCopies::finish` with the
discard that it reaches, and the two constructors, which no root reaches.
The adapters that lend the scheduler record and the ledger of the
executing CPU are rows of the open obligations of the
[scheduler](../../scheduling/scheduler/contract.md#open-obligations) and
[budget-ledger](../../scheduling/budget-ledger/contract.md#open-obligations)
contracts, and the one that finds the per-CPU record of the executing CPU
and masks its interrupts a row of those of the
[objects](../../objects-capabilities/objects/contract.md#open-obligations)
contract. The write-set buffer is not in that record: the first composer
of a write entry lends it by `&mut`, as the
[objects contract](../../objects-capabilities/objects/contract.md#extractability)
says.

The functions of the waits and scheduler components that the entries
call, `waits::begin`, `waits::deliver`, `waits::complete`,
`waits::source_ready`, `scheduler::block`, `scheduler::enqueue` and
`scheduler::requeue`, are reached by the extraction and not proved by this
target: the specification writes them on a local abstraction of the states
of those components ([local abstraction](specification.md#local-abstraction)).
They are functions of the crate, not external items, so they are never
`unconstrained`: they are listed in the `unclosed` of the target,
translated, and the refinement theorems of the roots take as a premise that
each acts on the projection of those states as its function on the local
abstraction does ([premises](#premises)). Where the translation of one of
them reaches what the extraction cannot translate, such as the deadline
table or the run queues, the registration of the obligations cuts it
instead, with its source and its reason, still in `unclosed`; such a cut is
a cut point of the boundary, which the guard reviews
(`registry-opaque-added`) and this page then lists.
The other functions of the module `waits` that the entries
call are the reads of a wait and of its queue links, `Waits::waiting` and
`Waits::queue`, the write of these links, `WaitCopies::set_queue`, and, at
the end of a queued call that a receive refuses, the write-back of the
copies with `WaitCopies::commit`, which drops them: those of the wait
records, of the wait sets, of the notifications and of the deadline table.
In the module `scheduler` it is `RunQueues::commit`, the write-back of its
copies at the same end. No function of the local abstraction stands for them:
this target proves them itself and lists them in its `proves`, with the
functions that they reach. The write of the results of that call,
`Completion::write`, is for the target [`waits`](../waits/proof.md#waits) to
prove, as a root that its registration adds; it is among the `unclosed` of
this one, with the functions of the context component that it reaches. The
specification of the waits component aligns its wait records with the local
abstraction, and the refinement theorems of the target `waits` are to
discharge the premise for its functions; the scheduler has no specification
in this release, and its functions stay unclosed until it has one. A premise
that a translated function does not keep would make the refinement theorems
hold vacuously: the review of the registration of the obligations checks each
such premise against the translated body, and the source mutants of the
entries, each of which must fail its theorem, would survive, which the gate
reports.

The order of the operations of different components within a transition
is the composer's: the dispatch settles an expired wait before the
operation of the transition and the waits through a revocation in its
pending transition, and orders the events of one transition; the
lifecycle component orders the steps of the destruction of a process. The
composed layer of the specification is refined by no target of this
component, and the agreement of the object table of the capabilities state
with that of the budget-ledger layer on the thread pool is not stated
here. The sequential composition of these by the composing components, the
dispatch, creation and lifecycle, is the proof of object lifetimes, waits
and sequential composition, by release 0.2, and the specifications of
those components align with it
([dependencies](specification.md#dependencies)).

## Mutants

The target is to register 20 source mutants, 1 to 3 for each row of the
entry table, among them the defects that the rules exclude: a call that
closes a cycle through a queued call (`call-walk-ignores-queued`), a badge
taken from the words (`call-badge-from-words`), a receive by a thread that
is not bound (`receive-any-thread`), a reply that an old capability
completes (`reply-ignores-generation`) and a kill that makes its thread
ready (`settle-cancelled-wakes`). Each mutant is to be registered with its
file, the text that it finds and replaces and the theorems that must fail
with the obligations of the target; the table describes the edit, and the
final list follows the classes that the implementation finds applicable.
The composed layer has no mutant.

| Name | Line | Source change | Must fail |
| --- | ---: | --- | --- |
| `init-endpoint-unresolved` | 111 | `init_endpoint` binds the reference of the thread without resolving it | Refinement of `init_endpoint` |
| `init-endpoint-keeps-queue` | 111 | `init_endpoint` writes `bound` and leaves `first`, `last` and `receiver` as they were | Refinement of `init_endpoint` |
| `call-cycle-unchecked` | 112 | Check 4 tests `SelfCall` alone and skips the walk | Refinement of `call` |
| `call-walk-ignores-queued` | 112 | The walk follows delivered calls alone | Refinement of `call` |
| `call-badge-from-words` | 112 | The delivery gives the receiver the first word as the badge | Refinement of `call` |
| `receive-any-thread` | 113 | Check 3 is skipped, so any thread with RECEIVE receives | Refinement of `receive` |
| `receive-takes-last` | 113 | The receive takes the last queued call instead of the first | Refinement of `receive` |
| `receive-loan-depth-nine` | 113 | The delivery of a queued call accepts the depth 9, beyond `MAX_LOAN_DEPTH` = 8 | Refinement of `receive` |
| `reply-ignores-generation` | 114 | The check of the generation against the badge is skipped | Refinement of `reply` |
| `reply-keeps-capability` | 114 | The reply does not close the reply capability | Refinement of `reply` |
| `reply-generation-kept` | 114 | The end of the call by a reply does not raise the caller's reply generation | Refinement of `reply` |
| `settle-cancelled-wakes` | 115 | A settlement with `Cancelled` makes its thread ready | Refinement of `settle` |
| `settle-revoked-no-pause` | 115 | A settlement with `Revoked` records no pause | Refinement of `settle` |
| `settle-ended-again` | 115 | A settlement of a thread whose call has ended writes its outcome again instead of giving `none` | Refinement of `settle` |
| `reply-deleted-any-generation` | 116 | `reply_deleted` ends a delivered call whatever the generation of its reply record | Refinement of `reply_deleted` |
| `reply-deleted-timeout` | 116 | `reply_deleted` ends the call with `Timeout` instead of `PeerClosed` | Refinement of `reply_deleted` |
| `drain-queue-first` | 117 | A step settles the first queued call before the receiver | Refinement of `drain_step` |
| `drain-skips-served` | 117 | A step gives `drained` while the bound thread serves a call to the endpoint | Refinement of `drain_step` |
| `check-receiver-any-thread` | 118 | `check_receiver` accepts every live thread | Refinement of `check_receiver` |
| `has-call-receiver` | 119 | `has_call` gives true when a receiver waits, instead of when the queue holds a call | Refinement of `has_call` |

### Specification mutations

Two changes of the specification check that the refinement theorems bind
it, by hand, until a tool makes such changes. Each strengthens the frame of
an entry where the contract fixes a write, so that the specification leaves
an item as it was that the implementation writes, and is expected to make
the refinement theorem of its function fail; when that theorem still
holds, the specification is weaker than the implementation where the
change lies, and that is recorded as a finding.

| Change | Expected outcome |
| --- | --- |
| The delivery of `State.deliver`: the receiver's `serving` is not written | The refinement theorems of `call` and `receive` fail on a delivery, after which the implementation records the call that the receiver serves ([Delivery](contract.md#delivery), step 4); so does the specification test `LendingRejected`, whose second receive of the server is then not refused with `ReplyPending` |
| The end of `State.endDelivered`: an end with `Timeout` keeps the caller's reply generation | The refinement theorem of `settle` fails on the timeout of a delivered call, after which the implementation refuses the reply with `ReplyGone` ([Replies](contract.md#replies)); so does the specification test `RepliesRejected` |

## Qualification

The implementation adopts these code shapes, so that the pinned tools
translate every root into code that a proof can rely on. Each cites the
[provable Rust subset](../../../conventions/provable-subset.md) or the
qualification cases that record the outcome of the shape in
`verification/qualification/cases.json`.

### Code shapes

1. **Entries at the roots.** The functions are defined at the paths of the
   roots, with the arguments of their rules, and in place of the kernel root
   of
   [rule 3](../../../conventions/provable-subset.md#3-flat-relations-and-one-kernel-root),
   which the core does not have yet, with its parts, as the
   [contract](contract.md#extractability) lists them: the state of the
   module and that of the waits by `&`, by `&mut` for `receive` alone, and
   what a write entry changes, with the object table, by `&mut`
   ([rule 8](../../../conventions/provable-subset.md#8-no-interior-mutability)).
   A function that branches while it lends the object table takes it by
   `&mut` (`mut-table-lent-shared`). A handle, the words, a deadline, the
   time, a slot and a generation are `u64` arguments, a thread and an
   endpoint references of the objects component, the running thread with its
   process a `Party`, an outcome an enumeration and whether an endpoint is
   served a `bool`.
2. **Checks first, one error type.** Each entry makes its checks in the
   order of its rule before its first write, the walk of the call graph and
   the reads of the queued calls of a receive that would block among them,
   and returns `Result` with one error enumeration, `IpcError`, of the
   names of the contract; an error of a lookup or of `resolve` is matched
   to the error of this page without a conversion (`error-conversion`,
   `checks-before-loop`).
3. **Exact arithmetic.** A reply or wait generation is compared with
   $2^{64} - 1$ before it is raised, the depth of a loan with
   `MAX_LOAN_DEPTH` before the delivery, and a deadline passes when it is
   not 0 and not later than `now`, each with a comparison and `+`, not
   with a function of the library (`arithmetic`, `checked`).
4. **Index loops, bounded.** The walk of the call graph, the calls that a
   receive takes and the chain of a withdrawal are loops with a counter,
   not iterator adapters or `for` loops (R2, `index-loop`,
   `single-loop`), each bounded by its work bound: the thread capacity less
   one steps, the thread capacity calls and `MAX_LOAN_DEPTH` threads
   ([rule 4](../../../conventions/provable-subset.md#4-bounded-work-per-entry)).
   The thread capacity is the sum of the three counts of the thread pool,
   which `ObjectTable::counts` gives.
5. **No closures, no allocation.** `match` takes the place of combinators
   with closures, and no function takes a callback
   ([R4](../../../conventions/provable-subset.md#r4-closures-as-callbacks),
   `option-combinators`). The queue of an endpoint is the links of the
   wait records of its threads by thread slot, and each step of the walk
   reads the records of a thread and of an endpoint by their slot numbers,
   through the copies, with no collection
   ([rule 2](../../../conventions/provable-subset.md#2-no-allocation-at-run-time),
   `loop-through-mut-table`, `shared-table-read`).
6. **Handles and generations.** The badge of a reply capability is the
   generation of the caller's reply record, compared as a `u64` with that
   generation (`generation-handle`); a handle is split into its slot and
   generation as the capabilities component splits it.
7. **One shape for every board.** The capacities are values, not a `cfg`
   ([rule 7](../../../conventions/provable-subset.md#7-no-shape-changing-cfg),
   `cfg-shape`); the only `cfg` is that of the module of the host tests, and
   the module has no interior mutability
   ([rule 8](../../../conventions/provable-subset.md#8-no-interior-mutability)).
8. **Visibility.** The items are `pub(crate)`, as
   [extractability](contract.md#extractability) states.

The qualification cases cover these shapes, the walk of the call graph
while the object table is held by `&mut` with `link-walk-with-mut-table`,
an entry that lends that table by `&` in its branches and its loop with
`mut-table-lent-shared`, and a write set that calls entries of three other
components after its checks with `components-in-one-write-set`; each shape
of the implementation that no case records gets a case of its own before
the target is registered as formal.

## Not proved

- **The order of the composer.** That an expired wait is settled before
  the operation of its transition, so that the walk of a call finds its
  edge gone ([IPC-R03](requirements.md#ipc-r03)), and that of several
  events of one transition the first in the order of timeout,
  cancellation, revocation, peer closure and reply decides
  ([IPC-R08](requirements.md#ipc-r08)): the dispatch and the waits
  component order these settlements, and the vectors give the order as
  their steps. Carried by the proof of object lifetimes, waits and
  sequential composition by release 0.2.
- **Reclamation and service.** That the binding of an endpoint holds back
  no reclamation and that an endpoint is not served once the process of
  its bound thread has ended ([IPC-R01](requirements.md#ipc-r01)): the
  reclamation of the objects component and the state of the lifecycle
  component, which passes `served`, carried by the same proof by release
  0.2.
- **Release and destruction.** The release of an endpoint at its last
  capability or the destruction of its owner, the order of the steps of a
  destruction and that the endpoint is not served between them, so that a
  call made then ends at once ([IPC-R09](requirements.md#ipc-r09)): the
  composition by the objects, capabilities and lifecycle components,
  carried by the same proof by release 0.2. The specification states each
  step of a drain, that the steps end and that a call through an endpoint
  that is not served ends at once with `PeerClosed`.
- **The pause of a revoked thread.** That the pause lasts until the step
  of the revocation that removes the capability
  ([IPC-R10](requirements.md#ipc-r10)): the composition of
  `waits::unpause` with the steps of `Tables::revoke`, carried by the same
  proof by release 0.2; the specification states the pause that the
  settlement records.
- **The waits and scheduler components.** The functions of those
  components that the entries call are proved by no target here; their
  effect on the projection is a premise of the refinement theorems. The
  specification of the waits component aligns its wait records with the
  [local abstraction](specification.md#local-abstraction), but not the
  results that a completion writes into a saved context; the target
  `waits` is to discharge the premise for its functions, and the scheduler
  has no specification ([unclosed dependencies](#unclosed-dependencies)).
  That the owner that the dispatch names, which the charges of `block` and
  `requeue` use, is the owner of the context of its thread is the
  scheduler's to keep; no invariant here states it.
- **The composition.** The refinement theorems relate each entry to its
  specification; the projection of each transaction to the steps of the
  budget-ledger layer is a statement of the specification, and that the
  composing components make those transactions, with the premises that
  they give, `State.PartyRuns`, `State.EndpointUnused` and
  `State.OwnersDistinct`, that the object tables of the capabilities state
  and of the budget-ledger layer agree on the thread pool, and that the
  capabilities of every state that the kernel reaches are those of a
  reachable state of the composed layer of the capabilities component, the
  premise of two parts of `WritesWithinKeys`, is the proof of sequential
  composition ([unclosed dependencies](#unclosed-dependencies)).
  `State.PartyRuns`, `State.OwnersDistinct` and the conjuncts of
  `State.ReceiversWait` and `State.RepliesHeld` that read the owner, that
  a receiver waits through an entry of the table of its owner and that
  the current reply capability of a delivered call lies in the table of
  the owner of its server, hold only under the reading of the owner of a
  thread slot as the process of the thread itself, which departs from the
  objects and creation contracts
  ([invariants](specification.md#invariants)): the specifications of the
  creation and lifecycle components are to align it, and the statements
  of the specification that read it change with it.
- **Capabilities in replies.** A reply carries two words and no
  capability in this release ([Replies](contract.md#replies)); a later
  release that lets a reply carry a capability changes the write set of
  `reply` and the rules of transfer, and verifies the statements of
  `reply`, of the transfer and of `State.RepliesHeld` again.
- **Steps.** The [work bounds](contract.md#work-bounds) bound the steps of
  each entry; the refinement theorems show that each function returns, and
  no theorem states the number of its steps or its time, nor when a server
  receives or replies.
- **Concurrency.** The tokens of the endpoints and of the thread slots of
  servers are held by one CPU at a time, and with one CPU by the executing
  CPU; the transactions of `Krepi.Spec.Ipc.Tokens` are sequential, and no
  theorem states the order in which several CPUs take the tokens of the
  same endpoint or reply record, nor the check of a settlement that no
  revocation through its wait has become pending, which one CPU always
  passes.
- **Write sets and faults.** The number of items of each write set, within
  $W$, and the fault-injection points of test builds are the host tests of
  the contract; the specification states the keys of each write set and
  that nothing outside them changes.
