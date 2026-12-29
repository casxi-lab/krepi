---
targets:
  - waits
planned: []
---

# Waits proof path

The proof path of the `waits` component: the target that refines the
[specification](specification.md) of the [contract](contract.md), the
premises of its theorems with the guards that keep them, the code shapes
that the implementation adopts so that the tools translate it into code a
proof can rely on, its trusted boundary, its mutants and what no theorem
states. The module `waits` holds every root. The target is registered in
`verification/targets.json` as a formal target, with its roots, the
functions that it proves, its obligations, its proof modules and its
mutants in two parts
([proof targets](../../../formal-verification.md#proof-targets)), and the
gate verifies it.

The statements of the specification itself, its invariants, its properties,
the alignment of its wait records with those of the
[IPC specification](../ipc/specification.md) and its specification tests,
166 in all, are registered in
[`verification/statements.json`](../../../../verification/statements.json)
as proved, with their theorems below
[`verification/Krepi/Proofs/Waits/`](../../../../verification/Krepi/Proofs/Waits/)
([statements and proofs](../../../formal-verification.md#statements-and-proofs)).
They are not obligations of the target: the refinement theorems of the
target take the invariants that they need as hypotheses
([premises](#premises)). No proof module imports one of the four that hold
these theorems, `Invariants`, `Properties`, `Align` and `Stp`; the lemmas
that they rest on are in the `*Lemmas` modules beside them. The expiry of
the deadline table (`State.expire`) and the operation `wait_set_add` of an
endpoint (`State.addSource`) are compositions of the dispatch and not
functions of this component, so they have no root, no mutant and no
refinement here ([not proved](#not-proved)).

The refinement is stated in 18 statements below
[`verification/Krepi/Statements/Waits/`](../../../../verification/Krepi/Statements/Waits/),
one for each root. Eleven more stand beside them
([beside the roots](#waits)): five
propositions that the target [`ipc`](../ipc/proof.md) assumes, two on what
the representation of the state gives of the records of the code, and four of
the specification alone, on a premise of seven entries.
`verification/statements.json` registers the 29 with the theorem that proves
each, in the nine modules below
[`verification/Krepi/Proofs/Waits/Refinement/`](../../../../verification/Krepi/Proofs/Waits/Refinement/)
that have the names of the modules of the statements. The theorem of a root
is the first of its obligation. Each of the 29 holds under the
[premises](#premises) that its statement takes, and none takes an assumption
on a function of the code, since the target proves every function that it
reaches.

## Targets

### waits

| Field | Value |
| --- | --- |
| Name | `waits`, formal |
| Module | `Waits`, the namespace of the generated definitions |
| Feature | `krepi.kernel.waits`, [Waits](../../../features/kernel/waits.md), whose `theorems` are the theorems of the 27 proved statements |
| Entries | The 12 rows of the [entry table](contract.md#entry-points), lines 115 to 126 of the contract: one target, not split, since the rows are at most 12; none is excluded, since the module has no `unsafe` code, assembly or MMIO; the [open obligations](contract.md#open-obligations) of the contract that the target does not close are functions that no entry reaches |
| Roots | 18: the 17 functions that the rows name, below, and `Completion::write` ([results](#waits)) |
| Budget | Two parts, each with a budget of its own ([cluster and budget](#cluster-and-budget)) |

The roots are the full paths of the functions that the rows of the entry
table name and of `Completion::write`, in the crate `krepi_kernel` of the
root package and its module `waits`
([extractability](contract.md#extractability)): its `start_from`.
The value types, the wait record, the registration, the fields of a
notification slot, the deadline table, the outcomes, the results and
`WaitsError`, and the constant `WAIT_SET_SOURCES` are not roots: the
extraction reaches them through the functions that use them.

| Line | Functions | Roots | Statements in `Krepi.Statements.Waits` |
| ---: | ---: | --- | --- |
| 115 | 1 | `krepi_kernel::waits::signal` | `Signal` |
| 116 | 1 | `krepi_kernel::waits::wait` | `Wait` |
| 117 | 1 | `krepi_kernel::waits::sleep` | `Sleep` |
| 118 | 2 | `krepi_kernel::waits::check_source`, `krepi_kernel::waits::wait_set_add` | `CheckSource`, `WaitSetAdd` |
| 119 | 1 | `krepi_kernel::waits::wait_set_remove` | `WaitSetRemove` |
| 120 | 2 | `krepi_kernel::waits::sources`, `krepi_kernel::waits::wait_set_wait` | `Sources`, `WaitSetWait` |
| 121 | 2 | `krepi_kernel::waits::begin`, `krepi_kernel::waits::deliver` | `Begin`, `Deliver` |
| 122 | 1 | `krepi_kernel::waits::complete` | `Complete` |
| 123 | 1 | `krepi_kernel::waits::first_deadline` | `FirstDeadline` |
| 124 | 2 | `krepi_kernel::waits::source_ready`, `krepi_kernel::waits::drain` | `SourceReady`, `Drain` |
| 125 | 2 | `krepi_kernel::waits::revoked`, `krepi_kernel::waits::unpause` | `Revoked`, `Unpause` |
| 126 | 1 | `krepi_kernel::waits::cancel` | `Cancel` |
| - | 1 | `krepi_kernel::waits::Completion::write` | `CompletionWrite` |

**Results.** A completion leaves its results in the copies, and the
completer writes them into the saved context with `Completion::write`, which
no function of the rows reaches. So `krepi_kernel::waits::Completion::write`
is a root of its own, as the [`fdt`](../../boot-platform/fdt/proof.md#fdt)
target has the `next` of its iterators. Its statement `CompletionWrite` says,
for every completion, every saved context, every code of the outcome and all
bounds that keep `Bounds.WellFormed`: when `validate` accepts the context,
the registers of the form hold the code and the values, 0 where the outcome
has none, and every other field stays; when it refuses, no field changes.
Those are the two cases of `State.writeResults`, which records the form and
the results of a completed wait beside a saved context that it leaves as it
was. Every wait of the kernel has the form of six registers, so what it
records is what the last such write left in `x0` to `x5`. The root has a
[mutant](#mutants) of its own, `write-unused-registers`.

**Obligations.** One for each root: its refinement theorem states that, for
every input of its machine widths
([widths and quantifiers](specification.md#widths-and-quantifiers)) and
under the [premises](#premises) that its statement takes, the function
returns the value that its specification gives. For a write entry the
records of the code, read through the copies after it, stand for the state
that the specification gives (`StateRepr`); the buffer keeps the items that
it held and gains the keys of the specification and no other; and a record
that the relation does not read stays as it was, or is that of the object
which its slot holds (`RecordsKept`). Or the function fails with the error
that its specification gives in the same order, with the copies and the
buffer as they were, as they also are after a call that changes nothing. The
theorem of an entry that ends a wait says which completion it leaves in the
copies, by the thread, the form of the wait and the results of the
specification (`Handed`), or that a kill leaves none; that of an entry that
ends no wait says that the completion stays. An entry that takes the object
table by `&mut` leaves it as it was (`TableKept`). Every loop of a function
is bounded by the [work bounds](contract.md#work-bounds) of its entry, so
each refinement theorem shows that the function returns.

The obligations hold the public theorems of the proof modules, those declared
as theorems and not the projections of a structure, whose statements name a
definition that Aeneas generated for a function or a constant, directly or
through a definition of the statements or of the proof modules, 315 in all,
each in the first obligation, in the order of the roots, whose root reaches
every generated definition that its statement names; what a proof alone names
does not count. The target lists 199 functions in `proves`, 135 of the module,
38 of the capabilities, 20 of the objects and six of the context component.
Each has a theorem of its own among them, which states the result of the
function on every path, under premises on its arguments where the theorem needs
them, such as the shape of the copies (`WaitsShaped`). Each of the 17 functions
that the rows name has an equation of its code beside its refinement theorem,
such as `signal_code_eq`. The theorems cover paths as well that no root reaches
under its premises: a slot number beyond its table, a table of copies that is
full or whose index names a place beyond the copies, and a position beyond the
four (`queue_all`, `wait_at_all`, `copy_of_eq`, `notification_at_all`,
`set_notification_all`, `held_in_all`, `held_at_all` and `set_held_all`, none
of which takes a premise), and a full buffer (`stage_eq`, which takes
`Usize64`). Those of eight other functions take a position below four ([not
proved](#not-proved)). Each of the 14 loops of these functions has a theorem
too, from any position or step on. That of `last_not_later`,
`last_not_later_loop_eq`, gives a walk of at most 256 steps, the constant
`RECORDS`, whatever the links of the deadline table are, and takes the shape of
the copies as its one premise.

**Beside the roots.** Eleven statements that are no refinement of a root:

| Statements in `Krepi.Statements.Waits` | What they say |
| --- | --- |
| `WaitsBegin`, `WaitsDeliver`, `WaitsComplete`, `WaitsSourceReady`, `CompletionWriteReturns` | The propositions of the same names that the statements of the target `ipc` assume, about the generated definitions of this target ([cluster and budget](#cluster-and-budget)). The first four take neither a state of the specification nor its invariants, so the refinement theorems do not give them; the last, that `Completion::write` returns, follows from its own |
| `WaitersSettled`, `WaitSetsLinked` | What the representation of a state in which the invariants hold gives of the records of the code: that a thread which waits has a record of its own, of six result registers and without a pause; and that the wait set of every reference is linked in the waiter queues |
| `BootNoticesCurrent`, `StepNoticesCurrent` | Of the specification alone: `NoticesCurrent`, a [premise](#premises) of seven entries, holds after the boot, and each write entry keeps it |
| `ReleaseKeepsNotices`, `OccupyKeepsNotices` | Of the specification alone: `NoticesCurrent` stays when a notification is released whose waiter queue is empty while the waiter queues are linked, and when a free slot of the pool is occupied. The first says nothing of a release while a thread is in that queue, which holds the direct waiters and those of a wait set, nor of who empties it |

No root reaches another one, so the theorems of the five propositions are in
the obligations of `begin`, `deliver`, `complete`, `source_ready` and
`Completion::write`, the functions that they name. Those of the other six
name no definition that Aeneas generated for a function or a constant, so
they are in no obligation; the base round builds and audits the six, as it
does those of the 166.

### Premises

The refinement statements take these premises where a function needs them.
Each is a relation between the code and the state, an invariant of the
specification ([invariants](specification.md#invariants)), a rule that a
caller keeps or the platform of the extraction; the relations and the rules
are named as in `Krepi.Statements.Waits`. The translation does not show
which module may build a value, so the
[compile-time guards](#compile-time-guards) make each premise of a value
true of every value that another module holds. "No theorem" says that no
registered theorem gives the premise, and what follows it names who is to
keep it, which the proof of object lifetimes, waits and sequential
composition carries by release 0.2. What an entry preserves of the
representation is in its own refinement theorem. The module
`Krepi.Statements.Waits.Witnesses` proves for each entry a state and
arguments on which the premises on them hold together and the entry succeeds,
and for one of these states two values of the code that stand for it, with
empty copies and within a write set. It does not cover `BoundsWellFormed` nor
the premises of the five propositions for `ipc`.

| Premise | Established by | Preserved by | Consumed by |
| --- | --- | --- | --- |
| A `usize` has 64 bits (`Usize64`, `System.Platform.numBits = 64`), the first premise of every refinement statement | The extraction triple, `aarch64-unknown-none`, and the 64-bit platforms that the contract describes | - | The 18 roots and the five propositions for `ipc`: it does not restrict the inputs, it names the platform of the contract and of the extraction; the code indexes the records and the copies by slot numbers in `usize` |
| The wait records, the wait sets, the notifications and the ends of the deadline table with their copies, the object table and the write-set buffer stand for the state that the write set would leave, but for its capability tables, its saved contexts, its results and the bounds of the EL0 window (`StateRepr`): the buffer is well-formed over the table (`WriteSet.WellFormed`) and, written back, gives the object table of the state; the thread pool has at most `RECORDS` = 256 slots and the notification pool at most `NOTIFICATIONS` = 256, with one slot of the state for each; each slot reads as the state has it, a record that is not that of the present object of its slot as the record of a new thread, a wait set without a registration or a cleared notification (`wait_eq`, `registrations_eq`, `notification_eq`), the wait record and the wait set of one thread slot each by the reference that it holds itself; the entries of such a wait record fill its first cell before its second (`entries_packed`); the copies keep their shape, with the key of each in the buffer, and that of the ends of the deadline table once these have a copy (`shaped`, `staged`, `ends_staged`); and a wait set that is not that of the present thread of its slot registers no notification twice and has no links (`stale_sets`) | No theorem: the boot, with new records, empty copies and an empty buffer, and for the two capacities its wiring ([extractability](contract.md#extractability)) | Each write entry, for the copies and the buffer that it leaves. No theorem gives it after the write-back of a composer, after the writes of the `queue` links by the IPC component, nor after a slot is released and occupied again: the kill, which ends the wait of a thread before its slot is released, unlinks its wait set | The 16 roots but `check_source` and `Completion::write`, and `WaitersSettled` and `WaitSetsLinked`: at a slot at or beyond its table a read of the code gives the record of a new object and a write changes nothing |
| The capability tables and the object table stand for the capabilities state without the buffer (`Caps.Stored`) | No theorem: the composer, whose write set has changed nothing in them before the call | - | `wait`, `check_source`, `wait_set_wait`, `revoked` and, of a handle, `signal`, whose lookups and paths read the tables and not the buffer |
| A reference to a thread, to a notification or to an endpoint resolves on the object table of the code exactly when it resolves on that of the state (`SameLive`) | No theorem: the composer, whose write set has neither occupied nor released a slot of the pool before the call | - | For threads `begin`, `deliver`, `complete`, `source_ready`, `unpause`, `cancel` and `drain` of an endpoint, for notifications `signal` of a reference and `drain` of a notification, for endpoints `sources`, since the code reads the table and not the buffer; the entries of the row above have it from there |
| The state keeps `State.WellFormed`: at most $2^{16}$ slots in a capability table, one notification slot for each slot of the notification pool and one thread slot for each slot of the thread pool, the links and the ends of every queue below the thread capacity, 4 positions in every thread slot, at most two entries in its record and in every registration an entry whose generation a handle holds | The boot (`BootWellFormed`) | Each write entry (`SignalWellFormed` to `CancelWellFormed`), under the whole of `State.Holds` and the premises of its step (`State.Step`); `State.expire` repeats `complete`, and `State.addSource` writes what `wait_set_add` does, so these theorems hold of their steps as well. No theorem gives it of the writes of the `queue` links of a queued call by the IPC component, which the invariant bounds by the thread capacity, nor after a slot is released and occupied again | `signal`, `wait`, `sleep`, `wait_set_wait`, `begin`, `first_deadline` and `drain`: the numbers of their links and ends then lie within the pool, and the handles of `wait_set_wait` name the entries of the registrations, for which `StepNoticesCurrent` takes it too; `complete`, `source_ready` and `cancel` take it with the row below, for the lemmas on the queues of a state, such as `chained_of_settled`, which the proofs of all ten use |
| The state keeps the functional invariants, `State.Holds`: the waiter queues, the direct queues and the deadline table linked, the registrations linked, the kinds matched, the sources distinct, the direct waits on zero and the pauses settled | The boot (`Boot<Invariant>`). No theorem for a slot that is released or occupied again: the creation and lifecycle components; the release of a notification follows the drains, which have emptied its queues, and that of a thread the kill, which has ended its wait; the fields of the next notification of the slot then read as cleared, the record of the next thread as that of a new one and its wait set as one without a registration | Each write entry (`<Entry><Invariant>`), under both rows, and with them the steps of the two compositions of the dispatch, as in the row above. No theorem gives it of the writes of the `queue` links of a queued call by the IPC component, which no conjunct reads | The ten entries of the row above, and `WaitersSettled`, `WaitSetsLinked` and `StepNoticesCurrent`: `signal` and `drain`, which take the first thread of a queue and complete its wait; every end of a wait, which unlinks the thread between its neighbours; the walk to the place of a new wait in the deadline table, whichever end it starts from; `first_deadline`, which reads the first wait of the table |
| Every notification that a waiting thread waits on, directly or through its wait set, is live, and the reference that the thread holds is its present one (`NoticesCurrent`) | The boot (`BootNoticesCurrent`) | Each write entry, none of which writes the object table (`StepNoticesCurrent`, under the two rows above and the premises of its step); a new wait has it from the lookup of `wait`, or from those of `wait_set_wait`, which blocks only once each has succeeded. `ReleaseKeepsNotices`, for an empty waiter queue alone, and `OccupyKeepsNotices` give it for the release and the occupation of a notification slot. That the queue is empty at the release is for the lifecycle component to keep, which drains a notification before it releases it, and for the capabilities component, which releases one with its last capability, when no thread waits on it | `StepNoticesCurrent` of the state before the step, and `signal`, `wait`, `wait_set_wait`, `complete`, `source_ready`, `drain` and `cancel`: the code finds the record of a notification by the reference that the thread holds and reads that of another one of the slot as cleared, where the specification finds it by the slot. No conjunct of `State.Holds` compares the two |
| The caller runs, `State.PartyRuns`: its thread is live, has no pending wait and no pause, and its registrations were made through the table of its process | No theorem: the dispatch, which passes the running thread of the system call with its own process, the one process of the thread; a running thread is not blocked | - | `wait`, `sleep` and `wait_set_wait`, whose thread slot is then that of the caller, in no queue: neither the code nor the specification checks that the caller does not wait, and none of the three needs that it has no pause; `wait_set_wait`, whose lookups are then those of the entries of the registrations. No conjunct reads the owner of a thread slot, which is the process that created the thread |
| The thread of the caller is live (`PartyLive`) | No theorem: the dispatch, as above | - | `sources`, `wait_set_add` and `wait_set_remove`, which do not resolve it: the code reads the wait set of an earlier thread of the slot as one without a registration, the specification that of the slot |
| The write-set buffer has room, within $W$ = 64, for the keys that the call stages and the buffer does not hold (`Room`), of which an entry of this page has at most 11 | No theorem: the composers ([Check and execute](contract.md#check-and-execute)) | - | The 13 write entries, whose `stage` then never gives `WriteSetFull`, which they drop; since each copy has its key in the buffer, the copies then have room as well |
| The target of the scan is a reference to an entry and not the empty one | No theorem: the dispatch, which passes the capability that the pending revocation names | - | `revoked`: a path of the specification may hold the empty reference, and then gives the wait, where the code, for which nothing descends from it, gives none |
| The bounds of the EL0 window are well-formed (`BoundsWellFormed`) | `Bounds::new`, of the [context proof path](../../boot-platform/context/proof.md#premises); no theorem gives it of the bounds that the completer passes | - | `Completion::write`, whose `validate` reads the bounds, and `CompletionWriteReturns` |
| Each field of the [state fields](contract.md#state-fields) is written under its token, held by one CPU at a time from the first check of a transaction to its write-back; with one CPU, the executing CPU | No theorem: the caller | - | Every write entry, whose refinement is sequential; the transactions of `Krepi.Spec.Waits.Tokens` |

An outcome that `complete` takes stands for one of the specification
(`OutcomeRel`): a success for each of the values that have its five
registers, and the positions of `Revoked` for each list with the same
positions. The first four propositions for `ipc` take conditions of their own
on the records, the copies and the buffer, those that [`ipc`
lists](../ipc/proof.md#assumptions) beside its assumptions.

A premise that is false of a state of the kernel leaves the theorems that take
it without a word on that state, and the gate does not show it: a proof can
use the premise without meeting its falsehood, and the source mutants of the
entries then fail it all the same. The witnesses show that the premises that
they cover do not contradict each other, not that the kernel keeps them. What
finds a false one is the review of each premise against the code that is to
keep it; for those without a theorem, a proof of that code is still to come,
as the table says.

These are no premises:

- The answers of `ipc::has_call` that `wait_set_wait` takes, and the time:
  each is an argument, and no theorem uses that the time does not decrease
  or stays below $2^{63}$.
- That the source of `wait_set_add` is the one that `check_source` gave on
  the same state, and that `ipc::check_receiver` has accepted the caller for
  an endpoint. The entry writes the source as it is; the preservation of
  `State.RegistrationsLinked` needs the first, a premise of its step.
- That a call has left the queue of its endpoint before its completion: a
  premise of the statement `CompleteAligned` of the specification, which the
  IPC component keeps, not of the refinement of `complete`.
- That the copies hold no completion when a wait ends: a write set ends at
  most one wait, a rule of the composers. Every end of a wait replaces the
  completion that the copies hold, by none for a kill, and an earlier one
  would be lost.
- That the dispatch makes the expiry before the operation of a transition,
  and that the scan of a pending revocation and the end of its pauses reach
  every thread, premises of the composition: the entries do not need them to
  give the values of their specifications ([not proved](#not-proved)). That
  the lifecycle component drains an object before its release and kills a
  thread before it tears down its table is such a premise too; what the
  entries need of it, on the state that they take, is `NoticesCurrent`.

### Compile-time guards

Premises that the translation does not show are fixed when the code compiles
([rule 6](../../../conventions/provable-subset.md#6-compile-time-guards)),
each with a compile-fail case below `kernel/compile-fail/` that the `subset`
step runs
([mechanical checks](../../../conventions/provable-subset.md#mechanical-checks)).
For each of the four types that hold the state of the page, one guard keeps
its fields private and one refuses a copy; a ninth keeps the fields of a
source private:

| Guards | Type | Private fields | No duplication |
| --- | --- | --- | --- |
| 1, 2 | The wait record of a thread | Every field but the `queue` links is private to the module, so that only its entries begin and end a wait, raise a generation or write a pause; the `queue` links are open to the core, since the IPC component links its queues of calls through them, with `Waits::queue` and `WaitCopies::set_queue` ([extractability](contract.md#extractability)) | A copy would let two records of one thread diverge, one ended while the other stays pending, so that a wait could complete twice |
| 3, 4 | The wait set of a thread, its four positions with their registrations | The positions and the fields of a registration are private to the module, so that only its entries register, clear and link a source, each at its position | A copy at a second position would register one object twice and link the thread twice into one queue; a copy of the set would put back a registration that a report has cleared |
| 5, 6 | The fields of this page in the notification slots, the table `Notifications` | The table is private to the module, so that only its entries write a word and the ends of the two queues | A copy would let two words of one notification diverge, so that bits could be delivered twice |
| 7, 8 | The deadline table | Its first and last wait are private to the module, so that only its entries link a wait | A copy would let two tables diverge, one still naming a wait that has ended |
| 9 | A source, which `check_source` gives and `wait_set_add` takes | The fields are private to the module, so that only `check_source` makes one, whose object is that of its capability; `Source::endpoint` gives the object of an endpoint, and none for a notification, with which the dispatch calls `ipc::check_receiver` | None: a copy names the same capability, and `wait_set_add` refuses its object at a second position |

Two rules stay with their callers. Guard 1 does not keep the core from
writing the `queue` links of a thread that does not wait in a call: the rule
of the contract excludes it, by which the IPC component alone writes them,
for a queued call ([state fields](contract.md#state-fields)). And guard 9
does not show that a source was given on the state on which it is
registered, which is the premise of the dispatch above.

The case of a guard on private fields writes a struct literal of the type in
another module and expects `E0451`. That of a guard against duplication
derives `Clone` for the type and expects the assertion of rule 6 to fail the
build with `E0283`. The release and the occupation of a slot need no
constructor of this module: the fields of a notification that names another
generation of its slot read as cleared, a record that names another
generation as that of a new thread, and a wait set that names one as a wait
set without a registration. The handles, the references, the generations, the
positions and the outcomes that the entries take are values that a caller
passes, each checked by its entry against the state or an argument of its
theorem, so a forged, stale or copied one gives an error or ends no wait;
they carry no premise and are `Copy`. `WaitsError` and the other enumerations
of the module are values whose every variant the specification describes. The
`subset` step also checks the module for `static mut`, interior mutability
and `cfg` outside its allowlist
([rules 7 and 8](../../../conventions/provable-subset.md#8-no-interior-mutability)),
so the state, its copies and the buffer come in as arguments, and the module
has no `unsafe` code and no assembly
([extractability](contract.md#extractability)).

### Cluster and budget

The target cuts no function. It reaches the entries of three components: of
the [objects](../../objects-capabilities/objects/proof.md) component,
`ObjectTable::resolve`, with which it resolves a reference, and
`WriteSet::stage`, with which it stages the items of its write set; of the
[capabilities](../../objects-capabilities/capabilities/proof.md) component,
`Tables::lookup` and `Tables::in_subtree`, by which `revoked` finds the
entries in the subtree of a revocation; and, from `Completion::write` alone,
of the [context](../../boot-platform/context/proof.md) component,
`Context::set_return_values` and `Context::set_return_registers`, which
reach `Context::validate`. It proves them again, on its own generated types
and for every input under the premises of their proof paths, and lists them
in its `proves` with the functions that they reach in turn, as the
capabilities and IPC targets do for the functions that they reach, so it
depends on no theorem of those targets. No root of another target reaches
`Tables::in_subtree`, so this target alone proves it, with the two functions
below it, `in_subtree` and `holds` of `reads.rs`. Six functions of
`copies.rs` the target `ipc` proves as well, each target on its own generated
types: `Waits::queue`, `WaitCopies::set_queue`, `wait_of`, `wait_at`,
`copy_of` and `same`. Its proof modules import directly, of the proof sides
of the three components, eight `*Lemmas` modules alone, five of the objects,
two of the capabilities and one of the context component; neither these nor
the modules that they import hold generated definitions or a registered
theorem.

The target is registered without any premise of another one
([premises](../../../formal-verification.md#premises)). The functions
below could be cut instead of proved again, each with a premise that restates
the registered theorem of its target over the generated types of this one:

| Function | Provided by | Statement |
| --- | --- | --- |
| `objects::ObjectTable::resolve` | The formal target `objects` | `Krepi.Statements.Objects.ObjectTableResolve` |
| `objects::WriteSet::stage` | The formal target `objects` | `Krepi.Statements.Objects.WriteSetStage` |
| `context::Context::set_return_values` | The formal target `context` | `Krepi.Statements.Context.ContextSetReturnValues` |
| `context::Context::set_return_registers` | The formal target `context` | `Krepi.Statements.Context.ContextSetReturnRegisters` |
| `capabilities::Tables::lookup` | The formal target `capabilities` | `Krepi.Statements.Capabilities.TablesLookup` |

In the other direction this target proves, on its own generated definitions,
what the target [`ipc`](../ipc/proof.md) assumes of the functions of this
module. That target reaches `begin`, `deliver`, `complete`, `source_ready` and
`Completion::write`, and its refinement statements take one
[assumption](../ipc/proof.md#assumptions) on each, in this order
`WaitsBegin`, `WaitsDeliver`, `WaitsComplete`, `WaitsSourceReady` and
`CompletionWriteReturns` of `Krepi.Statements.Ipc`. Each is a proposition
about the generated definition of its function in that target, with the
conditions under which it holds stated in it. The first four say what the
function does to the wait records, to the copies and to the buffer, and the
last only that the function returns when the bounds of the EL0 window are
well-formed, not what it writes. The statements of the same names in
`Krepi.Statements.Waits` say the same of the generated definitions of this
target, each in the text of its namesake, and the target proves the five.
`ipc` registers the five as
[premises](../../../formal-verification.md#premises) that restate these
theorems over its own generated types
([assumptions](../ipc/proof.md#assumptions)). The gate checks that both
targets register the same proposition; the definitions of the two come from
one source and are different constants, so no theorem here is one about those
of `ipc`. The module of the five imports neither the specification of this
component nor the representation of its state.

Three premises of the statements of `ipc` are of the records of the waits as
well. Two follow from the representation of the state of this target with
`State.Holds`: that a thread which waits on a notification or on its wait
set, or sleeps, has no pause, from `WaitersSettled`; and that the wait set of
the bound thread of every endpoint is linked in the waiter queues, the
`WaitSetsLinked` of `ipc`, from the statement of that name here, which says
it of every reference. The third, that the bound thread of an endpoint is
live while the thread in its slot waits on its wait set with that endpoint
registered (`SetWaiterBound`), is not of this component, which knows no bound
thread: it rests on the dispatch, which calls `ipc::check_receiver` before
`wait_set_add`, and is for the composition to give. The statements
`BeginAligned`, `DeliverAligned`, `CompleteAligned` and `SourceReadyAligned`
relate the two specifications and not the code, so they give none of them.
The entries of the dispatch and lifecycle components that compose this page
are to rely on the refinement of all these functions.

**External items.** With the code shapes below the target reaches no
external item without a model, so its `unconstrained` is empty. Of the
registered targets only `fdt` lists one, `core::str::as_bytes`, and this
module handles no string, so no item is declared by two targets, which a
Lean module could not import together
([R6](../../../conventions/provable-subset.md#r6-enumeration-names-across-targets)).
A target that cuts a function of this module declares it at the root under
its Rust path; this target translates each of its functions, in its own
namespace, so such a cut of another target clashes with nothing here, while
two targets that both cut one of them would clash with each other.

Its proofs and its budget:

- The statements of the specification: 126 statements of invariants, 8
  properties, 6 statements of the alignment and 26 specification tests, 166
  in all. The three queues share one definition of a linked queue and one
  each of the insertion, the append and the unlinking of a thread, so the
  effect of each on the queues of a state is proved once, on the list of the
  threads of a queue, for the preservation of three invariants by thirteen
  entries and for `SingleWinner`, `ExpiryOrdered` and `DrainInOrder`; the
  end of a wait on a wait set leaves up to 4 waiter queues and the deadline
  table in turn and rests on `State.SourcesDistinct`. The specification
  tests are closed terms that `decide +kernel` evaluates below the default
  `maxHeartbeats`, each from literal states: the two fixtures and, for `SignalsRejected`,
  `WinnersAccepted`, `WinnersRejected`, `RevocationsAccepted`,
  `RevocationsRejected` and `ReleasesAccepted`, which exceed that limit from
  the fixtures as built, the states after the leading steps of a case. Each
  literal state is checked against the specification by a decision of its
  own, as in the proofs of the
  [IPC tests](../ipc/proof.md#cluster-and-budget), and two conjuncts of
  `RevocationsAccepted` are decided apart. The witnesses are proved in the
  specification.
- The refinement: the 315 theorems of the [obligations](#waits) in the 46
  proof modules of the target, and the six theorems beside them. The nine
  modules with the names of those of the statements only restate theorems that
  the `*Lemmas` modules beside them prove. The functions that read and
  write the records have equations over the view of the records that the code
  reads through its copies (`ViewLemmas`); what an operation changes in a view
  and that a view stands for a state of the specification are proved apart, in
  modules whose theorems name no function of the code (`MovedLemmas` and the
  `Shows*Lemmas`). The end and the beginning of a wait are each related to the
  specification once, by `end_wait_spec` and `start_wait_spec`, for the five
  entries that end a wait and the four that begin one. The functions of the
  objects, capabilities and context components are proved in modules of their
  own. Seven of the 53 modules, `Notices` among them, import no generated
  definitions and are no proof modules of the target.
- The gate: the gate runs the 30 registered mutants of the target in two
  parts, each a job with its own budget ([shards and
  merge](../../../formal-verification.md#shards-and-merge)). The parts take
  the [mutants](#mutants) in turn, in the order of the registry, the first
  into part 1, the second into part 2, the third into part 1 and so on, so
  that each takes fifteen. Each part extracts the target, builds its proofs
  and then runs its mutants; part 1 also prints the terms of the theorems
  that the target `ipc` restates as premises and concludes the target. The
  budget of a part is 1.5 times the most seconds that the part took in three
  runs on the standard runner, rounded up to a minute, at most 1,800 s and at
  least 1.25 times those seconds, and the parts of a target have at most
  7,200 s in all. The number of parts is the least for which no part takes
  more than 1,440 s: at the pace of the first three runs one part of all 30
  would take 1,850 s to 2,360 s. In these part 1 took 844 s, 1,195 s and
  1,276 s and part 2 1,188 s, 846 s and 1,282 s. Since then the gate reads
  the Lean sources by more rules before it builds the proofs of a part, 48 s
  to 49 s and not about 3 s, and part 1 prints the terms, 18 s to 19 s. In
  the four runs since, part 1 took 1,327 s, 1,355 s, 1,321 s and 1,285 s and
  part 2 took 1,302 s, 1,241 s, 1,298 s and 1,241 s. So each has a budget of
  1,800 s. The lane `waits` holds the modules of the statement side of the
  component and of its proofs, those of the refinement among them, with the
  budget of 2,400 s; it took 858 s to 900 s in the first three runs and 708 s
  to 1,011 s in the four. It imports the specifications, with their
  invariants, and lemma modules of the proofs of the objects, capabilities,
  context and IPC components, and the fixtures of the IPC specification
  tests; through those of the IPC component it imports the specification of
  the budget-ledger component, with its invariants, and lemma modules of its
  proofs as well. Its guards replay the three vectors of a property over
  every order in about 30 s of its build on a Darwin host, the largest single
  part of the statement side, and the replay of the 799 cases of the vector
  file takes about 30 s there, a separate run of `cargo xtask formal
  vectors`.

## Trusted boundary

The target relies on these rows of the
[trusted boundary](../../../formal-verification.md#trusted-boundary): the
Lean kernel and the three standard axioms; Mathlib and the Aeneas Lean
library; Charon, the Rust nightly and Aeneas; and the compiler, which no
proof covers. It relies on no assembly, `unsafe` code, atomics, IRQ path or
hardware: the module has none. The state of the module, its copies and the
write-set buffer come from the composer of a write entry, which holds or
lends them; none is a trusted item
([unclosed dependencies](#unclosed-dependencies)).

The target adds no trusted item to the boundary:

- **Cut points.** None, and no `opaque` entry: no function of the module
  reads hardware or global state, and the time is an argument.
- **Models and trusted axioms.** None: no item of `models.json` or
  `tcb.json`, and no `trusted_axioms`. The witnesses use `decide +kernel` or
  the cases of a token, which the kernel checks, and no native decision.
  The proofs use none either, and no axiom of the Aeneas library that
  `tcb.json` would have to admit.
- **Derived methods.** The module calls no method that a `#[derive(..)]`
  defines, such as a derived `eq` of references, kinds or outcomes, which
  would stay unverified: it compares references field by field, and kinds
  and outcomes with `match`. The extraction translates the `clone` that
  `#[derive(Clone)]` defines for `EntryRef` and `ItemQuota`, which the repeats
  that fill arrays of these types reach through their `Clone` bound; the
  generated repeats copy the value without them. The target lists the two in
  `derived`, and they stay unverified.
- **Unconstrained items.** None while the module keeps the
  [code shapes](#code-shapes), and the target lists none. Each library item
  below would otherwise be reached as an external declaration without a model
  ([R2](../../../conventions/provable-subset.md#r2-iteratorany)).

| Library item | Where the module would reach it | Shape that avoids it |
| --- | --- | --- |
| The provided methods of `Iterator` and the `IntoIterator::into_iter` of a `for` loop | The positions of a wait set, the walk of the deadline table and the entries of a wait | Code shape 4 |
| `Option` and `Result` combinators that take closures | The links of a queue, a registration, a pause and the resolution of a reference | Code shape 5 |
| `checked_add`, `count_ones` | The raise of a generation; the sets of a report | Code shape 3 |
| `Vec` and the other collections of `alloc` | The queues, the registrations and the positions of a report | Code shape 5 |

## Unclosed dependencies

The target leaves open what the contract lists in
[open obligations](contract.md#open-obligations), the three functions of the
module that no root of a formal target reaches: the constructors
`Waits::new` and `WaitCopies::new`, and `Source::endpoint`, which the
dispatch calls. Nine others that no root of this target reaches, the target
[`ipc`](../ipc/proof.md#unclosed-dependencies) proves: the read of a wait,
`Waits::waiting`, and the write-back and the drop of the copies,
`WaitCopies::commit` and `WaitCopies::discard`, with the six functions below
these two. The code of the page is safe Rust without assembly or MMIO. The
`unclosed` of the target is empty, since it proves again every function of
the core that it reaches. The adapter that finds the per-CPU record of the
executing CPU and masks its interrupts is a row of the open obligations of the
[objects](../../objects-capabilities/objects/contract.md#open-obligations)
contract; the write-set buffer, which is not in that record, comes to the
entries as an argument, which the first composer of a write entry lends.

What the entries give to the scheduler, the thread to make ready or to
block, is a value, so no function of the scheduler is reached. The state of
the IPC component comes in as values, and the functions of that component
are not reached either ([extractability](contract.md#extractability)). The
sequential composition of the entries by the dispatch, IPC and lifecycle
components is the proof of object lifetimes, waits and sequential
composition, by release 0.2 ([dependencies](specification.md#dependencies)).

The target `ipc` lists `begin`, `deliver`, `complete`, `source_ready` and
`Completion::write` in its
[`unclosed`](../ipc/proof.md#unclosed-dependencies), with the functions that
it reaches through them alone: 77 of this module in all and six of the context
component. This target proves the 83 on its own generated types. On those of
`ipc` they have no theorem, and its statements take the
[assumptions](../ipc/proof.md#assumptions) on the five.

## Mutants

The target registers 30 source mutants, 1 to 3 for each row of the entry
table and one for `Completion::write`, among them the defects that the rules
exclude: a signal that wakes a wait-set waiter before a direct one
(`signal-waiters-first`), a wait that times out after it took the word
(`wait-word-before-deadline`), a second completion that takes effect
(`complete-any-generation`), an expiry in the order of registration alone
(`join-table-tail`) and a kill that writes a result (`cancel-writes-result`).
Each mutant is registered with its file, the text that it finds and replaces,
the part that runs it ([cluster and budget](#cluster-and-budget)) and the
theorems of which one must fail: the refinement theorem of the function that
it names and the theorem of the function, or of its loop, whose body the edit
changes ([obligations](#waits)). The text that each finds occurs once in its
file.

Each edit changes what the function that it names does on an input that the
premises admit, so none is equivalent to the source. Some show on few states
alone. `signal-waiters-first` and `drain-direct-first` need a wait-set waiter
that began to wait before the first direct one. `begin-stale-record` needs a
slot whose record is of an earlier thread, which the representation admits.
`cancel-direct-keys-missing` leaves every record and the result as the source
does and lacks a key alone, that of an item that links to the thread in the
direct queue and in none of its other queues. The build of `signal-keeps-word`
fails only because the proof of `signal_code_eq` uses up its heartbeats, which
shows that the proof does not finish, not that the theorem is false; the edit
changes the word that a signal with a direct waiter leaves, which is then that
of its bits and not 0. The table describes the edits.

| Name | Line | Source change | Must fail |
| --- | ---: | --- | --- |
| `signal-waiters-first` | 115 | `signal` completes the first thread of the waiter queue also when the direct queue holds one | Refinement of `signal` |
| `signal-keeps-word` | 115 | A signal that completes a direct waiter leaves in the word the bits that it has ORed into it, in place of 0 | Refinement of `signal` |
| `signal-replaces-word` | 115 | `signal` writes the bits instead of ORing them into the word | Refinement of `signal` |
| `wait-word-before-deadline` | 116 | `wait` takes a word that is not 0 before it reads the deadline | Refinement of `wait` |
| `wait-one-queue` | 116 | A wait that blocks joins the waiter queue and not the direct queue | Refinement of `wait` |
| `wait-generation-kept` | 116 | A wait that blocks keeps the generation of the last one | Refinement of `wait` |
| `sleep-zero-blocks` | 117 | `sleep` until 0 blocks as a wait without a deadline | Refinement of `sleep` |
| `join-table-tail` | 117 | A wait joins the deadline table at its tail, whatever its deadline | Refinement of `sleep` |
| `check-source-endpoint-send` | 118 | `check_source` looks an endpoint up with SEND instead of RECEIVE | Refinement of `check_source` |
| `add-duplicate-unchecked` | 118 | `wait_set_add` compares the object with the other positions and passes over an equal one | Refinement of `wait_set_add` |
| `remove-empty-accepted` | 119 | `wait_set_remove` of a free position succeeds | Refinement of `wait_set_remove` |
| `sources-released` | 120 | `sources` gives a registered endpoint also when its reference does not resolve | Refinement of `sources` |
| `set-wait-keeps-removed` | 120 | A report at once leaves the registrations that it reports removed | Refinement of `wait_set_wait` |
| `set-wait-consumes` | 120 | A report at once sets the word of the notification at position 0 to 0 | Refinement of `wait_set_wait` |
| `begin-pause-ignored` | 121 | `begin` accepts a thread that is paused | Refinement of `begin` |
| `begin-stale-record` | 121 | A read of a wait record takes that of an earlier thread of the slot for the thread's own, so `begin` refuses a thread whose predecessor was still waiting | Refinement of `begin` |
| `deliver-keeps-source` | 121 | `deliver` leaves the source of the transfer among the entries | Refinement of `deliver` |
| `complete-any-generation` | 122 | `complete` ends a pending wait whatever its generation | Refinement of `complete` |
| `complete-revoked-wakes` | 122 | A completion with `Revoked` gives the thread to be made ready | Refinement of `complete` |
| `complete-keeps-deadline` | 122 | The end of a wait leaves the thread in the deadline table | Refinement of `complete` |
| `first-deadline-last` | 123 | `first_deadline` gives the last wait of the table | Refinement of `first_deadline` |
| `source-ready-any-set` | 124 | `source_ready` completes a wait on a wait set that does not register the endpoint | Refinement of `source_ready` |
| `drain-direct-first` | 124 | `drain` takes the first direct waiter before the first of the waiter queue | Refinement of `drain` |
| `drain-keeps-registration` | 124 | The end of a wait on a wait set leaves the registrations that it reports removed | Refinement of `drain` |
| `revoked-target-only` | 125 | `revoked` takes an entry in the subtree for one only when it is the target itself | Refinement of `revoked` |
| `unpause-any-entry` | 125 | `unpause` clears every pause, whatever entry it names | Refinement of `unpause` |
| `cancel-writes-result` | 126 | `cancel` leaves the results of `Timeout` in the copies | Refinement of `cancel` |
| `cancel-first-source-only` | 126 | The end of a wait on a wait set takes the thread out of the waiter queue of position 0 alone | Refinement of `cancel` |
| `cancel-direct-keys-missing` | 126 | The end of a direct wait stages the neighbours of the thread in the waiter queue in the place of those in the direct queue | Refinement of `cancel` |
| `write-unused-registers` | - | A completion without values writes its code into the registers of the values, in the place of 0 | Refinement of `Completion::write` |

Of the source mutants that `cargo xtask formal mutants` generates from the
functions of the target with all nine operators ([source mutants and
survivors](../../../formal-verification.md#source-mutants-and-survivors)), 566
in all, 553 are killed, none is untranslated, 13 do not build and none
survives
([`verification/mutants/waits.json`](../../../../verification/mutants/waits.json)).
The 13 that do not build are 12 constants that index an array beyond its end
and one that subtracts below 0, which the compiler refuses. Of the killed, 511
fail with an error of a proof itself; 18 only because a proof uses up its
heartbeats, 11 of them that of `Context::set_return_registers`, which shows
that the proof does not finish and not that its theorem is false; and 24, the
two for each of twelve conditions, only because a function that the condition
calls is then called nowhere and no longer generated, so that neither its own
theorem nor one that uses that theorem builds, which says nothing of the
function that holds the condition.

### Specification mutations

Two changes of the specification check that the refinement theorems bind it, by
hand, until a tool makes such changes. Each strengthens the frame of an entry
where the contract fixes a write, so that the specification lacks a write that
the implementation makes, and must make the refinement theorem of its function
fail; if that theorem still held, the specification would be weaker than the
implementation where the change lies. Each also makes false three witnesses of
the module `Witnesses` of the specification that state the old value, and the
second one of the module `Witnesses` of the statements. Each was made in a copy
of the sources, with the lemmas of the specification side that the refinement
rests on proved again of the changed specification. The lemma of the refinement
that a row names then failed and, once it was restated as well, the refinement
theorem; and Lean modules outside the repository prove false of the changed
specification the statement of that lemma, the registered statement that the
row names, on the assumption that this statement takes, that `usize` has 64
bits, the statement of the invariants, and the properties and the specification
tests that the row names, but for three: `GenerationsAccepted`,
`GenerationsRejected` and `NoChangeAccepted`, whose own proofs, by `decide`,
evaluate them to false.

| Change | Outcome |
| --- | --- |
| The signal of `State.signal` with a direct waiter: the word is not set to 0 | `signal_eq` fails, on which the refinement theorem of `signal` rests, and the statement of `signal` is false on a notification with a direct waiter, whose word the implementation clears ([Notifications](contract.md#notifications)). So are the statement `SignalDirectWaitsOnZero` of the invariants, the property `BitsDeliveredOnce` and the specification tests `SignalsAccepted`, `WinnersAccepted`, `WinnersRejected`, `GenerationsAccepted`, `GenerationsRejected` and `NoChangeAccepted` |
| The report at once of `State.waitSetWait`: the removed registrations are not cleared | `waitSetWait_eq` fails, on which the refinement theorem of `wait_set_wait` rests, and the statement of `wait_set_wait` is false on a wait set with a removed source, whose registration the implementation clears ([Wait sets](contract.md#wait-sets)). So are the property `OneResult` and the specification test `ReportsAccepted` |

## Qualification

The implementation adopts these code shapes, so that the pinned tools
translate every root into code that a proof can rely on. Each cites the
[provable Rust subset](../../../conventions/provable-subset.md) or the
qualification cases that record the outcome of the shape in
`verification/qualification/cases.json`.

### Code shapes

1. **Entries at the roots.** The functions are defined at the paths of the
   roots, with the arguments of their rules, and take not the kernel root,
   which by
   [rule 3](../../../conventions/provable-subset.md#3-flat-relations-and-one-kernel-root)
   only a composer receives, but the parts of the state: the write entries take
   the state of the module by `&`, its copies, the object table and the
   write-set buffer by `&mut`; the read entries take no buffer, and the state
   and its copies, if at all, by `&`; and those of both that look up a
   capability or read the path of an entry take the capability tables by `&`
   ([rule 8](../../../conventions/provable-subset.md#8-no-interior-mutability)).
   They branch while they hold the object table by `&mut` and lend it by `&`
   in each call (`mut-table-lent-shared`), since a function that takes it by
   `&` may not branch. A handle, the bits, a position, a
   deadline, the time and a generation are `u64` arguments, a thread, a
   notification and an endpoint references of the objects component, an entry
   one of the capabilities component, a caller, the target of a signal or of
   a drain, a source, the kind of a wait and an outcome values of this
   module, and the answers of `ipc::has_call` an array of four `bool`s.
2. **Checks first, one error type.** Each entry makes its checks in the
   order of its rule before its first write and returns `Result` with one
   error enumeration, `WaitsError`, of the names of the contract; an error
   of a lookup or of `resolve` is matched to the error of this page without
   a conversion (`error-conversion`, `checks-before-loop`). The error of
   `set_return_values` and `set_return_registers` is no error of a
   completion: `Completion::write` drops it.
3. **Exact arithmetic.** A generation is compared with $2^{64} - 1$ before
   it is raised, a position with `WAIT_SET_SOURCES` before it indexes, and a
   deadline passes when it is not 0 and not later than `now`, each with a
   comparison and `+`, not with a function of the library (`arithmetic`,
   `checked`). The sets of a report are arrays of four `bool`s, one for each
   position; only the values of a result make a number of each, bit by bit.
4. **Index loops, bounded.** The positions of a wait set, the entries of a
   wait and the walk of the deadline table are loops with a counter, not
   iterator adapters or `for` loops (R2, `index-loop`, `single-loop`),
   bounded by `WAIT_SET_SOURCES`, by the six entries that a wait has at most
   in its record and its registrations, and by the thread capacity
   ([rule 4](../../../conventions/provable-subset.md#4-bounded-work-per-entry)).
   The walk may start from either end of the table: the specification fixes
   the place that it finds, not its direction; the code starts from the last
   wait. No entry loops over a waiter
   queue or a direct queue.
5. **No closures, no allocation.** `match` takes the place of combinators
   with closures, and no function takes a callback
   ([R4](../../../conventions/provable-subset.md#r4-closures-as-callbacks),
   `option-combinators`). A queue is the links of its threads by thread
   slot, and the registrations are an array of four positions by thread
   slot, each a structure with one optional field, which is read by value and
   written alone, since neither array has elements that are `Copy`
   (`fields-of-nested-elements`). The records, the wait sets and the
   notifications are read through the state and its copies, found by the slot
   number without a loop, with no collection
   ([rule 2](../../../conventions/provable-subset.md#2-no-allocation-at-run-time),
   `loop-through-mut-table`, `shared-table-read`).
6. **One end of a wait.** `complete`, `signal`, `source_ready`, `drain` and
   `cancel` end a wait through one helper, which leaves the queues, clears
   the removed registrations, leaves the results in the copies and sets the
   kind to none, as `State.endWait` does but for the write of the results, so
   its refinement is proved once for the five. The three queues share one
   function for the insertion and one for the unlinking, as the
   specification states them once by `Queue`, and the links of a thread in a
   waiter queue are read and written by one pair of functions.
7. **One shape for every board.** The capacities are values, not a `cfg`
   ([rule 7](../../../conventions/provable-subset.md#7-no-shape-changing-cfg),
   `cfg-shape`); the only `cfg` is that of the module of the host tests, and
   the module has no interior mutability.
8. **Visibility.** The items are `pub(crate)`, as
   [extractability](contract.md#extractability) states.

The qualification cases cover these shapes, the entries that hold the object
table by `&mut` with `mut-table-lent-shared`, the change of the copies of
two or three records, a thread with its neighbours in a queue, with
`queue-neighbours-in-copies`, an array of optional registrations of a thread
with `optional-registrations`, the links that the kind of a wait chooses with
`links-by-wait-kind`, the registrations of each thread with their copies,
an array of elements in an array of records, with
`fields-of-nested-elements`, a structure update of the result of a call with
`update-from-call`, the links, the ends and the keys that an enumeration with
an object reference chooses with `queue-by-payload`, and a loop that writes two
arrays of flags in each turn and lends a table by `&mut` with
`flags-with-lent-table`. A shape of the implementation that no case records
gets a case of its own before the code that has it merges.

## Not proved

- **The order of the composer.** That the dispatch makes the expiry before
  the operation of every transition, so that an event at the deadline of a
  wait finds it settled ([WAIT-R04](requirements.md#wait-r04)), and that of
  several events of one transition the first in the order of timeout,
  cancellation, revocation, peer closure and the event of the wait decides
  ([Cancellation](contract.md#cancellation)): the specification states the
  expiry as a composition and each event as a step of its own, and the
  vectors give the order as the order of their steps. Carried by the proof
  of object lifetimes, waits and sequential composition by release 0.2.
- **The compositions of the dispatch.** That the loop of `first_deadline` and
  `complete` acts as `State.expire`, and that `ipc::check_receiver` with
  `wait_set_add` acts as `State.addSource` for an endpoint: the statements of
  the expiry are of the specification alone, and the refinement of
  `wait_set_add` takes any source and does not ask whether the caller is the
  receiver of the endpoint. Carried by the same proof by release 0.2.
- **Blocking and readiness.** That a thread begins a wait only while it
  runs, that the thread that an entry gives is made ready, or blocked, in
  the same transaction, that no operation cancels the wait of another
  thread, and that a killed thread never runs again
  ([WAIT-R01](requirements.md#wait-r01),
  [WAIT-R09](requirements.md#wait-r09)): the scheduler, which has no
  specification in this release, and its composers, carried by the same
  proof by release 0.2.
- **The scan and the pauses of a revocation.** That the pending transition
  completes every wait through the subtree, that each step ends the pauses
  of the capabilities that it removes, at most four, and that no thread is
  paused once the revocation is complete
  ([WAIT-R10](requirements.md#wait-r10)): the composition of `revoked`,
  `complete` and `unpause` with the steps of `Tables::revoke` by the
  dispatch, carried by the same proof by release 0.2.
- **Release and destruction.** That the drains of an object and its release
  are one transition, that the next notification of the slot has another
  generation, by which its word and its queues read as cleared, and that no
  thread waits on an object at its last capability
  ([WAIT-R11](requirements.md#wait-r11)): the composition by the lifecycle
  and capabilities components, carried by the same proof by release 0.2.
  Seven entries take what they need of it as a premise, `NoticesCurrent`
  ([premises](#premises)): a thread that waits on a notification that is no
  longer live is outside their theorems. That a release with an empty waiter
  queue and an occupation keep it two theorems of the specification state
  ([beside the roots](#waits)).
- **The answers about calls.** That the dispatch passes the answers of
  `ipc::has_call` as they are ([WAIT-R07](requirements.md#wait-r07)), and
  that the IPC component calls `source_ready` whenever a call joins a queue
  ([WAIT-R08](requirements.md#wait-r08)): the composition, carried by the
  same proof by release 0.2.
- **The IPC component.** The alignment statements cover the wait records and
  not the results, the readiness or the queue of an endpoint, and no theorem
  states that the two states stay aligned over a sequence of entries of both
  components: that is the sequential composition. That the generated
  definitions of this target and those of `ipc` are the same no theorem states;
  the gate checks that the five propositions are
  ([cluster and budget](#cluster-and-budget)).
- **The constructors, the write-back, the drop and a slot occupied again.** The
  roots do not reach 12 functions of the module. No root of a formal target
  reaches `Waits::new`, `WaitCopies::new` and `Source::endpoint`, so no theorem
  covers the three. The other nine, `Waits::waiting`, `WaitCopies::commit` and
  `WaitCopies::discard` with the three functions `write_back` and the three
  `forget` that these two call, the target `ipc` proves on its own generated
  types, and this one says nothing of them. The theorem of an entry ends at the
  copies and the buffer that it leaves. That a composer writes them back into
  the tables, which then stand for the state that the last entry left, or drops
  them and leaves the state from before the write set, no theorem of this
  target states; `Finish` of `ipc` does for the write sets of its own
  entries, on its own generated types and in its own relation
  ([composition](../ipc/proof.md#composition)). Nor does a theorem state that
  the relation of the [premises](#premises) holds once the slot of a
  notification or of a thread has been released and occupied again. Carried
  by the proof of object lifetimes, waits and sequential composition by
  release 0.2.
- **Functions outside the premises of their theorems.** Where the theorem of a
  function takes the shape of the copies (`WaitsShaped`), no theorem says what
  the function does on copies without it. Nor does one say what
  `Tables::lookup`, `Tables::in_subtree`, `lookup::lookup`, `marked`,
  `is_gone`, `is_within`, `scan`, `check_sources` and `wait_set_wait` do on
  capability tables that stand for no state of the specification;
  `check_source`, `wait`, `revoked`, and `signalled` and `signal` of a handle,
  call one of them, and their equations leave the result open there. The
  refinement of `revoked` speaks of a target that is not the empty reference;
  for the empty one its equation alone says what the code does. Three more
  premises are on arguments, and no theorem speaks of others: a position below
  4 for `check_add`, `endpoint_at`, `entry_at`, `queue_at`, `single`,
  `leave_source`, `source_keys` and `released`, and a place below 64 for
  `write_copy`; a wait generation below $2^{64} - 1$ for `begun`, whose callers
  refuse the last one before; and well-formed bounds of the EL0 window for
  `Context::validate`, `pc_ok`, `sp_ok`, `set_return_values`,
  `set_return_registers` and `Completion::write`. Under the premises of the
  roots every call that they make meets the first two.
- **The vectors.** The replay of the frozen vectors compares, for their 799
  cases alone, the answers of the specification with those that the host tests
  record of the code. It says nothing of another input nor of a composer of the
  kernel, and of the wait sets the cases have one registration and one wait,
  which is refused with `GenerationExhausted`: none reports or blocks. None
  revokes the source of a copied capability after its delivery.
- **Results at EL0.** The numbers of the statuses, the registers of the
  values and the encoding of the two sets of a report belong to the ABI
  inventory, and the write of the results of a call at once to the dispatch.
- **Steps.** The [work bounds](contract.md#work-bounds) bound the steps of
  each entry; the refinement theorems show that each function returns, and
  no theorem states the number of its steps or its time, nor when an event
  comes.
- **Concurrency.** The tokens of the notifications and of the deadline table
  are held by one CPU at a time, and with one CPU by the executing CPU; the
  transactions of `Krepi.Spec.Waits.Tokens` are sequential, and no theorem
  states the order in which several CPUs take the tokens, nor the check of a
  completion that no revocation through its wait has become pending, which
  one CPU always passes.
- **Write sets and faults.** The number of items of each write set, at most
  11 of this page and within $W$ with those of its composers, and the
  fault-injection points of test builds are the host tests of the contract;
  the specification states the keys of each write set and that nothing
  outside them changes.
