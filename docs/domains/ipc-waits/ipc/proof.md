---
targets:
  - ipc
planned: []
---

# IPC proof path

The proof path of the `ipc` component: the target that refines the
[specification](specification.md) of the [contract](contract.md), the
premises of its theorems with the guards that keep them, the code shapes
that the implementation adopts so that the tools translate it into code a
proof can rely on, its trusted boundary, its mutants and what no theorem
states. The target is registered in `verification/targets.json` as a formal
target, with its roots, the functions that it proves and reaches, its
obligations, its proof modules and its mutants in four parts
([proof targets](../../../formal-verification.md#proof-targets)), and the
gate verifies it.

The statements of the specification itself, its invariants, its properties
and its specification tests, among them the projections to the composed
layer of the budget ledger, are registered in
[`verification/statements.json`](../../../../verification/statements.json)
and proved below
[`verification/Krepi/Proofs/Ipc/`](../../../../verification/Krepi/Proofs/Ipc/)
([statements and proofs](../../../formal-verification.md#statements-and-proofs)).
They are not obligations of the target: the refinement theorems of the
target take the invariants that they need as hypotheses
([premises](#premises)). No proof module imports one of the five that hold
these theorems, `Invariants`, `Properties`, `Composed`, `Composition` and
`Stp`; the lemmas that they rest on are in the `*Lemmas` modules beside them.
The composed layer of the specification, by which each transaction is aligned
with the steps of the composed layer of the budget-ledger specification
([Composed](specification.md#composed)), is not a target: no function of
this component implements those transitions, which the composing components
make, so it has no root, no mutant and no refinement here.

The 11 refinement statements, below
[`verification/Krepi/Statements/Ipc/`](../../../../verification/Krepi/Statements/Ipc/),
one for each of the nine entries and one for each of `ledger::charge_if` and
`ledger::available`, the functions of the ledger that the scheduler calls,
are registered there as well, each with the refinement theorem that proves
it. That of an entry is the first theorem of its obligation, and those of the
two functions of the ledger are in the obligation of `ipc::call`, the first
root that reaches them. Each holds under the [premises](#premises) that it
takes. Six of them, those of `call`, `receive`, `reply`, `settle`,
`reply_deleted` and `drain_step`, hold under [assumptions](#assumptions) as
well, each under those on the functions of the waits and scheduler
components that its entry calls, among eight assumptions in all. The five on
the waits follow from the premises of the registry that the target takes; the
three on the scheduler no theorem proves.

Four more statements there are registered with their theorems: that of the
tenth root, `IpcCopies::finish`, and three of an entry with the `finish` after
it ([composition](#composition)).

## Targets

### ipc

| Field | Value |
| --- | --- |
| Name | `ipc`, formal |
| Module | `Ipc`, the namespace of the generated definitions |
| Feature | `krepi.kernel.ipc`, [IPC](../../../features/kernel/ipc.md), whose `theorems` are the 11 refinement theorems and the four of the [composition](#composition) |
| Entries | The 9 rows of the [entry table](contract.md#entry-points), lines 111 to 119 of the contract: one target, not split, since the rows are at most 12; none is excluded, since the module has no `unsafe` code, assembly or MMIO, and the effects of its operations on other components are not parts of its entries; the rows of lines 120 to 129, the functions of the test composition `ipc_rig`, are outside the target ([open obligations](contract.md#open-obligations)) |
| Roots | 10: the 9 functions that the rows name, below, and `IpcCopies::finish`, with which a composer ends its write set ([composition](#composition)) |
| Budget | Four parts, each with a budget of its own ([cluster and budget](#cluster-and-budget)) |

The roots are the full paths of the functions that the rows of the entry
table name and of `IpcCopies::finish`,
in the crate `krepi_kernel` of the root package and its module
`ipc` ([extractability](contract.md#extractability)): its `start_from`.
The value types, the reply record, the fields of an endpoint, the state
`Ipc` and its copies, the outcomes and `IpcError`, and the constant
`MESSAGE_WORDS` are not roots: the extraction reaches them through the
functions that use them.

| Line | Functions | Roots | Statement in `Krepi.Statements.Ipc` |
| ---: | ---: | --- | --- |
| 111 | 1 | `krepi_kernel::ipc::init_endpoint` | `InitEndpoint` |
| 112 | 1 | `krepi_kernel::ipc::call` | `Call` |
| 113 | 1 | `krepi_kernel::ipc::receive` | `Receive` |
| 114 | 1 | `krepi_kernel::ipc::reply` | `Reply` |
| 115 | 1 | `krepi_kernel::ipc::settle` | `Settle` |
| 116 | 1 | `krepi_kernel::ipc::reply_deleted` | `ReplyDeleted` |
| 117 | 1 | `krepi_kernel::ipc::drain_step` | `DrainStep` |
| 118 | 1 | `krepi_kernel::ipc::check_receiver` | `CheckReceiver` |
| 119 | 1 | `krepi_kernel::ipc::has_call` | `HasCall` |
| - | 1 | `krepi_kernel::ipc::IpcCopies::finish` | `Finish` |

**Obligations.** One for each of the ten roots, and one for each of the three
statements of a transaction ([composition](#composition)), where `Finish` is
described too. The refinement theorem of an entry states that, for
every input of its machine widths
([widths and quantifiers](specification.md#widths-and-quantifiers)) and
under the [premises](#premises) and the [assumptions](#assumptions) that its
statement takes, the function returns the value that its specification
gives, or fails with the error that its specification gives in the same
order, with nothing written, which rests on the premises
([errors after a write](#errors-after-a-write)). A write entry that succeeds
leaves in the copies the endpoint fields, reply records, capability entries,
budget records and loans of its specification, with the projection of the
waits and scheduler states, related to them by the representation of the
state, and adds to the buffer the keys that the statement gives. It writes
no endpoint record and no reply record but of the live object of its slot,
and no wait record but of the live thread of its slot, except its links in
the deadline table, which can change in any wait record. The wait sets and
the notifications stay but where a call wakes its bound thread, whose
completion is a success with the position of the endpoint in its report.
The results of a wait that ends are those that the entry hands to
`Completion::write`; what that function makes of the saved context is not
stated. `receive` refines `State.receive` with the end of each queued call
whose delivery it refuses, a transaction of its own within the call;
`drain_step` refines `State.drainStep` step by step, and that a drain ends
is the statement `DrainTerminates` of the specification, not of the target.
Every loop of a function is bounded by the
[work bounds](contract.md#work-bounds) of its entry, so each refinement
theorem shows that the function returns. Two more refinement theorems are of
functions that are no roots: the assumptions on the scheduler name the
results of these two, and the statements `LedgerChargeIf` and
`LedgerAvailable` relate the results to the specification of the budget
ledger.

The refinement theorems lie below `Krepi.Proofs.Ipc.Refinement`, in five
modules, `Endpoints`, `Call`, `Receive`, `Ends` and `Ledger`, that restate
theorems about the generated functions that other modules there prove, so
that the build of a mutant fails in those modules, and the modules that
import a module that fails are not built. The theorem of the module `Finish`
and the three of `Composition` each open the body of `finish` themselves, and
no other theorem does, so that a mutant of that body fails in the theorem
that it names. The obligations hold the public theorems of these modules,
those declared as theorems and not the projections of a structure, that name
a definition that Aeneas generated for a function or a constant, directly or
through a definition of the statements or of the proof modules, 552 in all,
each in the first obligation, in the order of the roots, whose root reaches
every generated definition that the theorem names; the theorem of the six
write entries together, `enter_spec`, is with `LendingKeepsBudgets`. Each of
the 360 functions that the target lists in `proves`, 99 of the module, 133 of
the capabilities, 56 of the objects and 51 of the budget-ledger component, 15
of the module `waits` and six of the module `scheduler`, has a theorem of its
own among them. It states the result of the function on every path, under
premises on its arguments where the theorem needs them. For a function that
calls one of the eight functions of the [assumptions](#assumptions) it is an
equation that gives the result by that of the call, such as `queue_call_eq`,
and another theorem relates the function to the specification under the
assumption; only the theorems of `write_results`, `write_back` and `finish`,
which write the results of a completion, take the assumption or its premise
itself. The theorems cover paths as well that no entry reaches under its
premises: a full buffer (`stage_eq`, `init_endpoint_code_eq`), a buffer
without the copy that a write needs (`set_entry_eq`, `set_record_eq`), a full
array of changed counts (`change_eq`), a record that finds no place among the
copies (`set_endpoint_eq`, `set_reply_eq`), an armed fault point
(`write_back_armed`), the release of an object, which no deletion of these
entries makes (`release_copies_spec`), and an error after the first write
(`deliver_eq`, `at_once_eq`, `queue_call_eq`, `reply_code_eq`). The 82
modules there are the proof modules of the target.

### Premises

The 11 refinement statements take these premises where a function needs them,
beside the [assumptions](#assumptions) on the waits and on the scheduler.
Each is a relation between the code and the state, an invariant of a
specification, a rule that a caller keeps or the platform of the extraction;
the relations and the rules are named as in `Krepi.Statements.Ipc`. The
translation does not show which module may build a value, so the
[compile-time guards](#compile-time-guards) make each premise of a value
true of every value that another module holds. "No theorem" says that no
registered theorem gives the premise, and what follows it names who is to
keep it: but for what the rows leave to the target
[`waits`](../waits/proof.md#waits), the proof of object lifetimes, waits and
sequential composition carries these by release 0.2. What an entry preserves
is in its own refinement theorem. The module
`Krepi.Statements.Ipc.Witnesses` proves for each entry a state and arguments
on which the premises on them hold together; it does not cover those on the
values of the code.

| Premise | Established by | Preserved by | Consumed by |
| --- | --- | --- | --- |
| A `usize` has 64 bits (`Usize64`, `System.Platform.numBits = 64`), the first premise of every refinement statement | The extraction triple, `aarch64-unknown-none`, and the 64-bit platforms that the contract describes | - | The 9 entries, `charge_if` and `available`: it does not restrict the inputs, it names the platform of the contract and of the extraction; the code indexes the records and the copies by slot numbers in `usize` |
| The endpoint records with their copies, the object table and the write-set buffer stand for the endpoints and the object table that the write set would leave (`EndpointsRepr`): the buffer is well-formed over the table (`WriteSet.WellFormed`); the endpoint pool has at most `RECORDS` = 256 slots; each slot reads as the state has it, as cleared when its record is not that of the present endpoint (`endpoint_eq`); and the copies keep their shape, with the key of each in the buffer (`shaped`, `staged`) | No theorem: the boot, with empty records, copies and buffer, and for the capacity its wiring ([extractability](contract.md#extractability)) | Each write entry, for the copies and the buffer that it leaves. `Finish` gives it at the end of a write set, written back or discarded; no theorem gives it after a slot is released and occupied again | The 9 entries |
| The reply records, the wait records, the scheduler record and the ledger with their copies stand for the rest of the state, but for its results and the capability tables (`StateRepr`): the thread pool has at most `RECORDS` slots, and the loans of the budget-ledger layer one entry for each (`loans_len`); each thread slot reads as the state has it, but that the badge, the words, the transfer and the links in the queue of an endpoint are compared for a queued call alone (`thread_eq`); a thread whose call is not queued has no badge, no words and no transfer in the record of the code (`call_cleared`); a thread that waits is `Blocked` for the scheduler, takes six result registers and has no pause (`wait_code`); the wait of a call or of a receive has its endpoint and its entry (`wait_record`); while a thread waits in a receive, the receiver that its reply record names is that thread, in the process of that entry (`party`), and of a thread that does not, the slots of a receive and the entry of a wait may be left of different waits; the dispatch is that of the state, its thread the present one of its slot (`dispatch_eq`, `dispatch_ref`); the ledger stands for that of the state (`ledger_repr`), whose object table agrees with that of the capabilities state on the thread pool (`pools_agree`); and the copies keep their shape, with the key of each in the buffer (`copies_shaped`, `copies_staged`) | No theorem: the boot, as for the endpoints, with new reply records, which have none of the three | Each of the six entries of the last column, for the copies and the buffer that it leaves, and `charge_if` the relation of the ledger. `Finish` gives it at the end of a write set. No theorem gives it after a thread slot is released and occupied again, for the dispatch that the scheduler chooses, for a wait on a notification or on a wait set or for a sleep, or for the copies that an entry of another component has written before in the same write set. That a thread in a wait on a notification or on a wait set, or in a sleep, has no pause the target [`waits`](../waits/proof.md#waits) proves on its own generated types, of records that stand for a state in which the invariants of its specification hold (`WaitersSettled`) | `call`, `receive`, `reply`, `settle`, `reply_deleted` and `drain_step`; `available` takes the relation of the ledger alone (`Ledger.StateRepr`), and `charge_if` that and the one of the buffer with its keys (`WriteSetRepr`), which asks neither that it is well-formed over the table nor that it has room |
| The capability tables with their changed counts, the object table and the buffer stand for the capabilities state (`Caps.StateRepr`) | The premises of the [capabilities proof path](../../objects-capabilities/capabilities/proof.md#premises), of which it is the relation on the generated types of this target | Its entries, proved in the target `capabilities` on the generated types of that one and here, for those that this target reaches, on its own; `call`, `receive` and `reply`, for the copies and the buffer that they leave. `Finish` gives it at the end of a write set | `call`, `receive` and `reply`; the other entries do not take the tables |
| The capability tables and the object table stand for the same capabilities state without the buffer (`Caps.Stored`) | No theorem: the composer, whose write set has changed nothing in them before the call | - | `call` and `reply`, whose lookups read the tables and not the buffer; `receive` has it from `AtRest` |
| A reference to a thread, or to an endpoint, resolves on the object table of the code exactly when it resolves on that of the state (`SameLive`) | No theorem: the composer, whose write set has neither occupied nor released a slot of the pool before the call | - | For threads `init_endpoint`, `settle`, `reply_deleted` and `drain_step`, for endpoints `drain_step`, `check_receiver` and `has_call`, since the code reads the table and not the buffer; `call`, `receive` and `reply` have it from the row above |
| The buffer and every table of copies are empty, no wait has completed, and the scheduler record and the ledger are as the last write-back left them (`AtRest`) | `Finish`, at the end of a write set. That `receive` begins in a new one is for the composer ([extractability](contract.md#extractability)) | - | `receive`, which writes the end of each queued call that it refuses back, and with it whatever the buffer and the copies hold |
| The copies hold no completion | No theorem: the composers, whose write set ends at most one wait, by a completion or by a kill ([extractability](contract.md#extractability)) | - | `call`, which leaves an earlier one in place when it joins the queue; `receive` has it from `AtRest`. The entries that end a wait do not take it: they replace an earlier one, whose results are lost. A kill leaves no completion, so the premise does not exclude an earlier one in the write set: the rule of the composers does |
| The write-set buffer has room, within $W$ = 64, for the keys that the call stages and the buffer does not hold (`Room`, and `CallRoom` for `call`); the items of an entry with those of the entries that it composes are at most 25 | No theorem: the composers ([Check and execute](contract.md#check-and-execute)) | - | The write entries, of a call that the specification accepts and that writes, whose `stage` then never gives `WriteSetFull`; `receive` has it from `AtRest` |
| The endpoint is the present one of its slot (`EndpointHere`) | No theorem: the creation component, which occupies the slot in the same write set | - | `init_endpoint`, which stores the reference without resolving it |
| The thread of the party is live, is that of the dispatch and is running (`Runs`): `State.PartyRuns` without its conjunct on the owner of the thread | No theorem: the dispatch, which passes the running thread of the system call | - | `call`, `receive` and `reply`, whose thread is then the one that the code charges and blocks, or from which it withdraws. The refinement does not need that the process of the party is that of the thread. The preservation of the invariants below does: a reply through the table of another process would end a call and leave the loan and the `serving` of its server |
| The thread of the party has no pause (`NoPause`) | No theorem: the dispatch, which settles a pause before the thread runs again | - | `call` and `receive`: `waits::begin` refuses a paused thread, where the specification clears the pause |
| The owner that the dispatch names is a live thread (`DispatchOwnerLive`) | No theorem: the scheduler, which takes the owner from `ledger::available` and has no specification | As established | Every write entry but `init_endpoint`: a charge of the dispatch resolves the owner |
| A thread that runs is that of the dispatch (`RunningIsCurrent`) | No theorem: the scheduler | As established | `settle`, `reply_deleted` and `drain_step`, whose withdrawal may end at a running thread: `scheduler::requeue` then charges the present dispatch, whatever its thread |
| The period is from 1 tick to below $2^{62}$ and `now` from the epoch to below $2^{63}$; and the dispatch began at a time not later than `now`, and the `spent` of the record of its owner, the `spent` of the class ledger of its class and the `cpu` of its thread are at most that time less the epoch (`Times`) | For the period `Ledger::new` (`NewWellFormed` of the specification of the budget ledger). For the rest no theorem: the clock and the scheduler; none bounds the spent ticks by the start of a dispatch | - | Every write entry but `init_endpoint`; `charge_if` and `available` take the parts that they need. The code divides by the period, and its sums and products then stay within 64 bits |
| `State.QueuesLinked`; `State.CallsWait`, `State.LoansFollowCalls` and `State.ServingMatches`, of the [invariants](specification.md#invariants) of the specification | The boot (`Boot<Invariant>`) | Each write entry (`<Entry><Invariant>`), under the whole of `State.Holds`, which fails on states of the kernel (below), and under the premise of its step: `State.PartyRuns` for `call`, `receive` and `reply`, whose conjunct on the owner fails there too, and `State.EndpointUnused` for `init_endpoint`. From a state in which `State.Sound` holds, of which they are parts, `StepSound` gives them of the next one, for the process that the composer names of each thread and with `State.PartyRunsIn` in the place of `State.PartyRuns` ([composition](#composition)); no theorem says that the states of the kernel are sound | The first `call`, `receive` and `drain_step`, which take the ends of a queue; the others every write entry but `init_endpoint`, but the last not `reply`: a withdrawal follows the calls in the code and the loans in the specification |
| `Composed.LoansMatch` of the composed layer of the budget ledger | Its reachable states (`ReachableLoansMatch`), of which the one after the boot is one (`BootLedgerReachable`) | Each write entry, whose transaction projects to steps of that layer (`<Entry>Projects`), which keep its state reachable (`ProjectsReachable`), under the same premises | Every write entry but `init_endpoint`: `lend` and `withdraw` read the source of the borrower, the specification the loan of the lender |
| The capabilities state keeps its `State.WellFormed` and `State.Holds`, and its object table `ObjectTable.WellFormed` | The premises of the [capabilities proof path](../../objects-capabilities/capabilities/proof.md#premises) | `State.WellFormed` and `State.Holds`, its entries; `ObjectTable.WellFormed`, those of the [objects](../../objects-capabilities/objects/proof.md#premises) component. Of the object table in the middle of a delivery, after the installation and the reservation, no registered statement gives it: the proofs of `call` and `receive` derive it there, since both charge one quota record alone | `call` and `receive`, whose delivery installs, reserves and commits in one write set. `receive` also needs `State.Counted`, of `State.Holds`, for its write-back of a refused call: the commit clears the count of each slot in the buffer that holds no object, which that of a neighbour in the deadline table may be, since no premise says that the neighbour is live, and the specification leaves the counts as they were, which are 0 there by `State.Counted`. `reply` takes `State.WellFormed`, `State.LinksMatch` and `State.UsageCovers` of them alone |
| The receiver of every endpoint slot waits in a receive on that slot and has named its two slots (`ReceiverWaits`), a part of `State.ReceiversWait` that does not read the owner | The boot (`BootReceiversWait`), without a receiver. As a part of `State.Sound`, each write entry, by `StepSound` ([composition](#composition)) | As established; for the steps of the other components but that of a revocation (`RevokeStepSound`) no theorem | `call`, which delivers to the receiver, and `drain_step`, which ends its receive |
| A thread that waits in a receive is the receiver of the endpoint slot of its wait (`ReceiveHeld`), another such part | As above | As above | `settle`, which clears the receiver of that endpoint |
| The endpoint of a thread that waits in a call or in a receive is live and the present one of its slot (`SourcesCurrent`) | The lookup of `call` and of `receive`: a part of `State.Sound`, by `StepSound` | Each write entry, by `StepSound`. No theorem for the lifecycle component, which drains an endpoint before it releases it | `call`, `settle`, `reply_deleted` and `drain_step`: the code reads the endpoint by its reference, the specification by its slot |
| The server of every delivered call is live (`ServersLive`) | The delivery: a part of `State.Sound`, by `StepSound` | Each write entry, by `StepSound`. No theorem for the lifecycle component, which drains the endpoints of a thread before it releases the thread | `settle`, `reply_deleted` and `drain_step`, whose withdrawal resolves the server |
| The transfer of every queued call has well-formed rights, and the checks of its delivery give no error but `StaleReference` and `LoanDepth` (`TransfersKept`) | No theorem: `call`, which checks the transfer as it queues the call | No theorem: the caller is blocked, and a revocation or a teardown ends its call first | `receive`, whose code has these two errors alone for a refused call |
| The quota of a process has room for the capability slots of a delivery, 1 or with a transfer 2 (`QuotaRoom`) | No theorem on this state: the creation component, which sets the limit. In the reachable states of its own specification the usage is the number of filled slots and the limit is the size of the table (`Krepi.SpecProperties.Creation.FirstCaps.ReachableHolds`); `State.UsageCovers` bounds the usage from below alone | As established | `receive`, for each call in the queue once its own checks have passed; `call`, in the next row |
| The receiver that waits on the endpoint can take the call (`ReceiverReady`): it serves no call, its process is live and has the quota, and the reply slot that it named, and for a transfer its transfer slot, is free to fill | No theorem: `receive`, which checks the slots when it begins | No theorem: while the receiver waits, no thread fills its table | `call`, for its delivery at once |
| When the thread slot of the bound thread of an endpoint holds a thread that waits on its wait set with the endpoint registered, the bound thread is live (`SetWaiterBound`) | No theorem: the dispatch, which calls `check_receiver` before `waits::wait_set_add` | No theorem: the composition of the two components, which none relates yet; the target [`waits`](../waits/proof.md#cluster-and-budget) knows no bound thread | `call`, which wakes it: the code resolves its reference, the specification reads its slot |
| The wait set of the bound thread of every endpoint is linked in the waiter queues (`WaitSetsLinked`) | No theorem on the types of this target: that of the same name of the target [`waits`](../waits/proof.md#waits) gives it of every reference on its own generated types, where the records stand for a state in which the invariants of its specification hold. Of its specification `State.SourcesDistinct`, `State.WaiterQueuesLinked` and `State.RegistrationsLinked` say the like | As established | `call`, for the assumption `WaitsSourceReady` |
| The bounds of the EL0 window are well-formed (`BoundsWellFormed`) | `Bounds::new`, of the [context proof path](../../boot-platform/context/proof.md#premises); no theorem gives it of the bounds that the composer passes | No entry changes them | `receive` and `finish`, for the assumption `CompletionWriteReturns` |
| Each field of the [state fields](contract.md#state-fields) is written under its token, held by one CPU at a time from the first check of a transaction to its write-back; with one CPU, the executing CPU | The caller | - | Every write entry, whose refinement is sequential; the transactions of `Krepi.Spec.Ipc.Tokens` |

No function of the specification reads the owner of a thread slot; only the
invariants read it, through `State.ownerOf`. The refinement statements take
nothing that reads it: neither the last conjunct of `State.PartyRuns`, that
the process of the party owns its thread, nor `State.OwnersDistinct`, nor
`State.ReceiversWait`, of which `ReceiverWaits` and `ReceiveHeld` are what
the entries need, nor `State.RepliesHeld`. On the states that the creation
component produces under the objects and creation contracts, the first fails
for the thread of a child with its own process and for the root's thread,
the second once a creator has two live children, the third once a thread
waits in a receive and the fourth once a call is delivered; a refinement
theorem that took them would not apply to the calls of the kernel.
`State.Holds`, which has the last three as conjuncts, fails with them, so
the preservation of the other invariants, which is proved under the whole of
it, does not reach these states. `StepSound` states the preservation with the
process of each thread as a parameter in the place of the owner, and is proved
of the seven write entries ([composition](#composition)).

Nor do the statements take `State.WellFormed`, whose numbers of slots are in
the relation; `State.EndpointUnused`, since `init_endpoint` writes a new
record over any; `State.WaitsBlock`, which the relation gives; or
`State.RootBooted` and `State.Acyclic`.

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

### Errors after a write

That an entry which gives an error has written nothing rests on the
premises; it is not a proof that the code cannot fail after a write. Once
its checks have passed, a write entry writes copies and calls entries of
other components, each of which can give an error, and it undoes no write.
The premises exclude the states on which one of them would, and no theorem
shows that the calls of the kernel meet them. The premises that exclude such
an error are:

- of the relation, the shape of the copies and the keys of the copies in the
  buffer, `endpoint_eq`, `thread_eq`, `wait_code`, `party`, `dispatch_eq`
  with `dispatch_ref`, `ledger_repr`, `pools_agree` and `Caps.StateRepr`;
- of the write set, `Caps.Stored`, `SameLive`, `AtRest` and `Room`;
- of the state and of the call, `State.QueuesLinked`, `State.CallsWait`,
  `State.ServingMatches`, `State.LoansFollowCalls`, `Composed.LoansMatch`,
  `ReceiverWaits`, `SourcesCurrent`, `ServersLive`, `Runs`, `NoPause`,
  `DispatchOwnerLive`, `RunningIsCurrent`, `TransfersKept`, `QuotaRoom`,
  `ReceiverReady`, and of the capabilities state `State.WellFormed` and
  `State.Holds`, for `reply` the two conjuncts of it in the table.

Some exclude, instead of such an error or beside it, an overflow, a division by
0 or an index beyond a table, at which the code does not return at all:
`Times`, `BoundsWellFormed`, the shape of the copies, `State.CallsWait`, which
bounds the reply generation of a live call, and the counts of the capabilities
state with its `State.Holds`. `ObjectTable.WellFormed` excludes both an
overflow, of the sum of the counts of a pool, and another result: with counts
that give fewer slots than the pool has, the walk of a call can miss a cycle.
That the functions of the waits and of the scheduler give no error where their
conditions hold is assumed, not proved here.

### Assumptions

The entries call four functions of the waits and three of the scheduler, and
`receive` also `Completion::write`, as does `finish`; the three statements of
a transaction take all eight. The target translates the eight and
proves none ([unclosed dependencies](#unclosed-dependencies)). What the
entries need of each is a closed proposition about its generated definition,
in
[`Assumptions.lean`](../../../../verification/Krepi/Statements/Ipc/Assumptions.lean),
and the statement of an entry takes those of the functions that it calls.
They do not say that a function acts as that of the
[local abstraction](specification.md#local-abstraction), which is false of
the code: `waits::begin` gives an error for a paused thread or for a
deadline that has passed, where `State.begin` begins the wait. Each states
its conditions:

| Assumption | Function | Conditions | States | Taken by |
| --- | --- | --- | --- | --- |
| `WaitsBegin` | `waits::begin` | The thread is live and has no wait and no pause, its wait generation is below $2^{64} - 1$, and the deadline is 0 or later than `now` | It succeeds, and the record of the thread is the new wait at the next generation, for six result registers | `call`, `receive` |
| `WaitsDeliver` | `waits::deliver` | The thread is live and waits in a call | It succeeds, and takes the source of the transfer out of the entries of the wait | `receive` |
| `WaitsComplete` | `waits::complete` | The thread is live and waits in a call or in a receive at the generation given | It ends the wait, leaves the completion of the outcome, none for a kill, and gives the thread when it is to be made ready | Every write entry but `init_endpoint` |
| `WaitsSourceReady` | `waits::source_ready` | For a live thread that waits on its wait set with the endpoint registered, that this wait set is linked (`WaitSetLinked`) | It ends the wait of such a thread, with a report that names the position of the endpoint, and gives the thread; for any other it changes nothing, and gives none or an error | `call` |
| `SchedulerBlock` | `scheduler::block` | There is a dispatch, and its charge by `ledger::charge_if` succeeds | It succeeds with the ledger of that charge, the thread `Blocked` and no dispatch | `call`, `receive` |
| `SchedulerEnqueue` | `scheduler::enqueue` | The thread is `Blocked`, and `ledger::available` gives its credit | It succeeds, and the thread is `Ready` | Every write entry but `init_endpoint` |
| `SchedulerRequeue` | `scheduler::requeue` | `ledger::available` gives the credit of the thread; if the thread runs, the dispatch is its own and its charge succeeds | A thread that runs goes on from `now` with the owner of its credit, with the ledger of the charge; one that is ready changes its queue without a charge; for any other the function gives `InvalidState` and changes nothing but the keys of the buffer | `receive`, `reply`, `settle`, `reply_deleted`, `drain_step` |
| `CompletionWriteReturns` | `Completion::write` | The bounds are well-formed (`BoundsWellFormed`) | It returns; what it writes is not stated | `receive`, `finish` |

All eight take `Usize64`. The first seven take conditions on the copies and
on the buffer as well, their shape, a key for each copy and room for the
keys that the function stages, and a slot number below 256 for the thread
whose record they change, and state these keys, in the order of the code,
and what stays of the other threads; where `SchedulerRequeue` gives
`InvalidState` and changes no record, it takes the bound on the slot number
and the room all the same, but not a key for each copy.

**The five on the waits are premises of the registry**
([premises](../../../formal-verification.md#premises)): the target registers
those of
[`FromWaits.lean`](../../../../verification/Krepi/Statements/Ipc/FromWaits.lean),
each of which restates, over the generated definitions of this target, what
the target [`waits`](../waits/proof.md#waits) proves of its own. Each gives
the assumption of its name, by a theorem of `FromWaitsLemmas`, such as
`waitsBegin_of`. The check `premises` of the merge says that both targets
register the same proposition, and no more: not that it is true, which is the
theorem of `waits`, and not that the generated definitions of the two targets
are one, which come from one source with one set of tools and are different
constants. The scheduler has no specification in this release, so that its
three have no theorem at all. So a refinement theorem says that its entry
refines the specification if the assumptions that it takes hold.

An assumption that is false of the code would make every theorem that takes
it hold vacuously, and the gate does not show it: a proof can use the
assumption without meeting its falsehood, and the source mutants of the
entries then fail it all the same. What finds it is the review of each
assumption against the translated body and, for the five on the waits, the
theorem of the target `waits` that the premise restates.

### Composition

Ten statements are about the entries as they run one after the other, each
with the end of its write set: `Finish` and three of a whole transaction,
below, and six of the specification alone
([specification](specification.md#composition)).
All ten are proved: the four below are [obligations](#ipc) of the target, and
the six are registered in `verification/statements.json` alone.

| Statement in `Krepi.Statements.Ipc` | What it says |
| --- | --- |
| `Finish` | Of `IpcCopies::finish`, on copies and a buffer that stand for a state `s` and tables that stand for the state of the last write-back (`Written`). A write set that passed, with the fault-injection point not armed: `finish` succeeds, the values stand for `s`, and the saved context of the thread of a completed wait is what `Completion::write` gives, with the code of the outcome. One that passed, with the point armed, gives `InjectedFault`, and one that did not pass gives success: the values then stand for the state of the last write-back, and the records of the module and of the waits, the object table, the audit counters and the saved contexts are as they were, as are the capability tables, the scheduler record and the ledger outside their copies. In every case the buffer and the copies are at rest afterwards |
| `LendingKeepsBudgets` | After a transaction the class, the ceiling and the holdings of every record of the ledger, its unallocated holdings and its caps are those of before, and of each class the holdings, the unallocated one among them, add up to the cap. Of the live threads whose contexts belong to one thread, at most one can run; and a thread without a delivered call is the owner of no loan |
| `OneOutcome` | Each thread slot keeps its thread, and one of four things holds of it: its wait and its saved context stay; it begins a call or a receive, at the next generation; its call or receive ends, with the results of the outcome that the specification gives written into its saved context, or with that context as it was for a kill; or a call wakes it from its wait set. A transaction that is not done changes no wait and no context but of the calls that a receive refused. An entry that comes after the end of the wait or call that it names answers so and changes neither the state nor a saved context |
| `RevocationSettles` | For a live capability `r` that is marked for revocation: a settlement with `Revoked` of a thread that waits in a call or a receive through the subtree of `r`, at the first such entry of its wait, is done when the composer keeps it and the point is not armed; when it is done, that thread alone has left the subtree, and `r` is still marked. No entry makes another thread wait through the subtree. Once no call and no receive waits through it and `r` is still marked, a step of the revocation deletes no capability on which one waits |

**A transaction** (`transact`) is the generated function of one of the six
write entries other than `init_endpoint`, `Op`, followed by the generated
`finish`. The composer chooses whether it keeps a success of the entry and
whether the fault-injection point is armed; the transaction is done when the
entry succeeds, the composer keeps it and `finish` gives no error. Between
two transactions the values rest for a state `s` (`Rests`): they stand for
`s`, with an empty buffer and empty copies, and `s` keeps the invariant
`State.Sound` of the composed state, whose conjuncts the
[specification page](specification.md#composition) lists. Each of the three
statements takes `Rests` and `Given`, below, and gives values that rest for a
state `s'`, so that its conclusion is the premise of the next transaction and
a run of transactions is a chain of these statements. `After` says which state
`s'` is: that of the specification of the entry when the transaction is
done, and `s` when it is not, except that the calls which a receive has
refused, each in a write set of its own, have ended.

**The process of a thread** is a parameter of the statements, `own`, which
gives the process of the thread of each thread slot. The object table holds
the owner of a thread, which is the process that created it, so the
invariants that read the owner fail on states of the kernel
([premises](#premises)). The state of `ipc` does not hold the process: the
composer gives `own`, as the state of the creation component does in its
field `processOf`, and no statement compares it with the object table.
`State.Sound` asks that no two thread slots with a thread have one process
(`State.HomesDistinct`): once a process has two threads, the three statements
say nothing of any entry.

**What the composer gives** for each transaction beside `Rests` is `Given`,
by cases on the entry, each condition on the values and the state before it.
No theorem gives any of them from one transaction to the next; the last two
columns say which component is to keep it and when it is to hold. The proof of
object lifetimes, waits and sequential composition carries them by release
0.2, with the assumptions on the scheduler and what the statements leave out,
both below ([not proved](#not-proved)). Two parts of `State.Sound` and one
condition of `Given` have theorems of the creation component, each of its own
state alone; no theorem carries them to the state of `ipc`. A creation keeps
each process with one thread (`SpawnCommitThreadsPaired`,
`BootRootThreadsPaired`) and the thread pools of the two object tables in
agreement (`SpawnCommitPoolsAgree`, `BootRootPoolsAgree`), as `State.Sound`
asks of `own` and of the state. In its reachable states the usage of the
capability slots of a process is the number of its filled slots and the limit
is the size of the table (`FirstCaps.ReachableHolds`), so that a free slot
has room, as `QuotaRoom` asks.

| Entry | Condition | To be kept by | When |
| --- | --- | --- | --- |
| Each of the six | `BoundsWellFormed`, which `finish` needs | `Bounds::new`, which refines the function of its specification (`BoundsNew` of the target `context`, on its own generated types), whose result is well formed (`BoundsNewWellFormed` of that specification); no theorem gives it of the bounds that the composer passes | Once the bounds are built; no entry changes them |
| Each of the six | `DispatchOwnerLive` | The scheduler | From each dispatch on, while the owner of its budget is not released |
| Each of the six | `Times` | The clock, the boot of the ledger and the scheduler. The period is from `Ledger::new`, which refines the function of its specification (`LedgerNew` of the target `budget-ledger`, on its own generated types), whose result has it from 1 tick to below $2^{62}$ (`NewWellFormed` of that specification); no entry changes it, and of a state between two transactions `State.Sound` gives it; no theorem gives it of the ledger with which the boot begins | While the time does not decrease and stays below $2^{63}$, and no more ticks are charged than have passed |
| `call`, `receive`, `reply` | The party runs, and its process is that of its thread by `own` (`State.PartyRunsIn`) | The dispatch of the system call | When the system call enters |
| `call`, `receive` | `NoPause`, of the thread of the party | The dispatch | When the system call enters: a paused thread runs again only after its pause has ended |
| `call` | `ReceiverReady`, once the lookups of the call have succeeded | `receive`, which checks the slots; the creation component, which sets the limit of the quota; and the lifecycle component, which keeps the process live | While the receiver waits: its process has one thread, so nothing fills its table |
| `call` | `SetWaiterBound` | The dispatch, which calls `check_receiver` before `wait_set_add`, and the lifecycle component | From the registration until the wait ends, if a thread is released only after its wait has ended |
| `call` | `WaitSetsLinked` | The waits component | After each of its entries; its target proves the like of its own generated types (`WaitSetsLinked` of `waits`, from its relation and its invariants) |
| `receive` | `TransfersKept` | `call`, which checks a transfer as it queues the call | While each process has one thread, except between the mark of a revocation and the last settlement of a wait through its subtree, when no thread is to run |
| `receive` | `QuotaRoom` for every call in the queue, once the checks of the receive have passed | The creation component, which sets the limit | When the limit of the process leaves room for the slots of one delivery |
| `settle`, `reply_deleted`, `drain_step` | `RunningIsCurrent` | The scheduler | From each dispatch on |

**What keeps the parts of `Rests`.** After an entry of `ipc` that succeeds
the copies and the buffer stand for the next state of the specification in
the relations that its refinement statement names: `Call`, `Receive` and
`Reply` give `StateRepr` and `Caps.StateRepr`, `Settle`, `ReplyDeleted` and
`DrainStep` `StateRepr`, and `InitEndpoint` `EndpointsRepr` alone; `Finish`
takes the first two and gives them back at rest. Of the six followed by
`finish` the three statements give back the whole of `Rests`, `State.Sound`
among it. After a step of another component no theorem gives `StateRepr`,
`EndpointsRepr` or that the values of `ipc` are at rest, and only the
theorems of the capability entries that the target reaches give
`Caps.StateRepr` ([premises](#premises)); `State.Sound` stays after a step of
a revocation when no call and no receive waits through the subtree, by
`RevokeStepSound` of the specification. The table names what is to keep the
single parts then. The theorems in it are each of a component's own state or
generated types; none is carried to those of `ipc`. What has no theorem is
for the same proof of release 0.2.

| Part | To be kept by | Theorem, or when |
| --- | --- | --- |
| The record of an earlier generation of a slot reads as cleared, or as that of a new thread | The components that occupy and release slots, creation and lifecycle | At each release and occupation; a record holds the reference that it describes, so a release has nothing to clear |
| The pools of endpoints and of threads have at most 256 slots, the length of the records | `KernelRoot::new`, which refuses larger pools | From the boot on; no entry changes a capacity |
| The dispatch of the scheduler record is that of the state, and names its thread by the present reference | The scheduler | At each choice of a thread, and each stop of the one that runs |
| A thread that waits on a notification, on a wait set or asleep has the form of six registers and no pause | The waits component | `WaitersSettled` of `waits` |
| The scheduler record of such a thread has its present reference and is blocked | The waits component and the scheduler | From `block` until `enqueue`, or `remove` for a kill |
| The capabilities state and its object table keep their structure and their invariants | The components capabilities and objects | `ReachableWellFormed` and `ReachableHolds` of `capabilities`, `ReachableWellFormed` of `objects` |
| No thread waits in a call or a receive on an endpoint that is released | The lifecycle component, which drains the endpoint first, and the count of its capabilities | At the release |
| A thread that is released serves no delivered call | The lifecycle component, which drains the endpoints bound to it and tears down its table first | At the reap |

`Rests` says nothing of the notifications on which a thread waits, or which
its wait set registers while it waits. That they are live, by their present
references, is a premise of seven entries of the waits component. Of its own
state `waits` has theorems that it holds after the boot
(`BootNoticesCurrent`) and stays after each write entry under the invariants
of its specification (`StepNoticesCurrent`), after the occupation of a
notification slot (`OccupyKeepsNotices`) and after the release of a
notification whose waiter queue is empty, while the waiter queues are linked
(`ReleaseKeepsNotices`). That the queue is empty then is for the lifecycle
component, which drains it in the same transition, and for the count of the
capabilities of the notification.

**What is assumed.** Beside `Usize64`, the three statements of a transaction
take the [assumptions](#assumptions) `SchedulerBlock`, `SchedulerEnqueue` and
`SchedulerRequeue`, which stay assumptions: no theorem proves them. Of the
waits they take the five [premises of the registry](#assumptions), of which
`Finish` takes `CompletionWriteReturns` alone. `Finish` also takes
well-formed bounds of the EL0 window and, of `s`, the capabilities state
well-formed (`State.WellFormed`, `State.Counted`) with a well-formed object
table, which `State.Sound` gives of a state between two transactions.

Five comments of the statement modules are older than these proofs:
`Premises` says in three places that no theorem gives a premise yet, while
`ReceiverWaits`, `ReceiveHeld`, `SourcesCurrent` and `ServersLive` are now
parts of `State.Sound`, and `Assumptions` and `FromWaits` say that the step
from the premises to the assumptions is still to be shown. This page holds.

**A settlement names a thread and not a wait.** `settle(thread, outcome,
now)` takes no generation, so a late settlement ends whatever call or receive
the thread waits in when it runs: decided for a wait that has ended since, it
falls on the new wait of the same thread. For `OneOutcome` a settlement comes
too late only when the thread is not live or waits in neither. The composer
must therefore find the wait and settle it in one transition, with nothing
between that lets the thread begin another; no statement says that it does.

**What the statements leave out**, beside the conditions above:

- **Other components.** That their steps between two transactions keep the
  values at rest and, but for a step of a revocation as above, the state
  sound, change no wait in flight and put no thread into the subtree of a
  revocation; the values with which the boot begins; a change of `own`, as
  when a thread is reaped; and `init_endpoint`. Of that entry the creation
  component is to give that the endpoint is the present reference of its
  slot, which it occupies in the same write set (`EndpointHere`), and that no
  thread waits in a call or a receive on that slot (`State.EndpointUnused`).
- **Shared write sets.** A transaction here has a write set of its own. In the
  contracts four uses of the entries never have one: `init_endpoint`, with
  the occupation of the slot, the charge of the quota and the first
  capability of a new endpoint; `settle` with `Cancelled`, which a kill makes
  with the process slot and the removal from the scheduler; `drain_step`,
  with the process slot and the cursor of the destruction; and
  `reply_deleted`, with the close of a reply capability or
  with a step of a teardown. The three statements say nothing of those
  transitions, and so not that a wait in flight that ends there with
  `Cancelled` or `PeerClosed` ends once. `Finish` and the refinement
  statements of these entries take a buffer that holds items; that their
  premises hold there is not shown. That each caller of the other transitions
  begins its write set at rest, puts nothing between and ends it with
  `finish` is for the dispatch of system calls and the lifecycle component,
  whose code is not written: today the test composition alone does.
- **Budgets and order.** The time charged to a budget, and that a charge falls
  on the owner of the context that ran: no invariant relates the owner in
  the dispatch to the context of its thread. Nor the order in which the
  composer settles several events of one transition.
- **The revocation.** `RevocationSettles` covers calls and receives, not the
  waits on notifications and on wait sets. That the target is marked first,
  that every thread through the subtree is found and settled before a deletion,
  and that each deletion ends the pause of the thread that was paused at that
  capability, are for the composers, the dispatch of system calls and the
  teardown of the lifecycle component; and that a transaction other than such a
  settlement keeps `r` live and marked is not stated.
- **The results.** `OneOutcome` compares outcomes by name: the composer may
  pass equal codes for two. A saved context may refuse the write and then
  stays, and a thread slot beyond the contexts has none. How the answer of an
  entry that is not late relates to the specification is for the refinement
  statement of the entry. That an entry which comes too late changes nothing
  is said of the state that the relation reads and of the saved contexts; the
  refinement statement says it of the copies and the buffer.
- **The end of a write set.** `Finish` says nothing of copies that stand for no
  state, of the audit counters after a write-back or of the record of an
  object that is not live. A write set holds the completion of one wait, so a
  second settlement in it would replace that of the first; the contract gives
  each settlement a transaction of its own. A kill leaves no completion, so the
  premise that the copies hold none does not see an end by a kill: that a write
  set ends at most one wait is for its composer.

The module `Witnesses` proves that `State.Sound` holds on its states with
initialized endpoints and on one with a pending revocation (`sound`). On a
state with a delivered call it holds with what the composer gives `reply`,
while `State.Holds` fails (`delivered`), and on that of the revocation with
what the composer gives `settle` (`revocation`). As for the premises, this
covers the conditions on the state of the specification and not those on the
values of the code.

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

The target cuts no function. It reaches the entries of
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
`Tables::write_counts` and `Ledger::commit`; and `finish` reaches the
discards, `WriteSet::discard`, `Tables::drop_counts` and `Ledger::discard`.
It proves them on its own generated types and for every input under the
premises of their proof paths, and lists them in its `proves`, with the
functions that they reach in turn, as the capabilities and budget-ledger
targets do for the functions of the objects component that they reach, so it
depends on no theorem of those targets. Twenty-four of these functions no
root of those targets reaches, so this target alone proves them:
`Tables::write_counts` and the three checks of a reservation, with the four
functions below them; `charge_if`, `check_loan_depth` and `Ledger::commit`,
with the six below them; the three that set the changed counts of the
capability tables in the object table; and `drop_counts` and
`Ledger::discard`, with the two below it. Its proof modules import, of the
proof sides of the three components, the `*Lemmas` modules alone that neither
import generated definitions nor hold a registered theorem. It reaches as
well the functions of the waits and scheduler components that the entries
call, of which it proves only those of the module `waits` that read a wait
and its queue links, write these links and write back or drop the copies, and
of the scheduler `RunQueues::commit` and `RunQueues::discard`, which write
its copies back and drop them, and `record` of `copies.rs`, which reads the
copy of the record of the CPU ([unclosed
dependencies](#unclosed-dependencies)).

It reads and writes the object table, the capability tables and the ledger
with its records, whose invariants the `objects`, `capabilities` and
`budget-ledger` targets rely on too: they are part of the specifications
that these targets import, and no premises of the registry
([premises](../../../formal-verification.md#premises)). What the entries
[assume](#assumptions) of the functions of the waits and scheduler
components, which the target leaves unproved, stands in their statements as
a hypothesis; for the five on the waits the target takes the theorems of
`waits` as premises of the registry. The tie with the target `budget-ledger`
runs both ways and is listed apart: the two rules of the IPC component on
which `lend` and `release` rely ([premises of the
composition](../../scheduling/budget-ledger/contract.md#lending)),
that a lender has lent its context to no other thread and that the loans
downstream of a thread are withdrawn before the reap of its process, are
kept by this component, `State.LoansFollowCalls` and `State.WaitsBlock`
with the withdrawal at the end of every delivered call, while the theorems
of this target rest on the premises of that one. A Lean module can import
the generated definitions of several of these targets, but not two
declarations of one external item
([R6](../../../conventions/provable-subset.md#r6-enumeration-names-across-targets)).

Its proofs and its budget:

- The proved statements of the specification: 105 statements of invariants,
  7 properties, 22 specification tests and the six of the
  [composition](#composition), 140 in all. Those of the entries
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
  specification, and those of the refinement premises beside its statements.
- The refinement: the 552 theorems of the [obligations](#ipc) in the 82 proof
  modules of the target. Those of the objects, capabilities and budget-ledger
  components follow the proofs of the targets of these on the generated types
  of this one, among them the loops of the walks of the capability tables and
  of `WriteSet::position`, and their termination.
- The gate: the gate runs the 26 registered mutants of the target in four
  parts, each a job with its own budget
  ([shards and merge](../../../formal-verification.md#shards-and-merge)).
  The registry gives the parts 6, 7, 7 and 6 mutants of the [mutant
  table](#mutants), divided and ordered by the times of earlier runs so that
  the parts take about as long as each other. Each part extracts the target,
  builds its proofs and then runs its mutants; part 1 also prints the terms
  of the premises and concludes the target. The functions of the waits
  and scheduler components that the entries call bring their own callees,
  the deadline table and the run queues among them, into the extraction and
  the type check of the target. The budget of a part is 1.5 times the most
  seconds that the part took in three runs on the standard runner, rounded
  up to a minute, at most 1,800 s and at least 1.25 times those seconds,
  and the parts of a target have at most 7,200 s in all. The number of
  parts is the least for which no part takes more than 1,440 s: with three,
  the slowest would take about 1,600 s, by the times of the mutants. In the
  three runs, at one commit, part 1 took 1,297 s, 1,341 s and 865 s, part 2
  took 1,429 s, 1,315 s and 1,404 s, part 3 took 1,344 s, 1,331 s and 1,345
  s, and part 4 took 846 s, 1,336 s and 1,279 s, so their budgets are 1,800 s
  each. An earlier run took 1,452 s in one part of another split, which was
  not registered. The target is so at each of its limits, four parts and
  7,200 s in all: a proof or a mutant that adds much to a part calls for
  another division of the mutants, fewer of them or a second target. The lane
  `ipc` holds the modules of the statement side of the component and of its
  proofs, those of the refinement among them, with the default budget of
  2,400 s; in these runs and the earlier one it took 1,004 s to 1,445 s. The
  replay of the 345 cases of the vector file takes a few seconds on a Darwin
  host.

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

The target adds no trusted item to the boundary:

- **Cut points.** None, and no `opaque` entry: no function of the module
  reads hardware or global state, and the time and whether an endpoint is
  served are arguments. The functions that it reaches and does not prove,
  those of the waits, scheduler and context components, are unclosed,
  not trusted: a function without a proof is never trusted by a proof
  ([unclosed dependencies](#unclosed-dependencies)).
- **Models and trusted axioms.** None: no item of `models.json` or
  `tcb.json`, and no `trusted_axioms`. The witnesses and the proofs of the
  specification tests use `decide +kernel` or `rfl`, which the kernel checks,
  and the proofs use no native decision and no axiom of the Aeneas library
  that `tcb.json` would have to admit.
- **Derived methods.** The module calls no method that a `#[derive(..)]`
  defines, such as a derived `eq` of references, states or outcomes, which
  would stay unverified: it compares references field by field and
  states, kinds and outcomes with `match`. The extraction translates the
  `clone` that `#[derive(Clone)]` defines for `EntryRef`, `WriteKey` and
  `ItemQuota`, which the repeats that fill arrays of these types reach
  through their `Clone` bound; the generated repeats copy the value without
  them. The target lists the three in `derived`, and they stay unverified.
- **Unconstrained items.** None while the module keeps the
  [code shapes](#code-shapes), and the target lists none. Each library item
  below would otherwise be reached as an external declaration without a
  model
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
carries: the two constructors, `Ipc::new` and `IpcCopies::new`, which no root
reaches.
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
translated, and the refinement statements of the roots that call them take
what they need of each as an [assumption](#assumptions) about its translated
body, under conditions. The target cuts none of them.

The other functions of the module `waits` that the entries
call are the reads of a wait and of its queue links, `Waits::waiting` and
`Waits::queue`, the write of these links, `WaitCopies::set_queue`, and, at
the end of a queued call that a receive refuses, the write-back of the
copies with `WaitCopies::commit`, which drops them: those of the wait
records, of the wait sets, of the notifications and of the deadline table.
In the module `scheduler` it is `RunQueues::commit`, the write-back of its
copies at the same end. Where a composer drops its write set, `finish` calls
`WaitCopies::discard` and `RunQueues::discard` in their place. No function of
the local abstraction stands for them: this target proves them itself and
lists them in its `proves`, with the functions that they reach. It lists
`record` of `scheduler/copies.rs` there as well, the read of the copy of the
record of the CPU, which the entries reach only through the functions of the
scheduler that this target assumes: it has a theorem of its own,
`run_record_eq`. The write of the results of that call, `Completion::write`,
the target [`waits`](../waits/proof.md#waits) proves, as a root of its own;
it is among the `unclosed` of this one, with the functions of the context
component that it reaches, and `receive` and `finish` assume that it returns.

The `unclosed` of the target has 129 functions: 77 of the waits component,
which the formal target [`waits`](../waits/proof.md#cluster-and-budget)
proves on its own generated types, 46 of the scheduler, which the proof of
object lifetimes, waits and sequential composition carries by release 0.2,
and six of the context component, which the formal targets `context` and
`waits` prove, each on its own. No theorem of this target opens the body of
one: what a theorem says of such a function, as `requeue_spec` and
`wake_bound` do, it takes from the [assumption](#assumptions) on the function.
Those of the scheduler stay open obligations of the contract of their
component, and `cargo xtask formal check` names all 129
in its output
([legacy inventory and admission](../../../formal-verification.md#legacy-inventory-and-admission)):

| File below `kernel/src/` | Functions | Among them | Carried by |
| --- | ---: | --- | --- |
| `context.rs` | 6 | `Context::set_return_values`, `Context::set_return_registers`, `Context::validate` | Proved by the targets `context` and `waits`, each on its own types |
| `scheduler.rs` | 3 | `block`, `enqueue`, `requeue` | The proof of object lifetimes, waits and sequential composition, by release 0.2 |
| `scheduler/copies.rs` | 8 | The reads and writes of the copies of the scheduler | The same proof |
| `scheduler/queues.rs` | 10 | The run queues | The same proof |
| `scheduler/readiness.rs` | 15 | The steps that make a thread ready | The same proof |
| `scheduler/stops.rs` | 10 | The steps that stop a thread | The same proof |
| `waits.rs` | 6 | `begin`, `deliver`, `complete`, `source_ready` | Proved by the target `waits` on its own types |
| `waits/copies.rs` | 4 | `set_wait` | Proved by the target `waits` on its own types |
| `waits/deadlines.rs` | 4 | The deadline table | Proved by the target `waits` on its own types |
| `waits/notifications.rs` | 4 | The notifications | Proved by the target `waits` on its own types |
| `waits/queues.rs` | 14 | The waiter queues | Proved by the target `waits` on its own types |
| `waits/records.rs` | 23 | `Completion::write`, the wait records | Proved by the target `waits` on its own types |
| `waits/registrations.rs` | 22 | The wait sets | Proved by the target `waits` on its own types |

The specification of the waits component aligns its wait records with the
local abstraction, and the target `waits` proves of its own generated
definitions what this one assumes of them; the scheduler has no specification
in this release, and those of its functions that the entries call stay
unclosed until it has one.

The order of the operations of different components within a transition
is the composer's: the dispatch settles an expired wait before the
operation of the transition and the waits through a revocation in its
pending transition, and orders the events of one transition; the
lifecycle component orders the steps of the destruction of a process. The
composed layer of the specification is refined by no target of this
component. That the object table of the capabilities state agrees with that
of the budget-ledger layer on the thread pool, all that the refinement needs
of the second table, is a [premise](#premises) that no theorem gives
(`pools_agree`). The sequential composition of these by the composing
components, the dispatch, creation and lifecycle, is the proof of object
lifetimes, waits and sequential composition, by release 0.2, and the
specifications of those components align with it
([dependencies](specification.md#dependencies)).

## Mutants

The target registers 26 source mutants, 1 to 3 for each row of the entry
table and two for each of the three statements of a transaction, among them
the defects that the rules exclude: a call that closes a
cycle through a queued call (`call-walk-ignores-queued`), a badge taken from
the words (`call-badge-from-words`), a receive by a thread that is not bound
(`receive-any-thread`), a reply that an old capability completes
(`reply-ignores-generation`) and a kill that makes its thread ready
(`settle-cancelled-wakes`). The composed layer has no mutant, and `Finish`
none that names it. Each mutant is registered with its file, the text that it
finds and replaces, the part that runs it ([cluster and
budget](#cluster-and-budget)) and the theorems of which
one must fail: the refinement theorem of the function that it names and the
theorem of the function, or of its loop, whose body the edit changes
([obligations](#ipc)). In the place of the first, `withdraw-one-level`,
`discard-keeps-waits` and `discard-keeps-run-queues` name a theorem of a
transaction. The three `finish-inverts-passed-*` are one edit that
names one theorem of a transaction each, and no theorem of `finish`, so each
shows that its theorem finds the fault itself. The text that each finds occurs
once in its file.

Each edit changes the result of the function that it names on an input that
the premises admit, so none is equivalent to the source. That of
`drain-queue-first` shows only on an endpoint with a receiver and a queued
call at once, which the premises of `drain_step` admit and the invariant
`State.ReceiversWait` of the specification excludes. The table describes the
edits.

| Name | Line | Source change | Must fail |
| --- | ---: | --- | --- |
| `init-endpoint-unresolved` | 111 | `init_endpoint` binds the reference of the thread without resolving it | Refinement of `init_endpoint` |
| `init-endpoint-keeps-queue` | 111 | `init_endpoint` writes a queue whose first and last thread is the bound thread, instead of an empty one | Refinement of `init_endpoint` |
| `call-cycle-unchecked` | 112 | A walk of check 4 that reaches the caller does not refuse the call, so check 4 refuses `SelfCall` alone | Refinement of `call` |
| `call-walk-ignores-queued` | 112 | The walk follows delivered calls alone | Refinement of `call` |
| `call-badge-from-words` | 112 | The call keeps the first word in the place of the badge of the caller's capability, and the delivery gives the receiver that word | Refinement of `call` |
| `receive-any-thread` | 113 | Check 3 is skipped, so any thread with RECEIVE receives | Refinement of `receive` |
| `receive-takes-last` | 113 | The receive takes the last queued call instead of the first | Refinement of `receive` |
| `receive-loan-depth-nine` | 113 | The checks of the delivery of a queued call accept a loan that `ledger::check_loan_depth` refuses, of the depth 9, beyond `MAX_LOAN_DEPTH` = 8 | Refinement of `receive` |
| `reply-ignores-generation` | 114 | The check of the generation against the badge is skipped | Refinement of `reply` |
| `reply-keeps-capability` | 114 | The reply closes the handle 0, which names no capability, instead of the reply capability, and passes over the refusal | Refinement of `reply` |
| `reply-generation-kept` | 114 | The end of the call by a reply does not raise the caller's reply generation | Refinement of `reply` |
| `settle-cancelled-wakes` | 115 | A settlement with `Cancelled` ends the call with `Timeout`, so it makes its thread ready | Refinement of `settle` |
| `settle-revoked-no-pause` | 115 | A settlement with `Revoked` ends the call with `Cancelled`, so it records no pause | Refinement of `settle` |
| `settle-ended-again` | 115 | A settlement of a live thread without a call or a receive, such as one whose call has ended, gives `settled` instead of `none` | Refinement of `settle` |
| `reply-deleted-any-generation` | 116 | `reply_deleted` ends a delivered call whatever the generation of its reply record | Refinement of `reply_deleted` |
| `reply-deleted-timeout` | 116 | `reply_deleted` ends the call with `Timeout` instead of `PeerClosed` | Refinement of `reply_deleted` |
| `drain-queue-first` | 117 | A step settles the first queued call before the receiver | Refinement of `drain_step` |
| `drain-skips-served` | 117 | A step gives `drained` while the bound thread serves a call to the endpoint | Refinement of `drain_step` |
| `check-receiver-any-thread` | 118 | `check_receiver` accepts every live thread | Refinement of `check_receiver` |
| `has-call-receiver` | 119 | `has_call` gives true when a receiver waits, instead of when the queue holds a call | Refinement of `has_call` |
| `finish-inverts-passed-budgets` | - | `finish` discards a write set that passed and writes back one that did not | `LendingKeepsBudgets` |
| `finish-inverts-passed-outcome` | - | The same | `OneOutcome` |
| `finish-inverts-passed-revoke` | - | The same | `RevocationSettles` |
| `withdraw-one-level` | - | A withdrawal takes back one loan and leaves those downstream of it | `LendingKeepsBudgets` or the loop of `withdraw` |
| `discard-keeps-waits` | - | The discard of `transaction.rs` keeps the copies of the waits | `OneOutcome` or the discard of `transaction.rs` |
| `discard-keeps-run-queues` | - | The discard of the scheduler keeps the changed copy of the record of the CPU | `RevocationSettles` or the discard of `scheduler/copies.rs` |

Two faults of `finish` the three statements of a transaction do not see, and
`Finish` alone rejects: a discard that returns an error after a write set that
did not pass, and another error than `InjectedFault` with the point armed. A
transaction is not done in either case, and what it leaves is right. No
registered mutant makes them.

Of the source mutants that `cargo xtask formal mutants` generated from the
functions that the target proved before `finish`, with all nine operators
([source mutants and survivors](../../../formal-verification.md#source-mutants-and-survivors)),
905 in all, 896 are killed, none is untranslated, five do not build and
four survive
([`verification/mutants/ipc.json`](../../../../verification/mutants/ipc.json)).
One is of the class `equivalent`: it turns the `<` of `smaller` into `<=`,
and the two differ only for equal values, of which the function gives the
same value either way. No source mutant of the nine functions that `finish`
alone reaches, itself among them, was tried. Three are of the class
`missing-lemma`, all in the loop of `any_passes`, which walks the queue of an
endpoint until a call passes the checks of its delivery, the queue ends or it
has visited as many calls as there are threads. The proofs do not build with
any of the three, but the only declaration that failed was a theorem about
the loop that was private then and in no obligation, so the gate counts them
as survivors. It is `any_passes_loop_spec`, now in the obligation of
`ipc::receive`; the three were not run again since:

- `calls -= 1` for `calls += 1`: after the first queued call that does not
  pass, the count goes below 0, which overflows. `any_passes_spec`, a
  theorem of an obligation, does not hold of this mutant, but it takes the
  statement about the loop as given, so the failure does not count against
  it.
- `calls += 0` for `calls += 1`: the walk stops only at a call that passes
  or at the end of the queue. On a linked queue, the premise of
  `any_passes_spec`, it returns what the source returns, so that theorem
  does not tell the two apart; on a cycle of calls of which none passes, it
  does not stop.
- `calls <= threads` for `calls < threads`: the walk may visit one call
  more. A linked queue ends before that, so `any_passes_spec` does not tell
  the two apart either.

That the last two return what the source returns on a linked queue is
argued here and not proved. The property that the theorems of the
obligations lacked then is that the answer is that of the first calls along
the links, at most as many as there are threads, also where the queue is not
linked; `any_passes_loop_spec` states it where each of these is a queued call
that waits.

The five that do not build read or write past the end of an array.

A mutant is killed when an error of its build falls in a theorem of the
obligations, whatever the error
([judging the build of a mutant](../../../formal-verification.md#judging-the-build-of-a-mutant)).
For 854 of the 896 a proof fails with an error of its own, such as a goal
that it leaves open; for seven of them, all in `period_end` and `charged`
of the ledger, that error is a hypothesis that an earlier step no longer
gives. Such an error does not by itself show that the theorem is false of
the mutant: at least three of the 854 are equivalent to the source, `>=`
for `>` in `minus` of `ledger.rs` and `<=` for `<` in the two comparisons
of `borrowed_effective` of `ledger/lending.rs`, whose proofs do not fit the
changed code. The other 42 fail without such an error:

- 28 fail only because a function is gone. They replace a condition by
  `true` or by `false`, 14 conditions in all, each with the only call of a
  function, so the extraction no longer gives that function or those that it
  alone calls, and a statement or a proof that names one of them fails.
  Whether each changes a result of an entry was not checked. By reading,
  some do not under the premises, such as `false` for the check of `reaches`
  that a thread is live, since a thread that is not live has no call.
- 14 fail only because a proof uses up its heartbeats, which shows that the
  proof does not finish, not that its theorem is false; in ten of them the
  theorems that use its theorem, which is then missing, fail as well. By
  reading, twelve change a result: two shift the generation of a handle
  wrongly in `handle_of` of `ipc/transfers.rs`, two take the wrong neighbour
  in `unlink` of `capabilities/removal.rs`, and eight make `Tables::delete`
  leave one key of a deletion unstaged. The other two do not:
  - One is equivalent to the source: `encode` of `capabilities/entry.rs`
    starts from an array of ones instead of zeros, and then writes each of
    its 92 words.
  - One makes `Tables::delete` stage the key of the counts in the place of
    that of the process slot of the table. The two sides differ only for an
    entry that has both siblings, children and a live ancestor and whose
    deletion releases its object. A child counts for the same object, so a
    state in which the counts match has no such entry
    ([capabilities](../../objects-capabilities/capabilities/proof.md#mutants)).

### Specification mutations

Two changes of the specification check that the refinement theorems bind
it, by hand, until a tool makes such changes. Each strengthens the frame of
an entry where the contract fixes a write, so that the specification leaves
an item as it was that the implementation writes, and must make the
refinement theorem of its function fail; if that theorem still held, the
specification would be weaker than the implementation where the change lies.
Each also changes the one witness of the module `Composed` that states the
old value; the first makes five more false, three of the module `Witnesses`
of the specification and two of that of the statements. Each was made in a
copy of the sources, with the lemmas of the specification side that the
refinement rests on proved again of the changed specification. The lemma of
the refinement that a row names then failed, and Lean modules outside the
repository prove false of the changed specification the statement of that
lemma, the registered statement that the row names, on the assumptions that
this statement takes, and the specification test.

| Change | Outcome |
| --- | --- |
| The delivery of `State.deliver`: the receiver's `serving` is not written | `deliver_spec` fails, on which the refinement theorems of `call` and `receive` rest, and the statement of `call` is false: after a delivery the implementation records the call that the receiver serves ([Delivery](contract.md#delivery), step 4). That the statement of `receive` is false as well follows by reading alone. The specification test `LendingRejected` is false, since a second receive of the server is not refused with `ReplyPending` |
| The end of `State.endDelivered`: an end with `Timeout` keeps the caller's reply generation | `endDelivered_fwd` fails, and the statement of `settle` is false on the timeout of a delivered call, after which the implementation refuses the reply with `ReplyGone` ([Replies](contract.md#replies)); so is the specification test `RepliesRejected` |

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
   only a composer receives, but the parts of the state, as the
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
components after its checks with `components-in-one-write-set`; the fields
of a record that no slot describes with `record-from-constant`, the results
written into a saved context, an element of a slice, with
`slice-element-by-mut`, and the decisions on a pair with a `Result` in it
with `match-on-pairs`. A shape of the implementation that no case records
gets a case of its own before the code that has it merges.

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
- **The waits and scheduler components.** Of the functions of those
  components that the roots call, this target proves the reads, the queue
  links, the write-backs and the discards alone; what the refinement theorems
  need of the others is eight [assumptions](#assumptions), none of them
  proved of the generated definitions of this target. Five of them it takes
  from the target `waits`, as premises of the registry; that target proves
  beside them that `Completion::write` writes the results of a completion
  into a saved context, which no theorem here states;
  the scheduler has no specification. The specification of the waits component
  aligns its wait records with the
  [local abstraction](specification.md#local-abstraction) ([unclosed
  dependencies](#unclosed-dependencies)). That the owner that the dispatch
  names, which the charges of `block` and `requeue` use, is the owner of the
  context of its thread is the scheduler's to keep; no invariant here states
  it, and the refinement takes as a premise that this owner is live
  (`DispatchOwnerLive`).
- **The constructors and a slot occupied again.** No root reaches `Ipc::new`
  and `IpcCopies::new`, so the target proves neither. Nor does a
  theorem state that the relations of the [premises](#premises) hold once
  the slot of an endpoint or of a thread has been released and occupied
  again. Carried by the proof of object lifetimes, waits and sequential
  composition by release 0.2.
- **The composition.** The composed layer of the specification,
  `Krepi.Spec.Ipc.Composed`, is no target, and no theorem relates the code to
  it. The refinement theorems relate each entry to its specification under
  the [premises](#premises) of its statement, and no theorem shows that the
  calls of the kernel give them. The theorems of a transaction show what a run
  of transactions of this component keeps, on the conditions that the composer
  gives for each and with what they leave out
  ([composition](#composition)). The projection of each transaction to the
  steps of the budget-ledger layer is a statement of the specification, and
  that the composing components make those transactions, with the premises
  that they give, `State.PartyRuns`, `State.EndpointUnused` and
  `State.OwnersDistinct`, that the object tables of the capabilities state
  and of the budget-ledger layer agree on the thread pool, and that the
  capabilities of every state that the kernel reaches are those of a
  reachable state of the composed layer of the capabilities component, the
  premise of two parts of `WritesWithinKeys`, is the proof of sequential
  composition ([unclosed dependencies](#unclosed-dependencies)).
  `State.PartyRuns`, `State.OwnersDistinct` and the conjuncts of
  `State.ReceiversWait` and `State.RepliesHeld` that read the owner, that a
  receiver waits through an entry of the table of its owner and that the
  current reply capability of a delivered call lies in the table of the owner
  of its server, hold only under the reading of the owner of a thread slot as
  the process of the thread itself, which departs from the objects and
  creation contracts ([invariants](specification.md#invariants)): the proof
  of object lifetimes, waits and sequential composition, by release 0.2, is
  to align it, and the statements of the specification that read it change
  with it. Those
  of the composition take the process of each thread as a parameter instead.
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
- **The vectors.** The replay of the frozen vectors compares, for their 345
  cases alone, the answers of the specification with those that the host
  tests record of the code. It says nothing of another input, and the
  composition of the entries in these tests is that of their bench, in
  `kernel/src/ipc/tests.rs`, not that of the composers of the kernel.
- **Write sets and faults.** The number of items of each write set, within
  $W$, and the fault-injection points of test builds are the host tests of
  the contract. The specification states the items that each of its
  functions changes and that nothing outside them changes; the code stages
  more, and each refinement statement names the keys that its entry stages,
  exactly but for the neighbours of a thread in a run queue, of which it
  gives the kind and the largest number. That the buffer of a composer has
  room for them (`Room`) no theorem shows.
