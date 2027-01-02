---
specifications:
  - Krepi.Spec.Lifecycle.Basic
  - Krepi.Spec.Lifecycle.State
  - Krepi.Spec.Lifecycle.Sync
  - Krepi.Spec.Lifecycle.Checks
  - Krepi.Spec.Lifecycle.Leave
  - Krepi.Spec.Lifecycle.Destroy
  - Krepi.Spec.Lifecycle.Acknowledge
  - Krepi.Spec.Lifecycle.Reap
  - Krepi.Spec.Lifecycle.Observe
  - Krepi.Spec.Lifecycle.Tokens
  - Krepi.Spec.Lifecycle.Composed
  - Krepi.Spec.Lifecycle.Witnesses.Fixture
  - Krepi.Spec.Lifecycle.Witnesses.Operations
  - Krepi.Spec.Lifecycle.Witnesses.Destroy
  - Krepi.Spec.Lifecycle.Witnesses.Steps
---

# Lifecycle specification

The Lean specification of the `lifecycle` component, written from its
[requirements](requirements.md) and [contract](contract.md) and never from an
implementation. It is an executable model: every definition is computable and
public (`@[expose]`), none is `noncomputable` or chooses with
`Classical.choice`, and none loops: every recursion and every fold is
structural, over a list of the state or over a number that bounds it, such as
the process capacity for a descent. The modules lie below
[`verification/Krepi/Spec/Lifecycle/`](../../../../verification/Krepi/Spec/Lifecycle/)
and build on the specifications of the components whose entries this one
composes ([Dependencies](#dependencies)). The [proof path](proof.md) plans the
proof of the code against this specification, as the planned target
`lifecycle`.

This page describes the modules of the state machine: the states, the reasons,
the errors, the plans and the steps; the state, which holds the record of each
process with one copy of the fields of the components that the entries compose;
the functions of the IPC and waits components on both copies of a wait record;
the checks; phase 0 with `exit` and `fault`; the steps of a destruction with
`kill`; the acknowledgement of a plan; the reap; `init`, `is_alive`, `query`
and `watch`; the shared fields as transactions that hold a token; and the boot,
the calls and the steps of other components. The ten functions of the
[entry table](contract.md#entry-points) are stated in `Leave`, `Destroy`,
`Acknowledge`, `Reap` and `Observe`, and its two constants in `Basic`.

The invariants, the properties and the alignment are stated in
[`verification/Krepi/SpecProperties/Lifecycle/`](../../../../verification/Krepi/SpecProperties/Lifecycle/),
`Parts`, `Invariants`, `Errors`, `Properties`, `Align`, `AlignParts` and
`AlignCreation`, and the specification tests in `Stp` below
[`verification/Krepi/SpecTests/Lifecycle/`](../../../../verification/Krepi/SpecTests/Lifecycle/),
all on the statement side. Each proposition that a theorem proves is a
definition there, registered as proved in
[`verification/statements.json`](../../../../verification/statements.json), 162
in all: 121 of the invariants, 8 properties, 11 of the alignment and 22
specification tests. Its theorem below
[`verification/Krepi/Proofs/Lifecycle/`](../../../../verification/Krepi/Proofs/Lifecycle/)
has the name of the statement with a small first letter
([statements and proofs](../../../formal-verification.md#statements-and-proofs)).
The 58 witnesses that the specification is not vacuous are proved in the three
modules `Operations`, `Destroy` and `Steps` below `Witnesses`, and three more
checks stand beside the specification tests ([Witnesses](#witnesses)).
[`Krepi.SpecTests.Lifecycle.Replay`](../../../../verification/Krepi/SpecTests/Lifecycle/Replay.lean)
replays the cases of the
[vector file](../../../../verification/vectors/objects-capabilities/lifecycle.vectors)
through the specification ([vector notation](#vector-notation)).

## Widths and quantifiers

An entry that writes takes the state and its arguments and gives an
`Except Error` of the state after it with its result. A failure is one error
and nothing else: a refused call gives no state, no plan and no signal, so its
caller keeps the state from before it. The entries act on the state as on the
copies of a write set; the write-set buffer, its staging, its commit and its
discard belong to the objects component and to the code of the entries, which
ends its own transactions, or to the caller of `init`. `now` is the
time that the dispatch read on entry. The entries,
their results and what each changes:

| Entry | Lean | Result | Changes |
| --- | --- | --- | --- |
| `init` | `State.init` | The state alone | The record of the new process, the last child of its owner, and the next sibling of the former last child |
| `is_alive` | `State.isAlive` | A `Bool` | Nothing: a read entry |
| `exit` | `State.exit` | `noReturn`, or `halt` for the root | Phase 0 of the process of the caller and its death notifications: its record; the current thread, which is removed and charged; the notifications and the threads that they wake. Nothing for the root and for a process that is not alive |
| `fault` | `State.fault` | As `exit` | As `exit`, with the fault record |
| `kill` | `State.kill` | `again`, a plan, `done`, `noReturn` or `halt` | Phase 0 of an alive target with its death notifications; for a dying one what `destroy_step` changes; nothing for the root and for a dead one |
| `destroy_step` | `State.destroyStep` | As `kill`, without `halt` | One step on the process that the descent reaches: phase 0 of a child, a step of the phases 1 to 8, or the reap of a dead child |
| `acknowledge` | `State.acknowledge` | `again`, or the next zero plan | The progress in 6a; the progress and the tables in 6b; in 6c one frame with its bytes, the VM head and one page of the quota record |
| `reap` | `State.reap` | The state alone | The two slots of the process and of its thread, with every row that they have; the limits, the usage of child processes and the chain of the owner; the holdings of its thread; and the charge of a dispatch on the context of that thread |
| `query` | `State.query` | A `Status` | Nothing: a read entry |
| `watch` | `State.watch` | The state alone | One registration of an alive target; for another target the notification and the thread that the signal wakes |

The definitions of `query` and of `watch` take no time. The contract gives none
to `query` either, and gives `now` to `watch`
([Entry points](contract.md#entry-points)), for the enqueue of a thread that
its signal completes; the order in which woken threads enter the run queues is
not modelled ([Limits](#limits)), so the argument would decide nothing here.

Each entry is stated for all of its inputs at their machine widths, on every
state:

| Value | Lean type | Range |
| --- | --- | --- |
| The handles `process` and `notification` | `UInt64` | $[0, 2^{64})$: the slot is the handle modulo $2^{16}$ and the generation its quotient, also beyond the table |
| `code`, `selector`, `bits` | `UInt64` | $[0, 2^{64})$: the check of each is a check of the entry |
| `now` | `UInt64` | $[0, 2^{64})$, in ticks |
| The references `process` and `target`, and those of the caller and of its process | `ObjectRef` | Every value, also a stale or foreign one |
| The owner that `init` takes | `Owner` | A process or the kernel domain |
| The fault record | `FaultRecord` | Every value of the type, which holds the class bits and the address where the contract has them |
| Whether a fault-injection point is armed | `Bool` | Both, for the six entries with one; `init`, `is_alive`, `query` and `acknowledge` have none |
| A cursor, a slot, the number of an ASID, of a frame or of the tables in use | `Nat` | Exact |

Inside a definition arithmetic is on `Nat`, which does not wrap. The functions
are total, so "for every input the entry returns" holds of the specification by
construction. The results that the contract fixes are those on states that the
invariants describe ([Invariants](#invariants)); each statement below names the
premises that it takes, and a statement that names none holds on every state.

## Model

### Basic

[`Basic.lean`](../../../../verification/Krepi/Spec/Lifecycle/Basic.lean): the
shared values. The constants are `WATCH_SLOTS` = 4, `SCAN_BATCH` = 64 and the
largest exit code, `EXIT_CODE_MAX` = $2^{32} - 1$. A `ProcessState` is `alive`,
`dying` or `dead`, and a `Reason` `exited`, `killed` or `faulted`; that a
process no longer exists after its reap is no state. A `FaultRecord` has a
constructor for each cause, but three for `Alignment`, of a data access, of the
program counter and of the stack pointer, and one more for a saved context that
`validate` refuses; which record has the class bits and which an address
follows from the constructor (`FaultRecord.cause`, `FaultRecord.ec`,
`FaultRecord.address`), so a record of another shape than the contract gives
does not exist. A `Cause` is an exit with its code, a kill or a fault with its
record, and gives the reason, the code and the record that phase 0 writes.
`Status` holds the results of `query`, by the values of their registers.

`Error` has the 15 errors of the [error table](contract.md#errors), those of
the waits, capabilities and objects components among them; `injectedFault`, of
a fault-injection point of a test build; and `broken`, a carrier.
`Error.broken` names a component and is what an entry gives where the contract
has every step succeed and the state does not let it: a function of that
component refuses after the checks of this page have passed, or, for
`lifecycle`, a process has no thread or its chain of children does not end. It
is no error of the table. In the checks and the first transaction of a call the
code gives `InvalidState` in its place, the last case of that row of the table,
and after them, and in `fault`, `Step::Failed`; `ErrorsAsListed` states that no
entry gives `Error.broken` from a state of its premises. `Error.name` gives
the name of the contract, and
`Error.place` the place in the order of errors of the
[security model](../../../security.md#internal-choices), with 9 for a fault and
for the carrier. `both` puts two checks together, as `watch` does: when both
fail, the error of the earlier place decides, and at the same place the first.

A `Plan` is what it changes: `release`, the invalidation of an ASID; `reset`,
the write plan that zeroes the tables in use of a process; and `zero`, the zero
plan of a frame. A `Step` is a plan, `again`, `done`, `noReturn`, by which the
calling thread gets no result, or `halt`.

### State

[`State.lean`](../../../../verification/Krepi/Spec/Lifecycle/State.lean): the
state on which the entries act, with the record of a process. A `Record` holds
the fields of [States and exit reasons](contract.md#states-and-exit-reasons),
and `Progress` where a destruction stands: `devices` for phase 1, `endpoints`,
`bindings` and `notifications` with their cursor for the phases 2 to 4, `table`
with the next slot for phase 5, `asid`, `tables`, `frames` and `release` for 6a
to 6d, the first two with whether their plan has been given, and `children` for
phase 7. Phase 8 is the name of the step that finds the chain empty, which no
progress holds. `Record.new` is what `init` writes, and `Record.cleared` the
record of a slot without a process, which says Dead, so that no such slot reads
as alive.

An entry of this component composes functions of the capabilities,
budget-ledger, IPC, waits and VM components, with the objects component below
them. Their specifications are imported and not changed, and their functions
are called on their own states. The state here holds each field once;
`State.ipc`, `State.waits` and `State.vm` put the state of a component together
from it, and `State.putIpc`, `State.putWaits`, `State.putVm` and
`State.putCaps` write back what a function has changed:

| Fields | Of |
| --- | --- |
| `caps` | The [composed layer](../capabilities/specification.md#composed) of the capabilities component, with that of the objects component in it: the object table, the quota records and the capability tables |
| `ledger` | The [composed layer](../../scheduling/budget-ledger/specification.md#composed) of the budget-ledger component |
| `processes`, `homes` | This component: the record of each process slot, and the process of the thread of each thread slot |
| `endpoints`, `threads`, `dispatch` | The [IPC](../../ipc-waits/ipc/specification.md#state) component |
| `notifications`, `waiting`, `deadlines`, `bounds` | The [waits](../../ipc-waits/waits/specification.md#state) component, with the saved context of each thread |
| `config`, `pool`, `contents`, `spaces` | The [VM](../../memory/vm/specification.md#state) component |
| `asids`, `addressSpaces` | The address-space component, which has no specification: the slots of the ASID allocator, and the ASID of each process with the generation of its token |
| `staged` | The creation component: whether the staging record of a process slot holds anything |

The owner of a thread slot is the process that created the thread and not the
process of the thread, so an entry finds the thread of a process by `homes`
alone (`State.threadOf`).

Three things have a copy in two of these components. The wait record of a
thread is in `threads`, as the IPC component reads it, and in `waiting`;
[Sync](#sync) keeps the two in step. The result registers of a thread are in
both as well: those of `waiting` are the ones that its saved context holds, and
no entry here reads the others. The thread pool is in the object table and in
the table of the ledger, whose slots a creation and a reap change together
(`State.PoolsAgree`).

`asids`, `addressSpaces` and `staged` are local abstractions. The CPUs that an
address space records are not in the state; `State.loaded` reads instead
whether the executing CPU runs a thread of the process. Of the staging record
the state has one bit, since the reap clears the record and reads nothing of
it. The device grants of a process are not in the state either
([Limits](#limits)). `State.putCaps` clears besides the row of a notification
and of an endpoint whose slot a function of the capabilities component has
released (`releasedAt`).

`State.Running` and `State.Quiet` are the two premises of a call that the
dispatch guarantees ([the premises](#the-premises)).

### Sync

[`Sync.lean`](../../../../verification/Krepi/Spec/Lifecycle/Sync.lean): the
settlements, drains, cancellations and signals that the entries compose, each a
function of the IPC or of the waits component on its own state, with the write
that keeps the other copy of the wait record in step. Every wait that an entry
of this component ends, it ends by a function here.

After `ipc::settle`, `ipc::drain_step` and `ipc::reply_deleted`
(`State.settle`, `State.drainStep`, `State.replyDeleted`, by `State.afterIpc`)
the links of the calls that stay in a queue are copied first, and then
`waits::complete` ends the same wait in the record of the waits component, with
its generation and the outcome. In the other order the ended call would keep
the links of a queue that it has left. After `waits::cancel`, `waits::signal`,
`waits::drain` and `waits::unpause` (`State.cancel`, `State.signal`,
`State.drain`, `State.unpause`, by `State.afterWaits`) the projection of the
record of the one thread is written into the record of the IPC component, and
the thread that the function gives is made ready.

`State.wake` makes a thread ready only while its process is alive
(`State.schedulable`): the scheduler refuses the enqueue of a thread that it
has removed, and so does each function here, with `Error.broken`. That no state
of the premises leads there is a part of `ErrorsAsListed`.

### Checks

[`Checks.lean`](../../../../verification/Krepi/Spec/Lifecycle/Checks.lean):
what the entries check before they write. `State.lookup` is the lookup of a
handle by the capabilities component for the use of the operation, and
`State.lookupBoth` the two of `watch`. `State.resolve` resolves the reference
of a target, and `State.dying` checks besides that it is dying. `State.descend`
is the descent of [Children](contract.md#children), Phase 7: from a process
that is dying in phase 7 to its first child, as long as there is one. It gives
the process reached, and the one before it on the path, its owner. It reads at
most as many slots as the process pool has; an earlier end by that bound gives
`Error.broken`. `State.thread` is the thread of a process.

### Leave

[`Leave.lean`](../../../../verification/Krepi/Spec/Lifecycle/Leave.lean): phase
0, the death notifications, `exit` and `fault`. `State.phase0` is one
transaction: the end of the wait of the thread, by `ipc::settle` with
`Cancelled` for a call or a receive and by `waits::cancel` for every other wait
and for a pause (`State.endWait`); the removal of the thread, by the function
`block` of the IPC specification, which stands for the scheduler and charges
the dispatch of the current thread (`State.remove`); and the record
(`Record.leave`). `State.notify` then signals each registration that the
transaction took, in the order of the positions, and none whose notification is
no longer live. `State.leave` is both, and an armed fault takes the place of a
call that would succeed.

`State.killed` is the same by a kill or by the destruction of the owner, with
the step that it gives: `noReturn` when the thread is the current one, and
otherwise `again`. `State.exit` checks the code; then both `exit` and `fault`
halt for the root, make phase 0 for an alive process, and change nothing for
any other, with `noReturn` (`State.endSelf`).

### Destroy

[`Destroy.lean`](../../../../verification/Krepi/Spec/Lifecycle/Destroy.lean):
the steps of the phases 1 to 8, `destroy_step` and `kill`. `scan` finds the
first slot of a pool from a cursor on, within `SCAN_BATCH` slots, that a step
has to work on, and `scanned` gives where the progress stands when it finds
none: 64 slots on, or at the next phase when no slot is left. One definition
states each step:

| Phase | Definition | What a step does |
| --- | --- | --- |
| 1 | `State.advance` | Goes on to phase 2: a process that uses no device grant |
| 2 | `State.stepEndpoints`, `State.drainEndpoint` | One `ipc::drain_step` at the first endpoint that the process owns; once that gives `drained`, `waits::drain` until it gives none, and the release of the endpoint |
| 3 | `State.stepBindings` | One `ipc::drain_step` at the first endpoint of another process that binds the thread; the endpoint stays |
| 4 | `State.stepNotifications` | `waits::drain` until it gives none at the first notification that the process owns, and its release |
| 5 | `State.stepTable` | One step of the teardown of the table, with `ipc::reply_deleted` for each reply capability that it deletes; or, at the target of a pending revocation, one step of that revocation, with the ends of the pauses that name a capability that it removes |
| 6a | `State.stepAsid` | Gives the release plan of the ASID of the process, whose address space is loaded on no CPU |
| 6b | `State.stepTables` | Gives the plan of the reset of its lower tables |
| 6c | `State.stepFrames` | One `vm::revoke_step`, which gives the first zero plan of at most 64 frames, or completes the revocation |
| 6d | `State.stepRelease` | Frees the ASID at its generation and clears the address space |
| 8 | `State.stepDead` | Makes the process dead, once its chain of children is empty |

`State.advance` chooses among them by the progress. `State.destroyStep` checks
the target, descends, checks that no plan of the process reached is in flight,
and then, by the state of that process, makes one such step, ends an alive
child by phase 0, or reaps a dead one. `State.kill` looks up the handle and
goes by the state of the target: `halt` for the root, `State.killed` for an
alive process, `State.destroyStep` for a dying one, and `done` without a change
for a dead one.

### Acknowledge

[`Acknowledge.lean`](../../../../verification/Krepi/Spec/Lifecycle/Acknowledge.lean):
`State.acknowledge` finds the process of the plan by the same descent. The
release plan of 6a changes no field of the state, so its acknowledgement writes
the progress alone. The reset plan of 6b shows as the step `reset` of the
[VM specification](../../memory/vm/specification.md#composed), which takes the
plan as executed. A zero plan of 6c returns its frame by `vm::acknowledge`,
which gives the next zero plan or the end of the step
(`State.acknowledgeFrame`).

### Reap

[`Reap.lean`](../../../../verification/Krepi/Spec/Lifecycle/Reap.lean):
`State.release` is the reap without its checks, which phase 7 makes for a dead
child: one step `reap` of the composed layer of the objects component, with the
credit in the ordinary class, one step `reap` of that of the budget ledger, the
unlinking from the chain of the owner (`State.unlink`) and the cleared rows of
the two slots (`State.clearRows`). `State.reap` puts the lookup, the check of
the owner and that of the state before it, and the charge of the current
dispatch when that runs on the context of the thread of the owner
(`State.requeueOwner`).

The contract has the reap write no record of the IPC and waits components:
their references then name an earlier generation of the slot and read as those
of a new thread. This specification has no such reading, so it writes these
rows as those of a new thread. One value stays: a thread slot that retires
keeps its generation, so the generation of its replies stays with it.

### Observe

[`Observe.lean`](../../../../verification/Krepi/Spec/Lifecycle/Observe.lean):
the entries of a new process and of its observers. `State.init` writes
`Record.new` and links the process at the end of the chain of its owner
(`State.link`); the kernel domain has no chain. `State.isAlive` is total.
`State.query` checks the selector and looks up the handle, and gives the record
with the CPU time that the ledger holds, or the fault record. `State.watch`
checks the bits and makes the two lookups; for an alive target it joins the
bits to the registration of the same notification, or writes a new one in a
free position (`State.register`, `State.watchSlot`), and for any other target
it signals the notification.

### Tokens

[`Tokens.lean`](../../../../verification/Krepi/Spec/Lifecycle/Tokens.lean): the
three rows of [State fields](contract.md#state-fields), all under the token of
the process slot. Each entry that writes one of them is a transaction
(`State.initUnder` and its like) that takes the tokens of the process slots
that it names and gives nothing without one of them (`Tokens.hold`). A step of
a destruction takes those of every process on the path of its descent
(`State.stepSlots`, `State.killSlots`), and every other entry that of its one
process. With one CPU the executing CPU holds every token, `Tokens.executing`,
and each transaction is the entry itself. `is_alive` and `query` write nothing
and are no transactions here.

### Composed

[`Composed.lean`](../../../../verification/Krepi/Spec/Lifecycle/Composed.lean):
the boot of the root, the calls, and the steps of other components.

**The commit of a creation.** `init` is called with the first write set of
`spawn_commit` and with that of the boot of the root, after the occupation of
the
slots of the new process. Between the two the new slot has an owner and stands
in no chain, a state that no other entry sees and in which the invariants do
not hold. So the call of `init` is here the whole commit in one step
(`State.commit`): the charge of the dispatch on the context of the creator; the
occupation with the first capabilities, by `Creation.FirstCaps.spawnCommit`;
the admission of the thread to the ledger; the space of the process with its
private pages taken; its ASID, `homes` and the ready thread (`State.start`);
and `init`. `Commit` holds what the checks of the creation component have
fixed. The tables and the leaves of the image come after the commit and are
steps of other components here. `State.boot` is the same for the root.

**The first states.** `State.Booted` holds of the state after the boot of the
root, from the state before it as the entries of the boot build it
(`State.before`), for any capacities, storage, parameters of the ledger,
`Config` that `check_config` gives, page-aligned start of the pool within the
physical addresses, bounds of the EL0 window and time.

**The calls.** `Call` is a call of one of the eight entries that write, with
its arguments and without an armed fault; `State.Permits` holds the premises
that its composer guarantees; and `State.StepBy e s s'` says that a successful
call of the entry `e` leads from `s` to `s'`. A refused call changes nothing
and is no transition.

#### The steps of other components

Between two calls the other components take steps of their own: a creation of
an endpoint, a derivation, a call, a wait, a timeout, an operation on a region,
a dispatch of another thread. They are not listed, since that list is the
composition of the kernel. A step of another component is any change that meets
eight requirements, each a rule of its component or of the dispatch. The first
seven are `State.OtherStep`, which `State.otherAllowed` decides on two states;
the eighth reads the invariants of this component and is in
`State.OtherStepSound`.

| Requirement | What it asks | Used for |
| --- | --- | --- |
| 1. `State.KeepsProcesses` | The records, `homes`, the ASIDs, the address spaces, the creator of each thread, the capacities and the numbers of the pools, and the owner and the generation of every process slot and thread slot stay; no tables of a process are reset; and every list with an element for each slot of a pool keeps its length | `ReasonMatches`, `ChildrenLinked`, `OwnersAcyclic`, `RootAlive`, `ThreadsPaired`, `SpacesMatch`; `PlansSettled`, by the mark of the reset; `WellFormed`, by the lengths |
| 2. `State.LeftGetNothing` | A process that has left Alive, and a slot without a process, gets no endpoint, notification, capability, pending revocation, further descendant of a pending one or staged creation; and its VM space and its frames stay as they are | `Swept`; the measure of a destruction; `WellFormed`, for what an empty slot has staged |
| 3. `State.UnservedGetNoWait` | An endpoint whose owner or whose bound thread's process has left Alive gets no call into its queue, no receiver and no delivery | `Swept`, for the drained endpoints; the measure |
| 4. `State.BindsAlive` | A thread that an endpoint binds anew is live and its process alive; an endpoint that is new in its slot binds anew, whatever the slot still holds of an earlier one | The measure, for the endpoints of phase 3; `WellFormed`, for the pool of the reference; `Swept` |
| 5. `State.RemovedStayOut` | A removed thread, or a slot without one, is not made ready or chosen, begins no wait or pause, becomes the receiver of no endpoint, joins no queue of calls, and gets no call to serve and no context | `ThreadsRemoved`; `Swept`, for the calls served and the contexts lent |
| 6. `State.KeepsNotifications` | A notification slot without a notification is cleared, and the generation of a slot does not fall | `WellFormed`; `WatchesDistinct` |
| 7. `State.StaysQuiet` | No plan is in flight and no private page is still to be taken, before the step and after it | No statement on an invariant rests on it alone: for a process that has left Alive, the second requirement gives it. It gives `State.Quiet` to the next call of a run |
| 8. In `State.OtherStepSound` | The state after the step has the invariants of the four layers below, and one thread pool in both layers | `ThreadsPaired`; there is no statement `OtherLayersHold`, since it would repeat the requirement |

The cleared slot of the sixth and the thread pools of the eighth are parts of
the invariants that rest on them, stated of the state after the step; for these
the statement about the step of another component adds nothing to the
requirement, which that component has to meet.

Three clauses complete the first, the fourth and the fifth requirement, each
because a statement does not hold of a change that the others allow: the mark
of the reset with the lengths of the lists of spaces and of staged creations;
that an endpoint new in an empty slot counts as bound anew; and that a removed
thread becomes no receiver and joins no queue of calls. Each is a rule of its
component. The reset of the tables is written by the acknowledgement of 6b
alone, and no entry changes the length of a list. A new endpoint is written by
`init_endpoint` of the IPC component, whose composer checks that the
process of the thread is alive
([endpoints](../creation/contract.md#endpoints)). And a receive or a call is an
operation of the running thread, while a removed thread does not run.

The real steps meet the requirements as follows. The witness
`otherStepsDistinguish` checks the marked ones on literal states, and shows for
each of the seven requirements changes that break it alone;
`otherLayersDistinguish` does the same for the eighth.

| Step | Of | Why it is one |
| --- | --- | --- |
| The creation of an endpoint and of a notification (marked, also with another process dying) | Creation | It writes an unoccupied slot, clears a notification before its use, and binds a thread whose process is alive; its caller runs, so its process is alive |
| A derivation, a transfer, a close and a step of a revocation (marked, also the close of a capability of a dying process) | Capabilities | They write no table of a process that has left Alive but to remove; a marked subtree gets no descendant; the release at the last capability clears the slot |
| A call into a queue, a delivery, a receive, a reply (the first two marked) | IPC | The caller runs; an endpoint that is not served refuses it with `PeerClosed` |
| A wait, a signal, a timeout, a wait set (the wait marked) | Waits | The caller runs; a completion ends a wait and begins none |
| A dispatch and a replenishment of a budget (marked, although no operation asks for the second) | Scheduler, budget ledger | They choose a ready thread, and a removed one is blocked |
| `reserve`, `commit`, `decommit`, `mprotect` and `release` with their plans | VM | The process runs, and the transition runs to its result |
| The staging of a creation | Creation | The process runs, and the commit empties its staging record |

The commit of a creation is not among them: it is the call of `init`
([Limits](#limits) says what this leaves to the composition).

### The premises

Three named premises stand beside the invariants. The first two are what the
dispatch guarantees of a call, and `State.Permits` gives them to each entry:

| Premise | What it says | Given to |
| --- | --- | --- |
| `State.Running` | The thread of the caller is the current thread and runs, its process is that of the thread, and that process is alive | `init`, for the creator; `exit`, `kill`, `reap` and `watch`, for the caller; `fault`, for the process that the fault ends |
| `State.Quiet` | No plan of a destruction is in flight, no VM head holds a cursor, and no private page that a creation charged is still to be taken | The same entries and `destroy_step`. `acknowledge` follows a plan and takes neither premise; `query` and `is_alive`, which write nothing, take neither |
| `State.PartsHold` | The invariants of the IPC and waits components hold of the state ([`Parts.lean`](../../../../verification/Krepi/SpecProperties/Lifecycle/Parts.lean)) | The eighteen statements below |

`State.PartsHold` is the conjunction of six named parts. An entry of this
component ends waits, drains endpoints and withdraws loans by functions of the
two components, and what such a function does, and whether it can fail, rests
on the invariants of its own component:

| Part | Content |
| --- | --- |
| `State.CallsHold` | The IPC view is well-formed, and twelve invariants of the IPC component hold of it for the processes of `homes`: `HomesDistinct`, `QueuesLinked`, `ReceiversWaitIn`, `CallsWait`, `WaitsBlock`, `ServingMatches`, `LoansFollowCalls`, `Acyclic`, `RepliesHeldIn`, `InFlightHeld`, `TransfersListed` and `ServersLive` |
| `State.WaitsHold` | The waits view is well-formed, and its eight invariants hold: `WaiterQueuesLinked`, `DirectQueuesLinked`, `DeadlinesLinked`, `RegistrationsLinked`, `KindsMatch`, `SourcesDistinct`, `DirectWaitsOnZero` and `PausesSettled` |
| `State.RecordsAligned` | The two copies of the wait record of each thread agree |
| `State.NoneThroughMarked` | No pending wait goes through the subtree of a pending revocation |
| `State.WaitEntriesHeld` | The capabilities through which a thread waits on a notification or on its wait set are live, in the table of its own process, and to the object that it waits on, which is there |
| `State.DispatchOwned` | The owner of the context of the present dispatch is a live thread |

Eighteen statements take it, and what they say is said under this premise:
fifteen of preservation and three properties. The last column names the parts
that a proof is expected to read. It comes from a reading of the definitions
and is no part of a statement: each takes the whole premise.

| Statements | Expected to read |
| --- | --- |
| `ExitWellFormed`, `FaultWellFormed`, `KillWellFormed`, `DestroyStepWellFormed`, `WatchWellFormed` | `WaiterQueuesLinked`, `DirectQueuesLinked` and `RegistrationsLinked`: a wait that ends leaves the queues of the notifications that it names, and none of these is a free slot, whose fields are cleared; for `kill` and `destroy_step` also `RecordsAligned`: the call that ends with a reply capability in phase 5 is in no queue of a notification that the same step releases |
| `ExitThreadsRemoved`, `FaultThreadsRemoved`, `KillThreadsRemoved`, `DestroyStepThreadsRemoved` | `RecordsAligned`, `CallsWait`, `ReceiversWaitIn` and `QueuesLinked`: the end of the one wait of the leaving thread takes it out of every queue and out of every place of a receiver, in both records |
| `ExitSwept`, `FaultSwept` | `QueuesLinked`: a queued call that ends is taken out of the queue of its own endpoint, not out of one that another destruction has drained |
| `KillSwept`, `DestroyStepSwept` | As `ExitSwept`; and `ServingMatches`, `CallsWait`, `InFlightHeld`, `ServersLive` and `LoansFollowCalls`: when `ipc::drain_step` gives `drained`, no delivered call of the endpoint is left, and once every endpoint that the thread serves is drained, it serves no call and holds no lent context |
| `WatchThreadsRemoved` | `RecordsAligned`: the signal writes the wait record of the thread that it completes into the IPC view, its links among them, so a record that did not agree there could link a removed thread into a queue of calls |
| `WatchSwept` | None that the reading finds: a signal ends one wait and begins none, and it leaves the endpoints, the calls and the tables. It takes the premise with the others of the five entries that end waits |
| `ErrorsAsListed`, for `exit`, `fault`, `kill`, `destroy_step` and `watch` | `KindsMatch`, `RecordsAligned`, the parts on the queues and `ServersLive`: every thread whose wait ends is live, a drain gives none within the thread capacity plus one calls, and none that is made ready has been removed; `DispatchOwned`: a charge finds the owner of the context. So none of these gives `Error.broken` |
| `DestructionCompletes`, its first and third clause | As `ErrorsAsListed` for `destroy_step`; and `QueuesLinked` and `ReceiversWaitIn`: each drain ends a wait on the endpoint that it drains, so the steps left fall |
| `WritesWithin`, for the same five entries | `RecordsAligned`, `KindsMatch`, the parts on the queues, `PausesSettled`, `ServingMatches`, `LoansFollowCalls`, `RepliesHeldIn`, `InFlightHeld` and `WaitEntriesHeld`: the wait that ends is one that the step may end, and every other thread keeps its record and its place |

No statement says that an entry keeps `State.PartsHold`, and it does not follow
from the invariants and the premise. Two facts stand behind that:

- **The owner of the dispatch.** `State.DispatchOwned` asks for a live thread
  and not for one whose process is alive. From a state in which the current
  thread runs on the context of the thread of a dead process, the reap of that
  process releases the thread, and the premise does not hold after it. The
  steps as they are written do not lead to such a state, by this derivation:
  phase 0 of a caller settles its delivered call, which withdraws its context
  from every thread downstream, and a dispatch that ran on that context goes
  on, charged, on the context that the current thread has then; and from phase
  0 on a thread lends nothing. The witness `leaveLedgerForms` shows the forms
  of phase 0, a context lent on to a second thread among them. This is a
  derivation with one witness and no proof.
- **The endpoints of a wait set.** That a thread that has registered an
  endpoint in its wait set is the bound thread of that endpoint is in none of
  the parts. `waits::drain` of an endpoint ends the wait of the bound thread,
  so from a state in which another thread waits on the endpoint through its
  wait set, the release of the endpoint in phase 2 leaves that wait as it is.

### Invariants

[`Invariants.lean`](../../../../verification/Krepi/SpecProperties/Lifecycle/Invariants.lean)
of the properties: twelve invariants of the state, and the statements of their
establishment and of their preservation. The definitions extend the namespace
of the specification, so that they read as fields of its state; the statements
are in `Krepi.SpecProperties.Lifecycle`. A structural invariant states the
shape of the values that the entries write; a functional invariant states what
the state means. Every invariant quantifies over the slots of a pool or of a
list, so each is decidable in the specification; `State.Holds`, their
conjunction, is evaluated one invariant at a time, since the instance of the
whole is beyond the default `synthInstance.maxSize`. The **stage** of a process
(`Record.stage`) is 0 while it is alive, 1 to 5 in the phases 1 to 5, 6 to 9 in
the sub-steps 6a to 6d, 10 in phase 7 and 11 once it is dead. The column "Boot
check" says whether the kernel can check the invariant at boot on its own
state.

| Invariant | Kind | States | Established by | Preserved by | Read by | Boot check |
| --- | --- | --- | --- | --- | --- | --- |
| `State.WellFormed` | Structural | Every list has the length of its pool, and that of the ASIDs the process capacity; each record has four positions, each free or with a shaped registration, a cursor at most the capacity of its pool, or in phase 5 a slot of its table, and links that name process slots; a slot without a process holds the cleared record and nothing staged, and one without a notification the cleared fields; and an endpoint binds a reference of the thread pool | The boot, `BootWellFormed` | Every entry: a registration is written with a live notification and bits that are not 0, a scan ends at the capacity, and a reap and a release clear their slots | Every statement that follows a slot by its number; the drain of an endpoint, which fails for a bound reference of another pool alone | Yes |
| `State.ReasonMatches` | Functional | An alive process has no reason, the code 0, no fault record and no progress; one that has left Alive has a reason and no registration; the code is 0 but for an exit; only a fault has a record; and exactly a dying process has a progress | The boot, whose root is alive | Phase 0, which writes the fields of the cause and takes the registrations in one write set; `watch`, which registers with an alive process alone; the step that makes a process dead, which empties the progress | `query`; the refusals of `reap` and `destroy_step` | Yes |
| `State.WatchesDistinct` | Functional | No two registrations with one target have the same reference, and the generation of each is at most that of its notification slot now | The boot, without a registration | `watch`, which joins the bits to a registration of the same reference before it takes a free position; the generations, which do not fall | Phase 0, which signals each registered notification once | Yes |
| `State.ChildrenLinked` | Functional | The chain of the children of every process, in both directions, holds exactly the processes that it owns, dying and dead ones among them; a process of the kernel domain has no sibling. The order of the chain is not said here (`ChildrenInOrder`) | The boot, with one process | A creation, which links the child last; a reap, which takes one process out | The descent of phase 7; phase 8, for which an empty chain means that no child is left | Yes |
| `State.OwnersAcyclic` | Functional | From every process the walk along its owners reaches a process of the kernel domain within the process capacity, and exactly one process has the kernel domain as its owner | The boot | A creation, whose child has no child yet; a reap, whose process has none left | The descent, which then ends | Yes |
| `State.ThreadsRemoved` | Functional | The thread of a process that is not alive is blocked and not current, has no wait, no pause and no call in progress, is the receiver of no endpoint and in no queue of calls. It may still serve a call until a drain of phase 2 or 3 ends it; that it serves none is stated from 6a on, by `State.Swept` | The boot, whose one thread is that of the root | Phase 0, which ends the wait of the thread and removes it in the write set that leaves Alive | 6a, whose address space is then loaded on no CPU; `reap`, which may release the slot | Yes |
| `State.Swept` | Functional | What the phases of a destruction have passed is gone: no endpoint and no notification of a passed slot is the process's own, an endpoint of a passed slot that binds its thread is drained, and a passed slot of its table is not filled (`State.scansSwept`); from 6a on its thread serves no call and runs on no lent context, from 6d on it holds no frame and its VM head is that of a new process, and once it is dead it has no child, no usage but its page tables, no loan and no thread that it created (`State.stagesSwept`) | The boot, whose process is alive | The steps, each of which passes a slot that it has emptied; the requirements on other steps, which give a process that has left Alive nothing new | `reap`, which finds every usage but that of the page tables at 0, and no loan; the measure of a destruction | Yes |
| `State.RootAlive` | Functional | A process of the kernel domain is alive | The boot | `exit`, `fault` and `kill`, which halt before a write for the root; `destroy_step`, whose target is dying and whose descent goes to owned processes | The reap, whose owner is live; the end of a wait of the root | Yes |
| `State.SpacesMatch` | Functional | A process has an address space whose ASID is held at the generation of its token, and which no lower slot has, until 6d is over, and none afterwards; a slot without a process has none; and every ASID that is held is that of one of these address spaces | The boot | A creation, which takes a free ASID; 6d, which frees the ASID and clears the address space together | 6a and 6d, which find the ASID held | Yes |
| `State.PlansSettled` | Functional | The tables of a process are reset exactly from the stage of 6c on; and for a process that has left Alive no page is still to be taken, and the VM head holds a cursor in 6c alone | The boot | The steps and `acknowledge`, each of which changes the progress, the reset and the cursor of its own sub-step together; phase 0, which begins with no plan in flight | `acknowledge`: the reset asks for tables that are not reset, the return of a frame for the cursor of a revocation | Yes |
| `State.ThreadsPaired` | Functional | Every thread is that of one live process, which has the same owner, and its creator is the thread of that owner; every process has a thread; and the object table and the ledger hold one thread pool (`State.PoolsAgree`) | The boot | A creation, which occupies a process slot and a thread slot with one owner; a reap, which releases the two in both layers | Every entry that looks for the thread of a process | Yes |
| `State.LayersHold` | Functional | The invariants of the layer of the first capabilities, of the composed layers of the objects component and of the budget ledger, and of the VM component hold; the root is booted and admitted; and no process has a control usage of child processes | The boot | The entries, which take only steps of these layers | The release of a process; the credits of a teardown; the revocation of the frames | Yes |

What the invariants leave unsaid: that a registered notification is live, since
it may be released first; that the owner of a process is alive, since a dying
owner ends its children in phase 7; that a slot that a phase has passed is
free, since another process may occupy it; and that no capability to a dead or
reaped process is left, since its lookup fails.

The statements:

| Transition | Statements | Premises |
| --- | --- | --- |
| The boot of the root | `Boot<Invariant>`, 12; `BootPartsHold`, 1 | `State.Booted` |
| Each of the eight entries that write | `<Entry><Invariant>`, 96: `Init`, `Exit`, `Fault`, `Kill`, `DestroyStep`, `Acknowledge`, `Reap` and `Watch` with each invariant | `State.Holds` and `State.StepBy`, the premise of the composer with it; fifteen of them `State.PartsHold` as well ([the premises](#the-premises)) |
| A step of another component | `Other<Invariant>`, 11, all but `LayersHold` | `State.Holds` and `State.OtherStepSound` |
| Every reachable state | `ReachableHolds`, 1 | `State.Reachable`; the conclusion is `State.Holds` |

**The reachable states.** `State.Reachable` is conditional. It holds of the
state after the boot, and of the state after a call of an entry or after a step
of another component from a reachable state that satisfies `State.PartsHold`.
So `ReachableHolds` speaks of the states that a run reaches while the premise
holds, and says of no run that it does. `BootPartsHold` gives the premise for
the first state of every run.

**Outside the reachable states.** A statement of preservation takes the twelve
invariants and its premises, and no reachability. So it holds of states that
the kernel does not reach as well, such as a state in which two processes have
a plan in flight, although no plan is in flight between two transitions. The
proof of a composition can use it between any two steps, and a host test may
build such a state.

**States that no evaluation has built.** Before any proof the statements were
evaluated on 723 states that satisfy the twelve invariants, 711 of them with
`State.PartsHold`; on 646 with pools of up to 130 endpoints and notifications;
and on some 20,000 steps of other components. The entries, the steps of other
components and changes of single fields make these states. Capability tables,
object tables and ledgers that were changed by themselves are among them, and
so are chains of three loans, wait sets with several sources, slots at their
last generation and reply capabilities in states that no entry gives them. No
statement was false. `ReachableHolds` was not evaluated, since its premise is
an inductive relation; it follows by induction from the statements on the boot,
on each entry and on the steps of other components. These classes of states
were not among them. For each, whether a statement could be false there alone:

- *A reap with no current thread, or with a current thread that is not that of
  the caller.* `State.Running` excludes both, so a statement on `reap` says
  nothing of them.
- *Several dispatches at once.* The state has one. This is a limit of the model
  ([Limits](#limits)) and no finding about several CPUs.
- *An endpoint or a notification that the kernel domain owns.* No entry creates
  one. The statements compare an owner with a process, which the kernel domain
  is not; and phase 3 drains an endpoint that binds the thread of the process,
  whoever owns it. The reading finds none.
- *Tables of up to 2^16 slots and pools beyond 130.* A slot is a natural number
  in the specification, and the one cursor of 64 bits, that of phase 5, stays
  below 2^16. The reading finds none.

One class is excluded by the premise and not by the invariants: a thread that
waits on a notification that is gone, in whose slot another one lies. No run
leaves one, since the release of a notification ends the waits on it.
`WritesWithin` would be false there: a signal finds the waiter by the slot, and
the statement allows the end of a wait on the notification that is signalled
and of no other. `State.WaitEntriesHeld` asks that the object of a wait is
there.

### Properties

[`Errors.lean`](../../../../verification/Krepi/SpecProperties/Lifecycle/Errors.lean)
and
[`Properties.lean`](../../../../verification/Krepi/SpecProperties/Lifecycle/Properties.lean)
of the properties: eight statements over all inputs. Each takes `State.Holds`,
and each names besides the premises of its calls and, where the table says so,
`State.PartsHold`. The expected values are written from the contract. Some
definitions beside them repeat calls: `signalAll` the `signal` of the waits
component with `State.afterCompletion`; `afterPlans`, `killAndSettle` and
`killsFrom` those of `acknowledge` and `kill`; `drainedBefore` and `scanWithin`
those of `State.drain`, `State.drainStep` and the `drain_step` of the IPC
component; `ReclaimInOrder` and `stepWithin` the step of the teardown of the
capabilities component; and `stepHasPoint` that of `destroy_step`.
`FirstCauseDecides` compares the kill of a dying process with `destroy_step`,
and `DeathSignalledOnce` a call with the same one without a registration.
A defect of one of these shows on both sides of a clause that uses it. Other
statements cover it, but for four things that a defect of
`State.afterCompletion`, which the signals of a death and `State.drain` share,
could change: the word of a notification that a death signals; the results of a
wait that this signal ends; the report of a wait on a wait set that
`State.drain` ends, with the registration that goes with it; and the rest of
the reply record of a thread whose wait one of the two ends. The test
`WatchesAccepted` and the witnesses `watchOk` and `armedInjects` have values of
the first three, and the
[specification](../../ipc-waits/waits/specification.md) of the waits component
covers what its `signal` and its `drain` write. Neither writes the reply
record.

| Statement | Content |
| --- | --- |
| `ErrorsAsListed` | For each of the seven entries with an error, a table of conditions in the words of the contract, in the order of its checks (`exitTable` and its like): the entry gives an error exactly when a condition of its table holds, and then that of the first. `fault` has the injected fault alone. An armed fault is the last row, for a call with a fault-injection point that would otherwise succeed. So no entry gives `Error.broken`. A successful `query` gives the values of the contract for the state, the reason, the code and the fault record, and the CPU time that the ledger holds. `exit`, `fault` and `kill` halt exactly in four cases, after their checks and without a change: the root exits, its thread faults, it kills itself, or another holder of CONTROL kills it. The clauses of `exit`, `fault`, `kill`, `destroy_step` and `watch` take `State.PartsHold` |
| `FirstCauseDecides` | An exit, a fault and a kill of an alive process other than the root leave it dying in phase 1 with the reason, the code and the record of that cause and without a registration, and what each gives. A kill of a dying process is one `destroy_step` of it. No call changes the reason, the code or the record of a process that has left Alive or makes it alive again, until its reap. A kill of a dead process, and an exit or a fault of a process that is not alive, change nothing |
| `DeathSignalledOnce` | The call by which a process leaves Alive does what it does without a registration, which signals nothing and leaves the word of every notification that stays, also of one on which its thread waited, and then signals each registration whose notification is live, once, in the order of the positions. A `watch` of a process that is not alive signals its notification once and does nothing else. No other call signals |
| `ReapAtDead` | A reap succeeds exactly when its handle passes the lookup with CONTROL, the process of the caller is the owner, and the target is dead; no capability, binding or other reference is asked. Then, as sums: the five split limits of the owner grow by those of the process, its usage of child processes falls by one, and the thread of the owner holds in each class what it held and what the reaped thread held; one process slot and one thread slot are allocated less; the chain of the owner loses that process; and a `query` that succeeded for the process before gives `StaleReference` with the same handle. For every other lookup this follows with `ErrorsAsListed`, since no capability is touched and the reference names no process any more |
| `DestructionCompletes` | Four clauses. A step for a dying target, from a state of `State.PartsHold` with no plan in flight, succeeds with its acknowledgements, at most 64, and leaves fewer steps to make (`stepsLeft`). The steps left are at most the formula of the contract ([Work bounds](contract.md#work-bounds)), with one step more for an alive process and, for each descendant, its formula and two. A kill of a process that is not the root, by a caller that is neither it nor a descendant of it, makes it dead within the steps left when nothing comes in between, provided that every state between two calls satisfies `State.PartsHold`. And while no descendant of a dying process is alive, a step of another component does not raise its steps left |
| `ChildrenInOrder` | After a creation each chain is as it was, or has at its end the new process, which the process of the chain owns; that the chain of the creator has it is `InitChildrenLinked`. Every other call leaves the order of what stays, so a chain is in the order of creation. A step of phase 7 works on the first child of the first child and so on: an alive one is killed, a dead one is reaped with the reason that it had, and one without a child in phase 7 is made dead. Every other process keeps its state |
| `ReclaimInOrder` | The stage of a process does not fall and rises by at most one in a call, that of 6a and of 6b by `acknowledge` alone; and what a step of the phases 1 to 6 gives. A frame leaves the chain of a process only by `acknowledge` in 6c, the first of the chain; the address space changes only in 6d, with no frame and usages of 0, and its ASID is then free at the same generation, with every other one as it was. A step of the phases 1 to 4 is that of the scan (`scanWithin`): it stops at the first object of its phase within 64 slots from the cursor, and without one it writes the progress alone, the cursor behind these slots or the start of the next phase. At an endpoint it makes one `ipc::drain_step`: while that gives `more`, the cursor stays there; once it gives `drained`, phase 3 moves the cursor to the next slot and phase 2 releases the endpoint. A step releases an endpoint or a notification after `waits::drain` has given none. The object is one that the process owns, no other slot of its pool is released, no lower slot of the pool holds another of the process, and the cursor then stands at the next slot (`releasedInOrder`); that nothing of another pool goes is `DestroyStepProjects`. A step of phase 5 leaves the cursor where the step of the teardown of the capabilities component leaves it, and begins 6a once that is complete |
| `WritesWithin` | What each entry may write, field by field, and what it leaves ([Check and execute](contract.md#check-and-execute)): `init` its three records, from a state in which the slot of the new process is still free (`InitMatchesCreation` has the commit as a whole); `exit`, `fault`, `kill` and `destroy_step` the fields of the phase of the process that they reach (`stepWithin`), with which waits of other threads may end in it (`mayEnd`), with `PeerClosed` in the phases 2 to 5, or no result for a saved context that `validate` refuses (`endsWithin`), with every queue as it was but for the threads whose wait has ended, and still linked (`queuesWithin`), with the wait, the wait set and the reply record of every other thread as they were but for what the end of a wait writes (`threadWithin`), and with the results, the saved context, the wait set and the reply record of its own thread as they were but for the end of its call and of the call that it serves (`ownWithin`); `acknowledge` the fields of its sub-step, the cursor of the VM head among them, and what it gives; `reap` the two slots, cleared (`slotsReaped`); `watch` the registrations of an alive target (`registered`), and of another one no field of this component. The ledger and, but for its thread at a reap, the dispatch are left to the alignment statements. The clauses of the four entries, and that of a `watch` whose target has left Alive, take `State.PartsHold` |

The process on which a step works is written apart from the descent of the
entries, as `State.workerOf`.

### Alignment statements

[`Align.lean`](../../../../verification/Krepi/SpecProperties/Lifecycle/Align.lean),
[`AlignParts.lean`](../../../../verification/Krepi/SpecProperties/Lifecycle/AlignParts.lean)
and
[`AlignCreation.lean`](../../../../verification/Krepi/SpecProperties/Lifecycle/AlignCreation.lean)
of the properties. Each statement on a layer gives the steps of that layer that
a call takes, as a list and in their order, which `kernelAfter` or
`ledgerAfter` walks from the state before to the state after; what the layer
proves of its steps then holds along the entries. None takes `State.PartsHold`.

| Statement | Content |
| --- | --- |
| `ReapProjects` | A reap is one step `reap` of the objects component, for the target and its thread, credited in the ordinary class, and the same step of the composed layer of the capabilities component |
| `DestroyStepProjects` | The steps of a `destroy_step` on the objects, by the process that it reaches: the release of the endpoint of phase 2 or of the notification of phase 4, when the step makes one; in phase 5 one for each capability of the batch, the release of its object when it is the last capability and otherwise the credit of one slot, or the credits of the capabilities that a step of a pending revocation removes; `reap` for a dead child; and none otherwise |
| `AcknowledgeProjects` | An `acknowledge` in 6c is the credit of one page, of the item that counts its frame; in 6a and 6b it is no step |
| `OthersProject` | `init` alone, `exit`, `fault`, a kill of a process that is not dying and `watch` take no step of the objects; and `init`, `watch`, `acknowledge` and a kill of a dead process or of the root none of the ledger, and leave the dispatch |
| `ReapProjectsLedger` | A reap is, on the ledger, the charge of the present dispatch when that runs on the context of the thread of the caller, and then the step `reap`; and what the dispatch is after it |
| `LeaveProjectsLedger` | A call by which a process leaves Alive takes, on the ledger, when its delivered call ends and the server of that call still runs on the context of another, the step `finish` of the withdrawal, with the charge of the current thread when that is the last from which the context is taken, and no step when it runs on none; and one charge when its thread is the current one. The dispatch ends with its thread, and otherwise continues |
| `DestroyStepProjectsLedger` | A `destroy_step` that reaches a process that is not alive takes, on the ledger: in the phases 2 and 3 the steps for the end of the delivered call that it ends; in phase 5 those for the live reply capabilities that it deletes; `reap` for a dead child; and none otherwise; and the dispatch continues, after a charge from the time of the step |
| `HomesMatchPools` | In every state of the invariants, `homes`, the object table and the ledger agree on every thread slot, each live process is that of one thread, and the threads have distinct processes in the sense of the IPC component (`HomesDistinct`); after a reap, by the entry or in phase 7, the slot of the thread holds no thread in any of the three, and every slot still agrees |
| `PartsKeepCaps` | The functions of the IPC and waits components that the entries call leave the state of the capabilities component as it was, and those of the waits component the bounds of the window too. Those of the VM component that the steps of 6b and 6c and their acknowledgements call leave the state of the objects component, but for the credit of a returned page; the take of a private page in a commit is not among them. It speaks of functions of other components alone |
| `InitMatchesCreation` | Under a relation `Abstracts` between the state here and the core state of the [creation specification](../creation/specification.md), a commit writes what `Core.start` and `Core.linkChild` write, for an ASID that was free; its capabilities are those of the transaction `spawnCommit`, its steps of the ledger the charge of a dispatch on the context of the creator and `spawn`; the new process and its thread start with nothing of an earlier one (`startsAlone`); the staging record of the creator is empty; every other thread and process keeps its rows but for the links, and the endpoints, the notifications and the content of the pages stay; the dispatch continues; and every charged page is taken. The boot of the root writes what `Core.start` writes |
| `IsAliveMatchesCreation` | For a core state that abstracts the state (`Abstracts`) and has its object table, `is_alive` gives what `Core.isAlive` gives, and whether the creation finds the process of a thread alive is whether the scheduler has not removed that thread here |

### Specification tests

[`Stp.lean`](../../../../verification/Krepi/SpecTests/Lifecycle/Stp.lean)
states, for each of the eleven requirements LIFE-R01 to LIFE-R11, what the
specification must accept, with the result, and what it must reject, with the
errors: twenty-two propositions on concrete values, each of which a theorem of
`Krepi.Proofs.Lifecycle.Stp` proves. Each instantiates the criterion of
its requirement or a rule of its text, which its docstring names. The states
are those of the witnesses and those of
[`Builder.lean`](../../../../verification/Krepi/SpecTests/Lifecycle/Builder.lean),
which runs entries of this and of other components from the state before the
boot. For the runs that `every` of `Stp` lists, a guard checks at every step the
premises before it and the invariants with `State.PartsHold` after it
(`Machine.sound`). The expected values are literals written from the
requirements and the contract. An error carries no state, by
the type of the entries; the tests say all the same that a refused call leaves
every field.

| Test | Requirement | Input and result |
| --- | --- | --- |
| `CausesAccepted` | LIFE-R01 | P leaves Alive by `exit(3)`, by a data translation fault or by a kill, and after each another exit, another fault and a kill find it dying: the query gives the reason 1 with the code 3, 3 with the record, or 2, before and after the kill to its result. A child that the destruction of its owner has killed keeps the reason 2 under an exit, a fault and the kill of another holder; and one that has faulted before that destruction keeps the reason 3 with its record |
| `CausesRejected` | LIFE-R01 | A fault of P, dying and dead after its `exit(7)`, leaves every field; P is not alive while it is dying, once it is dead and once it has been reaped |
| `ExitsAccepted` | LIFE-R02 | `exit` with the codes 0, 1, 2, 255 and 4294967295: the query gives the code back, the thread is blocked and does not return, and the progress is at phase 1 |
| `ExitsRejected` | LIFE-R02 | `exit(4294967296)` and `exit(18446744073709551615)` are `InvalidExitCode`, also of the root, which then does not halt |
| `FaultsAccepted` | LIFE-R03 | Each of the eleven records of the contract, and that of the alignment fault of a data access: the four results of the selector 1, and another process whose thread stays ready and whose record is as it was |
| `FaultsRejected` | LIFE-R03 | After an exit and after a kill the four results are 0; the record of a refused context has neither class bits nor an address; a fault of the root halts and leaves every field |
| `KillsAccepted` | LIFE-R04 | A kill of P ready, in a receive, in a delivered call with its context lent on, in a wait on a notification and on its wait set, in a sleep, and in a queued call between two others and before them: the thread has no wait, the context is withdrawn from both servers, the end of the delivered call has raised the generation of the replies, and the other calls stay linked. P that kills itself does not return. A second kill of the dead P succeeds and leaves every field |
| `KillsRejected` | LIFE-R04 | A handle without CONTROL is `PermissionDenied`, one of a reaped process `StaleReference`, and one of a slot that was never filled `NoCapability` |
| `DestructionAccepted` | LIFE-R05 | A process with two endpoints, two queued calls, an endpoint of another process that binds its thread, a notification with a waiter, five capabilities and 65 frames takes 21 steps after phase 0, with the progress and the plans of each, where the formula gives 43; the calls and the wait end with `PeerClosed`, P uses nothing but its page tables, its 65 frames are free, and the endpoint of the other process still names its thread. A process whose thread serves a call of the first of two endpoints of another process, while a call waits in the queue of the second, keeps the call that it serves through phase 0; phase 3 ends one call in a step, in the order of the slots, each with `PeerClosed`, and the lent context goes back with the first |
| `DestructionRejected` | LIFE-R05 | While the plans of 6a and 6b are in flight no frame is free that was not before. `destroy_step` while a plan is in flight, `acknowledge` without one, both for P alive and dead, and a step for the root are `InvalidState` |
| `ChildrenAccepted` | LIFE-R06 | A tree of depth 3 whose slots are not in the order of creation, killed from its top: the order of death is G, A, B, P, and B, which had exited, keeps Exited with its code. Killed from A: G, A, with P and B as they were |
| `ChildrenRejected` | LIFE-R06 | G, a descendant of P, kills P: the step that reaches G makes its phase 0 and gives no result, and P is dying and cannot be reaped |
| `ReapsAccepted` | LIFE-R07 | A reap with capabilities of others to the process and to its thread and an endpoint that binds the thread: the limits and the holdings of R grow, the next child has the slot at the next generation, and the old handles are `StaleReference`. A child whose owner has closed its capability goes with the destruction of the owner |
| `ReapsRejected` | LIFE-R07 | Without CONTROL `PermissionDenied`; by a holder of CONTROL that is not the owner `NotOwner`, whatever the state; of an alive and of a dying process `InvalidState`; of the root `NotOwner`; and by an owner that has closed its capability `NoCapability` |
| `QueriesAccepted` | LIFE-R08 | The four results of the selector 0 for P alive, dying and dead, with the CPU time of 10 ticks that stays while Q runs; and those of the selector 1 for a fault, and for an exit, where all four are 0 |
| `QueriesRejected` | LIFE-R08 | A selector above 1, CONTROL alone, a handle of a thread, and one of a reaped process |
| `WatchesAccepted` | LIFE-R09 | Two registrations of one notification joined, three of other observers, of which one lapses: the exit of P signals the words 3, 8 and 16 and nothing to the notification that took the slot of the lapsed one; R, waiting on its wait set, wakes; the kill signals nothing; and a late `watch` takes the word from 3 to 7. A thread that waits on the notification gets the bits once |
| `WatchesRejected` | LIFE-R09 | Bits of 0, a notification without SIGNAL, a process without OBSERVE; a fourth observer is `WatchCapacity` while the owner finds position 0; and the kill of a dead process signals nothing |
| `RootAccepted` | LIFE-R10 | The exit, the fault and the kill of the root, by itself and by another holder of CONTROL, each halt and leave every field, a registration on the root among them |
| `RootRejected` | LIFE-R10 | A kill of the root with OBSERVE alone; `destroy_step` and the reap of the root, by itself and by another holder of CONTROL; and the same fault of P ends P |
| `RefusalsAccepted` | LIFE-R11 | Calls of `reap`, `watch` and `query` that break several rules, put right one rule at a time: each gives the error of the first rule that is still broken, and the last succeeds |
| `RefusalsRejected` | LIFE-R11 | A state and a call for each error of the table, with its error and every field as it was; the two lookups of `watch` that fail at the same place; and an armed reap, which is `InjectedFault` and then succeeds |

### Witnesses

The 58 theorems of the witnesses show on concrete states that no definition is
vacuous. They are in the modules `Operations`, 34, `Destroy`, 10, and `Steps`,
14, below
[`Witnesses/`](../../../../verification/Krepi/Spec/Lifecycle/Witnesses/), on
the literal state `F` of
[`Fixture.lean`](../../../../verification/Krepi/Spec/Lifecycle/Witnesses/Fixture.lean),
after the boot of the root R and the creation of its children P and Q with two
notifications, and on states made from it. Every expected value is a literal
worked out from the contract, and the theorems are proved by evaluation.

| Group | Theorems | What they show |
| --- | --- | --- |
| Successes, 10 | `initOk`, `isAliveOk`, `exitOk`, `faultOk`, `queryOk`, `watchOk`, `killOk`, `destroyStepOk`, `acknowledgeOk`, `reapOk` | The result of each of the ten entries and the state after it; for `kill` and `destroy_step` every step of a whole destruction |
| Errors, 28 | The theorems that name an entry and an error, such as `reapNotOwner`; `<entry>BadHandle` has the four errors of the form of a handle, and `<entry>Pending` the two of the state of an entry | Each error of each entry |
| Orders, 5 | `exitErrorOrder`, `killErrorOrder`, `queryErrorOrder`, `reapErrorOrder`, `watchErrorOrder` | For pairs of consecutive checks, a call that breaks both and the error that decides ([below](#the-pairs-of-checks)) |
| The position | `watchSlots` | Which position a registration takes |
| Both answers | `notAlwaysRejecting`, `notAlwaysSucceeding` | Each entry with an error accepts a call and refuses one |
| Tokens | `recordTakesToken`, `watchesTakeToken`, `progressTakesToken` | A transaction is the entry with every token, and does not run without the token of the process that it writes |
| Fault injection | `armedInjects` | Where an armed fault takes the place of a success, and which calls have no such point |
| Premises | `premisesDistinguish`, `otherStepsDistinguish` | `State.Running` and `State.Quiet` each hold and fail; and the requirements on other steps, each on steps that meet it and on changes that do not |
| Steps below | `leaveLedgerForms`, `reapLedgerForms`, `teardownKernelForms` | The steps of the ledger when a process leaves Alive and at a reap, and those of the objects in phase 5, as literal lists |
| Built states | `pendingMoveBuilt`, `replyBranch` | What a state with a pending move is; and the deletion of a live reply capability in phase 5 |
| Reachability | `fixtureReached` | The literal states are those that the boot and the steps give |

Three more checks stand in
[`Builder.lean`](../../../../verification/Krepi/SpecTests/Lifecycle/Builder.lean)
and are not registered, since they read the invariants, which the modules of
the specification do not import. `initPremiseHolds` shows that the premise of
`init` can be met and that the state between the occupation of the slots and
`init` does not satisfy the invariants. `otherLayersDistinguish` shows for the
eighth requirement states that meet it and, for each part, one that does not.
And `partsHoldDistinguish`, a value that the module checks, shows for each of
the 26 conjuncts of `State.PartsHold` a state on which that one alone fails.

#### The pairs of checks

An entry makes its checks one after the other. With the rows of `destroy_step`
and of `acknowledge` that give `InvalidState` taken as one check, 47 pairs of
consecutive checks have an error on both sides, or, for one pair of `exit` and
one of `kill`, an error and then the halt of the root. The witnesses of the
orders and the entries of the table above cover them so:

- 28 are broken together by one call in a state that the kernel reaches, and
  the witnesses of the orders give the error of the earlier: 1 of `exit`, 5 of
  `kill`, 6 of `query`, 6 of `reap` and 10 of `watch`.
- 9 need the source of a pending move, a state that the entries of the
  capabilities component do not leave between two calls: 2 of `kill`, 1 of
  `query`, 2 of `reap` and 4 of `watch`. The witnesses build it, and
  `pendingMoveBuilt` shows what it is.
- 2 are `WrongPool` with `StaleReference` for the reference of `destroy_step`
  and of `acknowledge`, which no composer passes; `destroyStepWrongPool` and
  `acknowledgeWrongPool` have such a reference.
- 1 has the same error on both sides: both rights of `watch` missing.
- 7 cannot be broken together. A slot beyond the table has no entry, so
  `InvalidHandle` excludes `NoCapability`, for the handles of `kill`, `query`
  and `reap` and for the two of `watch`; and a reference that names no process
  has no state, so `StaleReference` excludes `InvalidState`, for `destroy_step`
  and `acknowledge`.

## Design decisions

### Readings of the contract

Where the contract leaves a rule open, or two of its rules meet, the
specification takes the reading below. None changes what the contract requires.

| Reading | Contract | Basis |
| --- | --- | --- |
| "Exactly once" of leaving Alive is at most once: a process may stay alive | [States and exit reasons](contract.md#states-and-exit-reasons) | The root does not leave Alive, and nothing ends a process that nobody ends |
| `init` is the commit of a creation as a whole, with its takes of the private pages and its ASID | States and exit reasons, Initialization; [Children](contract.md#children), The chain | Between the occupation of the slots and `init` the new process stands in no chain, and no other entry runs. `initPremiseHolds` shows the state in between |
| The process of a thread is recorded beside the owner of its slot (`homes`) | [Terms](contract.md#terms), Process and thread | The owner of a thread slot is the process that created the thread. An entry that read the owner would find the thread of a sibling |
| `scheduler::remove` is the function `block` of the IPC specification, and a removed thread is one whose process is not alive | [Kill](contract.md#kill), The thread of the target | The scheduler has no specification of its own. `State.wake` refuses such a thread, which is what the scheduler does with one that it has removed |
| The copies of a wait record change in one step, whichever component ends the wait | Kill; [Destruction](contract.md#destruction) | The code has one record of a wait. The two specifications have a copy each, and `State.RecordsAligned` says that they agree |
| A plan takes effect in the state when it is acknowledged | Destruction, Acknowledgement | A step runs with its plans in one transition, and no plan fails. The release plan of 6a changes no field of the state |
| A plan of 6c in flight is the cursor of the VM head, and one of 6a or 6b a flag of the progress | Destruction, Acknowledgement; Progress | The contract calls both a plan in flight. `State.inFlight` reads both, and the refusals of `destroy_step` and `acknowledge` rest on it |
| `kill` of a dying target is `destroy_step`, also when that reaches the process of the caller | Kill, The call; Children, The caller | `FirstCauseDecides` states it |
| One armed fault-injection point for an entry, at the first transaction of the call | [Check and execute](contract.md#check-and-execute) | A failure at any item of the first transaction discards the same copies; the later transactions of a call have no point. `armedInjects` lists the calls without one |
| The rows of the IPC and waits components of a reaped thread are written as those of a new thread | [Reaping](contract.md#reaping), The effect | The contract writes none, since a record of an earlier generation reads as that of a new thread. This state keeps no generation beside these rows |
| The process that a step works on is decided anew by each entry from its target, with no field that names it | Children, Phase 7; Destruction, Progress | The contract gives phase 7 no field of its own. No transition separates a plan from its acknowledgement, so both descents reach one process |
| `Error.broken` stands where the contract gives `InvalidState` for what no state that the kernel reaches holds, or `Failed` in `fault` and after the first write-back | [Errors](contract.md#errors), Totality | A total function must give something. `ErrorsAsListed` states that it does not appear on the states of its premises |

### Limits

What the specification does not state, or states under a premise, with who
carries it. Where a rule of the contract has no statement here, the item says
what a wrong component could do that every statement lets pass.

- **The premise after a step.** No statement says that an entry keeps
  `State.PartsHold`; `ReachableHolds` is conditional on it. `WritesWithin`
  states of the queues that `exit`, `fault`, `kill` and `destroy_step` leave
  them linked. A component that leaves another part of the premise wrong in a
  place that no statement here reads passes. The replay, and the specification
  tests for the runs that their guard lists, evaluate the premise after each
  step. That the steps of this component and of the others keep the invariants
  of the IPC and waits components is the proof of object lifetimes, waits and
  sequential composition, by release 0.2.
- **The steps of the other components.** The eight requirements are premises.
  That every transaction of the kernel is a call of an entry here or a step
  that meets them belongs to the same proof, and so do what holds when the
  steps of a destruction and those of other processes alternate, and that at
  the release of an endpoint or a notification no thread waits on it by a call
  that began in between.
- **The tokens of the ancestors.** A step of a destruction takes the token of
  every process on the path of its descent, by the row of `progress` in
  [State fields](contract.md#state-fields). No registered statement speaks of
  tokens; `recordTakesToken`, `watchesTakeToken` and `progressTakesToken` show
  for the last process of the path that a transaction does not run without its
  token. A component that takes the token of the last process alone passes.
  With one CPU the executing CPU holds every token, so nothing rests on it in
  release 0.1; the refinement and the host tests carry it, and the order of the
  CPUs that contend is a matter of the multicore release.
- **The rest of the reply record of a thread.** Its call, the generation of its
  replies and the call that it serves are stated (`threadWithin`, `ownWithin`),
  and in the phases 2 to 4 the whole record (`scanWithin`). Not stated is what
  the badge, the words, the transfer and the two slots of the record hold, and
  the links that its wait record keeps for a queue of calls or of waiters,
  after phase 0 for the thread that leaves, whatever it waited in, and after
  the deletion of a reply capability in phase 5 for the thread whose call it
  ends. A component that leaves the old values there or writes others passes.
  No entry reads them before they are written again. The thread that has left
  makes no call and no receive, and its reap clears both records. For another
  thread the next call writes the badge, the words and the transfer, the next
  receive the two slots, and the next entry into such a queue the links. The
  functions of the [IPC component](../../ipc-waits/ipc/specification.md) and of
  the [waits component](../../ipc-waits/waits/specification.md) write them, and
  the refinement carries that the code calls these.
- **The order of the wake-ups.** The threads that a call wakes become ready. In
  which order they enter the run queues, and when `scheduler::enqueue` is
  called for each, is not modelled, since the scheduler has no specification. A
  component that enqueues them in another order passes; the refinement and the
  host tests carry the order that [Determinism](contract.md#determinism) fixes.
  This is why `watch` takes no time here.
- **The CPU time of a process that queries itself.** `query` gives what the
  ledger has been charged so far. The interval of the present dispatch is not
  in it, as the contract states; the definition takes no time, so no argument
  could add it.
- **The write sets.** `WritesWithin` states which fields may change, but for the
  ledger and the dispatch: what `exit`, `fault`, `kill`, `destroy_step` and
  `reap` do to these two is in `LeaveProjectsLedger`,
  `DestroyStepProjectsLedger`, `ReapProjectsLedger` and `OthersProject`. It does
  not state the number of the items of a write set. The bounds of
  [Destruction](contract.md#destruction) and of Check and execute are the
  refinement's, and the work of a step and its bounds the host tests'.
- **Device grants.** Phase 1 is that of a process that uses no device grant:
  one step that begins phase 2. The invariant `GrantsFree` of the objects
  component, in `State.LayersHold`, says that no device-grant slot is in use.
  The drains of device grants are the device-authority rules', and their proof
  is that of device grants and interrupt routing, by release 0.2.
- **One CPU.** The state has one dispatch and no CPU record of an address
  space. "Loaded on no CPU" is that the executing CPU runs no thread of the
  process. A state with threads running on two CPUs cannot be written here, so
  nothing here is a finding about them.
- **The execution of the plans.** That the invalidation completes, that the
  tables hold no entry after the reset and that a frame is zero after its plan
  are premises of `acknowledge`. The proof of the cache and TLB primitives and
  that of contexts, user copies and the private VM, by release 0.2, carry them.
- **What a creation and the boot leave.** `InitMatchesCreation` states the ASID
  of a new process to be one that was free. That it is the lowest one, how many
  frames are free after a commit or after the boot, and what the boot does to
  the thread row of the root are not said; `fixtureReached` and the tests of
  the creation component have them as values.
- **The deletion of a live reply capability.** By the order of the phases the
  calls that a thread serves have ended before phase 5, so no reply capability
  of its table is live there. The branch is specified all the same, as the
  contract has it. The steps of the ledger for it are stated by the function of
  the branch itself, so one that does nothing passes the statements;
  `replyBranch` evaluates it on a state that is built for it.
- **A creation that fails.** `InitMatchesCreation` speaks of a commit that
  succeeds. A component that gives an error for a creation that could succeed,
  such as one that never gives an ASID twice, passes here. The
  [creation specification](../creation/specification.md) states the errors of a
  creation.
- **The record of a slot without a process.** It reads as dead, by
  `Record.cleared`. The statements name that record and not its fields, so
  another one there passes; every entry looks up the reference of a process
  before it reads the record.
- **Reads.** `WritesWithin` states what an entry writes. That an entry reads
  nothing of a process that it does not name is no statement.
- **The boundary of the core.** The operation numbers, the registers, the
  numeric values of the errors, the check of the unused registers and what the
  saved context of the caller gets belong to the ABI inventory and to the
  dispatch. The record that the fatal path writes and the halt itself belong to
  the boot component.

### Vector notation

The vector file holds the cases of
[legacy test vectors](contract.md#legacy-test-vectors): one line for each call
of a test and each value that its row asserts, with the output that it asserts,
in the order of the test. An input is the whole test up to the case, three
fields separated by single spaces, in this order:

| Field | Meaning |
| --- | --- |
| `fixture=` | One of the seven fixtures of the contract |
| `do=` | The earlier steps of the test and what the test itself writes, `-` for none, joined by `;`, run in order, their outputs dropped; the reads of a test, which change nothing, are not among them |
| `call=` | The step of the case |

**The fixtures.** The entries make them, from the boot at the time 0 on. The
page pool has 32 free frames after the boot, and the root 19 private pages.
Every child has the class and the ceiling interactive, and masks with every
right of the kind for the two slots of its own capabilities. The tables of
`abi` are those of the dispatch fixture instead: P has a capability to itself
with OBSERVE alone, C its two grants, to P and to its thread, and O none. The
amounts of a child in control, interactive and background, on which no output
depends:

| Child | Amounts |
| --- | --- |
| P | 0, 20 and 10 |
| Q, and a child that a step creates | 0, 10 and 5 |
| Q1 to Q4 of `crowd`; C and O of `abi` | 0, 5 and 2 |

The shares of a child are 16 committed pages and 2 private pages, no process
and no endpoint, and one notification where the fixture creates one for it. The
names of the processes are R, P, Q, Q1 to Q4, C and O, and those of the
notifications N of R, M of Q and M1 to M4 of Q1 to Q4.

A step is `<name>(<arguments>)`, the arguments joined by `,`, the first the
process that calls. A number is decimal, or hexadecimal after `0x`; a handle is
`<slot>@<generation>`; a reference is a name of the fixture or
`<pool>:<slot>:<generation>`; and rights are names joined by `+`, from the
lowest bit on: `observe`, `control`, `grant`, `revoke` and `create` of a
process, the first four of a thread, and `signal`, `wait`, `grant` and `revoke`
of a notification. The last argument of a step with a time is the time, in
ticks. A thread that is to call and does not run is dispatched first.

| Step | Entry, composition or write |
| --- | --- |
| `exit(P,<code>,<time>)` | `exit` |
| `fault(P,DataTranslation,<time>)` | `fault`, at the address `0x1000` |
| `kill(P,<handle>,<time>)` | `kill`, executed again until its result, with the `acknowledge` of each plan |
| `kill_first(P,<handle>,<time>)`; `kill_held(P,<handle>,<time>)` | The first execution alone; the executions up to the first plan, which the test holds |
| `acknowledge(P,<handle>)` | `acknowledge` of the plan that is held, for the target of the handle |
| `reap(P,<handle>,<time>)`; `query(P,<handle>,<selector>)`; `watch(P,<process>,<notification>,<bits>,<time>)` | The three entries |
| `spawn(P,<slot>,<slot>)` | A creation, its capabilities in two slots that follow each other |
| `create_notification(P,<handle>,<slot>)`; `derive(P,<handle>,<rights>,<slot>)`; `close(P,<handle>)`; `revoke(P,<handle>)` | The operations of the creation and capabilities components |
| `wait(P,<handle>,<deadline>,<time>)`; `signal(P,<handle>,<bits>,<time>)`; `expire(<time>)` | The operations of the waits component, and the end of the waits whose deadline has passed |
| `send(P,<handle>,<rights>,Q,<slot>)` | What a test writes: a copy of a capability of P in the table of Q |
| `pages(P,<n>)`; `fill(P,<n>,<byte>)`; `sleep(P,<deadline>,<time>)` | What a test writes: committed pages at the start of the VM window, a byte in each of them, and a sleep |
| `round()`; `rounds(<n>)` | A round of `joins-14`: a creation, a watch, a wait, the exit of the child, its kill, its reap and the two closes; and that many rounds, each compared with the first |

The output of an entry is `ok`, with the results of a `query` as
`state=<s> reason=<r> code=<c>` or `cause=<c> flags=<f> ec=<e> address=<a>`, or
`err=<error>`; `ends` for a call after which the thread does not return;
`halt`; `again`; and `plan=release`, `plan=reset` or `plan=zero`. A creation
gives its two handles, and `create_notification` and `derive` one. A wait gives
`blocks`, or its result: `ok bits=<n>`, `ok` with nothing for a report,
`timeout`, `peer-closed`, `revoked` or `refused`. `expire` gives `settled=`
with the processes of the threads whose wait has ended, or `-`.

The reads of a test, with their outputs:

| Read | Output |
| --- | --- |
| `resources()` | The usages of R by item, `child_processes=<n>` to `capability_slots=<n>`, and the free slots of the pools, the free frames and the free ASIDs, `free_processes=<n>` to `free_asids=<n>`; in the output of `round()` also `page_tables=<n>` |
| `usages(P)` | The five usages that a share limits |
| `free_frames()`, `free_asids()` | `free_frames=<n>`, `free_asids=<n>` |
| `object(<kind>,<slot>)` | `state=free`, `allocated` or `retired` with `generation=<n>`, and `owner=<name>` of an allocated one |
| `lookup(P,<handle>,<kind>,<rights>)` | `ok` with the reference, or `err=<error>` |
| `scheduled(P)` | `running`, `ready`, `blocked` or `removed` |
| `result(P)`; `context(P)` | The result that the last end of a wait of the thread wrote, or `none`; `Context::new(<entry>,<stack>)`, or `other` |
| `progress(P)`; `space(P)` | `phase=<1 to 5, 6a to 6d, 7> plan=<given or none>`; `asid=<n> segment=<n>` |
| `bytes(P,<n>)` | `bytes=<byte>,...` of the first pages of the VM window |
| `watches(P)`; `word(<notification>)` | `watches=<position>:<notification>(<bits>),...`, or `watches=-`; `word=<n>` |
| `unchanged()` | Whether the last of the earlier steps left every field as it was: `unchanged` or `changed` |

Every step of a run is checked against its premises, the invariants and
`State.PartsHold`; a line with a step that fails this gives `unsound`, and no
line of the file does. An input of another form gives `malformed`: a field that
is unknown, missing, twice or in another place; an unknown fixture, step,
process, kind or right; a wrong number of arguments; a number or a handle in
another form; a call of a process without a thread; and a read of an object
that is not live or of a slot beyond its pool.

### Vector disposition

Of the 47 vectors of [legacy test vectors](contract.md#legacy-test-vectors),
the vector file holds 30, in 210 cases, and names the 17 that have no case with
their reasons. It also holds the part of this page of ten vectors of other
pages or of none, in 34 cases, which the count of 47 leaves out: 244 cases in
all.

| Disposition | Vectors | Cases | Reason |
| --- | --- | ---: | --- |
| Replayed, 13 | `execution-lifecycle-10`; `joins-1`, `-2`, `-5`, `-10`, `-12`, `-13` and `-14`; `joins-failures-3` and `-13`; `objects-lifecycle-1`, `-4` and `-6` | 98 | Every part of the row is a line; the three lines of `joins-14` stand for its 64 rounds |
| Replayed but for the parts that the contract marks as having no case, 17 | `execution-lifecycle-1` to `-6` and `-9`; `joins-3`, `-4` and `-6`; `joins-failures-2`, `-6` and `-9`; `objects-lifecycle-2`, `-3`, `-5` and `-7` | 112 | A removed thread makes no later call; no activation, running domain, backend that fails, second object pool, count of references, record of a join or second thread of a process exists here |
| No case, 17 | `execution-lifecycle-7`, `-8` and `-11`; `joins-7`, `-8`, `-9`, `-11`, `-15` and `-16`; `joins-failures-1`, `-4`, `-5`, `-7`, `-8`, `-10`, `-11` and `-12` | 0 | An entry runs to its end, and a process ends by its own current thread; a process has one thread, and joins come in release 0.2; no operation cancels the wait of another thread; there is no registry, ticket or record of a join; deadlines are the waits component's; and the time does not decrease |
| Of other pages, 10 | `cx-18` and `cx-29`; `activations-dying-owner` and `activations-dead-owner`, which no page freezes; `abi-lifecycle-1` to `-3`; `abi-authority-1`, `-2` and `-4` | 34 | Their cases that are calls of an entry here or read its state |

The comments of the vector file name the source of each vector, its number of
cases and the parts that have none. The replay module checks one case of each
of the 40 vectors in a guard, and in one more guard that inputs of another form
are refused; the whole file is replayed through the same `replay` by the driver
of `cargo xtask formal vectors`. The contract names the module as the `replay`
of the file, so the command compares its answers with the results that the host
tests write ([host results](../../../formal-verification.md#host-results)).

### Coverage

Each error, in the order of the [error table](contract.md#errors), with the
witnesses, the specification tests and the vectors that give it; then the
rights checks; and then each field or result that an entry leaves. The
statement of every row of the first two tables is `ErrorsAsListed`. The
witnesses of the orders ([Witnesses](#witnesses)) give most of the errors again
beside their neighbours and stand in no row.

| Error | Entries | Witnesses | Tests | Vectors |
| --- | --- | --- | --- | --- |
| `InvalidExitCode` | `exit` | `exitInvalidExitCode` | `ExitsRejected`, `RefusalsRejected` | None |
| `InvalidSelector` | `query` | `queryInvalidSelector` | `QueriesRejected`, `RefusalsAccepted`, `RefusalsRejected` | None |
| `InvalidBits` | `watch` | `watchInvalidBits` | `WatchesRejected`, `RefusalsAccepted`, `RefusalsRejected` | None |
| `InvalidHandle`, `NoCapability`, `StaleHandle`, `WrongType` | `kill`, `query`, `reap`, `watch` | `killBadHandle`, `queryBadHandle`, `reapBadHandle`, `watchBadHandle` | `KillsRejected`, `ReapsAccepted`, `ReapsRejected`, `QueriesRejected`, `RefusalsAccepted`, `RefusalsRejected` | None |
| `StaleReference` | The four operations; `destroy_step`, `acknowledge` | `killStaleReference`, `queryStaleReference`, `reapStaleReference`, `watchStaleReference`; `destroyStepStaleReference`, `acknowledgeStaleReference` | `CausesAccepted`, `KillsRejected`, `ReapsAccepted`, `QueriesRejected`, `WatchesAccepted`, `RefusalsRejected` | `execution-lifecycle-5`, `joins-2`, `joins-10`, `joins-failures-2`, `objects-lifecycle-1`, `cx-29`, `abi-lifecycle-1` |
| `WrongPool` | `destroy_step`, `acknowledge` | `destroyStepWrongPool`, `acknowledgeWrongPool` | `RefusalsRejected` | None |
| `PermissionDenied` | `kill`, `query`, `reap`, `watch` | `killPermissionDenied`, `queryPermissionDenied`, `reapPermissionDenied`, `watchPermissionDenied` | `KillsRejected`, `ReapsRejected`, `QueriesRejected`, `WatchesRejected`, `RootRejected`, `RefusalsAccepted`, `RefusalsRejected` | `execution-lifecycle-6`, `joins-failures-2`, `joins-failures-3` |
| `RevocationPending`, `TransferPending` | `kill`, `query`, `reap`, `watch` | `killPending`, `queryPending`, `reapPending`, `watchPending` | `RefusalsRejected` | None |
| `NotOwner` | `reap` | `reapNotOwner` | `ReapsRejected`, `RootRejected`, `RefusalsAccepted`, `RefusalsRejected` | `joins-failures-3` |
| `InvalidState` | `reap`, `destroy_step`, `acknowledge` | `reapInvalidState`, `destroyStepInvalidState`, `acknowledgeInvalidState` | `DestructionRejected`, `ChildrenRejected`, `ReapsRejected`, `RootRejected`, `RefusalsAccepted`, `RefusalsRejected` | `joins-failures-13`, `objects-lifecycle-2` |
| `WatchCapacity` | `watch` | `watchWatchCapacity` | `WatchesRejected`, `RefusalsAccepted`, `RefusalsRejected` | `joins-failures-9` |
| `InjectedFault` of a test build | `exit`, `fault`, `kill`, `destroy_step`, `reap`, `watch` | `armedInjects` | `RefusalsRejected` | None |

| Right | Entry | Refused without it | Accepted with it alone |
| --- | --- | --- | --- |
| CONTROL on the process | `kill` | `killPermissionDenied`, `KillsRejected`, `execution-lifecycle-6` | `RootAccepted`; `joins-3`; `abi-lifecycle-3` |
| CONTROL on the process, with the caller its owner | `reap` | `reapPermissionDenied`; and `reapNotOwner` for the owner | `ReapsAccepted`, by a capability with every right |
| OBSERVE on the process | `query` | `queryPermissionDenied`, `QueriesRejected`, `joins-failures-3` | `joins-failures-3`, `abi-authority-2` |
| OBSERVE on the process | `watch` | `watchPermissionDenied`, `WatchesRejected`, `joins-failures-3` | `joins-failures-3`, `joins-failures-9` |
| SIGNAL on the notification | `watch` | `watchPermissionDenied`, `WatchesRejected`, `joins-failures-2` | `joins-failures-2` |

| Field or result | Statements | Witnesses | Tests | Vectors |
| --- | --- | --- | --- | --- |
| `state`, `reason`, `code` and `fault` of a process, and the results of `query` for them | `FirstCauseDecides`, `ErrorsAsListed`, `State.ReasonMatches` | `exitOk`, `faultOk`, `killOk`, `queryOk` | `CausesAccepted`, `ExitsAccepted`, `FaultsAccepted`, `QueriesAccepted` | `execution-lifecycle-1`, `-9`, `-10`; `joins-2`; `objects-lifecycle-2`, `-7`; `abi-lifecycle-1` |
| `cpu` | `ErrorsAsListed`, for the value that the ledger holds; `LeaveProjectsLedger`, for the last charge | `queryOk` | `QueriesAccepted` | None: the notation leaves it out |
| `watches`, with the position | `WritesWithin` (`registered`), `State.WatchesDistinct`, `FirstCauseDecides` | `watchOk`, `watchSlots` | `WatchesAccepted`, `WatchesRejected` | `joins-4`, `-12`; `joins-failures-6`, `-9` |
| The signals of a death | `DeathSignalledOnce` | `exitOk`, `watchOk` | `WatchesAccepted`, `RootAccepted` | `joins-1`, `-3`, `-5`, `-6`, `-10`, `-13`; `joins-failures-2`, `-6` |
| `progress` | `ReclaimInOrder`, `State.WellFormed` | `killOk`, `destroyStepOk`, `acknowledgeOk` | `DestructionAccepted` | `execution-lifecycle-4` |
| The four links | `ChildrenInOrder`, `State.ChildrenLinked`; `WritesWithin` for `init` | `initOk`, `reapOk` | `ChildrenAccepted` | None |
| The thread: its wait, its scheduling and its context | `State.ThreadsRemoved` and `WritesWithin` (`ownWithin`); `WritesWithin` (`threadWithin`) for the others | `exitOk`, `killOk` | `KillsAccepted`, `DestructionAccepted` | `execution-lifecycle-1`; `objects-lifecycle-3`, `-4`, `-6`; `cx-18`, `cx-29` |
| The endpoints, the notifications and the waits on them | `ReclaimInOrder`, `WritesWithin` (`endsWithin`, `queuesWithin`), `State.Swept` | `destroyStepOk` | `DestructionAccepted` | `joins-12`; `objects-lifecycle-4`, `-7` |
| The capability table | `WritesWithin`, `DestroyStepProjects`, `State.Swept` | `destroyStepOk`, `teardownKernelForms`, `replyBranch` | `DestructionAccepted` | None |
| The frames, with their bytes, the tables and the VM head | `ReclaimInOrder`, `WritesWithin`, `AcknowledgeProjects`, `State.PlansSettled` | `acknowledgeOk`, `destroyStepOk` | `DestructionAccepted`, `DestructionRejected` | `execution-lifecycle-3`, `-4`, `-5` |
| The ASID and the address space | `ReclaimInOrder`, `State.SpacesMatch` | `destroyStepOk` | `ChildrenRejected` | `execution-lifecycle-4`, `-5` |
| The limits, the usages and the holdings | `ReapAtDead`; `ReapProjects`, `ReapProjectsLedger`; `State.Swept` | `reapOk` | `ReapsAccepted` | `execution-lifecycle-1`, `-3`; `joins-14`; `objects-lifecycle-1`, `-2` |
| The slots of a reaped process and of its thread | `ReapAtDead`, `WritesWithin` (`slotsReaped`), `HomesMatchPools` | `reapOk`, `isAliveOk` | `ReapsAccepted` | `execution-lifecycle-5`, `joins-10`, `cx-29` |
| The dispatch | `ReapProjectsLedger`, `LeaveProjectsLedger`, `DestroyStepProjectsLedger`, `OthersProject` | `leaveLedgerForms`, `reapLedgerForms` | `KillsAccepted` | None |
| The step that an entry gives | `FirstCauseDecides`, `ChildrenInOrder`, `ReclaimInOrder` (`stepGives`), `WritesWithin` (`acknowledgeGives`), `ErrorsAsListed` for the halt | `killOk`, `destroyStepOk`, `acknowledgeOk` | `DestructionAccepted`, `RootAccepted` | `execution-lifecycle-4`, `-10` |
| The result of `is_alive` | `IsAliveMatchesCreation` | `isAliveOk` | `CausesRejected` | None |

## Contract correspondence

The rows of the [entry table](contract.md#entry-points) and the Lean
definitions that state them, of `Krepi.Spec.Lifecycle`:

| Entry | Lean |
| --- | --- |
| `lifecycle::WATCH_SLOTS` and `SCAN_BATCH` | The constants of the same names |
| `lifecycle::init` | `State.init` with `State.link`; its call, `State.commit` and `State.boot` |
| `lifecycle::is_alive` | `State.isAlive` with `State.alive` |
| `lifecycle::exit` | `State.exit` with `State.endSelf` and `State.leave` |
| `lifecycle::fault` with `lifecycle::FaultRecord` | `State.fault` with `State.endSelf`; `FaultRecord` |
| `lifecycle::kill` with `lifecycle::Step` | `State.kill` with `State.killed`; `Step`, `Plan` |
| `lifecycle::destroy_step` | `State.destroyStep` with `State.descend` and `State.advance` |
| `lifecycle::acknowledge` | `State.acknowledge` with `State.acknowledgeFrame` |
| `lifecycle::reap` | `State.reap` with `State.requeueOwner` and `State.release` |
| `lifecycle::query` with `lifecycle::Status` | `State.query` with `State.status`; `Status`, `Selector` |
| `lifecycle::watch` | `State.watch` with `State.register`, `State.watchSlot` and `State.signal` |

The sections of the contract:

| Contract | Lean |
| --- | --- |
| [Terms](contract.md#terms) | Process and thread: `State.homes`, `State.threadOf`; exit reason and code: `Reason`, `Cause`; step and plan: `Step`, `Plan`; working process: `State.descend`, `State.workerOf`; chain of children: the four links of `Record`; registration: `Registration`; composer: `State.Permits`; token: `Tokens` |
| [Entry points](contract.md#entry-points) | The table above; `EntryPoint`, `Call`, `State.call`. `query` and `watch` take no time ([Limits](#limits)) |
| [Extractability](contract.md#extractability) | None: it governs the module `lifecycle` of the core |
| [States and exit reasons](contract.md#states-and-exit-reasons) | `ProcessState`, `Record`, `Record.new`, `Record.leave`, `State.init`, `State.alive`; `FirstCauseDecides`, `State.ReasonMatches`, `State.ThreadsRemoved`; `InitMatchesCreation`, `IsAliveMatchesCreation` |
| [Exit](contract.md#exit) | `State.exit`, `State.phase0`, `State.remove`; `LeaveProjectsLedger` |
| [Faults](contract.md#faults) | `State.fault`, `FaultRecord` with `FaultRecord.cause`, `FaultRecord.ec` and `FaultRecord.address`. The record is made by the code of `lifecycle` from the cause that the address-space component gives, and the cases of the table are run on QEMU, but for that of the stack pointer, which is for the Raspberry Pi 5 (planned) |
| [Kill](contract.md#kill) | `State.kill`, `State.endWait`, `State.settle`, `State.cancel`; `FirstCauseDecides`, `State.ThreadsRemoved`, `LeaveProjectsLedger`. The dispatch executes the call again |
| [Destruction](contract.md#destruction) | The table of [Destroy](#destroy); `State.acknowledge`; `Progress`; `ReclaimInOrder`, `State.Swept`, `State.SpacesMatch`, `State.PlansSettled`, `DestroyStepProjects`, `DestroyStepProjectsLedger`, `AcknowledgeProjects`. Nothing new: `State.LeftGetNothing`, `State.UnservedGetNoWait`, `State.BindsAlive`. The numbers of items are not stated |
| [Children](contract.md#children) | `State.link`, `State.unlink`, `State.descend`; `ChildrenInOrder`, `State.ChildrenLinked`, `State.OwnersAcyclic` |
| [Reaping](contract.md#reaping) | `State.reap`, `State.release`, `State.clearRows`, `State.requeueOwner`; `ReapAtDead`, `ReapProjects`, `ReapProjectsLedger`, `State.ThreadsPaired`. The duties of the owner are its own |
| [Queries and CPU time](contract.md#queries-and-cpu-time) | `State.query`, `Status`, `Status.ofRecord`; the last clause of `ErrorsAsListed` |
| [Death notifications](contract.md#death-notifications) | `State.watch`, `State.register`, `State.watchSlot`, `State.freeWatch`, `both`; `State.notify`; `DeathSignalledOnce`, `State.WatchesDistinct`, `registered` of `WritesWithin` |
| [The root](contract.md#the-root) | `State.isRoot`, `Step.halt`; `State.RootAlive`; the halts of `ErrorsAsListed`. The fatal path belongs to the boot component |
| [Errors](contract.md#errors) | `Error`, `Error.name`, `Error.place`; `ErrorsAsListed`; the table below. The prototype's names have no definition |
| [Check and execute](contract.md#check-and-execute) | The checks before the write of each entry; the argument `armed`, `inject` and `injected`; `WritesWithin`. The items of a write set are not counted |
| [Work bounds](contract.md#work-bounds) | `scan`, `SCAN_BATCH`; `stepBound` and `stepsLeft` of `DestructionCompletes`; the 64 slots and the 64 acknowledgements of a step. The numbers of steps of the code are not stated |
| [Determinism](contract.md#determinism) | Every definition is a function of the state and the arguments; `ReclaimInOrder` for the order of the slots, `ChildrenInOrder` for that of the children, `DeathSignalledOnce` for that of the signals, `registered` for the position. The order of the wake-ups is not modelled |
| [State fields](contract.md#state-fields) | The table below; `Tokens.lean`; `WritesWithin` |
| [Testing obligations](contract.md#testing-obligations) | The replay of the vectors through `Krepi.SpecTests.Lifecycle.Replay`; the host tests and the QEMU tests are those of the implementation |
| [Open obligations](contract.md#open-obligations) | None is stated as closed here |
| [Legacy test vectors](contract.md#legacy-test-vectors) | The vector file, its [notation](#vector-notation) and its [disposition](#vector-disposition); `Krepi.SpecTests.Lifecycle.Builder` for the fixtures |
| [Current deviations](contract.md#current-deviations), [References](contract.md#references) | None: they compare the contract with the prototype and name its sources |

The rows of the error table, with the constructor of `Error` that each is, its
place, and the check that gives it:

| Error of the contract | `Error` | Place | Given by |
| --- | --- | ---: | --- |
| `InvalidExitCode` | `invalidExitCode` | 2 | `State.exit` |
| `InvalidSelector` | `invalidSelector` | 2 | `selector` |
| `InvalidBits` of the waits component | `invalidBits` | 2 | `State.watch` |
| `InvalidHandle`, `NoCapability`, `StaleHandle`, `WrongType` of the capabilities component | `invalidHandle`, `noCapability`, `staleHandle`, `wrongType` | 3 | `State.lookup`, `State.lookupBoth` |
| `StaleReference` of the objects component | `staleReference` | 3 | `State.lookup`, `State.lookupBoth`; `State.resolve` |
| `WrongPool` of the objects component | `wrongPool` | 3 | `State.resolve` |
| `PermissionDenied` of the capabilities component | `permissionDenied` | 4 | `State.lookup`, `State.lookupBoth` |
| `RevocationPending`, `TransferPending` of the capabilities component | `revocationPending`, `transferPending` | 6 | `State.lookup`, `State.lookupBoth` |
| `NotOwner` | `notOwner` | 6 | `State.reap` |
| `InvalidState` | `invalidState` | 6 | `State.reap`; `State.dying`, `State.destroyStep`, `State.acknowledge` |
| `WatchCapacity` | `watchCapacity` | 8 | `State.register` |
| `InjectedFault` of a test build | `injectedFault` | 9 | The argument `armed` of six entries |

The [state fields](contract.md#state-fields):

| Field of the contract | Lean | Token |
| --- | --- | --- |
| The `state`, `reason`, `code` and `fault` of each process | `Record.state`, `Record.reason`, `Record.code`, `Record.fault` | That of the process slot |
| The `watches` of each process | `Record.watches`, a list of four positions | That of the process slot |
| The `progress` of each process | `Record.progress`; for the plan of 6c in flight the cursor of its VM head | Those of the process slots on the path of the descent (`State.stepSlots`) |

## Requirement correspondence

Each requirement, with one row for each of its sentences and for each part of
its criterion: what governs it, by the invariants, the properties and the
alignment; the witnesses, the specification tests and the vectors that give an
instance; and what this specification leaves, with who carries it. A
requirement of the behaviour of the whole system is met only with what the last
column names. The carriers are these:

- **The refinement**: the proof of the code of the module `lifecycle` against
  this specification, the planned target [`lifecycle`](proof.md#lifecycle).
- **The composition**: the proof of object lifetimes, waits and sequential
  composition, by release 0.2, which composes these entries with the dispatch
  and the steps of the other components.
- **The execution of the plans**: the proof of the cache and TLB primitives and
  that of contexts, user copies and the private VM, by release 0.2.
- **The device-authority rules**: those of the devices and DMA domain, with the
  proof of device grants and interrupt routing, by release 0.2.
- **The boot proof**: that of the boot and board assembly, the kernel boot and
  initialization code and the unsafe sites, by release 0.2.
- **The host tests** and **the QEMU tests**: those of the
  [testing obligations](contract.md#testing-obligations).

A statement on `exit`, `fault`, `kill`, `destroy_step` or `watch` that takes
`State.PartsHold` governs a sentence under that premise
([the premises](#the-premises)).

### LIFE-R01

[LIFE-R01](requirements.md#life-r01), the states and the first cause:

| Sentence | Governed by | Witnesses | Tests | Vectors | Carried elsewhere |
| --- | --- | --- | --- | --- | --- |
| 1. A process is alive from its creation, leaves Alive by one of four causes, and is then dying, then dead, until its reap, after which it no longer exists | `InitMatchesCreation`; `FirstCauseDecides`; `ReclaimInOrder`, whose stage does not fall; `ReapAtDead` | `initOk`, `isAliveOk`, `exitOk`, `faultOk`, `killOk`, `reapOk` | `CausesAccepted`, `CausesRejected` | `execution-lifecycle-1`, `joins-10` | - |
| 2. Its reason is Exited with its code, Killed, or Faulted with its record | `FirstCauseDecides`, `State.ReasonMatches` | `exitOk`, `faultOk`, `killOk` | `CausesAccepted` | `execution-lifecycle-1`, `joins-3` | - |
| 3. The first cause decides it, and a later exit, fault, kill or destruction of the owner changes none of the three | `FirstCauseDecides`; `ChildrenInOrder`, for a child that the destruction of its owner reaches dead | `faultOk`, `killOk`, `fixtureReached` | `CausesAccepted`, `CausesRejected`, `ChildrenAccepted` | `execution-lifecycle-9`, `-10`; `objects-lifecycle-7` | - |
| 4. Its thread does not run again | `State.ThreadsRemoved` with its statements; `IsAliveMatchesCreation` | `exitOk`, `killOk` | `ExitsAccepted`, `KillsAccepted` | `execution-lifecycle-1`, `cx-18` | That the steps of other components do not wake or choose it is a requirement here (`State.RemovedStayOut`): the composition. That it does not run at EL0: the QEMU tests |
| 5. Criterion: for each pair of causes in both orders, the first decides, and the second changes nothing | `FirstCauseDecides` | `faultOk` | `CausesAccepted`, `CausesRejected` | `execution-lifecycle-9`, `-10` | The pairs that the tests leave out: the host tests |
| 6. Criterion: a process does not return to Alive | `FirstCauseDecides`; `ReachableHolds` with `State.ReasonMatches`, on the states that it speaks of | `isAliveOk` | `CausesRejected` | None | - |
| 7. Criterion: the frozen vectors of the order of causes | None: they are cases | None | None | `execution-lifecycle-9`, `-10`; `joins-1`, `-3`; `objects-lifecycle-2`, `-7` | - |

### LIFE-R02

[LIFE-R02](requirements.md#life-r02), the exit:

| Sentence | Governed by | Witnesses | Tests | Vectors | Carried elsewhere |
| --- | --- | --- | --- | --- | --- |
| 1. `exit` ends the caller's own process with the reason Exited and the code, a 32-bit value, which reaches every observer unchanged | `FirstCauseDecides`; `ErrorsAsListed`, for the values of a query | `exitOk`, `queryOk` | `ExitsAccepted` | `execution-lifecycle-1`, `joins-2`, `abi-lifecycle-1` | - |
| 2. The thread does not return | `FirstCauseDecides`, for what the call gives; `State.ThreadsRemoved` | `exitOk` | `ExitsAccepted` | `execution-lifecycle-1` | That the dispatch writes no result and returns another thread: the composition; at EL0 the QEMU tests |
| 3. The exit removes the thread and makes the death notifications | `State.ThreadsRemoved`, `DeathSignalledOnce`, `LeaveProjectsLedger` | `exitOk`, `leaveLedgerForms` | `ExitsAccepted`, `WatchesAccepted` | `joins-1`, `joins-10` | - |
| 4. The rest of the destruction waits for a kill | `WritesWithin`; `ReclaimInOrder`, whose stage rises by one at most in a call | `exitOk` | `ExitsAccepted` | `objects-lifecycle-2` | - |
| 5. Criterion: the codes 0, 1, 2 and 255 are read back unchanged | `FirstCauseDecides`, `ErrorsAsListed` | `queryOk` | `ExitsAccepted` | None | From EL0: the QEMU tests |
| 6. Criterion: a code beyond 32 bits is refused | `ErrorsAsListed` | `exitInvalidExitCode`, `exitErrorOrder` | `ExitsRejected` | None | - |
| 7. Criterion: the frozen vectors of exits | None: they are cases | None | None | `execution-lifecycle-1`; `objects-lifecycle-2`, `-7`; `joins-14` | - |

### LIFE-R03

[LIFE-R03](requirements.md#life-r03), user faults:

| Sentence | Governed by | Witnesses | Tests | Vectors | Carried elsewhere |
| --- | --- | --- | --- | --- | --- |
| 1. A user fault of a thread ends only its process, with the reason Faulted | `FirstCauseDecides`; `WritesWithin`, for every other process | `faultOk` | `FaultsAccepted`, `CausesAccepted` | `execution-lifecycle-1` | - |
| 2. The record holds the cause class, the exception class bits and, for the causes that have one, the address | The type `FaultRecord`; `FirstCauseDecides`; `ErrorsAsListed`, for the four results of the selector 1; `State.ReasonMatches` | `faultOk`, `queryOk` | `FaultsAccepted`, `FaultsRejected` | None | That the record is that of `ESR_EL1` and `FAR_EL1`: `classify` of the address-space component for the cause, and the function of the code that makes the record, with their tests |
| 3. The kernel is unchanged and other processes run on | `WritesWithin` | `faultOk` | `FaultsAccepted` | None | The kernel sentinel and the run at EL0: the QEMU tests |
| 4. Criterion: each of the eleven cases ends its process with the record of its row, while the sentinel is unchanged and another process runs on | `FirstCauseDecides`, `ErrorsAsListed`, for the record | None | `FaultsAccepted`, the eleven records | None | The cases themselves: the QEMU tests, and for the stack pointer the host tests and the Raspberry Pi 5 (planned); the vector entry: the boot proof |
| 5. Criterion: the frozen vectors of faults | None: they are cases | None | None | `execution-lifecycle-1`, `-10` | - |

### LIFE-R04

[LIFE-R04](requirements.md#life-r04), the kill:

| Sentence | Governed by | Witnesses | Tests | Vectors | Carried elsewhere |
| --- | --- | --- | --- | --- | --- |
| 1. A holder of CONTROL kills an alive process, which is then dying with the reason Killed | `ErrorsAsListed`, `FirstCauseDecides` | `killOk` | `KillsAccepted`, `CausesAccepted` | `joins-3`, `abi-lifecycle-3` | - |
| 2. The wait of its thread ends, and no thread observes it | `State.ThreadsRemoved`; `WritesWithin` (`ownWithin`), by which its result registers stay as they were | `killOk` | `KillsAccepted` | `objects-lifecycle-3`, `-6`; `cx-29` | - |
| 3. The loans of its context are withdrawn, and it returns whole | `LeaveProjectsLedger`; `State.LayersHold`, for the invariants of the ledger | `leaveLedgerForms` | `KillsAccepted` | None | - |
| 4. EL0 does not run in it again | `State.ThreadsRemoved` | `killOk` | `KillsAccepted` | `objects-lifecycle-6` | As sentence 4 of LIFE-R01 |
| 5. It then advances the destruction, and gives its result once the process is dead | `FirstCauseDecides`; `DestructionCompletes`, `ChildrenInOrder` | `killOk` | `KillsAccepted`, `DestructionAccepted` | `execution-lifecycle-3`, `-4` | The execution again after `Again`: the dispatch |
| 6. A kill of a dead process succeeds and changes nothing | `FirstCauseDecides` | `killOk` | `KillsAccepted`, `WatchesRejected` | None | - |
| 7. A kill without CONTROL is refused and changes nothing | `ErrorsAsListed` | `killPermissionDenied` | `KillsRejected` | `execution-lifecycle-6`, `joins-failures-3` | - |
| 8. Criterion: for each of the five states of a target, the kill stops EL0, returns the lent context whole and ends the wait with `Cancelled` | `State.ThreadsRemoved`, `LeaveProjectsLedger`. `Cancelled` is the outcome with which `State.settle` and `State.cancel` call the two components | `leaveLedgerForms` | `KillsAccepted` | `objects-lifecycle-3`, `-6` | The sentinel page: the QEMU tests. That the two components keep their own rules after the end: the composition |
| 9. Criterion: a second kill of the dead process gives the same result, and a kill without CONTROL is `PermissionDenied` | `FirstCauseDecides`, `ErrorsAsListed` | `killOk`, `killPermissionDenied` | `KillsAccepted`, `KillsRejected` | `execution-lifecycle-6` | - |
| 10. Criterion: the frozen vectors of kills | None: they are cases | None | None | `execution-lifecycle-6`, `-9`; `joins-3`; `joins-failures-3`; `objects-lifecycle-3`, `-4`, `-6` | - |

### LIFE-R05

[LIFE-R05](requirements.md#life-r05), the destruction in bounded steps:

| Sentence | Governed by | Witnesses | Tests | Vectors | Carried elsewhere |
| --- | --- | --- | --- | --- | --- |
| 1. The steps, by the kinds of what the process holds and then its children, in this order | `ReclaimInOrder`, `State.Swept` | `destroyStepOk` | `DestructionAccepted` | `execution-lifecycle-3` | The device grants, which phase 1 drains: the device-authority rules |
| 2. The invalidation of the ASID comes before the reset of the tables, and that before the return of the frames | `ReclaimInOrder`, `State.PlansSettled`, `State.SpacesMatch` | `acknowledgeOk`, `destroyStepOk` | `DestructionRejected` | `execution-lifecycle-4` | That a plan does what it says: the execution of the plans |
| 3. Each step stays within a fixed bound of work and writes | `ReclaimInOrder`, for 64 slots, one object and one `ipc::drain_step`; `DestructionCompletes`, for 64 acknowledgements | `destroyStepOk` | `DestructionAccepted` | None | The items of a write set: the refinement; the work of the code: the host tests |
| 4. Between two steps is a preemption point, at which the progress stays in the process and a later kill continues from it | `FirstCauseDecides`, by which a later kill is one step from the state as it is; `State.WellFormed`; `State.KeepsProcesses`, which other steps have to meet | `killOk` | `DestructionAccepted` | `execution-lifecycle-4` | The preemption by a timer: the QEMU tests; the steps of others in between: the composition |
| 5. The calls and the receives on its endpoints, the calls on the endpoints that its thread is bound to, and the waits on its notifications end in these steps with `PeerClosed` | `ReclaimInOrder`, for the drains of the phases 2 to 4; `State.Swept`, for the endpoints of phase 3; `WritesWithin` (`mayEnd`, `endsWithin`) | `destroyStepOk` | `DestructionAccepted` | `objects-lifecycle-4`, `-7` | That no thread waits on the object at its release: the composition |
| 6. A wait set that has registered an endpoint or a notification of it reports a removed source | `ReclaimInOrder`, whose drain is that of the waits component; `WritesWithin`, that the wait may end | `armedInjects` | None | None | The report: the waits specification, `waits::drain`, which the step makes |
| 7. Criterion: a property test finds the steps in order, every write set within its bound, and no frame back before the reset and the invalidation | `ReclaimInOrder` | `destroyStepOk` | `DestructionAccepted`, `DestructionRejected` | None | The property test: the host tests; the bound of a write set: the refinement |
| 8. Criterion: the same final state whether the kill is executed again at once or after other threads have run that change neither the tree, nor the capability, nor the caller's process | `DestructionCompletes`, for a kill without a step in between and for the steps left after one; every entry is a function of the state | `killOk` | None | None | That the final states are the same: the composition; samples: the host tests |
| 9. Criterion: the frozen vectors of destruction | None: they are cases | None | None | `execution-lifecycle-3`, `-4` | - |

### LIFE-R06

[LIFE-R06](requirements.md#life-r06), the children:

| Sentence | Governed by | Witnesses | Tests | Vectors | Carried elsewhere |
| --- | --- | --- | --- | --- | --- |
| 1. The children are destroyed after the other objects, children before their parents and siblings in the order of their creation | `ChildrenInOrder`, `ReclaimInOrder`; `State.ChildrenLinked`, `State.OwnersAcyclic` | `destroyStepOk` | `ChildrenAccepted` | None | When steps of other processes come in between: the composition |
| 2. A child that it reaches alive is killed with the reason Killed, and one that ended before keeps its reason | `ChildrenInOrder`, `FirstCauseDecides` | `destroyStepOk` | `ChildrenAccepted` | None | - |
| 3. The dying process reaps each dead child, whose limits return to it | `ChildrenInOrder`; `DestroyStepProjects`, `DestroyStepProjectsLedger` | `destroyStepOk`, `reapLedgerForms` | `ChildrenAccepted`, `ReapsAccepted` | None | - |
| 4. A kill that reaches the caller's own process ends the call there | `ChildrenInOrder`, for what the step gives | None | `ChildrenRejected` | None | - |
| 5. Criterion: trees of depth 3, killed from their root and from a middle process, in that order whatever the order of the slots | `ChildrenInOrder` | None | `ChildrenAccepted` | None | From EL0, two levels: the QEMU tests |
| 6. Criterion: a child that exited first keeps Exited | `FirstCauseDecides`, `ChildrenInOrder` | None | `ChildrenAccepted` | None | - |
| 7. Criterion: a child that kills its owner ends its own call at its phase 0 | `ChildrenInOrder` | None | `ChildrenRejected` | None | - |

### LIFE-R07

[LIFE-R07](requirements.md#life-r07), the reap:

| Sentence | Governed by | Witnesses | Tests | Vectors | Carried elsewhere |
| --- | --- | --- | --- | --- | --- |
| 1. Only the owner, holding CONTROL, reaps a process, and only once it is dead | `ReapAtDead`, `ErrorsAsListed` | `reapOk`, `reapNotOwner`, `reapInvalidState`, `reapPermissionDenied` | `ReapsRejected` | `joins-failures-3`, `-13`; `objects-lifecycle-2` | - |
| 2. The reap releases its process and thread, returns its limits and its holdings to the owner, and leaves every capability to it stale | `ReapAtDead`; `ReapProjects`, `ReapProjectsLedger`; `HomesMatchPools`; `WritesWithin` | `reapOk`, `reapLedgerForms` | `ReapsAccepted` | `execution-lifecycle-1`, `-2`, `-5` | - |
| 3. A dying owner reaps its dead children in its own destruction, without a capability | `ChildrenInOrder`, `DestroyStepProjects` | `destroyStepOk` | `ReapsAccepted` | None | - |
| 4. No capability, reference or binding holds back the reap | `ReapAtDead`, whose condition names none | `reapOk` | `ReapsAccepted` | `execution-lifecycle-2`, `objects-lifecycle-5` | - |
| 5. Once a process is dead, its objects, pages, capability slots and the limits of its children have returned; its own limits return at the reap | `State.Swept`, `State.LayersHold`; `ReapAtDead` | `destroyStepOk`, `reapOk` | `DestructionAccepted`, `ReapsAccepted` | `execution-lifecycle-3`; `objects-lifecycle-1` | - |
| 6. An owner without CONTROL cannot reap the child until it holds it again, and meanwhile the child is reclaimed only with the destruction of the owner | `ErrorsAsListed`, `ReapAtDead`; `ChildrenInOrder` | `reapPermissionDenied` | `ReapsAccepted` | None | - |
| 7. Criterion: the three refusals, each changing nothing | `ErrorsAsListed` | `reapPermissionDenied`, `reapNotOwner`, `reapInvalidState` | `ReapsRejected` | `joins-failures-3`, `-13` | - |
| 8. Criterion: after the reap and the two closes of the owner, the counts and its quota records are those before the creation, over three rounds | None for a round; `ReapAtDead` for the reap | None | None | `joins-14` | From EL0: the QEMU tests |
| 9. Criterion: the frozen vectors of reaping | None: they are cases | None | None | `execution-lifecycle-1`, `-2`, `-3`, `-5`; `joins-14`; `joins-failures-3`, `-13`; `objects-lifecycle-1`, `-2`, `-5` | - |

### LIFE-R08

[LIFE-R08](requirements.md#life-r08), queries and CPU time:

| Sentence | Governed by | Witnesses | Tests | Vectors | Carried elsewhere |
| --- | --- | --- | --- | --- | --- |
| 1. A holder of OBSERVE reads the state, the reason, the code and the CPU time, and with another selector the fault record, empty without a fault | `ErrorsAsListed` | `queryOk` | `QueriesAccepted`, `FaultsAccepted`, `FaultsRejected` | `joins-1`, `joins-failures-3`, `abi-lifecycle-1` | The CPU time as the sum of the charges: the [budget-ledger specification](../../scheduling/budget-ledger/specification.md) |
| 2. These stay readable until the reap | `FirstCauseDecides`; `ReapAtDead`, for `StaleReference` after it; for the CPU time `State.ThreadsRemoved` with the three ledger statements, by which an entry here charges the current thread alone | `queryStaleReference` | `QueriesAccepted`, `QueriesRejected` | `joins-2`, `abi-lifecycle-1` | That no step of another component charges a removed thread: the composition |
| 3. CONTROL alone does not read them | `ErrorsAsListed` | `queryPermissionDenied` | `QueriesRejected` | `joins-failures-3` | - |
| 4. Criterion: the values in each state, before and after the kill of an exited process; the record of a faulted one and the empty one | `ErrorsAsListed`, `FirstCauseDecides` | `queryOk` | `QueriesAccepted`, `FaultsRejected` | `execution-lifecycle-1`, `objects-lifecycle-2` | From EL0: the QEMU tests |
| 5. Criterion: an invalid selector and a holder of CONTROL alone are refused | `ErrorsAsListed` | `queryInvalidSelector`, `queryPermissionDenied` | `QueriesRejected` | `joins-failures-3` | - |
| 6. Criterion: the frozen vectors of queries | None: they are cases | None | None | `joins-1`, `-2`; `joins-failures-3`; `abi-lifecycle-1`, `-3` | - |

### LIFE-R09

[LIFE-R09](requirements.md#life-r09), the death notifications:

| Sentence | Governed by | Witnesses | Tests | Vectors | Carried elsewhere |
| --- | --- | --- | --- | --- | --- |
| 1. A holder of OBSERVE on a process and of SIGNAL on a notification registers it, and when the process leaves Alive it is signalled with the registered bits once | `ErrorsAsListed`; `WritesWithin` (`registered`); `DeathSignalledOnce`, `State.WatchesDistinct` | `watchOk`, `exitOk` | `WatchesAccepted` | `joins-1`, `-3`, `-4`; `joins-failures-6` | What the waiter gets: `waits::signal` of the waits specification |
| 2. A registration made after the death is signalled at once | `DeathSignalledOnce` | `watchOk` | `WatchesAccepted` | `joins-failures-2` | - |
| 3. One whose notification is released first lapses and does not reach a notification that takes its place | `DeathSignalledOnce`, `State.WatchesDistinct` | `watchSlots` | `WatchesAccepted` | `joins-12`, `-13` | - |
| 4. When an exit and a kill compete, one notification is made, for the first | `FirstCauseDecides` with `DeathSignalledOnce` | `fixtureReached` | `WatchesAccepted` | `joins-6` | The same order in every run at EL0: the QEMU tests |
| 5. One slot is kept for the owner, so other observers cannot keep the owner from its notification | `WritesWithin` (`registered`); `ErrorsAsListed`, for `WatchCapacity` | `watchSlots`, `watchWatchCapacity` | `WatchesRejected` | `joins-failures-9` | - |
| 6. A registration that finds no free slot is refused with an error of shared capacity | `ErrorsAsListed` | `watchWatchCapacity` | `WatchesRejected`, `RefusalsAccepted` | `joins-failures-9` | - |
| 7. Criterion: one case for each of the five rules, a source of a wait set, and a full set of observers beside the owner | As the sentences; for rule 5 `FirstCauseDecides` and `ReapAtDead` | `watchOk`, `watchSlots` | `WatchesAccepted`, `WatchesRejected` | `joins-failures-9` | The same cases from EL0: the QEMU tests |
| 8. Criterion: the frozen vectors of observation | None: they are cases | None | None | `joins-1`, `-4`, `-5`, `-6`, `-10`, `-12`, `-13`, `-14`; `joins-failures-2`, `-6`, `-9` | - |

### LIFE-R10

[LIFE-R10](requirements.md#life-r10), the end of the root:

| Sentence | Governed by | Witnesses | Tests | Vectors | Carried elsewhere |
| --- | --- | --- | --- | --- | --- |
| 1. The root does not become dying | `State.RootAlive` with its statements | `exitOk`, `faultOk` | `RootAccepted` | None | - |
| 2. Its exit, a user fault of its thread and a kill of it halt the system | `ErrorsAsListed`, for the halt in these cases and in no other, without a change; `DeathSignalledOnce` | `exitOk`, `faultOk`, `killErrorOrder` | `RootAccepted`, `FaultsRejected` | None | The fatal path of the boot, with its record and `CASXI_HALTED`: the QEMU tests, and the boot proof |
| 3. The root is not destroyed or reaped | `ErrorsAsListed`; `State.ChildrenLinked`, by which no descent reaches it | `destroyStepInvalidState`, `reapNotOwner` | `RootRejected`, `DestructionRejected` | None | - |
| 4. Criterion: a root that exits and one that another process kills through a derived capability with CONTROL end in the fatal path | `ErrorsAsListed`, for the halt | None | `RootAccepted` | None | The fatal path: as sentence 2 |
| 5. Criterion: no step of a destruction runs for the root | `ErrorsAsListed`, `State.RootAlive` | `destroyStepInvalidState` | `RootRejected` | None | - |

### LIFE-R11

[LIFE-R11](requirements.md#life-r11), no change on failure:

| Sentence | Governed by | Witnesses | Tests | Vectors | Carried elsewhere |
| --- | --- | --- | --- | --- | --- |
| 1. A refused operation writes nothing, signals nothing, gives no plan and counts nothing | None: an error carries no state and no step, by the type of the entries, and the state has no counter of refusals | The 28 refusals | The eleven `...Rejected` | `joins-failures-2`, `-3`, `-9`, `-13` | That the code makes its checks before its first write and discards its copies: the refinement |
| 2. The errors follow the order of the security model | `ErrorsAsListed` | The five orders | `RefusalsAccepted`, `RefusalsRejected` | None | The operation number, its version and the unused registers: the dispatch |
| 3. Criterion: for each error, a call that gives it leaves every field unchanged | `ErrorsAsListed`, for the error | The 28 refusals | `RefusalsRejected` | `execution-lifecycle-6` | Each fault-injection point of the code: the host tests |
| 4. Criterion: for each pair of consecutive checks whose errors differ and that one call can break together, the error of the earlier | `ErrorsAsListed` | The five orders ([the pairs](#the-pairs-of-checks)) | `RefusalsAccepted` | None | - |
| 5. Criterion: the frozen vectors of refusals | None: they are cases | None | None | `execution-lifecycle-6`; `joins-failures-2`, `-3`, `-9`, `-13` | - |

### Beside the requirements

The sections
[Liveness, time and performance](requirements.md#liveness-time-and-performance)
and [Scope](requirements.md#scope) hold bounds and exclusions.
`DestructionCompletes` governs that a destruction ends and grows with what the
process holds and with its descendants, `ReclaimInOrder` the batches of a step.
That no entry waits or takes a lock of its own is read off the definitions,
which have neither. No statement bounds the time until an owner kills or reaps
a process, and none is required.

## Dependencies

- `Basic` imports the shared values of the capabilities and waits
  specifications; `State` the composed layers of the capabilities and
  budget-ledger specifications and the states of the IPC, waits and VM
  specifications; `Sync` the settlements of the IPC specification and the
  alignment of the waits specification with it, `Krepi.Spec.Waits.Align`, which
  has the projection of a wait record; `Destroy` the teardown of the
  capabilities specification; `Acknowledge` the composed layer of the VM
  specification; and `Composed` the first capabilities of the creation
  specification, `Krepi.Spec.Creation.FirstCaps`. None of them is changed. None
  of the modules imports Mathlib, the Aeneas library, a generated module or a
  module of the properties.
- The properties import the invariants of the creation, budget-ledger, VM and
  waits components and the composition of the IPC component; `AlignCreation`
  adds the commit of the creation specification. The specification tests take
  the builder of the tests of the objects component and the boot of the
  creation specification.
- The replay of the vectors of the
  [creation](../creation/specification.md#vector-disposition) component imports
  the builder of the specification tests here, for its cases that need the kill
  and the reap of a process.
- The address-space and scheduler components have no specification. `asids`,
  `addressSpaces` and the function `block` of the IPC specification stand for
  the parts of them that the entries here use.
- The operation numbers, their registers and the values of the errors come from
  the ABI inventory.
- The vectors come from the prototype tree at the commit of the contract's
  [legacy test vectors](contract.md#legacy-test-vectors).
