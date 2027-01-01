---
specifications:
  - Krepi.Spec.Ipc.Basic
  - Krepi.Spec.Ipc.State
  - Krepi.Spec.Ipc.Walk
  - Krepi.Spec.Ipc.Call
  - Krepi.Spec.Ipc.Receive
  - Krepi.Spec.Ipc.Reply
  - Krepi.Spec.Ipc.Settle
  - Krepi.Spec.Ipc.Tokens
  - Krepi.Spec.Ipc.Composed
  - Krepi.Spec.Ipc.Witnesses
---

# IPC specification

The Lean specification of the `ipc` component, written from its
[requirements](requirements.md) and [contract](contract.md) and never from
an implementation. It is an executable model: every definition is
computable and public (`@[expose]`), none is `noncomputable` or chooses
with `Classical.choice`, and none loops: the walk of the call graph is
structural on the thread capacity less one, the calls that a receive takes
and the queue of an endpoint on the thread capacity, and the withdrawal at
the end of a call on its chain of loans, at most `MAX_LOAN_DEPTH`. The
modules lie below
[`verification/Krepi/Spec/Ipc/`](../../../../verification/Krepi/Spec/Ipc/)
and import Lean core, the capabilities specification up to its `Transfer`
module, the composed layer of the budget-ledger specification, the object
table of the objects specification below both, and the earlier modules of
the component alone ([Dependencies](#dependencies)). The
[proof path](proof.md) gives the proof of the code against this
specification, the formal target `ipc`, whose theorems of six of the nine
entries take [assumptions](proof.md#assumptions) on functions of the waits
and of the scheduler, which no theorem of that target proves.

This page describes the modules of the state machine: the errors, the
outcomes, the message and the results; the endpoint fields, the reply
records, the state and the local abstraction of the waits and scheduler
components on which the entries act; the walk of the call graph; the call
with the delivery; the receive with the entries of an endpoint; the reply
and the end of a delivered call; the settlement of a call and the drain of
an endpoint; the shared fields of the [state fields](contract.md#state-fields)
as transactions that hold a token; and the composed layer, the alignment of
each transaction with the steps of the composed layer of the
[budget-ledger specification](../../scheduling/budget-ledger/specification.md#composed).
The 9 functions of the 9 rows of lines 111 to 119 of the
[entry table](contract.md#entry-points) are stated in the four modules from
`Call` to `Settle`. The invariants, the properties and what a composition
of the entries relies on are stated in
[`verification/Krepi/SpecProperties/Ipc/`](../../../../verification/Krepi/SpecProperties/Ipc/),
`Invariants`, `Properties` and `Composition`, and the specification tests in
`Stp` below
[`verification/Krepi/SpecTests/Ipc/`](../../../../verification/Krepi/SpecTests/Ipc/),
all on the statement side. Each proposition that a theorem is to prove is
a definition there, registered in
[`verification/statements.json`](../../../../verification/statements.json)
with its theorem below
[`verification/Krepi/Proofs/Ipc/`](../../../../verification/Krepi/Proofs/Ipc/),
which proves it ([statements and
proofs](../../../formal-verification.md#statements-and-proofs)).
The witnesses that the specification is not vacuous are proved in
`Witnesses` and, for the composed layer and the tokens, at the end of
`Composed` and `Tokens` ([Witnesses](#witnesses)).
[`Krepi.SpecTests.Ipc.Replay`](../../../../verification/Krepi/SpecTests/Ipc/Replay.lean)
replays the cases of the
[vector file](../../../../verification/vectors/ipc-waits/ipc.vectors)
through the specification ([vector notation](#vector-notation)).

## Widths and quantifiers

The state of the component, `State`, is the state of the capabilities
specification, whose object table is the one on which every reference
resolves and whose capability tables hold the handles of the entries; the
state of the composed layer of the budget-ledger specification, its ledger,
its budget records by thread slot and its two relations, the creator of
each thread and the thread to which each thread has lent its context; the
endpoint fields of each endpoint slot and the thread slots of this
component, by slot number; and the dispatch of the executing CPU. A thread
slot holds the reply record of its thread and the projection of the waits
and scheduler states that the entries read and write
([Local abstraction](#local-abstraction)). An entry that writes returns, on
success, the state after it with its result, and a failure returns one
error and nothing else, since a result is an `Except IpcError α`: a
refused call changes no endpoint field, reply record, wait record,
capability, budget record or loan, and no counter of failures exists. The
entries act on the state as on the copies of the write set of their
caller; the write-set buffer, its staging, its commit and its discard
belong to the objects component and to the composing operation
([Readings of the contract](#readings-of-the-contract)). The modification
set of each entry, whose keys `Key` names ([State](#state)):

| Entry | Writes |
| --- | --- |
| `State.initEndpoint` | The endpoint slot (`initEndpointKeys`) |
| `State.call` | Nothing for a call that ends at once; for a queued call, the slots of the caller, the endpoint and the former last caller, the bound thread when `source_ready` completes its wait, and the items of the charge of the block; for a delivery at once, the slots of the caller, the receiver and the endpoint, the items of the capabilities component of the installation of the reply capability and of the transfer, and the items of the charge (`callKeys`) |
| `State.receive` | Nothing for a receive that ends at once; for a receive that blocks, the slots of the receiver and the endpoint and the items of the charge; for each call that it takes, the items of the end of a refused delivery or of the delivery and its requeue (`receiveKeys`, `takeCallKeys`) |
| `State.reply` | The slots of the replier and the caller, the threads of the withdrawal with their lenders, the items of the charge of the requeue and those of `Tables.close` of the reply capability (`replyKeys`) |
| `State.settle` | Nothing without a live call or a waiting receive; the slots of a queued call, its endpoint and its neighbours in the queue; the slots of a delivered call, its server and the withdrawal; the slots of a receiver and its endpoint (`settleKeys`) |
| `State.replyDeleted` | Nothing for a capability that is not live; otherwise the items of the end of a delivered call (`replyDeletedKeys`) |
| `State.drainStep` | Nothing when the endpoint is drained; otherwise the items of the one settlement that the step makes (`drainStepKeys`) |
| `State.checkReceiver`, `State.hasCall` | Nothing: they give no state |
| The transactions of `Tokens.lean` | Those of the entry that each holds the tokens of ([Tokens](#tokens)) |

`State.SameOutside keys s s'` states that `s'` equals `s` outside the items
of `keys`: the state of the capabilities component outside its items, the
state of the budget-ledger component outside its items with its object
table, the creator relation, the loan of every thread slot outside `keys`,
the number of endpoint and thread slots, every endpoint slot and thread
slot outside `keys`, and the dispatch unless the scheduler record is among
them. Each entry is stated for all of its inputs at their machine widths:

| Value | Lean type | Range |
| --- | --- | --- |
| The two words of a message | `Words`: `UInt64`, `UInt64` | $[0, 2^{64})$ each |
| A handle, a reply slot, a transfer slot, a rights mask | `UInt64` | $[0, 2^{64})$: also the slots at and beyond `capability_slots`, the masks 0, 32 and $2^{64} - 1$, and handles of any slot and generation |
| A deadline, the time `now` | `UInt64` | $[0, 2^{64})$; the deadline 0 is none, and a deadline passes when it is not 0 and not later than `now` |
| A badge, a reply generation, a wait generation | `UInt64` | $[0, 2^{64})$; the entries refuse to raise a generation of $2^{64} - 1$ |
| Whether the endpoint is served | `Bool` | Both, an input that the composer passes |
| A party | `Party`: two `ObjectRef` | The thread and the process of the running thread, as the composer passes them: every value, also a stale or foreign one |
| An object reference, a thread or an endpoint that an entry takes | `ObjectRef` of the objects specification | Every value, also one of another pool, of a slot beyond the pool or of another generation |
| An entry reference | `EntryRef` of the capabilities specification | Every value |
| A transfer | `Option TransferArg`: a source handle, a rights mask and a mode | None, a copy or a move |
| An outcome of a settlement | `SettleOutcome` | `Timeout`, `Cancelled` and `Revoked` with any entry reference |
| The endpoint fields and the thread slots | `List Endpoint`, `List ThreadSlot` | Every list, also one shorter or longer than its pool; a slot beyond its list reads as cleared or fresh, and a write there changes nothing |
| The capabilities state | `Capabilities.State` | Every value |
| The state of the composed layer of the budget ledger | `BudgetLedger.Composed` | Every value |
| The dispatch | `Option Dispatch`: a thread slot, a start and an owner | None and every value |

Every rule that compares with a power of two compares the exact value, on
`Nat`: a generation below $2^{64} - 1$, a slot below `capability_slots` and
the depth of a loan at most `MAX_LOAN_DEPTH`. A reply or wait generation is
raised by one on `UInt64`, where the entries raise it only below
$2^{64} - 1$, by the checks of `ReplyExhausted` and `GenerationExhausted`
and on the states where `State.CallsWait` holds, so it does not wrap. The
functions are total, so "for every input the entry returns" holds of the
specification by construction. The results that the contract fixes are
those on states that the invariants describe ([Invariants](#invariants)),
which the statements take as hypotheses.

## Model

### Basic

[`Basic.lean`](../../../../verification/Krepi/Spec/Ipc/Basic.lean): the
shared values. `MESSAGE_WORDS` = 2, `GENERATION_LIMIT` = $2^{64} - 1$ and
`REPLY_RIGHTS`, the mask of REPLY. `IpcError`, the errors of the
[error table](contract.md#errors) in its order, those of this component
and those of the objects, capabilities, waits and budget-ledger components
that the entries return as they are, with the two `GenerationExhausted`
apart, `slotGenerationExhausted` of a retired slot of a table and
`waitGenerationExhausted` of an exhausted wait generation; and `object`,
`capability` and `ledger`, which carry any other error of an entry of
those components that an entry meets in its write phase. `IpcError.name`
gives the name of the contract, `IpcError.place` the place of each error
in the order of errors of the security model, 2 for the form of an
argument, 3 for the resolution of a handle, 4 for rights, 6 for the state
of an object and 8 for a shared capacity, and `IpcError.first` the earlier
of two errors, which decides between the two failed lookups of a call;
`ofObject` and `ofCapability` map the errors of the checks of those
components to the errors of this page. `Words`, the message;
`SettleOutcome`, with `Timeout`, `Cancelled` and `Revoked` with an entry
reference, and its `results`, `pause` and `wakes`; `IpcStatus` and
`Results`, the status in `x0` and the values in `x1` to `x5` in the order
of the [results table](contract.md#results), with `Results.replied` and
`Results.received`; `TransferArg`, the transfer that a call names, and
`QueuedTransfer`, the transfer that a queued call keeps by the entry
reference of its source; `CallState`, with `none`, `queued` and
`delivered`; `CallReturn`, `ReceiveReturn`, `SettleResult` and
`DrainResult`, the results of the entries; `Party`, the thread and the
process of the running thread; and `passed`, whether a deadline has passed
at `now`.

### State

[`State.lean`](../../../../verification/Krepi/Spec/Ipc/State.lean): the
endpoint fields, the reply records, the state, the queue of an endpoint,
the keys of the write sets and the functions of the waits and scheduler
components that the entries call. An `Endpoint` holds the fields of
[Endpoint queues](contract.md#endpoint-queues): the bound thread, the
first and the last thread of the queue of calls and the receiver, the
threads by their thread slots, and `Endpoint.cleared` is the slot that
`init_endpoint` has not written. A `ReplyRecord` holds the fields of
[Replies](contract.md#replies): the generation of its replies, from 1, the
state of the call, the badge, the words and the transfer of a queued call,
the reply slot and the transfer slot while the thread waits in a receive,
and the caller whose delivered call it serves; `ReplyRecord.fresh` is the
record of a new thread. A `ThreadSlot` holds the reply record and the
projection of [Local abstraction](#local-abstraction); `State` holds the
capabilities state, the state of the composed layer of the budget ledger,
the endpoint fields, the thread slots and the dispatch, and `State.init`
is the state after `ObjectTable::new`, `Tables::new` and the boot of the
root by that layer, every endpoint slot cleared, every thread slot fresh
and no dispatch.

`State.resolveThread` and `State.resolveEndpoint` resolve a reference in
the object table with `WrongPool` and `StaleReference`; `State.threadRef`
is the reference of a thread slot at the generation of its slot, and
`State.processOf` the process that an entry reference names;
`State.contextOwner` is the owner of the source of the budget record of a
thread, its own reference when it has none; and `State.holdsLoan` whether
a thread holds a context that a thread lent to it, in the loan relation of
the budget-ledger layer. `State.queue` is the queue of calls of an endpoint
in its order, from `first` along the `next` links of the wait records, at
most the thread capacity; `State.pushQueue` appends a thread at its tail
and `State.unlinkQueue` takes a thread out of it between its neighbours.
`Key` names the items of a write set: a thread slot, which holds the reply
record, the wait record, the scheduling state, the result registers and
the budget record of its thread with its loan; an endpoint slot; the
scheduler record, which holds the dispatch; the class ledger of a class;
and an item of the capabilities component. `Key.capsKeys` and
`Key.ledgerKeys` give the items of the two other components, and
`State.SameOutside` is the frame ([Widths and quantifiers](#widths-and-quantifiers)).

#### Local abstraction

Beside the fields of this component, each thread slot holds a projection
of the states of the waits and scheduler components on this component,
only of the fields that the entries read or write. The
[wait record](../waits/contract.md#wait-records) of the thread, a
`WaitRecord`: its kind, `WaitKind`, with none, a call, a receive, a wait on
its wait set with the endpoints registered in it, or another wait of the
waits component, on a notification or a sleep; the endpoint of a call or a
receive; the entry references through which it waits; the generation of
its last wait that blocked; its deadline; the entry whose removal ends a
pause by revocation; and its links in the queue of an endpoint. The result
registers of its saved context, as the completion of a wait writes them.
Its scheduling state, `RunState`, running, ready or blocked, in the sense
of [blocking and readiness](../../scheduling/scheduler/contract.md#blocking-and-readiness),
where blocked also stands for a thread that the scheduler has not admitted
or has removed. And the state holds the dispatch of the executing CPU,
`Dispatch`: the thread that runs, the start of its dispatch or of its last
charge, and the owner of the context at that start, the parameters of the
charge of its stop.

These fields are the projection of the states of the waits and scheduler
components on this component. The
[specification of the waits component](../waits/specification.md#alignment-statements)
aligns its wait records with them, but not the results; the order of the
operations of different components within a transition and the quiescence of
the kernel are not in the projection. The functions of those components that
the entries call are written on this projection: `State.begin`,
`State.deliverWait` and `State.complete`, `waits::begin`, `waits::deliver`
and `waits::complete`; `State.sourceReady`, `waits::source_ready`, which
completes the bound thread when it waits on its wait set with the endpoint
registered; `State.enqueue`, `scheduler::enqueue`; and `State.block` and
`State.requeue`, `scheduler::block` and `scheduler::requeue`, which charge
the dispatch of the current thread by a step `account` of the composed layer
of the budget ledger (`State.charge`), the keys of which `State.chargeKeys`
gives. The deadline table, the run queues and their order, the wait sets
beyond whether the bound thread waits on its wait set with the endpoint
registered, and the reports of the completions of wait sets are not
modelled. The scheduler has no specification in this release.

### Walk

[`Walk.lean`](../../../../verification/Krepi/Spec/Ipc/Walk.lean): the call
graph and the walk of
[calls to oneself and cycles](contract.md#calls-to-oneself-and-cycles).
`State.edge?` is the outgoing edge of a thread, the bound thread of the
endpoint of its live call, queued or delivered; `State.walkStep` is one
step of the walk, which reads the slot of the thread and the slot of the
endpoint of its call; `State.reaches` whether the walk from a thread
reaches the caller within its fuel; `State.walkEnds` whether it ends, at a
thread that is not live or has no live call, within its fuel;
`State.walkPath` and `State.walkReads` the threads that it visits and the
items that it reads; and `State.walkBound` the thread capacity less one.
`State.checkCycle` gives `SelfCall` when the bound thread is the caller and
`Cycle` when the walk from the bound thread reaches it. A queued call is an
edge as a delivered one is, and the walk does not read the time: a wait
whose deadline has passed is an edge until its settlement, which the
composer makes before the operation of the transition. A walk that has
taken its bound of steps without reaching the caller accepts the call: on
the states that the entries reach the graph has no cycle, every walk ends
within the thread capacity steps, its last step perhaps to a bound thread
that is not live, and a walk that reaches the caller, which runs and has no
call, does so within the bound (`State.Acyclic`, `WalkBounded`).

### Call

[`Call.lean`](../../../../verification/Krepi/Spec/Ipc/Call.lean): row 2,
the delivery, which `call` and `receive` share, and the end of a queued
call, which `receive`, `settle` and `drain_step` share.
`State.call party endpoint words deadline transfer served now` makes the
six checks of [Calls and receives](contract.md#calls-and-receives) in
their order before its first write: `checkTransferForm`, the form of a
transfer (`InvalidRights`, `SelfTransfer`); `State.lookupCall`, the lookups
of the endpoint, for the kind endpoint with SEND, and of the source of a
transfer, for any kind with GRANT and the requested rights, with the error
of the earlier place when both fail and that of the endpoint at the same
place; the caller's reply generation (`ReplyExhausted`);
`State.checkCycle`; the caller's wait generation when the call would block
(`GenerationExhausted`); and `State.transferOf`, the new path of the
transferred capability (`DepthExceeded`), with `State.loanDepth`, the depth
of the loan of a delivery at once (`LoanDepth`). Then a deadline that has
passed ends the call at once with `Timeout` and an endpoint that is not
served with `PeerClosed`, each changing nothing; a receiver that waits
takes the call at once (`State.deliverAtOnce`), and the caller blocks
waiting for the reply; otherwise the call joins the tail of the queue
(`State.queueCall`), `source_ready` completes the bound thread when it
waits on its wait set with the endpoint registered, and the caller blocks.

`State.deliver` is the [delivery](contract.md#delivery), one transaction
whose checks, `State.deliveryChecks`, are those of `Tables::reserve` for a
transfer and of `ledger::lend` for the loan: `deliverCaps` installs the
reply capability into the receiver's reply slot, with the reference of the
caller, REPLY and the generation of the caller's reply record, and reserves
and commits a transfer into its transfer slot, with the entries of the
capabilities specification; the step `deliver` of the composed layer of
the budget ledger lends the caller's context; the caller's reply record
becomes delivered and the receiver's `serving` the caller; and the
receiver gets its results. `State.endQueued` ends a queued call with an
outcome or the error of a refused delivery: it takes the call out of the
queue, completes the wait with its results and, except for `Cancelled` and
`Revoked`, makes the caller ready; a queued call has lent nothing, so it
withdraws nothing. `State.callKeys`, `State.deliverKeys` and
`State.endQueuedKeys` are the keys of their write sets.

### Receive

[`Receive.lean`](../../../../verification/Krepi/Spec/Ipc/Receive.lean):
rows 1, 3, 8 and 9. `State.receive party endpoint deadline replySlot
transferSlot served now` makes the checks of
[Calls and receives](contract.md#calls-and-receives) in their order,
`State.receiveChecks`: both slots below `capability_slots` (`InvalidSlot`)
and different (`SameSlot`); the lookup of the endpoint for the kind
endpoint with RECEIVE; the receiver is the bound thread (`NotReceiver`);
it serves no call (`ReplyPending`); each slot, the reply slot first, holds
no capability (`SlotOccupied`) and has not retired (`GenerationExhausted`
of the capabilities component); and, when the receive would block, its
wait generation (`GenerationExhausted` of the waits component), where
`State.receiveBlocks` reads the queued calls and the checks of their
deliveries without a write. Then a deadline that has passed ends the
receive at once with `Timeout` and an endpoint that is not served with
`PeerClosed`; while the queue holds a call, `State.takeCall` takes the
first: when the checks of its delivery pass, it is delivered
(`State.deliverQueued`) and the receive returns its results without
blocking, its dispatch charged up to the loan by `scheduler::requeue`;
when they fail, the call ends with their error as its outcome, in a
transaction of its own, and the receive takes the next; with the queue
empty, `State.blockReceive` makes the receiver the receiver of the
endpoint, with its two slots in its reply record, and blocks it. The
receive takes at most the thread capacity of calls; one that has taken
that many without an empty queue blocks, which the states that the
entries reach do not have.

`State.initEndpoint endpoint thread` resolves the thread (`WrongPool`,
`StaleReference`) and writes the endpoint slot with the thread bound and an
empty queue, the only write of `bound`. `State.checkReceiver endpoint
thread` resolves the endpoint and gives `NotReceiver` for a thread that is
not its bound thread, which it compares and does not resolve;
`State.hasCall endpoint` resolves the endpoint and gives whether its queue
holds a call. Neither gives a state.

### Reply

[`Reply.lean`](../../../../verification/Krepi/Spec/Ipc/Reply.lean): rows 4
and 6 and the end of a delivered call, which `reply`, `settle`,
`reply_deleted` and `drain_step` share. `State.chainOf` is the chain of the
withdrawal from a server, the server and the threads downstream of it in
the loan relation of the budget-ledger layer, at most `MAX_LOAN_DEPTH`,
none when the server holds no lent context; `State.withdrawChain` makes
the step `finish` of that layer and `scheduler::requeue` of the last
thread withdrawn, and nothing for an empty chain. `State.serverOf` is the
bound thread of the endpoint of a delivered call. `State.endDelivered`
ends a delivered call: the withdrawal from its server, before the caller's
results and its wake; the generation of the caller's reply record raised
by 1 and the call none; the server's `serving` cleared; the caller's wait
completed; and the caller ready unless the outcome is `Cancelled` or
`Revoked`.

`State.reply party reply words now` looks up the handle for the kind reply
with REPLY, which gives `StaleReference` once the caller has been reaped,
then checks that the caller's call is delivered and that the generation of
its reply record equals the badge of the capability (`ReplyGone`); it ends
the call with the two words and deletes the reply capability with
`Tables.close` of the capabilities specification, in one write set.
`State.replyDeleted caller generation now` ends a delivered call whose
reply record has the generation with `PeerClosed`; for a capability that
is not live, because its caller has been reaped or its generation is old,
it gives `none` and writes nothing. It has no error.

### Settle

[`Settle.lean`](../../../../verification/Krepi/Spec/Ipc/Settle.lean): rows
5 and 7. `State.settle thread outcome now` resolves the thread
(`WrongPool`, `StaleReference`) and settles its live call or its waiting
receive with the outcome, and gives `settled`: a queued call by
`State.endQueued`, a delivered call by `State.endDelivered` and a receive
by `State.endReceive`, which clears the receiver of the endpoint and the
slots of the receiver. Each completes the wait, which writes the results
into the saved context except for `Cancelled` and records the pause for
`Revoked`; then, except for `Cancelled` and `Revoked`, the thread is made
ready. A thread with no live call that does not wait in a receive gives
`none` without a write, so a later settlement leaves an earlier outcome as
it was. `State.drainStep endpoint now` resolves the endpoint and settles
one wait on it with `PeerClosed`, the first of: the receiver; the first
queued call; the call that the bound thread serves when it is a call to
this endpoint (`State.servedCall?`). It gives `more` after a settlement,
and `drained` with the reference of the bound thread when none remains,
writing nothing.

### Tokens

[`Tokens.lean`](../../../../verification/Krepi/Spec/Ipc/Tokens.lean): the
three shared rows of the [state fields](contract.md#state-fields) as
transactions that hold a token, in the way of the
[objects](../../objects-capabilities/objects/specification.md#tokens) and
[capabilities](../../objects-capabilities/capabilities/specification.md#tokens)
specifications. A `TokenKey` is the token of an endpoint or of the thread
slot of a server; `Tokens` gives the keys that a CPU holds,
`Tokens.executing` every key and `Tokens.empty` none. The `bound` of an
endpoint, its queue and its receiver are under the token of the endpoint,
which `init_endpoint` and every call, receive, settlement and drain step on
it hold; the `serving` of a reply record is under the token of the thread
slot of the server, with the token of the endpoint of the call. The other
fields of a reply record are per-thread, and while the thread waits the
token of the endpoint of its wait covers them, so a settlement, a reply and
a drain step hold it (`State.waitTokens`, `callTokens`, `receiveTokens`,
`replyTokens`). Each entry is a transaction, `State.callUnder` and the
others, that takes the tokens of its keys and gives none when one is not
held; with one CPU the executing CPU holds every token, so every
transaction is the entry itself. The items of the other components are
under their own tokens.

### Composed

[`Composed.lean`](../../../../verification/Krepi/Spec/Ipc/Composed.lean):
the alignment of the transactions of this component with the
[composed layer](../../scheduling/budget-ledger/specification.md#composed)
of the budget-ledger specification, which states the transitions that the
composers of the kernel make on its ledger, its records, its thread pool
and its two relations. The projection of a state of this component,
`State.project`, is its state of that layer, which the entries change only
by its transitions. `LoanStep` is one transition `deliver`, `finish` or
`account` of that layer, taken with its enabling `Composed.apply`, and
`LoanSteps` a finite sequence of them, none included; `Projects s s'`
holds when the projection of `s'` follows from that of `s` by such a
sequence. `applyAll` and `projectsTo` state the sequence of one
transaction, for the witnesses. A delivery is a step `deliver` of the
caller to the receiver, the loan of `ledger::lend`; the end of a delivered
call whose receiver holds the context that the call lent is a step
`finish` of the receiver, the withdrawals of `ledger::withdraw` along the
chain, and no step when the receiver has lost that context to the end of
a call upstream, so no `finish` gives `noLoan`; the charge of the dispatch
that `scheduler::block` stops and that `scheduler::requeue` continues on a
new context is a step `account` of `ledger::charge`. Each form of a
transaction projects to this sequence, in its order:

| Transaction | Form | Steps |
| --- | --- | --- |
| `init_endpoint`, `check_receiver`, `has_call` | Every form | None |
| `call` | Ended at once, with `Timeout` or `PeerClosed` | None |
| `call` | Queued | `account`, the block of the caller |
| `call` | Delivered at once | `deliver`, then `account`, the block of the caller |
| `receive` | Ended at once | None |
| `receive` | Blocked | `account`, its block |
| `receive` | A call taken | `deliver`, then `account`, the requeue of the receiver |
| `receive` | The end of a queued call whose delivery it refuses | None, a transaction of its own |
| `reply` | The replier holds the context that the call lent | `finish`, then `account`, the requeue of the replier |
| `reply` | The replier has lost that context to the end of a call upstream | None |
| `settle`, `reply_deleted`, `drain_step` | A queued call or a receive | None |
| `settle`, `reply_deleted`, `drain_step` | A delivered call whose receiver holds the context that it lent | `finish`, then `account` when the last thread withdrawn runs |
| `settle`, `reply_deleted`, `drain_step` | A delivered call whose receiver has lost that context | None |
| `reply_deleted`, `drain_step` | A capability that is not live; a drained endpoint | None |

The steps are taken with the enabling of that layer, which enables them
once the root has booted (`State.RootBooted`). The statements that each
write entry projects to a finite sequence of such steps, that such a
sequence keeps the state of that layer reachable and that the boot leaves
it reachable are in `Invariants` ([Invariants](#invariants)); they do not
fix the form or the order of the table. The witnesses at the end of the
module show ten of its forms, on one state each ([Witnesses](#witnesses));
none shows `finish` then `account` at the end of a delivered call by
`settle`, `reply_deleted` or `drain_step` whose last thread withdrawn runs.
The layer is not an entry of the target `ipc`, and no code refines it here
([proof path](proof.md#unclosed-dependencies)).

### Invariants

[`Invariants.lean`](../../../../verification/Krepi/SpecProperties/Ipc/Invariants.lean):
the invariants of the state of the component and the statements of their
establishment, of their preservation and of the projection to the composed
layer. It imports `Composed.lean`. The definitions of the invariants,
`State.Boot`, `WriteEntry`, `State.PartyRuns`, `State.EndpointUnused` and
`State.Step` extend the namespace of the specification, so that they read
as fields of its values; the statements are in `Krepi.SpecProperties.Ipc`.
A structural invariant states the shape of the values that the entries
write; a functional invariant states what the state means. Every invariant
quantifies over the slots of the pools and the entries of the tables, so it
is decidable in the specification, and the definitions are reducible, so
that `decide` finds the instances of their quantifiers; it decides the
invariants one at a time, since the instance of the conjunction of ten is
not found by default. The column "Boot check" says whether the kernel can
check the invariant at boot, or at any time, on the state of this
component.

| Invariant | Kind | States | Established by | Preserved by | Read by | Boot check |
| --- | --- | --- | --- | --- | --- | --- |
| `State.WellFormed` | Structural | At most $2^{16}$ slots in a capability table, so that the slot numbers of handles and entry references name them all; one endpoint slot for each slot of the endpoint pool and one thread slot for each slot of the thread pool; one budget record, one creator and one loan of the budget-ledger layer for each slot of the thread pool; every endpoint slot and thread slot shaped, a reply generation of at least 1 and the thread slot numbers that a slot holds, the first and last call of a queue, the receiver, the served call and the links of a queue, below the thread capacity, while the thread that an endpoint is bound to is not bounded; the current thread a thread slot | The boot (`BootWellFormed`), whose capacities hold at most $2^{16}$ slots for a table | Each write entry, none of which writes the capacities, on a state where the functional invariants hold too (`<Entry>WellFormed`): the end of a delivered call raises the reply generation, which stays at least 1 only below $2^{64} - 1$ | Every entry that reads a slot by its number; the delivery, whose reservation of a transfer then names the slot that it reserves, so that its commit makes that reservation usable and no other; the functional invariants | Yes, on the capacities, the slots of this component and the records of the ledger |
| `State.RootBooted` | Functional | The budget-ledger layer has booted the root | `BootRootBooted` | Each write entry, none of which writes the root flag | The projections, whose steps that layer enables only once the root has booted | Yes, on the ledger |
| `State.OwnersDistinct` | Functional | No two thread slots hold threads of processes in the same process slot, the one thread of each process of this release | `BootOwnersDistinct`, where no thread slot holds a thread of a process | Each write entry, none of which writes an object slot | `reply`, whose replier, a thread of the process whose table holds the reply capability, is then the server of the call | Yes, on the thread pool, quadratic in its slots |
| `State.QueuesLinked` | Functional | The queue of every endpoint slot is linked: its threads, from `first` along `next`, are distinct and end at `last`, each with a queued call and a wait of the kind call on the endpoint and the thread before it as `prev`; every thread with a queued call on an endpoint is in its queue | `BootQueuesLinked` | Each write entry, `call` appending to the tail and `receive`, `settle` and `drain_step` unlinking | `receive`, which takes the first call; the end of a queued call, which unlinks it between its neighbours; `has_call` | Yes, quadratic in the thread slots |
| `State.ReceiversWait` | Functional | The receiver of every endpoint slot is its bound thread and waits in a receive on it, through an entry of the table of its own process, with its two slots, without a served call and with the queue empty; every thread that waits in a receive is the receiver of the endpoint of its wait | `BootReceiversWait` | Each write entry, `receive` setting the receiver as it blocks and the delivery at once, `settle` and `drain_step` clearing it | `call`, which delivers at once into the slots that the receiver named and installs the reply capability into the table of the receiver's process | Yes, on the slots of this component and the thread pool |
| `State.CallsWait` | Functional | A thread has a live call, queued or delivered, exactly when it waits in a call, and a live call has a reply generation below $2^{64} - 1$ | `BootCallsWait` | Each write entry, `call` beginning both and each end of a call completing both | `settle` and `drain_step`, which end the call that the reply record names; the end of a delivered call, which raises the generation | Yes, on the thread slots |
| `State.WaitsBlock` | Functional | A thread that waits in a call or a receive is blocked | `BootWaitsBlock` | Each write entry, the beginning of a wait blocking its thread and only the end of a wait making a thread ready | The premise of the entries by a thread, whose running thread therefore has no wait | Yes, on the thread slots |
| `State.ServingMatches` | Functional | A thread serves only a delivered call whose server it is, the bound thread of the endpoint of the call, and the server of every delivered call serves it | `BootServingMatches` | Each write entry, the delivery setting both and each end of a delivered call clearing both | `receive` (`ReplyPending`); `reply`, which withdraws from the replier; `drain_step`, which ends the call that the bound thread serves | Yes, on the thread and endpoint slots |
| `State.LoansFollowCalls` | Functional | A thread that has lent its context has a delivered call and lent it to the server of that call | `BootLoansFollowCalls`, where no thread has lent | Each write entry, the delivery making the loan and the withdrawals of the budget-ledger layer ending it | The withdrawal at the end of a delivered call, which starts at its server | Yes, on the loans of the ledger and the thread slots |
| `State.Acyclic` | Functional | The walk from every thread along the live calls and the bound threads of their endpoints ends within the thread capacity steps: the threads from which it steps are live and distinct, and its last step may reach a bound thread that is not live | `BootAcyclic`, where no thread has a call | Each write entry, `call` adding an edge only after its check of the cycle and the ends of calls removing edges | The check of the cycle of `call`, whose walk from the bound thread reaches the caller, which runs and has no call, within the thread capacity less one steps if at all; the bound of a chain of loans | Yes, quadratic in the thread slots |
| `State.RepliesHeld` | Functional | A filled reply capability holds REPLY alone, the rights of its kind; a usable reply capability to a thread at its generation has a badge at most the reply generation of the thread; one at that generation names a delivered call and lies in the table of the owner of the server of the call, at the generation of that owner | `BootRepliesHeld`, where no entry is filled | Each write entry, the delivery installing the reply capability with REPLY alone at the generation of the call, a transfer refusing a source without GRANT, and every end of a delivered call raising the generation | `reply`, whose check of the generation (`ReplyGone`) and whose replier, the server, rest on it; the transfer of `call` and `receive`, whose source is then never a reply capability | Yes, on the tables and the thread slots |
| `State.TransfersCommitted` | Functional | No entry of a table is reserved | `BootTransfersCommitted`, where every entry is empty | Each write entry, the delivery reserving and committing a transfer in one write set and no other entry reserving | No other statement: its statements of preservation take it beside `State.Holds` | Yes, on the tables |

`State.Holds` is the conjunction of the ten functional invariants that the
others read, the hypothesis of their preservation by the write entries;
`State.TransfersCommitted`, which no other statement reads, is apart from
it, and its statements of preservation take it beside `State.Holds`. The
bound of $2^{16}$ slots for a table, which the delivery reads, is part of
`State.WellFormed`, as it is of the structural invariant of the
capabilities component: past it, the reference of a reservation and the
handle of a slot truncate its number and name another slot.
`State.Boot` is a state after `ObjectTable::new`, `Tables::new`,
`Ledger::new`, the boot of the root by the composed layer of the budget
ledger on the same object table, and `State.init`, with the capabilities
state on the table that holds the root's thread, that of the layer.
`State.Step` is a successful call of a write entry,
`WriteEntry`, with any arguments and any value of `served`, under the
premises that its composer checks: for `call`, `receive` and `reply`,
`State.PartyRuns`, that the thread of the party is live, the current
thread and running, and owned by the process of the party, which the
dispatch of its system call is to give under the reading of the owner
below; for `init_endpoint`,
`State.EndpointUnused`, that no thread has a call or a receive on the
endpoint slot, which the creation of the endpoint gives; `settle`,
`reply_deleted` and `drain_step` take none. The 105 statements of the
module are in three groups:

- **Establishment**, 12: one statement for each invariant, that every
  state after the boot holds it, `Boot<Invariant>`, such as
  `BootQueuesLinked`.
- **Write entries**, 84: for each of the seven write entries,
  `init_endpoint`, `call`, `receive`, `reply`, `settle`, `reply_deleted` and
  `drain_step`, one statement that it keeps the state well-formed,
  `<Entry>WellFormed`, and one for each functional invariant that it keeps
  it, `<Entry><Invariant>`, such as `ReplyRepliesHeld`, each on a
  well-formed state where all of them hold.
- **The composed layer**, 9: for each write entry, that its transaction
  projects to a sequence of steps of the composed layer of the budget
  ledger on a well-formed state where the invariants hold,
  `<Entry>Projects`; `ProjectsReachable`, that such a sequence keeps the
  state of that layer reachable; and `BootLedgerReachable`, that the state
  of that layer after the boot is reachable. With the statements of
  preservation, what that specification states of its reachable states
  holds of the projection of every state that the entries reach from the
  boot.

A refused entry gives an error and no state, and the read entries
`check_receiver` and `has_call` give no state at all, so none of them
needs a statement: the caller keeps the state that it had. The invariants
are those of this component. The transitions of the other components on
the same state, the occupation and release of object slots, the entries of
the capabilities component, the creation and reap of threads by the
budget-ledger layer and the choice of the thread that runs, are their
composers' to state, with the premises that they give: the creation
component establishes `State.EndpointUnused` for a new endpoint slot, the
dispatch is to give `State.PartyRuns` and the composers are to keep
`State.OwnersDistinct`, under the reading of the owner of a thread below.
The
[lifecycle specification](../../objects-capabilities/lifecycle/specification.md)
states instead, in the planned statement `HomesMatchPools`, that the
processes that it records for the live threads differ, after a reap as
well: the premise `State.HomesDistinct` of [Composition](#composition). The
agreement of the object table of the capabilities state with that of the
budget-ledger layer on the thread pool is an invariant of the composition:
`State.ThreadPoolsAgree`, a part of `State.Sound`
([Composition](#composition)). The specification of the creation component
states of its own state that its steps keep the like, and it is proved
(`SpawnCommitPoolsAgree`, `BootRootPoolsAgree`); that of the lifecycle
component states it, in the planned statement `HomesMatchPools`, of every
state of which its invariants hold, after a release as well
([Dependencies](#dependencies)).

`State.ownerOf` reads the owner of a thread slot as the process of the
thread itself, and `State.OwnersDistinct`, `State.PartyRuns`,
`State.ReceiversWait` and `State.RepliesHeld` read it so. This departs from
the
[objects contract](../../objects-capabilities/objects/contract.md#object-kinds-and-pools),
whose owner of a thread is the owner of its process, and from the
[creation contract](../../objects-capabilities/creation/contract.md#child-processes),
which occupies the process slot and the thread slot of a child with the
creator as their owner, as `Kernel.spawn` of the objects specification
does; the objects specification records no process of a thread. On the
states that the creation component produces, the owner of the thread slot
of a child is its creator, and that of the root's thread the kernel
domain, for which `State.ownerOf` gives none. So `State.PartyRuns` does
not hold of a running thread with its own process; `State.OwnersDistinct`
fails once a creator has two live children; `State.ReceiversWait` fails
once a thread waits in a receive, since its wait names an entry of the
table of its own process, not of its owner; and `State.RepliesHeld` fails
once a call is delivered, since the delivery installs the reply
capability in the table of the server's own process, not of its owner.
The statements that take `State.PartyRuns`, those of `call`, `receive`
and `reply` through `State.Step` and `BadgesFromCapability`, therefore do
not yet apply to the calls of such a thread, nor those that take
`State.Holds` to a state where a creator has two live children, a thread
waits in a receive or a call is delivered; the builder of the tests gives
each thread its own process as owner and so builds states of this
reading. The statements of [Composition](#composition) take the process of
each thread as a parameter and so speak of these states too.
Aligning the reading with those contracts, by a process of a
thread in the objects specification or in this one, is left to the proof of
object lifetimes, waits and sequential composition, by release 0.2; it
changes `State.ownerOf` and the invariants that read it. The
[lifecycle specification](../../objects-capabilities/lifecycle/specification.md)
already holds the process of each thread beside its owner.

### Properties

[`Properties.lean`](../../../../verification/Krepi/SpecProperties/Ipc/Properties.lean):
the cross-cutting properties, each a registered statement. The module
imports `Invariants`, whose invariants `WritesWithinKeys` and
`BadgesFromCapability` take as premises, as the statements of preservation
do: on a state where they hold, the thread slot numbers that the endpoint
slots, the thread slots and the dispatch hold, the first and last call of
a queue, the receiver, the served call, the links of a queue and the
current thread, are below the thread capacity, and every loan is to the
slot of a bound thread, so the reference that the budget-ledger layer forms
of a slot number, of 32 bits, names the slot of its key. The thread that an
endpoint is bound to is a reference that the well-formed state does not
bound (`Endpoint.shaped`), and the thread of a party is an argument: the
statements that read the slot of the thread of a party take
`State.PartyRuns`, whose live thread and dispatch put it within the thread
pool. It imports the composed layer of the capabilities component as well,
`Krepi.Spec.Capabilities.Composed`, for one more premise of the parts of
`WritesWithinKeys` for `call` and `receive`: that the capabilities are
those of a reachable state of that layer. Their delivery of a move deletes
the source, and the deletion of the last capability of an endpoint or a
notification releases the object as `release` of the objects component
does, which clears the quota record of its slot; that record is clear only
by an invariant of the objects layer, which holds on those states, so the
write leaves it as it was there alone, as the
[capabilities specification](../../objects-capabilities/capabilities/specification.md#properties)
states its own property on its reachable states. The other five entries
write the capabilities component only in the deletion of the reply
capability by `reply`, which releases no object, so their parts take no
such premise. `Writes s s'` is a successful call of a write entry with any
arguments.

| Property | States | Requirements | Contract |
| --- | --- | --- | --- |
| `LoansKeepBudgets` | No write entry changes a holding of the ledger, the unallocated holding of each class and the holdings of each record, so the total of the budgets stays the same while contexts are lent and withdrawn and no credit is copied | [IPC-R07](requirements.md#ipc-r07) | [Budget lending](contract.md#budget-lending) |
| `WalkBounded` | The walk of the check of a cycle visits at most its bound plus one threads and reads at most two items for each | [IPC-R03](requirements.md#ipc-r03) | [Work bounds](contract.md#work-bounds) |
| `DrainTerminates` | A step of a drain that gives `more` lowers the number of the waits on the endpoint, at most the thread capacity, on an endpoint whose receiver, first queued call and served call are as the drain reads them (`drainReady`) | [IPC-R09](requirements.md#ipc-r09) | [Release and peer closure](contract.md#release-and-peer-closure) |
| `WritesWithinKeys` | On a well-formed state where the functional invariants hold, and for `call` and `receive` where the capabilities are those of a reachable state of the composed layer of the capabilities component, each write entry that succeeds leaves every item outside the keys of its write set as it was (`State.SameOutside`) | [IPC-R11](requirements.md#ipc-r11) | [Check and execute](contract.md#check-and-execute) |
| `OutcomesFinal` | A settlement of a thread whose call or receive has ended, a deletion of a reply capability of an ended call and a step of a drained endpoint write nothing, so a later event leaves an earlier outcome as it was | [IPC-R08](requirements.md#ipc-r08) | [Settlement of a call](contract.md#settlement-of-a-call) |
| `RepliesOneShot` | A reply deletes its reply capability, which no later lookup finds, and raises the reply generation of the caller, as every other end of a delivered call does | [IPC-R04](requirements.md#ipc-r04) | [Replies](contract.md#replies) |
| `BadgesFromCapability` | On a well-formed state where the functional invariants hold, a call of a running party gives a waiting receiver the badge of the capability that its lookup finds and its words, or keeps both in its reply record in the queue, and a receive of a running party that delivers a call takes it from the queue of the endpoint that its lookup finds, serves it and gives the badge and the words that its reply record keeps, for every value of the words and the other arguments | [IPC-R05](requirements.md#ipc-r05) | [Badges and sender identity](contract.md#badges-and-sender-identity) |

That a failure changes nothing holds in the specification by the type of a
result: an entry that fails returns an error and no state, and
`check_receiver` and `has_call` return values and no state, so the caller
keeps the state that it had. `WritesWithinKeys` states what the types do
not, that an entry that succeeds writes only the items that its write set
names, on the states where the invariants hold and, for `call` and
`receive`, where the capabilities are those of a reachable state of the
composed layer of the capabilities component. The walk is bounded by its
fuel (`WalkBounded`) and ends before it on the states where `State.Acyclic`
holds; the termination of a drain is stated as one step that lowers a
measure within a bound. That every walk from a reachable state ends within
the thread capacity steps, and that a drain gives `drained` within the
thread capacity plus one steps, follow from these with `State.Acyclic` and
the preservation statements; a call made between the
steps of a drain adds no wait, since the composer passes the endpoint of an
owner in its destruction as not served and the call ends at once with
`PeerClosed`. In the code, the refinement theorems of the target `ipc`
state that a write entry which fails returns nothing else and writes
nothing ([obligations](proof.md#ipc)), under premises that exclude the
errors of its write phase
([errors after a write](proof.md#errors-after-a-write)) and, for six of the
nine entries, under [assumptions](proof.md#assumptions) that no theorem of
that target proves.

### Composition

[`Composition.lean`](../../../../verification/Krepi/SpecProperties/Ipc/Composition.lean):
one invariant of the whole state between two transactions, and six statements
on it, each proved. The definitions take the process of the thread of each
thread slot as a parameter, `own`, in the place of its owner, which is the
process that created it. The composer gives `own`; no field of the state
holds it, and nothing here compares it with the object
table.

| Definition | States |
| --- | --- |
| `State.HomesDistinct`, `State.RepliesHeldIn`, `State.PartyRunsIn`, `State.StepIn` | `State.OwnersDistinct`, `State.RepliesHeld`, `State.PartyRuns` and `State.Step` with the process by `own` in the place of the owner |
| `State.ReceiversWaitIn` | `State.ReceiversWait` in the same way, and that the bound thread of an endpoint with a receiver is live |
| `State.InFlightHeld` | Of each thread that waits in a call or in a receive (`State.InFlight`): the endpoint of its wait is live and the reference its present one; every entry of the wait is live and lies in the table of the process of the thread; and the first is a capability to that endpoint |
| `State.TransfersListed` | The source of the transfer of a queued call is an entry of its wait, and that of a move is not the first |
| `State.ServersLive`, `State.ThreadPoolsAgree` | The server of every delivered call is live; the object tables of the capabilities state and of the budget-ledger layer have one thread pool |
| `State.Sound` | All of these but `State.PartyRunsIn` and `State.StepIn`, with the ten invariants of `State.Holds`, the three that read the owner over `own`; and the well-formed state of `ipc`, of the capabilities with their object table and of the budget-ledger layer, with the functional invariants of these two components |
| `State.Marked`, `State.Below`, `State.Through` | A capability `r` is live and marked for revocation; another is live and descends from `r`; a thread waits in a call or in a receive through one below `r` |
| `State.left` | The state that a receive leaves when its result is not written back: the calls that it refused have ended |
| `State.OneUser` | Of the live threads whose contexts belong to one thread, at most one can run |
| `Period` | A sequence of write entries and of steps of other components, which leave the budget-ledger layer as it was or make one `spawn`, `reap` or `account` of it |

| Statement | Says |
| --- | --- |
| `BootSound` | The state after the boot is sound, for every `own` that gives no two thread slots the same process slot |
| `StepSound` | A write entry that succeeds with the premises of `State.StepIn` keeps the state sound, for the same `own` |
| `RevokeStepSound` | A step of the revocation of a live, marked `r` keeps it sound when no call and no receive waits through the subtree; every capability on which a call or a receive waits is live after it, and a step that completes the revocation leaves nothing below `r` |
| `NoNewThrough` | While `r` is live and marked, no write entry makes a thread wait through its subtree that did not before |
| `SoundOneUser` | A sound state keeps `State.OneUser` |
| `PeriodKeepsTotals` | Over a `Period` from a sound state the cap of each class stays, the holdings with the unallocated one add up to it, and every loan matches the source of the thread that holds it |

They speak of the specification alone; the statements on the code that take
`State.Sound` are on the [proof path](proof.md#composition). No step of
another component than that of a revocation is said to keep it, nor a change of
`own`. `State.Sound` holds of states that no run of the kernel reaches. It says
nothing of the pause of a thread, of the wait sets, of a bound of a quota from
above or of the owner of the dispatch, and not that a thread which waits is
live.

### Specification tests

[`Stp.lean`](../../../../verification/Krepi/SpecTests/Ipc/Stp.lean): for
each requirement, one input that the specification must accept, with the
result that it must give, and one that it must reject, with the error or
the outcome that it must give. Each test is a proposition, registered in
`statements.json` with its theorem in `Krepi.Proofs.Ipc.Stp`, and quotes
the words of the criterion of its requirement that it instantiates. The
expected results are literals written from the requirements and the
contract; none is computed by the specification. A case runs its steps on
a fixture of
[`Builder.lean`](../../../../verification/Krepi/SpecTests/Ipc/Builder.lean):
`F`, the fixture of the prototype's IPC tests, with the threads A, B, S,
D and O in thread and process slots 1 to 5 at generation 1 and O's
endpoint E in endpoint slot 0, bound to S; or `F10`, of ten threads with
nine endpoint slots and tables of 4 slots, for a chain of nested calls. An
entry by a thread first makes it the current thread. The criteria of
IPC-R08 and IPC-R10 name events of one transition: an expiry in the same
transition as another event is the settlement with `Timeout` that the
composer makes first, a step of its own, and the end of a pause by
revocation is the waits component's, so the test of IPC-R10 shows the
pause that the settlement records and the removal of the capability.

| Requirement | Test | Input | Result |
| --- | --- | --- | --- |
| [IPC-R01](requirements.md#ipc-r01) | Accepted: `EndpointsAccepted` | The receive of S, the bound thread, and `check_receiver` of S; A's call | The receive blocks and `check_receiver` accepts; A's call is delivered at once with the reply capability `1@1`, the badge 0 and A's words |
| [IPC-R01](requirements.md#ipc-r01) | Rejected: `EndpointsRejected` | A's receive through a capability with RECEIVE and `check_receiver` of A; A's call after the reap of S | `NotReceiver` twice; the call ends at once with `PeerClosed`, the queue empty and A without a call |
| [IPC-R02](requirements.md#ipc-r02) | Accepted: `CallsAccepted` | Three calls of A and B with their badges, the first ended by its reply; a receive before a call and one after it | S takes B's call and then A's second, each with its badge and words; the two receives give the same results |
| [IPC-R02](requirements.md#ipc-r02) | Rejected: `CallsRejected` | A call through S's capability, a receive through A's, a call through a capability to a thread | `PermissionDenied`, `PermissionDenied`, `WrongType` |
| [IPC-R03](requirements.md#ipc-r03) | Accepted: `CyclesAccepted` | The calls of the cycle test after A's call has ended with `Timeout` | S's call queues, and the walk from every thread ends |
| [IPC-R03](requirements.md#ipc-r03) | Rejected: `CyclesRejected` | S's call that closes the cycle S, A, B; S's call to E | `Cycle`; `SelfCall` |
| [IPC-R04](requirements.md#ipc-r04) | Accepted: `RepliesAccepted` | S's reply to A's delivered call | A's call ends with the words, the slot of the reply capability is empty, and A's reply generation is 2 |
| [IPC-R04](requirements.md#ipc-r04) | Rejected: `RepliesRejected` | A reply after a timeout, a kill, a revocation and a peer closure; a second reply; the old `1@1` after A's next call | `ReplyGone` four times; `NoCapability`; `ReplyGone` |
| [IPC-R05](requirements.md#ipc-r05) | Accepted: `BadgesAccepted` | B's call through its capability with the badge 20, whose words hold A's badge 10 | S receives the badge 20 and the words 10 and 10 |
| [IPC-R05](requirements.md#ipc-r05) | Rejected: `BadgesRejected` | B's call through a capability without a badge; the counterexample of the contract, B's call through its capability with the badge 5 in its slot 5 whose words are A's badge 9 and the value of A's handle `6@1` | The badge 0; the badge 5 and the words unchanged, not the badge of the words |
| [IPC-R06](requirements.md#ipc-r06) | Accepted: `TransferAccepted` | A's call with a copy of its `0@1`, queued, then S's receive; a move of A's `1@1` delivered at once | No result and an empty slot 2 before the receive; then the words and the copy in slot 2, with A's source kept; the move fills S's slot 2 and empties A's slot 1 |
| [IPC-R06](requirements.md#ipc-r06) | Rejected: `TransferRejected` | A move of the capability of the call; a source without GRANT; the rights 0 | `SelfTransfer`, `PermissionDenied`, `InvalidRights` |
| [IPC-R07](requirements.md#ipc-r07) | Accepted: `LendingAccepted` | S serving A's call; its reply, A's `Timeout` or the drain of E; A's `Timeout` in nested calls | S runs on A's context at the depth 1, then on its own with A ready; D keeps the context that S lent after S lost B's |
| [IPC-R07](requirements.md#ipc-r07) | Rejected: `LendingRejected` | A ninth nested delivery on `F10`; a receive of S while it serves A's call | `LoanDepth`; `ReplyPending` |
| [IPC-R08](requirements.md#ipc-r08) | Accepted: `DeadlinesAccepted` | After the expiry of A's delivered call at 10, a reply, a kill and a drain at 10 and a later reply | `ReplyGone`; A's `Timeout` stays |
| [IPC-R08](requirements.md#ipc-r08) | Rejected: `DeadlinesRejected` | A call and a receive with the deadline 10 at 10; a settlement of A after its `Timeout` | `Timeout` at once, the call changing nothing but A's dispatch; `none` |
| [IPC-R09](requirements.md#ipc-r09) | Accepted: `ClosureAccepted` | The steps of the drain of E with B's queued call and A's served call, and D's call made between the steps, which the composer passes E as not served; the step with S's waiting receive | D's call ends at once with `PeerClosed` and adds no wait; B's and A's calls end with `PeerClosed`, then `drained` with S; S's receive ends with `PeerClosed` |
| [IPC-R09](requirements.md#ipc-r09) | Rejected: `ClosureRejected` | D's call after the drain of E and the reap of S; a step on a reference of another pool and on a stale endpoint | `PeerClosed` at once; `WrongPool`; `StaleReference` |
| [IPC-R10](requirements.md#ipc-r10) | Accepted: `RevocationAccepted` | A's call through a send capability derived from its `3@1`, settled with `Revoked` | `Revoked`; A blocked with the pause on `1@1` and no call |
| [IPC-R10](requirements.md#ipc-r10) | Rejected: `RevocationRejected` | A's call through `1@1` after the revocation removed it; `Revoked` of a thread with no call or receive | `NoCapability`; `none` |
| [IPC-R11](requirements.md#ipc-r11) | Accepted: `NoChangeAccepted` | A refused call, receive and reply between the steps of a case | The state of the fixture as it was, and S takes A's call as without them |
| [IPC-R11](requirements.md#ipc-r11) | Rejected: `NoChangeRejected` | One refused entry for each of `InvalidHandle`, `StaleHandle` and `NoCapability` of a call, `InvalidSlot`, `SameSlot` and `SlotOccupied` of a receive, `WrongPool` and `StaleReference` of a settlement and `WrongPool` of `init_endpoint` | Each error with no state |

### Witnesses

[`Witnesses.lean`](../../../../verification/Krepi/Spec/Ipc/Witnesses.lean):
the 79 theorems that witness that the specification is not vacuous
([specifications](../../../formal-verification.md#specifications)). For
each of the 9 functions of lines 111 to 119 of the entry table, one input
on which it succeeds, with the values that it gives (`<function>Ok`); and
for each of the 51 errors that the contract gives a function, one input on
which it fails with that error (`<function><Error>`), 16 of `call`, 15 of
`receive`, 9 of `reply`, 3 of `check_receiver` and 2 of each of
`init_endpoint`, `settle`, `drain_step` and `has_call`; `reply_deleted` has
none. Seventeen witnesses give the order of the errors: for each pair of
consecutive checks of `call` and `receive` whose errors differ, and within a
check where the contract orders two errors, an input that breaks both, with
the error of the earlier, such as `callCycleBeforeWaitGeneration` and
`receiveNotReceiverBeforeReplyPending`; so do `reply`, whose lookup comes
before its check of the generation, and `check_receiver`, whose resolution
comes before its check of the binding. `callEndpointBeforeSource` gives
both cases of two failed lookups, at different places and at the same
place; `SlotOccupied` and the `GenerationExhausted` of a retired slot
cannot hold for one slot, since a filled slot is not retired, so
`receiveReplySlotBeforeTransferSlot` takes them on the two slots. Every
pair can hold together on one input, so no witness of the order is dropped.
Within check 4 of `call` the contract decides `SelfCall` first and walks
only from another bound thread, so `SelfCall` and `Cycle` are two cases of
one check that never hold together on one input, and `callSelfCall` and
`callCycle` give one each. `notAlwaysRejecting` and `notAlwaysSucceeding`
refute the two variants that reject or accept every input. The inputs are
the states of the composed witnesses and states that change one of them,
some into states that no sequence of entries makes but that the entries
take: a reply or wait generation of $2^{64} - 1$, a source whose path holds
sixteen references, a loan at the depth 8, a capability marked for
revocation or the source of a pending move, and a reply capability without
REPLY.

The 10 theorems at the end of `Composed.lean`, in
`Krepi.Spec.Ipc.ComposedWitnesses`, witness ten forms of the projection on
the table of a record with `processes=4 threads=4 endpoints=3
notifications=1 device_grants=1 capability_slots=4 vm_regions=1` and the
ledger `period=100 caps=20/50/20 margin=10 epoch=0`: the root's thread R
and the threads A, B and C in thread slots 0 to 3, their processes in
process slots 1 to 3, and the endpoints E0, E1 and E2 in endpoint slots 0
to 2, bound to B, C and A. They are a call that ends at once with no
step, a queued call with its `account`, a call delivered at once with
`deliver` and `account`, a blocked receive with its `account`, a receive
that takes a call with `deliver` and the `account` of its requeue, the end
of a queued call whose delivery a receive refuses, its source released,
with no step, a reply with `finish` and the `account` of its requeue, the
settlement of a queued call with no step, the settlement of a delivered
call with `finish`, and the settlement of a delivered call whose receiver
has lost the context upstream with no step; no witness shows `finish` then
`account` at the end of a delivered call whose last thread withdrawn runs.
The 2 theorems at the end of `Tokens.lean`, in
`Krepi.Spec.Ipc.TokenWitnesses`, show that with the tokens of the executing
CPU `settle` and `drain_step` are the entries, on
every state and input, and without the token of the endpoint are not
enabled. They are registered with their modules,
not with the target. Every witness is proved in its module, by
`decide +kernel` or, for the tokens, by `rfl` and its cases, and its
expected values are literals worked out from the contract.

## Design decisions

### Readings of the contract

Where the contract leaves a rule open, the specification takes the reading
below.

| Reading | Contract | Basis |
| --- | --- | --- |
| The entries by a thread take a `Party`, the reference of the thread and of its process, which the composer passes; the process of a thread is not a field of the local abstraction. The receiver of a delivery at once is found as the process of the entry reference through which it waits | [Terms](contract.md#terms); [Calls and receives](contract.md#calls-and-receives) | The dispatch of a system call names the running thread and its process; the wait record holds the entries of the wait |
| Whether an endpoint is served is an input of `call` and `receive`, quantified over both values | [Entry points](contract.md#entry-points); [Extractability](contract.md#extractability) | "Whether an endpoint is served is a state of the lifecycle component, in layer 7, which the composer passes as a value" |
| The status in `x0` is a value of `IpcStatus`, and the values take `x1` to `x5` in the order of the results table; their numeric values and registers belong to the ABI inventory | [Results](contract.md#results) | The ABI inventory holds the numbers of the statuses and the registers of the results |
| When both lookups of a call fail, the error of the earlier place in the order of errors decides: the resolution of a handle at 3, rights at 4, the state of an object at 6 and a shared capacity at 8; at the same place that of the endpoint | [Calls and receives](contract.md#calls-and-receives), check 2; [Errors](contract.md#errors), Order | The [order of errors](../../runtime-sdk/dispatch/contract.md#order-of-errors) of the dispatch contract, whose rules place each argument and each composed check, and the order of errors of the security model, which places the errors and not the arguments |
| The walk counts queued and delivered calls and does not read the time; the order of the settlement of expired waits within a transition is the composer's | [Calls to oneself and cycles](contract.md#calls-to-oneself-and-cycles) | "A wait whose deadline has expired settles before the operation of its transition, so its edge is gone when the walk runs" |
| The walk and the calls that a receive takes are bounded by the thread capacity; a walk that reaches its bound accepts and a receive that reaches it blocks, which no state that the entries reach has | [Work bounds](contract.md#work-bounds) | `State.Acyclic`, `WalkBounded` and `State.QueuesLinked` |
| `scheduler::requeue` charges only the current thread, a step `account`; a ready thread moves to another queue, which is not modelled, and charges nothing. So the end of a delivered call by `settle`, `reply_deleted` or `drain_step` makes `account` only when the last thread withdrawn runs | [Budget lending](contract.md#budget-lending) | The scheduler's [blocking and readiness](../../scheduling/scheduler/contract.md#blocking-and-readiness): the charge of a requeue is that of the dispatch that it continues |
| The end of a delivered call makes `finish` only when its server holds a context that a thread lent to it in the loan relation of the budget-ledger layer, so no `finish` gives `noLoan` | [Budget lending](contract.md#budget-lending) | "A receiver whose withdrawal gives `none` has lost the context to the end of a call upstream, which withdrew the chain with it" |
| `init_endpoint` resolves the thread alone and writes the endpoint slot by the slot number of its reference, without resolving it: the creation occupies the slot in the same write set | [Entry points](contract.md#entry-points); [Endpoint queues](contract.md#endpoint-queues) | "in the write set that occupies the slot of a new endpoint" |
| The errors of the checks of the capabilities component map to the errors of this page; an error of an entry of another component in the write phase is carried as it is in `object`, `capability` or `ledger`, which the invariants exclude | [Check and execute](contract.md#check-and-execute), Reads that decide the effect | "decide what an entry does, not whether it fails after its checks, and cannot fail" |
| The check before a settlement that no revocation through the wait has become pending is not modelled: with one CPU it always passes. `source_ready` writes the completion and the readiness of the bound thread, not the report of the wait set; without a dispatch, `block` only blocks its thread | [Determinism](contract.md#determinism), Several CPUs; the [waits contract](../waits/contract.md#wait-records) | One CPU; the local abstraction holds no report of a wait set |
| The read entries give no state, so that they change nothing holds by their types and needs no statement | [Entry points](contract.md#entry-points) | "Read entry" |
| A process has one thread, and the threads are told apart by the process slot of their owners (`State.OwnersDistinct`), since a lookup reads the table of a process slot. The owner of a thread slot is read as the process of the thread itself, which departs from the objects and creation contracts, whose owner of a thread is the creator of its process; the alignment is left to the proof of object lifetimes, waits and sequential composition, by release 0.2 ([invariants](#invariants)) | [Replies](contract.md#replies) | The requirements' [scope](requirements.md#scope): "A process has one thread" |
| The per-thread fields of a reply record are covered, while the thread waits, by the token of the endpoint of its wait, and `serving` by the token of the thread slot of the server | [State fields](contract.md#state-fields) | The rows of the reply record and of the endpoint fields |
| The feature document `krepi.kernel.ipc` covers the component, and the statements name it | [Requirements](requirements.md) | The key `features` of the page |

### Vector notation

The vector file holds the cases of
[legacy test vectors](contract.md#legacy-test-vectors): one line for each
step of a test and each value that its row asserts, with the output that
it asserts, in the order of the test. An input holds the whole test up to
the case, fields separated by single spaces:

| Field | Meaning |
| --- | --- |
| `fixture=` | `ipc`, the fixture of the prototype's IPC tests: the threads A, B, S, D and O in thread and process slots 1 to 5, with tables of 12 slots, O's endpoint E in endpoint slot 0 with S's thread bound, `0@1` of A, B and D a capability to E with SEND and GRANT and `0@1` of S one with RECEIVE; or `abi`, the fixture of the prototype's tests of the ABI of IPC: the threads C, S, N and X in slots 1 to 4, with tables of 12 slots, S's endpoint E in endpoint slot 0 with S's thread bound, `4@1` of S a capability to E with every right, `0@1` of S one with RECEIVE, and `0@1` of C one with SEND, GRANT and REVOKE and the badge 9833440827789222417, which S derived from `4@1` and moved to C. The root's thread R is in thread slot 0 |
| `do=` | The earlier steps of the test, `-` for none, joined by `;`, run in order, their outputs dropped |
| `call=` | The step of the case |

A step is `<name>(<arguments>)`, the arguments joined by `,`. A thread is
a name of its fixture, `R`, or a reference `<pool>:<slot>:<generation>`,
with the pool numbers 1 to 6 of the process, thread, endpoint,
notification, device-directory and device-grant pools; an endpoint is
`E`, `3:0:1`, or a reference; a handle is `<slot>@<generation>`, and
`<handle>~<badge>` is a send capability with that badge, which the caller
derives from the handle with SEND into its lowest empty slot from slot 5
before the call; a rights mask is a decimal value, `all`, or names joined
by `+`. The steps of this component, each by a thread at a time `<t>`,
which it first makes the current thread:

| Step | Entry |
| --- | --- |
| `call(X,<handle>,<w0>,<w1>,<deadline>,<t>)` | `call` |
| `receive(X,<handle>,<deadline>,<t>)`, or with `,<reply>,<transfer>` | `receive`, into the reply slot 1 and the transfer slot 2 unless named |
| `reply(X,<handle>,<w0>,<w1>,<t>)` | `reply` |
| `settle(X,<outcome>,<t>)` | `settle`, with `timeout`, `cancelled` or `revoked:<slot>@<generation>`, the entry of that slot of X's table |
| `reply_deleted(X,<generation>,<t>)` | `reply_deleted` |
| `drain_step(<endpoint>,<t>)`; `drain(<endpoint>,<t>)` | One step of a drain; the steps until `drained` |
| `init_endpoint(<endpoint>,X)`, `check_receiver(<endpoint>,X)`, `has_call(<endpoint>)` | The three entries |

The steps of the other components, as their composers make them:
`add(<owner>,<bound>,<callers>)`, the creation of an endpoint with a
capability to it with RECEIVE in slot 3 of the table of the bound thread's
process and one with SEND and GRANT in slot 4 of each caller's, the
callers joined by `+`, `-` for none; `release(<endpoint>)`; `reap(X,<t>)`
and `respawn(X)`; `install(X,<slot>,<reference>,<kind>,<rights>)`;
`derive(X,<handle>,<rights>,<slot>)`, with `,<badge>` for a badge;
`send(X,<handle>,<rights>,Y,<slot>)` and `move(...)`; `close(X,<handle>)`;
`revoke(X,<handle>)`, the calls of `revoke` until completion; and
`reply_generation(X,<generation>)`, which a test sets. The reads of a
test: `result(X)`, `received(X)`, `registers(X)`, `state(X)`, `run(X)`,
`serving(X)`, `source(X)`, `generation(X)`, `deadline(X)`, `pause(X)`,
`slot(X,<slot>)`, `badge(X,<slot>)` and `idle(<endpoint>)`.

The output of `call` is `queued` or `delivered` for a call that blocks,
the outcome for one that ends at once, or `err=<error>`; of `receive`,
`ok reply=<handle> badge=<badge> words=[<w0>, <w1>] transfer=<handle>`,
the handle 0 written `0`, `blocked`, the outcome or the error; of `reply`,
`ok`; of `settle` and `reply_deleted`, `settled` or `none`; of
`drain_step`, `more` or `drained bound=<reference>`, and of `drain` the
last; of `has_call`, `has_call=true` or `has_call=false`; of `add`,
`object=<reference>`; of `install`, `derive`, `send` and `move`,
`handle=<handle>`; and of the other steps `ok`. The reads give
`reply [<w0>, <w1>]`, the outcome, `err=<error>` or `none` for a result;
`x0=<status> x1=<n> ... x5=<n>` for the registers; `none`, `queued` or
`delivered` for a state; `running`, `ready` or `blocked`;
`serving=<reference>`, `source=<reference> depth=<n>`,
`generation=<n>`, `deadline=<n>`, `pause=<slot>@<generation>`, with
`none` where there is none; `state=<state> generation=<n>` for a slot;
`badge=<n>`; and `idle` or `busy`. An input whose fixture cannot be
built, or that names an unknown step, thread, endpoint, handle, kind or
rights, or a step of the other components that fails, gives `malformed`.
The replay writes each output in this canonical form, so that the driver
compares it with the expected output as text.

An expiry in the same transition as another event is the settlement with
`Timeout` that the composer makes first, a step of its own before that
event; the kill of a thread is `settle` with `Cancelled`; and the
destruction of a process is its kill, the drains of the endpoints that it
owns or that its thread is bound to, and its reap. Three readings of the
fixtures: the capability `0@1` of S in the `abi` fixture, with RECEIVE, is
installed directly and is not derived from `4@1`, so that the revocation
of `4@1` removes C's capabilities and leaves S's receive, as the rows of
`abi-ipc-authority-7` give; the table of X, of 8 slots in the prototype,
has the 12 slots of every table, since `capability_slots` is one value for
all tables, and no case of X uses a slot beyond 0; and the owner of an
endpoint that `add(R,…)` creates for the root is the reference of process
slot 0, which only decides which endpoints the destruction of a process
drains, a step that the vectors make explicitly. The value `served` of a
call or a receive is whether the bound thread of its endpoint lives, as the
composer passes it; the owner of an endpoint is not alive from the start of
its destruction, so a call made between the steps of that destruction is
passed the endpoint as not served, which no case of the vectors makes and
the specification test of IPC-R09 does. And the send capabilities `0@1` of
A, B and D in the `ipc` fixture, which the contract names send
capabilities, hold GRANT beside SEND, which the cases of a transfer and of
a derivation from them need.

### Vector disposition

Of the 48 vectors of [legacy test vectors](contract.md#legacy-test-vectors),
the vector file holds 41, in 345 cases, and names the 7 that do not apply
with their reasons.

| Disposition | Vectors | Reason |
| --- | --- | --- |
| Replayed, 38 | `ipc-admission-1` to `-7`; `ipc-closure-1` to `-4`; `ipc-lifetime-1` to `-4` and `-6`; `ipc-ordering-1` to `-5` and `-7`; `abi-ipc-authority-1`, `-2`, `-4`, `-5` and `-6`; `abi-ipc-lifecycle-1` to `-7` and `-9`; `abi-ipc-validation-3`, `-5` and `-6` | Every case of an entry of this component is a line |
| Replayed in part, 3 | `abi-ipc-authority-3`; `abi-ipc-authority-7`; `abi-ipc-validation-4` | The first: the lookup of a thread capability for the query of a thread is an operation of the lifecycle component; the call and the receive through it are lines. The second: the removal of the pause by the step of the revocation that removes the capability is the waits component's; the end of C's call with `Revoked`, the pause, the revocation, the receive that blocks and the refused call are lines. The third: the earliest deadline of the CPU is the waits component's; the queued call and the deadline of its wait, all 64 bits, are lines |
| Not applicable, 7 | `ipc-lifetime-5`; `ipc-ordering-6`; `abi-ipc-lifecycle-8`; `abi-ipc-validation-1`, `-2`, `-7` and `-8` | A result is written into the saved context at the end of a wait and never taken, so the prototype's take and its error do not exist; the time does not decrease within a boot, a premise that no entry checks, and no operation closes an endpoint; the version, the operation number and the reserved registers are refused by the [dispatch component](../../runtime-sdk/dispatch/contract.md#vectors-of-other-pages) before any entry of this page; the prototype's second dispatcher does not exist; and the numbers of the operations and statuses belong to the ABI inventory |

The 21 vectors of the [waits contract](../waits/contract.md#legacy-test-vectors)
whose entry is on this page are not in the file: they are the waits
contract's, and are replayed with its vectors. The comments of the vector
file name the source of each vector, its number of cases and the part
that a vector replayed in part leaves out. The replay module checks one
case of each of the 41 replayed vectors in a guard, and the whole file is
replayed through the same `replay` by the driver of
`cargo xtask formal vectors`, which compares each output with that of the
host tests ([host results](../../../formal-verification.md#host-results)).

## Contract correspondence

Each row of lines 111 to 119 of the [entry table](contract.md#entry-points)
and the Lean definitions that state its function, below `Krepi.Spec.Ipc`:

| Line | Entry | Lean |
| ---: | --- | --- |
| 111 | `ipc::init_endpoint` | `State.initEndpoint`, `initEndpointKeys` |
| 112 | `ipc::call` | `State.call` with `checkTransferForm`, `State.lookupCall`, `State.checkCycle`, `State.transferOf`, `State.deliverAtOnce`, `State.queueCall` and `State.deliver` |
| 113 | `ipc::receive` | `State.receive` with `State.receiveChecks`, `State.receiveBlocks`, `State.takeCall`, `State.deliverQueued`, `State.endQueued` and `State.blockReceive` |
| 114 | `ipc::reply` | `State.reply` with `State.endDelivered` and `State.withdrawChain` |
| 115 | `ipc::settle` | `State.settle` with `State.endQueued`, `State.endDelivered` and `State.endReceive` |
| 116 | `ipc::reply_deleted` | `State.replyDeleted` with `State.endDelivered` |
| 117 | `ipc::drain_step` | `State.drainStep` with `State.servedCall?` |
| 118 | `ipc::check_receiver` | `State.checkReceiver` |
| 119 | `ipc::has_call` | `State.hasCall` |

The rules of the contract and the definitions that state them:

| Contract | Lean |
| --- | --- |
| [Terms](contract.md#terms): endpoint, bound thread, call, receiver, reply record, reply capability, outcome, served | `Endpoint`, `Endpoint.bound`, `CallState`, `Endpoint.receiver`, `ReplyRecord`, the installation of `deliverCaps`, `SettleOutcome` and `IpcStatus`, the argument `served` |
| [Endpoint queues](contract.md#endpoint-queues) | `Endpoint`, `State.queue`, `State.pushQueue`, `State.unlinkQueue`, `State.initEndpoint`, `State.hasCall`; `State.QueuesLinked` |
| [Calls and receives](contract.md#calls-and-receives) | `State.call`, `State.receive`, `State.checkReceiver`; `State.ReceiversWait`, `State.CallsWait`, `State.WaitsBlock` |
| [Delivery](contract.md#delivery) | `State.deliver`, `State.deliveryChecks`, `deliverCaps` |
| [Results](contract.md#results) | `Results`, `Results.replied`, `Results.received`, `SettleOutcome.results` |
| [States and transitions](contract.md#states-and-transitions) | `CallState`, the reply record's `slots` and `serving`, `WaitKind`; `State.ServingMatches` |
| [Bound thread](contract.md#bound-thread) | `State.initEndpoint`, check 3 of `receive`, `State.checkReceiver` |
| [Calls to oneself and cycles](contract.md#calls-to-oneself-and-cycles) | `Walk.lean`; `State.Acyclic`, `WalkBounded` |
| [Replies](contract.md#replies) | `State.reply`, `State.replyDeleted`, `State.endDelivered`; `State.RepliesHeld`, `State.OwnersDistinct`, `RepliesOneShot` |
| [Badges and sender identity](contract.md#badges-and-sender-identity) | The badge of the lookup that `State.lookupCall` gives, kept by a queued call and delivered by `Results.received`; `BadgesFromCapability` |
| [Capability transfer](contract.md#capability-transfer) | `TransferArg`, `QueuedTransfer`, `State.transferOf`, the reservation and commit of `deliverCaps`, `State.deliverWait`; `State.TransfersCommitted` |
| [Budget lending](contract.md#budget-lending) | `State.deliver` with the step `deliver`, `State.withdrawChain` with the step `finish`, `State.block` and `State.requeue` with the step `account`; `State.LoansFollowCalls`, `LoansKeepBudgets`, the composed layer |
| [Settlement of a call](contract.md#settlement-of-a-call) | `State.settle`, `SettleOutcome`; `OutcomesFinal` |
| [Release and peer closure](contract.md#release-and-peer-closure) | `State.drainStep`, `State.replyDeleted`, the argument `served`; `DrainTerminates` |
| [Errors](contract.md#errors) | `IpcError` with `place`, `first`, `ofObject` and `ofCapability`; the order of each entry is that of its definition; the order witnesses |
| [Check and execute](contract.md#check-and-execute) | Each entry checks every rule before it returns a state; `Key`, the key lists of the entries and `State.SameOutside`; `WritesWithinKeys` |
| [Work bounds](contract.md#work-bounds) | `MESSAGE_WORDS`, `State.walkBound`, the fuel of the queue and of a receive, `MAX_LOAN_DEPTH`; `WalkBounded` |
| [Determinism](contract.md#determinism) | Every definition is a function of its arguments, the time and `served` among them; the order of the queue and of a drain |
| [State fields](contract.md#state-fields) | The transactions of `Tokens.lean` |

## Requirement correspondence

Each requirement, the definitions that state it, its registered
statements, its specification tests and its vectors. The last row is the
section of liveness, time and performance of the requirements, which has
no ID.

| Requirement | Stated by | Registered statements | Specification tests | Vectors | Not stated by the specification |
| --- | --- | --- | --- | --- | --- |
| [IPC-R01](requirements.md#ipc-r01) | `State.initEndpoint`, check 3 of `receive`, `State.checkReceiver`, the argument `served` of `call` | `State.ReceiversWait` and its statements | `EndpointsAccepted`, `EndpointsRejected` | `ipc-admission-4` and `-7`, `ipc-lifetime-2` and `-3`, `abi-ipc-authority-4` | That the binding holds back no reclamation and that the endpoint is not served once the bound thread's process has ended: the reclamation of the objects component and the state of the lifecycle component, carried by the proof of object lifetimes, waits and sequential composition by release 0.2 |
| [IPC-R02](requirements.md#ipc-r02) | `State.call`, `State.receive`, `State.queue`, `Results` | `State.QueuesLinked` and its statements | `CallsAccepted`, `CallsRejected` | `ipc-admission-1` to `-3`, `ipc-lifetime-4`, `abi-ipc-lifecycle-1` and `-2`, `abi-ipc-validation-4` and `-6` | The register form of the results at EL0, the ABI inventory's |
| [IPC-R03](requirements.md#ipc-r03) | `Walk.lean`, `State.checkCycle` | `State.Acyclic` and its statements, `WalkBounded` | `CyclesAccepted`, `CyclesRejected` | `ipc-admission-4` and `-5`, `ipc-ordering-7`, `abi-ipc-authority-6` | That an expired wait is settled before the operation of the transition, so that its edge is gone when the walk runs: the order of the composer, carried by the proof of object lifetimes, waits and sequential composition by release 0.2 |
| [IPC-R04](requirements.md#ipc-r04) | `State.reply`, `State.replyDeleted`, `State.endDelivered` | `State.RepliesHeld` and its statements, `RepliesOneShot` | `RepliesAccepted`, `RepliesRejected` | `ipc-admission-6`, `ipc-ordering-2`, `-3` and `-5`, `abi-ipc-lifecycle-2` to `-4`, `-6` and `-7` | - |
| [IPC-R05](requirements.md#ipc-r05) | `State.lookupCall`, `Results.received` | `BadgesFromCapability` | `BadgesAccepted`, `BadgesRejected` | `ipc-admission-1` and `-2`, `abi-ipc-lifecycle-1` | - |
| [IPC-R06](requirements.md#ipc-r06) | `State.transferOf`, `deliverCaps`, `State.endQueued` | `State.TransfersCommitted` and its statements; the statements of `call` and `receive` | `TransferAccepted`, `TransferRejected` | The vectors of transfers of the waits contract | - |
| [IPC-R07](requirements.md#ipc-r07) | `State.deliver`, `State.withdrawChain`, `State.block`, `State.requeue`; the composed layer | `State.LoansFollowCalls` and its statements, `<Entry>Projects`, `ProjectsReachable`, `BootLedgerReachable`, `LoansKeepBudgets` | `LendingAccepted`, `LendingRejected` | `ipc-admission-3`, `ipc-lifetime-2`, `abi-ipc-lifecycle-3` | The charges and effective classes of a loan, the budget-ledger component's |
| [IPC-R08](requirements.md#ipc-r08) | `passed`, `State.settle` | `OutcomesFinal` | `DeadlinesAccepted`, `DeadlinesRejected` | `ipc-closure-1` and `-4`, `ipc-ordering-1`, `-2`, `-4` and `-5`, `abi-ipc-validation-3`, `abi-ipc-lifecycle-6` and `-9` | That an expiry is settled before the operation of its transition, and that of several events of one transition the first decides: the order of the composer, which the vectors give as steps, carried by the proof of object lifetimes, waits and sequential composition by release 0.2 |
| [IPC-R09](requirements.md#ipc-r09) | `State.drainStep`, `State.replyDeleted`, the argument `served` | `DrainTerminates`, `OutcomesFinal` | `ClosureAccepted`, `ClosureRejected` | `ipc-closure-1` to `-4`, `ipc-lifetime-1` to `-3`, `abi-ipc-lifecycle-5` and `-6` | The release of an endpoint at its last capability or the destruction of its owner, the order of the steps of a destruction and that the endpoint is not served between them: the composition by the objects, capabilities and lifecycle components, carried by the proof of object lifetimes, waits and sequential composition by release 0.2 |
| [IPC-R10](requirements.md#ipc-r10) | `State.settle` with `Revoked`, `SettleOutcome.pause` | The statements of `settle` | `RevocationAccepted`, `RevocationRejected` | `abi-ipc-authority-7` | That the pause lasts until the step of the revocation that removes the capability: the composition of the waits and capabilities components, carried by the proof of object lifetimes, waits and sequential composition by release 0.2 |
| [IPC-R11](requirements.md#ipc-r11) | Every entry, whose failure returns its error alone | `WritesWithinKeys`, `OutcomesFinal` | `NoChangeAccepted`, `NoChangeRejected` | `ipc-admission-4` to `-7`, `ipc-closure-3`, `abi-ipc-authority-1` to `-3` and `-6`, `abi-ipc-validation-5` | The discard of the buffer and the fault-injection points, those of the objects component's [write-set transactions](../../objects-capabilities/objects/contract.md#write-set-transactions) |
| [Liveness, time and performance](requirements.md#liveness-time-and-performance) | Every definition is total and no entry loops; the walk, the calls of a receive and a withdrawal are bounded | `WalkBounded`, `DrainTerminates` | None | Every case returns | The time of an entry, and when a deadline expires, the waits component's timer |

### IPC-R01

[IPC-R01](requirements.md#ipc-r01), endpoints and their receive thread, is
`State.initEndpoint`, the only write of `bound`, check 3 of `receive` and
`State.checkReceiver`, which refuse every other thread with `NotReceiver`
and write nothing, and the argument `served`, with which a call to an
endpoint that is not served ends at once with `PeerClosed` and queues
nothing, for both of its values. `State.ReceiversWait` keeps the receiver
the bound thread. That the binding holds back no reclamation, and that the
endpoint is not served once the process of its bound thread has ended, are
the objects component's reclamation and the lifecycle component's state,
carried by the proof of object lifetimes, waits and sequential composition
by release 0.2 ([not proved](proof.md#not-proved)).

### IPC-R02

[IPC-R02](requirements.md#ipc-r02), calls and receives, is `State.call`
and `State.receive` with the queue of an endpoint: a message of two words,
the delivery at once to a waiting receiver or the queue in the order of the
calls, the receive that takes the first deliverable call without blocking,
and the six result registers. `State.QueuesLinked` keeps the links of each
queue, its first and its last thread; the order of the calls is that of
`State.pushQueue`, which appends at the tail, and `State.unlinkQueue`, which
takes a call out between its neighbours, and no statement states it for
every state: the test shows it for three calls of two callers, also after
a call has ended, and for a receive before a call and one after it, which
give the same results, and the vectors of the queue show it.

### IPC-R03

[IPC-R03](requirements.md#ipc-r03), calls to oneself and cycles, is
`State.checkCycle` before any write, with the walk of `Walk.lean`, which
counts queued and delivered calls and does not read the time.
`State.Acyclic` states that every walk ends within the thread capacity
steps on the states that the entries reach, with each thread at most one
outgoing edge since a thread has at most one live call; the last step of a
walk may reach a bound thread that is not live, and a walk that reaches the
caller, which runs and has no call, does so within the thread capacity less
one steps of the check. `WalkBounded` states that the walk reads two items
for each thread. That an
expired wait is settled before the operation of the transition is the
order of the composer, carried by the proof of object lifetimes, waits and
sequential composition by release 0.2 ([not proved](proof.md#not-proved)).

### IPC-R04

[IPC-R04](requirements.md#ipc-r04), one-shot replies, is `State.reply`,
which deletes the reply capability and raises the caller's reply
generation, every other end of a delivered call, which raises it too, and
`State.replyDeleted`, with `PeerClosed` for a live capability and `none`
otherwise. `State.RepliesHeld` and `RepliesOneShot` state that an old
reply capability never completes a later call and that a second reply
finds no capability; `ReplyExhausted` is check 3 of `call`.

### IPC-R05

[IPC-R05](requirements.md#ipc-r05), badges and sender identity, is the
badge of the capability that the lookup of `call` finds, kept by a queued
call and delivered by `Results.received`, independent of the words and the
other arguments, which `BadgesFromCapability` states for every value of
them: a call delivered at once gives that badge and the words, a call that
queues keeps both in its reply record, and a receive that delivers a call
takes it from the queue of the endpoint that its lookup finds, serves it
and gives what its reply record keeps. Each part takes the premise of its
composer, `State.PartyRuns`: the receive serves the call in the slot of
the receiver's thread, which that premise puts within the thread pool, and
the well-formed state does not bound the thread that an endpoint is bound
to. That the badge and the words of a queued call stay as its
call wrote them until a receive takes it is shown by the tests and the
vectors of the queue; no statement states it for every state. The tests
take the counterexample of the contract.

### IPC-R06

[IPC-R06](requirements.md#ipc-r06), capability transfer, is the
reservation and commit of `deliverCaps` with the entries `reserve` and
`commit` of the capabilities specification, in the write set of the
delivery: before it the receiver has neither the message nor the
capability, afterwards both, the source kept for a copy and deleted for a
move, and a later outcome undoes neither. A queued call whose source has
been released ends with `StaleReference` when a receive refuses its
delivery, and the receive takes the next call. That no reservation
outlives the write set of its delivery is `State.TransfersCommitted`, which
the boot establishes and each write entry keeps: the delivery commits every
reservation that it makes.

### IPC-R07

[IPC-R07](requirements.md#ipc-r07), budget lending, is the alignment of the
composed layer: the delivery is a step `deliver`, the end of a delivered
call a step `finish` before the wake of the caller, and the charges of
`block` and `requeue` steps `account`. `State.LoansFollowCalls` keeps every
loan along a delivered call, `<Entry>Projects`, `ProjectsReachable` and
`BootLedgerReachable` put each transaction among the transitions of the
budget-ledger layer from a reachable state after the boot, whose
conservation gives `LoansKeepBudgets`; the checks of `ledger::lend` give
`LoanDepth` beyond `MAX_LOAN_DEPTH`, and check 4 of `receive` gives
`ReplyPending`. That a budget has one user and that a period keeps the totals
are `SoundOneUser` and `PeriodKeepsTotals`; of a transaction of the code
`LendingKeepsBudgets` says the like ([composition](proof.md#composition)).

### IPC-R08

[IPC-R08](requirements.md#ipc-r08), deadlines and the order of outcomes,
is `passed`, with which a call or a receive whose deadline has passed ends
at once with `Timeout` and changes nothing, and `State.settle` with each
outcome; `OutcomesFinal` states that a later event leaves an earlier
outcome as it was, and a timeout leaves what the server has received. That
an expiry is settled before the operation of its transition, and which of
several events of one transition decides, is the order of the composer:
the vectors give it as the order of their steps, and the proof of object
lifetimes, waits and sequential composition carries it by release 0.2
([not proved](proof.md#not-proved)). That a call or a receive in flight
ends once in the transactions of the code, and that an entry which comes too
late changes nothing, is `OneOutcome` ([proof path](proof.md#composition)).

### IPC-R09

[IPC-R09](requirements.md#ipc-r09), peer closure and release, is
`State.drainStep`, which ends the receiver, the queued calls and the
served call in that order with `PeerClosed` and then gives `drained` with
the bound thread, `State.replyDeleted` and the argument `served`.
`DrainTerminates` states that each step lowers the waits on the endpoint,
and the test shows that a call made between the steps, through an endpoint
that is not served, ends at once with `PeerClosed` and adds no wait. The
release of an endpoint at its last capability or the destruction of its
owner, the order of the steps of a destruction and that the composer passes
the endpoint as not served between them are the composition of the objects,
capabilities and lifecycle components, carried by the proof of object
lifetimes, waits and sequential composition by release 0.2
([not proved](proof.md#not-proved)).

### IPC-R10

[IPC-R10](requirements.md#ipc-r10), revocation of a waiting call, is
`State.settle` with `Revoked`, which ends the call or the receive,
withdraws a lent context, records the pause with the entry that the waits
component names and does not make the thread ready. That the pause lasts
until the step of the revocation that removes the capability is the
composition of `waits::unpause` with the steps of `Tables::revoke`,
carried by the proof of object lifetimes, waits and sequential composition
by release 0.2 ([not proved](proof.md#not-proved)). That no entry makes a
thread wait in a call or a receive through the subtree of a marked
capability, and that, once none waits through it, a step of the revocation
deletes no capability on which one waits, are `NoNewThrough` and
`RevokeStepSound`, and, of the transactions of the code, `RevocationSettles`
([proof path](proof.md#composition)).

### IPC-R11

[IPC-R11](requirements.md#ipc-r11), no change on failure, holds by the
type of every result; `WritesWithinKeys` states that a success changes only
its write set, on the states where the invariants hold, and for `call` and
`receive` where the capabilities are those of a reachable state of the
composed layer of the capabilities component, and `OutcomesFinal`
that `none` of `settle` and `reply_deleted` and `drained` of `drain_step`
write nothing. The witnesses give each error of each entry, and the tests
show that refused calls leave the later results as they are.

## Dependencies

- Lean core and the specifications of three components. `Basic.lean`
  imports `Krepi.Spec.Capabilities.Basic` and
  `Krepi.Spec.BudgetLedger.Composed`, and through them the objects modules
  `Basic`, `Capacities`, `Quota` and `Table` and every module of the
  budget-ledger specification but `Witnesses`; `State.lean` imports
  `Basic.lean` and `Krepi.Spec.Capabilities.Transfer`, and through it the
  capabilities modules `Table`, `Lookup`, `Derive` and `Close`; `Walk.lean`
  imports `State.lean`,
  `Call.lean` `Walk.lean`, `Receive.lean` and `Reply.lean` `Call.lean`,
  `Settle.lean` `Reply.lean`, `Tokens.lean` `Receive.lean` and
  `Settle.lean`, `Composed.lean` `Tokens.lean`, and `Witnesses.lean`
  `Composed.lean`. No module imports Mathlib, the Aeneas library, a
  generated module or the specification of another component, and the
  modules from `Basic.lean` to `Witnesses.lean` import neither the tokens
  nor the composed layers of the objects and capabilities specifications;
  the builder of the tests imports `Krepi.Spec.Capabilities.Teardown` as
  well, for the reap of a process, and `Properties.lean` imports
  `Krepi.Spec.Capabilities.Composed`, and through it the tokens, the
  revocation and the teardown of the capabilities specification and the
  write sets, the tokens and the composed layer of the objects
  specification, for the premise of reachable capabilities of two parts of
  `WritesWithinKeys`. `Composition.lean` imports the modules `Invariants` of
  this component and of the three.
  A change of those specifications changes the meaning of the references,
  the lookups, the installation and transfer of capabilities, and the
  loans of this one.
- The composed layer aligns the transactions of this component with the
  steps `deliver`, `finish` and `account` of the composed layer of the
  budget-ledger component, as that specification leaves to the IPC
  component ([dependencies](../../scheduling/budget-ledger/specification.md#dependencies)).
  That the object table of the capabilities state agrees with that of the
  budget-ledger layer on the thread pool (`State.ThreadPoolsAgree`) after an
  occupation of a thread slot is stated and proved by the creation component
  on its own state (`SpawnCommitPoolsAgree`, `BootRootPoolsAgree`); after a
  release the
  [lifecycle specification](../../objects-capabilities/lifecycle/specification.md)
  states it, in the planned statement `HomesMatchPools`, of the state of
  this component that its own state gives. No theorem carries the
  statements of the creation component to that state; for an occupation it
  rests on the composition.
- The waits and scheduler components, whose states the local abstraction
  projects ([Local abstraction](#local-abstraction)). The specification of
  the waits component aligns its wait records with these fields by a
  projection, in its
  [alignment statements](../waits/specification.md#alignment-statements),
  which leave out the results, the readiness and the queue of an endpoint;
  the scheduler has no specification in this release, and its blocking,
  readiness and charges rest here on the functions written on the
  projection. The order of the operations of different components within a
  transition and the quiescence of the kernel are not in it.
- The composing operations: the dispatch, which calls `call`, `receive`,
  `reply`, `check_receiver` and `has_call` with the premise
  `State.PartyRuns`, `settle` before the operation of a transition and in
  the pending transition of a revocation, and `reply_deleted` with the
  close of a reply capability; the creation component, which calls
  `init_endpoint` in the write set that occupies the slot, with the premise
  `State.EndpointUnused`; and the lifecycle component, which calls
  `settle` for a forced kill, `reply_deleted` with a step of a teardown and
  `drain_step` in the steps of a destruction, and passes whether an
  endpoint is served ([open obligations](contract.md#open-obligations)).
  That the dispatch gives `State.PartyRuns`, that the creation and
  lifecycle components keep `State.OwnersDistinct`, and that the wait of a
  receive names an entry of the table of the receiver's owner and a
  delivery installs the reply capability in that of the server's owner, as
  `State.ReceiversWait` and `State.RepliesHeld` read them, hold only under
  the reading of the owner of a thread slot as the process of the thread
  itself, which departs from the objects and creation contracts
  ([invariants](#invariants)); aligning it is left to the proof of object
  lifetimes, waits and sequential composition, by release 0.2.
- The objects component for the object table and the write sets in which
  the composers stage the items of these entries.
