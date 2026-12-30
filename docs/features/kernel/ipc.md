---
id: krepi.kernel.ipc
title: IPC
status: implemented
modules:
  - kernel/src/ipc.rs
  - kernel/src/ipc/checks.rs
  - kernel/src/ipc/copies.rs
  - kernel/src/ipc/delivery.rs
  - kernel/src/ipc/ending.rs
  - kernel/src/ipc/transaction.rs
  - kernel/src/ipc/transfers.rs
  - kernel/src/ipc/waiting.rs
  - kernel/src/ipc/walk.rs
  - kernel/src/ipc_rig.rs
tests:
  - kernel/src/ipc/tests.rs
  - kernel/src/ipc/tests/calls.rs
  - kernel/src/ipc/tests/compositions.rs
  - kernel/src/ipc/tests/cycles.rs
  - kernel/src/ipc/tests/endings.rs
  - kernel/src/ipc/tests/errors.rs
  - kernel/src/ipc/tests/examples.rs
  - kernel/src/ipc/tests/model.rs
  - kernel/src/ipc/tests/model/interleavings.rs
  - kernel/src/ipc/tests/model/properties.rs
  - kernel/src/ipc/tests/releases.rs
  - kernel/src/ipc/tests/replies.rs
  - kernel/src/ipc/tests/results.rs
  - kernel/src/ipc/tests/revocations.rs
  - kernel/src/ipc/tests/sources.rs
  - kernel/src/ipc/tests/transfers.rs
  - kernel/src/ipc/tests/transitions.rs
  - kernel/src/ipc/tests/winners.rs
  - kernel/src/ipc/tests/writes.rs
  - kernel/src/ipc_rig/tests.rs
suites:
  - qemu-boot
theorems:
  - Krepi.Proofs.Ipc.Refinement.Endpoints.initEndpoint
  - Krepi.Proofs.Ipc.Refinement.Call.call
  - Krepi.Proofs.Ipc.Refinement.Receive.receive
  - Krepi.Proofs.Ipc.Refinement.Ends.reply
  - Krepi.Proofs.Ipc.Refinement.Ends.settle
  - Krepi.Proofs.Ipc.Refinement.Ends.replyDeleted
  - Krepi.Proofs.Ipc.Refinement.Ends.drainStep
  - Krepi.Proofs.Ipc.Refinement.Endpoints.checkReceiver
  - Krepi.Proofs.Ipc.Refinement.Endpoints.hasCall
  - Krepi.Proofs.Ipc.Refinement.Ledger.ledgerChargeIf
  - Krepi.Proofs.Ipc.Refinement.Ledger.ledgerAvailable
  - Krepi.Proofs.Ipc.Refinement.Finish.finish
  - Krepi.Proofs.Ipc.Refinement.Composition.lendingKeepsBudgets
  - Krepi.Proofs.Ipc.Refinement.Composition.oneOutcome
  - Krepi.Proofs.Ipc.Refinement.Composition.revocationSettles
related:
  - krepi.kernel.capabilities
  - krepi.kernel.context
  - krepi.kernel.object-table
  - krepi.kernel.scheduling
  - krepi.kernel.waits
---

# IPC

## Summary

A thread calls a server through an endpoint, the server receives the call and
answers it with a one-shot reply, and each of them may block with a deadline.
This document covers the module `ipc`, with the endpoints and their queues,
the call, the receive and the reply, the badge of the caller, the transfer of
a capability with a message, the loan of the caller's budget to the server
and every other end of a call. What a call and a receive need of a blocked
thread, its wait record, its completion and the deadline table, is in the
module `waits` ([Waits](waits.md)).

The module is kernel state in EL1, and no program can make a
call yet: a program can create an endpoint, whose creation calls
the module, but the operations on calls and the destruction of a
process do not exist (planned). The [dispatch](dispatch.md) settles a call or a
receive whose deadline has passed and ends its write sets with this module. The
test composition `ipc_rig` of the core composes five of the nine entries of
`ipc` for a test image of QEMU virt, which makes one call with its reply at EL1,
and seven entries of `waits` for three waits after it. So the status is
`implemented` for the module; its composition in production belongs to the
features of the modules that compose it.

## Interface

Of the operations of the ABI only `create_endpoint`
calls it. Every item of the module `ipc` of the core
crate `krepi-kernel` is `pub(crate)`; those of `ipc_rig` that are listed here
are `pub`, for the test image.

### The module ipc

The entries are the rows of the
[IPC contract](../../domains/ipc-waits/ipc/contract.md#entry-points). The module
`dispatch` calls `settle` and the module `creation` `init_endpoint`;
the operations that are to call the others, of `dispatch` and `lifecycle`,
are planned:

- `ipc::init_endpoint(endpoint, thread)`: a new endpoint, bound to `thread`,
  the one thread that receives from it.
- `ipc::call(caller, endpoint, message, deadline, transfer, served, now)`: a
  call with two words through the handle `endpoint` with SEND, and with a
  `Transfer`, the handle of a source with the requested rights and the mode,
  or none.
- `ipc::receive(receiver, endpoint, deadline, reply_slot, transfer_slot,
  served, now)`: a receive through the handle `endpoint` with RECEIVE. The
  two slots of the receiver's table take the reply capability and a
  transferred capability.
- `ipc::reply(replier, reply, message, now)`: the reply with two words
  through the reply capability `reply`.
- `ipc::settle(thread, outcome, now)`: the end of the call or of the receive
  of `thread` with a `SettleOutcome`: a timeout, its kill, or a revocation
  with the entry that is revoked, as the module [`waits`](waits.md#interface)
  gives it.
- `ipc::reply_deleted(caller, generation, now)`: the end of a call whose
  reply capability is deleted without a reply.
- `ipc::drain_step(endpoint, now)`: the end of one wait on an endpoint, or
  `Drained` with its bound thread when none remains.
- `ipc::check_receiver(endpoint, thread)` and `ipc::has_call(endpoint)`:
  whether `thread` is the bound thread, and whether a call is queued.

A `Party` is the running thread with its process, `served` whether the bound
thread still serves the endpoint, and `now` the time of the transition. `call`,
`receive` and `reply` give `Returned`: `Blocked`, or the results of an
operation that ends at once. Every error is one of `IpcError`: a variant for
each name of the [contract](../../domains/ipc-waits/ipc/contract.md#errors),
two for its two errors `GenerationExhausted`, and five that carry an error that
another module gives in the write phase, which no composition meets.

The entries take the state of the module, `Ipc`, by `&`, and by `&mut` its
copies for the write set in progress, `IpcCopies`, with the state of the other
modules that they change. A composer ends the write set of an entry with
`IpcCopies::finish`, which writes everything back, and the results of a
completed wait into the saved context of its thread, or discards all of it.
`receive` alone takes `Ipc` by `&mut`, since it ends each queued call that it
refuses in a write set of its own.

### The module ipc_rig

A test composition for the test image `budget-schedule` of QEMU virt, which no
production code calls: `State::empty`, the state of the modules `ipc` and
`waits` with three saved contexts; `create`, a process for each of two threads
and an endpoint between them, with `init_endpoint`; `receive`; `call`, with
`has_call` after it; and `reply`. These three have no deadline and no transfer.

Five more functions compose entries of [`waits`](waits.md#interface) for the
same two threads: `create_notification`, a notification with a capability with
SIGNAL and WAIT for each; `wait`, with or without a deadline; `signal`, which
gives the thread whose wait it ends with its results; `wait_set`, the
registration of the notification at a position and the wait on the wait set, in
one write set; and `expire`, the end of the first wait of the deadline table
when its deadline is not later than the time given.

Each function that writes ends its write sets with their write-back or their
discard. The types are `State`, `Buffers`, `Cpu`, `Thread`, `Pair`, `Holder`,
`Loan`, `Registers`, `Woken` and `RigError`; the constants `SUCCESS` and
`TIMEOUT` are the codes of success and of a timeout in the first register of
the results, and `THREADS` is the number of the saved contexts.

## Semantics

The generations, the outcomes, the results and the deadlines of the waits are
those of [Waits](waits.md#semantics).

- **Endpoints.** An endpoint is bound to one thread for its life. Any other
  thread, also one with RECEIVE, is refused with `NotReceiver`.
- **Delivery.** A call that finds the receiver waiting is delivered at once
  and makes it ready; otherwise the call joins the tail of the queue. A
  receive takes the first queued call without blocking, and blocks on an
  empty queue. The receiver gets the handle of the reply capability, the badge
  of the capability of the call, the two words and the handle of a transferred
  capability or 0.
- **One reply.** The reply deletes its capability and ends the call: the
  caller gets the two words and is made ready. Every end of a delivered call
  raises the reply generation of the caller, so a later reply through the
  capability is refused with `ReplyGone`.
- **Cycles.** Before its first write a call walks the calls of the bound
  thread. A call to an endpoint that is bound to the caller is refused with
  `SelfCall`, and one that would close a cycle along queued and delivered
  calls with `Cycle`.
- **Transfers.** The capability of a call is copied or moved into the table of
  the receiver in the write set of the delivery, so it becomes visible with
  the message. A queued call whose source is gone when a receive takes it
  ends with `StaleReference`, one whose loan would be too deep with
  `LoanDepth`, and the receive takes the next one.
- **Loans.** A delivered call lends the budget of the caller to the server,
  nested to the depth of `MAX_LOAN_DEPTH` = 8. The end of the call withdraws
  that loan and the loans further along the chain before the caller is ready.
  A server that serves a call does not receive (`ReplyPending`).
- **Ends at once.** A deadline that has passed ends a call or a receive with
  `Timeout`, and an endpoint that is not served with `PeerClosed`; neither
  blocks nor changes anything.
- **Other ends.** `settle` ends a queued call, a delivered call or a receive.
  After a timeout the thread is made ready, after a revocation it is paused,
  and after a kill it stays blocked without a result. The deletion of the
  reply capability and the drain of the endpoint end a call with
  `PeerClosed`. A later event finds no call and changes nothing.
- **Checks first.** Each entry makes all its checks before its first write,
  and a refused entry changes and stages nothing. When a receive has ended a
  refused call it no longer fails.
- **Bounds of work.** The walk of a call takes fewer steps than the thread
  pool has slots, a receive takes at most as many calls as it has, and a
  withdrawal at most 8 loans. An entry writes at most 25 items; nothing is
  allocated.

## Examples

The examples are `ex6` to `ex10`, after the names of their tests. Each calls
the entries of the module, each call in a write set of its own that is
written back. A client holds SEND on an endpoint with the badge 5, a server
is its bound thread, and the client calls with the words 7 and 8.

### ex6: A call ends with its one reply

The server waits in a receive with the reply slot 2, and the client calls. The
server gets the handle of the reply capability in slot 2, the badge 5 and the
words 7 and 8, and the client blocks. The reply with 1 and 2 gives the client
these two words. A second reply finds no capability, `NoCapability`, and the
results of the client stay.

### ex7: A receive takes the first call

The client calls, and then a second client with the badge 6 and the words 9
and 1; both queue, since the server does not wait. The first receive gives the
server the badge 5 with 7 and 8 without blocking. After its reply the second
gives the badge 6 with 9 and 1, and no call is queued any more.

### ex8: A call that closes a cycle is refused

The client waits in a call to the server. The server's call to an endpoint of
the client is refused with `Cycle`, and its call to its own endpoint with
`SelfCall`. Nothing has changed: the server then receives the call of the
client. These are rejected inputs of the feature.

### ex9: A capability moves with the message

The client calls with a move of its capability to a notification, with SIGNAL,
while the server waits with the transfer slot 3. The server gets the handle of
slot 3 with the message, and the lookup of the notification through it
succeeds. The client's handle finds no capability.

### ex10: A reply after the timeout is too late

The client calls with the deadline 50, and the server gets the call and runs on
the client's budget. The settlement with `Timeout` at 50 gives the client that
outcome, and the server runs on its own budget again. Its reply at 60 is refused
with `ReplyGone`, and the client keeps `Timeout`. The old reply capability keeps
slot 2, so a receive that names it is refused with `SlotOccupied`; one with the
free slot 4 blocks.

## Design

- **A reply capability in the server's table.** The right to answer is an
  entry of the capability table with the generation of the caller's reply
  record as its badge. So it is looked up, closed and torn down as any other
  capability, and an old one never answers a later call.
- **A loan with every call.** A server runs on the budget of its caller while
  it serves the call, so its time is charged to that caller.
- **The delivery is one write set.** The message, the reply capability, the
  transferred capability and the loan become visible together, and no
  reservation of a capability outlives the write set, so a call that ends
  before its delivery has nothing to undo.
- **One end for every outcome.** One function takes a queued call out of its
  queue, and one ends a delivered call, with its loans and its reply
  generation, whatever ends the call.
- **Tables beside the object table.** `Ipc` holds 256 endpoints by endpoint
  slot and 256 reply records by thread slot, each with the reference of its
  endpoint or its thread; the slots of the object table hold none of it. The
  waits, the budget ledger and the scheduler keep their records like this too.
- **Copies.** The write entries change copies that the composer commits or
  discards with its write-set buffer. A copy is found by its slot number
  without a loop.
- **The layer.** `ipc`, in layer 6, refers to `objects`, `context`,
  `capabilities`, `waits`, `ledger` and `scheduler`, which it calls to block a
  thread or to make it ready.
- **A test composition.** `ipc_rig` stands in for the composers of the core
  for a test image that creates its threads itself. Its `create` and
  `create_notification` are not the creation of an object by an operation, and
  the thread of an operation is an argument, not the one that entered the
  kernel; its module documentation lists what it leaves out. The module goes
  once the operations on calls and waits exist and that image makes its calls
  from EL0 (planned).
- **Several CPUs.** The
  [state fields](../../domains/ipc-waits/ipc/contract.md#state-fields) name
  the owner or the token of each field; with one CPU the executing CPU holds
  every token.
- **Provable shapes.** The module follows the provable Rust subset in the
  [code shapes](../../domains/ipc-waits/ipc/proof.md#code-shapes) of its proof
  path: an entry holds the object table by `&mut` and lends it by `&` in each
  call, so it may return early from its checks.

## References

- The [requirements](../../domains/ipc-waits/ipc/requirements.md) and the
  [contract](../../domains/ipc-waits/ipc/contract.md) of the component, with
  the prototype rules that they take.
- The [porting record](../../porting/ipc.md) of the module `ipc`.

## Implementation

- `kernel/src/ipc.rs`: the types, the guards and the nine entries, each of
  which makes its checks and lets the submodules write.
- `kernel/src/ipc/checks.rs`: the checks of the entries and the errors of the
  other modules as those of this one.
- `kernel/src/ipc/walk.rs`: the walk of the call graph.
- `kernel/src/ipc/transfers.rs`: the source of a transfer, its checks at the
  call and again at the delivery, and its reservation with its commit.
- `kernel/src/ipc/delivery.rs`: the delivery of a call at once and by a
  receive, which ends the queued calls that it refuses.
- `kernel/src/ipc/waiting.rs`: the queue of an endpoint, the calls and
  receives that block, and the completion of a wait.
- `kernel/src/ipc/ending.rs`: the ends of a call and of a receive, and the
  withdrawal of the loans.
- `kernel/src/ipc/copies.rs`: the state after boot, the reads and writes of
  the copies, their write-back and their drop.
- `kernel/src/ipc/transaction.rs`: the write-back and the discard of a write
  set across all modules, and `IpcCopies::finish`.
- `kernel/src/ipc_rig.rs`: the test composition, with its value types,
  `State::empty`, `create`, `receive`, `call` and `reply`, and the functions of
  the waits.

## Verification

- **Host.** The tests of the module run in the `test` and `test-release`
  steps of `cargo xtask check`. They call the nine entries as their
  composers do, on tables, a scheduler record and a ledger of their own: the
  binding of an endpoint; a call with its reply in both orders of the call and
  the receive, with the badge, the words, the loan and the time that it
  charges; the order of the queue; operations that end at once; each outcome
  of each wait, and every later end without an effect; the errors of each
  entry, which change and stage nothing, and their order; rings of calls,
  queued, delivered and both, of up to 17 threads, or 16 when every call is
  delivered; a copy and a move of a capability, and a source that is released
  or revoked; the replies that come late, twice or to a thread that has been
  reaped; the drain of an endpoint and the death of a server or of the owner
  of its endpoint; the largest wait and reply generations; the items of the
  largest write set that the tests reach for each entry, against the numbers
  of the contract; write sets that fail at the fault-injection point; and
  `ex6` to `ex10`. No test counts the reads of a walk, which the contract
  bounds for each step: the code alone shows them. Those of
  `transitions.rs` compose the entries of this module and of
  [`waits`](waits.md) with the scheduler and the budget ledger, as the dispatch
  does, and settle the waits whose deadline has passed before the
  operation. They cover a call that expires, in its period and in the next one,
  after which the caller has its budget back, less what the server spent of it,
  as a model gives it that counts each tick; the expiry and the kill of a
  thread that waits on a notification, in both orders, with its removal from
  the scheduler; a thread without budget that a signal or an expiry makes
  ready, which reads its budget at the time of that transition; the items of
  four compositions, a signal and an expiry with `enqueue`, and a wait and a
  sleep with `block` and `charge`, against the numbers of the contract; and a
  saved context that `validate` refuses, which gets no result while its thread
  is made ready.
- **Host, wait sets, releases and revocations.** Five files compose the entries
  of both modules with the scheduler, the budget ledger and the capability
  tables, for the waits that [`waits`](waits.md) adds:
  - `sources.rs`: an endpoint in a wait set, which its bound thread alone
    registers, and two of them; a call that queues before the wait or during
    it; a signal, a call and an expiry, of which the first alone ends the
    wait, in both orders; and a wait on a notification, a sleep, a wait on a
    wait set and a call that expire in one transition.
  - `releases.rs`: the drains of a notification with direct and wait-set
    waiters in turn, in either order; those of an endpoint whose bound thread
    waits on its wait set, or was reaped; the death of the owner of a source; a
    signal before a release and after it; and the release at the last
    capability, which finds no waiter.
  - `revocations.rs`: for each kind of wait but a sleep, a revocation that
    becomes pending, the pause and its end at the step that removes the
    capability of the wait, with a step that fails at the fault-injection
    point; an expiry before a release and before a revocation; a signal and a
    call during a pause; a kill before and after the end of a pause; and one
    step that ends four pauses. The test itself names the thread of each
    capability that a step removes, since no entry of the capability tables
    gives it.
  - `compositions.rs`: the items of the write sets that end a wait on a wait
    set or begin one, with the parts of the scheduler and of the ledger,
    against the numbers of the contracts. Three bounds are not reached, here
    and in the tests of `settle` and of the pauses. A call that ends the wait
    of the bound thread on its wait set writes 17 items of 20: the queue of its
    endpoint is empty while that thread waits, so there is no former last
    caller, and the sum counts the slot of the caller and the scheduler record
    twice. The settlement of a pending revocation writes 14 of 15, for a
    delivered call, whose own slot the sum counts twice. The ends of four
    pauses in one step write 8 of 9, since there are three run queues and so at
    most three last threads.
  - `winners.rs`: a property test of the single winner. With four fixed seeds
    of 1,000 operations each, eleven threads wait on two notifications, on wait
    sets and in calls to an endpoint, while the notifications are signalled and
    drained, waits expire and threads are killed. An independent model without
    queues, a list of the waits in the order in which they began, gives the
    winner of each event. The test compares the queues, the words, the
    registrations, the first deadline, the results and the threads that are
    ready after every write-back. It samples sequences and does not prove the
    rule for all of them.
- **Vectors.** `kernel/src/ipc/tests/results.rs` answers the 41 frozen
  [vectors](../../domains/ipc-waits/ipc/contract.md#legacy-test-vectors) that
  have a case of an entry of `ipc`, in 345 cases, checks each output and writes
  them to `ipc-waits/ipc.results`, which `cargo xtask formal vectors` compares
  line by line with the answers of the
  [specification](../../domains/ipc-waits/ipc/specification.md). Where a
  vector completes a revocation, the test itself makes the paused thread
  ready, without `waits::unpause`; `revocations.rs` composes that entry with
  the steps of a revocation. The tests of this module also replay the vectors
  of the waits contract, many of which make calls
  ([Waits](waits.md#verification)).
- **Independent model.** `kernel/src/ipc/tests/model.rs` follows the contracts
  of `ipc`, the budget ledger and the scheduler: who waits for whom, the queues,
  the loans, and the time and the budget of each thread and each class. A test
  makes each operation on the model and on the module, and compares the result
  and, after every write-back, the calls, the receives, the queues, the
  deadlines and the results of the waits, the pauses, and the contexts, the
  classes and the budgets of the threads. It then checks that each thread has at
  most one call, that the calls have no cycle, that at most one thread that can
  run holds each context, that no capability is reserved and that no thread
  waits on an endpoint without a capability. Which objects are live, the model
  reads from the object table.
- **Orders of two events.** Tests on that model cover a reply at the time of a
  timeout; a kill and a reply, and the deletion of the reply capability and the
  drain, in both orders; a timeout and a released source before a receive; a
  revocation of a delivered call; a chain that lends eight more times after the
  end of a call upstream, and a ninth loan; a server that waits for the next
  period of its caller, and a caller and a receiver that wake with a new budget;
  and the budgets after the death of a server and of a caller.
- **Property test.** With 240 fixed seeds of 160 steps each, ten threads call,
  receive and reply at 11 endpoints, while waits expire, endpoints are drained,
  reply capabilities are deleted, sources are released, capabilities are revoked
  and processes are destroyed and replaced, each step compared with the model.
  Threads run across the end of a period on their own and on a borrowed budget.
  The test samples sequences and does not prove the rules for all of them, and
  it does not compare the reschedule flag of the scheduler.
- **Host, composition.** The tests of `ipc_rig` make the round trip with a
  server that waits and with a queued call, and a chain of two loans, and see a
  refused operation leave the wait records, the ledger, the run queues, the
  results and the capability tables as they were. Four more cover the functions
  of the waits ([Waits](waits.md#verification)).
- **Compile-time guards.** The `subset` step of `cargo xtask check` builds
  four compile-fail cases below `kernel/compile-fail/`: struct literals of
  `ReplyRecord` and `EndpointRecord` outside the module, which their private
  fields refuse, and a derive of `Clone` on each, which the guards of the
  module refuse.
- **Proofs.** The proof target `ipc` of `verification/targets.json` has the
  nine entries of the contract's
  [entry table](../../domains/ipc-waits/ipc/contract.md#entry-points) and
  `IpcCopies::finish` as its
  roots. For each entry, a theorem listed in `theorems` states that the
  function returns what the specification gives, for a write entry the state
  of the copies after it and the keys that it stages, or its error in the
  same order, and that a failure writes nothing, for every input of its
  machine widths, under the premises of the
  [proof path](../../domains/ipc-waits/ipc/proof.md#premises). Two more state
  of `ledger::charge_if` and `ledger::available`, which the scheduler calls,
  under premises of the same page, that they return the value or the error of
  the specification; an error of `charge_if` leaves the ledger as it was,
  with its keys staged as after a success. The theorems of `call`,
  `receive`, `reply`, `settle`, `reply_deleted` and `drain_step` also take
  [assumptions](../../domains/ipc-waits/ipc/proof.md#assumptions) on the
  functions of the waits and of the scheduler that the entry calls, among
  eight in all. The five on the waits it takes as premises of the registry,
  which restate what the target `waits` proves of its own generated
  definitions ([Waits](waits.md#verification)): the gate checks that both
  targets register the same propositions, and no theorem says that the two
  generated copies agree; the three on the scheduler no theorem proves. Four
  more are of the
  [composition](../../domains/ipc-waits/ipc/proof.md#composition): that
  `IpcCopies::finish` writes a write set back or discards it; and three of
  one of the six write entries other than `init_endpoint` followed by
  `finish`, whether the transaction is done or not: that it moves no amount
  of a budget and leaves each budget at most one user; that a wait ends at
  most once and with one outcome; and that it puts no thread into the subtree
  of a revocation, from which a settlement with `Revoked` at the first entry
  of the wait in it takes its thread and no other when it is done. The three
  hold on the conditions that the caller gives for each transaction, which
  the page lists, and under all eight assumptions, so also under the three on
  the scheduler that no theorem proves; `finish` takes the one on
  `Completion::write`. The gate builds and audits the
  theorems and runs the registered mutants of the target, which the proofs
  reject. The statements of the component are proved. No theorem on the code
  covers the constructors of the state and of the copies; the functions of
  `ipc_rig`; `init_endpoint` followed by `finish`; or how the callers compose
  a transaction, what they do between two of them and a write set that holds
  more than one entry or items of other components, which are open
  obligations.
- **QEMU.** The case `budget-schedule` of `cargo xtask qemu-boot` makes one
  call through the test composition, after its periods of scheduling: the
  control thread waits in a receive, the call of the interactive thread reaches
  it at once with the badge and the two words, the reply gives the caller its
  two words, and a second reply is refused with `NoCapability`. Two self-checks
  judge the results and the loan with the budgets of both
  ([testing](../../conventions/testing.md#entry-points)). The case runs the
  entries on the target at EL1, on capability tables in the storage that the
  boot carves; no thread enters or leaves EL0 for it. The deadline of a call,
  transfers, queued calls and the other ends of a call are left to the host
  tests. The three waits that the case then makes are in
  [Waits](waits.md#verification).
- **Board.** None: no run on the Raspberry Pi 5 makes a call.

## Limitations

- No program can call, receive or reply: of the operations of the ABI only
  `create_endpoint` reaches an entry, and those on calls do not exist yet
  (planned). For an image only the test composition composes the others. No
  image drains an endpoint: no call can wait on one that a program releases.
- A reply carries two words and no capability.
- No program makes a call or a receive, so host tests alone show the dispatch
  settle one whose deadline has passed.
- Outside the host tests no revocation pauses a thread or ends a pause: the
  dispatch does not compose `settle` and `waits::unpause` with its steps yet
  (planned).
- The records are kept for a thread pool and an endpoint pool of at most 256
  slots each; a slot beyond them reads as new or as cleared.
- One CPU: the order in which several CPUs take the tokens is not covered.
