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
  - kernel/src/waits.rs
  - kernel/src/waits/copies.rs
  - kernel/src/waits/deadlines.rs
  - kernel/src/waits/records.rs
tests:
  - kernel/src/ipc/tests.rs
  - kernel/src/ipc/tests/calls.rs
  - kernel/src/ipc/tests/cycles.rs
  - kernel/src/ipc/tests/endings.rs
  - kernel/src/ipc/tests/errors.rs
  - kernel/src/ipc/tests/examples.rs
  - kernel/src/ipc/tests/model.rs
  - kernel/src/ipc/tests/model/interleavings.rs
  - kernel/src/ipc/tests/model/properties.rs
  - kernel/src/ipc/tests/replies.rs
  - kernel/src/ipc/tests/results.rs
  - kernel/src/ipc/tests/transfers.rs
  - kernel/src/ipc/tests/writes.rs
  - kernel/src/ipc_rig/tests.rs
  - kernel/src/waits/tests.rs
  - kernel/src/waits/tests/deadlines.rs
  - kernel/src/waits/tests/examples.rs
  - kernel/src/waits/tests/registers.rs
  - kernel/src/waits/tests/rules.rs
  - kernel/src/waits/tests/writes.rs
suites:
  - qemu-boot
theorems: none
related:
  - krepi.kernel.capabilities
  - krepi.kernel.context
  - krepi.kernel.object-table
  - krepi.kernel.scheduling
---

# IPC

## Summary

A thread calls a server through an endpoint, the server receives the call and
answers it with a one-shot reply, and each of them may block with a deadline.
This document covers both parts of that: the module `ipc`, with the endpoints
and their queues, the call, the receive and the reply, the badge of the
caller, the transfer of a capability with a message, the loan of the caller's
budget to the server and every other end of a call; and the module `waits`,
with what a call and a receive need of a blocked thread: its wait record, the
first completion alone, with its results in the saved context of the thread,
and the deadline table, which keeps the waits that have a deadline in the
order in which they expire.

Both are kernel state in EL1, and no program can use them yet. No operation of
the ABI reaches them, since the modules that compose the entries into
operations do not exist: the creation of an endpoint, the dispatch of a system
call and the destruction of a process. The test composition `ipc_rig` of the
core composes five of the nine entries of `ipc` for a test image of QEMU virt,
which makes one call with its reply at EL1. So the status is `implemented` for
the module `ipc` and for the four entries of `waits` that it calls; their
composition in production belongs to the features of the modules that compose
them. Notifications, sleeps, wait sets, the expiry of a deadline and the parts
of a revocation, of the release of an object and of a kill in a wait belong to
the same [domain](../../domains/ipc-waits/README.md) and do not exist yet: they
are the other 13 functions of the
[entries](../../domains/ipc-waits/waits/contract.md#entry-points) of `waits`.

## Interface

No ABI operation exists yet. Every item of the modules `ipc` and `waits` of the
core crate `krepi-kernel` is `pub(crate)`; those of `ipc_rig` that are listed
here are `pub`, for the test image.

### The module ipc

The entries are the rows of the
[IPC contract](../../domains/ipc-waits/ipc/contract.md#entry-points). Their
callers, the modules `dispatch`, `creation` and `lifecycle`, are planned:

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
  of `thread` with a timeout, its kill or a revocation.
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

### The module waits

Its entries are rows of the component's
[contract](../../domains/ipc-waits/waits/contract.md#entry-points), called by
the module `ipc`:

- `waits::begin(thread, kind, endpoint, entry, transfer, deadline, now)`:
  the wait of a call or of a receive that blocks its caller. `entry` is the
  reference of the capability of the operation, and `transfer` that of the
  source of the capability that a queued call sends, or none.
- `waits::deliver(thread)`: the delivery of the queued call of `thread`,
  whose wait no longer goes through the source of its transfer.
- `waits::complete(thread, generation, outcome)`: the end of the wait of
  `thread`. It gives the thread to make ready, or none.
- `waits::source_ready(endpoint, thread)`: a call has joined the queue of an
  endpoint whose bound thread is `thread`. It gives the thread whose wait on
  its wait set this completes: none while no wait set exists.

An `Outcome` is `Success` with five values, `Timeout`, `PeerClosed`,
`Refused` with the error of a refused delivery, `Revoked` with the entry that
is revoked, or `Cancelled`. Every error is one of `WaitsError`: `WrongPool`,
`StaleReference`, `GenerationExhausted` and `InvalidState`.

Every entry also takes the state of the module, `Waits`, by `&`, and by
`&mut` its copies for the write set in progress, `WaitCopies`, the object
table, with which it resolves the thread, and the write-set buffer of the
executing CPU. The functions beside the entries:

- `Waits::new` and `WaitCopies::new`: no wait and no copy.
- `WaitCopies::commit(waits)` and `WaitCopies::discard()`: the write-back and
  the drop of the copies, which the composer calls with those of its buffer.
  The commit gives the results of the wait that the write set completed, a
  `Completion`.
- `Completion::write(context, bounds, code)`: the write of the results into
  the saved context of the thread, with the code of the outcome.
- `Waits::waiting` and `Waits::queue`: the kind, the source and the
  generation of the wait of a thread, and its links in the queue of an
  endpoint, which `WaitCopies::set_queue` writes without a check.

### The module ipc_rig

A test composition for the test image `budget-schedule` of QEMU virt, which no
production code calls: `State::empty`, the state of the modules `ipc` and
`waits` with three saved contexts; `create`, a process for each of two threads
and an endpoint between them, with `init_endpoint`; `receive`; `call`, with
`has_call` after it; and `reply`. An operation has no deadline and no transfer.
Each function that writes ends its write sets with their write-back or their
discard. The types are `State`, `Buffers`, `Cpu`, `Thread`, `Pair`, `Loan`,
`Registers` and `RigError`; the constant `SUCCESS` is the code of success in
the first register of the results, and `THREADS` the number of the saved
contexts.

## Semantics

### Calls, receives and replies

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

### Waits

- **One wait.** A thread has at most one pending wait. `begin` refuses, with
  `InvalidState`, a thread that waits or is paused and a deadline that has
  passed: its caller makes these checks before it blocks a thread.
- **Generations.** Each wait that begins takes the next 64-bit generation of
  its thread, from 1. At $2^{64} - 1$ no further wait begins
  (`GenerationExhausted`).
- **The first completion.** `complete` ends the pending wait with the
  generation that it names. For a wait that has ended, or another
  generation, it changes nothing and gives none, which is no error.
- **Outcomes.** Every outcome but `Revoked` and `Cancelled` gives the thread
  to make ready. `Revoked` pauses the thread until the capability is removed,
  and `Cancelled`, the kill of the thread, leaves no result.
- **Results.** A completion writes `x0` to `x5`: the code of the outcome, and
  the five values of a success or zeros. A saved context that `validate`
  refuses gets no register, and the wait has ended all the same.
- **Deadlines.** A deadline is a time in ticks of the virtual counter, and 0
  is none; it has passed when it is not later than `now`. The deadline table
  holds the pending waits with a deadline, the earliest first and equal ones
  in the order in which they began.
- **A new thread.** The record of a slot names the thread that it describes.
  A thread that takes the slot of another has no wait, the generation 0 and
  no pause.
- **Checks first.** Each entry makes all its checks before its first write,
  the reference of the thread first, and a refused entry changes and stages
  nothing.
- **Bounds of work.** `begin` walks the deadline table, at most 256 waits; no
  other entry loops over waits. `begin` and `complete` write at most 3 items
  and `deliver` 1; nothing is allocated.

## Examples

The examples `ex1` to `ex5` call the entries of the module `waits`, and `ex6` to
`ex10` those of the module `ipc`, each in a write set of its own that is
written back. In `ex6` to `ex10` a client holds SEND on an endpoint with the
badge 5, a server is its bound thread, and the client calls with the words 7
and 8.

### ex1: A call times out once

A thread begins a call at 3 with the deadline 10: the wait has the generation
1, and the deadline table holds the thread. The completion of the generation 1
with `Timeout` gives the thread, with `Timeout` as its results, and empties
the table. A second completion of the generation 1, with `Success`, gives none
and no results.

### ex2: The order of the deadline table

Four threads A, B, C and D begin calls in this order with the deadlines 20,
10, 20 and 0. The table holds B, A and C; D waits without a deadline. After the
completion of A's wait it holds B and C.

### ex3: A deadline that has passed begins no wait

A receive with the deadline 10 at 10 is refused with `InvalidState`, and the
thread has no wait and the generation 0. At 9 the same receive begins. This is
a rejected input of the feature.

### ex4: A completion of an earlier wait changes nothing

The first call of a thread ends with `PeerClosed`, and the thread begins a
second one, with the generation 2. A completion of the generation 1 gives none
and leaves the second wait pending; one of the generation 2 ends it.

### ex5: A revocation pauses the thread

A thread waits in a call through a capability. Its completion with `Revoked`
and the entry of that capability gives no thread, though it gives the results,
and the paused thread begins no wait: `begin` is refused with `InvalidState`.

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
- **One record for each thread.** A wait allocates nothing and never fails
  for want of a record, and its generation tells a late event of an earlier
  wait from one of the pending wait. The completer writes the results into the
  saved context and the thread returns with them, so no wait is polled or
  taken.
- **Tables beside the object table.** `Waits` holds 256 records by thread
  slot, each with the reference of its thread, and the ends of the deadline
  table, and `Ipc` 256 endpoints and 256 reply records in the same way; the
  slots of the object table hold none of it. The budget ledger and the
  scheduler keep their records like this too.
- **A list by thread slot.** The deadline table links the records of its
  waits in both directions, so the end of a wait is a fixed number of writes.
  The walk to the place of a new wait starts from the last one.
- **Copies.** The write entries change copies that the composer commits or
  discards with its write-set buffer. A copy is found by its slot number
  without a loop.
- **Two layers.** `waits`, in layer 5, refers to `objects`, `context` and
  `capabilities`, and gives the thread to make ready as a value. `ipc`, in
  layer 6, refers to these three, to `waits`, to `ledger` and to `scheduler`,
  which it calls to block a thread or to make it ready.
- **A test composition.** `ipc_rig` stands in for the composers of the core
  until they exist. Its `create` is not the creation of a process or of an
  endpoint by an operation, and the thread of an operation is an argument, not
  the one that entered the kernel; its module documentation lists what it
  leaves out. The module goes once the creation and the dispatch compose the
  entries.
- **Several CPUs.** The state fields of
  [ipc](../../domains/ipc-waits/ipc/contract.md#state-fields) and
  [waits](../../domains/ipc-waits/waits/contract.md#state-fields) name the
  owner or the token of each field; with one CPU the executing CPU holds every
  token.
- **Provable shapes.** The modules follow the provable Rust subset in the
  code shapes of their proof paths
  ([ipc](../../domains/ipc-waits/ipc/proof.md#code-shapes),
  [waits](../../domains/ipc-waits/waits/proof.md#code-shapes)): an entry
  holds the object table by `&mut` and lends it by `&` in each call, so it
  may return early from its checks.

## References

- The requirements and the contract of each component, with the prototype
  rules that they take: [ipc](../../domains/ipc-waits/ipc/requirements.md),
  [its contract](../../domains/ipc-waits/ipc/contract.md),
  [waits](../../domains/ipc-waits/waits/requirements.md) and
  [its contract](../../domains/ipc-waits/waits/contract.md).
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
- `kernel/src/ipc_rig.rs`: the test composition, with its value types and
  `State::empty`, `create`, `receive`, `call` and `reply`.
- `kernel/src/waits.rs`: the types, the guards and the four entries, each of
  which resolves the thread, checks its record, stages its keys and lets a
  submodule write the copies.
- `kernel/src/waits/records.rs`: the checks of the entries, the changes of a
  record at the beginning, the delivery and the end of a wait, and
  `Completion::write`.
- `kernel/src/waits/deadlines.rs`: the place of a wait in the deadline table,
  the links of its neighbours and the keys of the items.
- `kernel/src/waits/copies.rs`: the state after boot, the reads and writes of
  the copies, their write-back and their drop.

## Verification

- **Host.** The tests of both modules run in the `test` and `test-release`
  steps of `cargo xtask check`. Those of `ipc` call the entries as their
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
  bounds for each step: the code alone shows them.
- **Vectors.** `kernel/src/ipc/tests/results.rs` answers the 41 frozen
  [vectors](../../domains/ipc-waits/ipc/contract.md#legacy-test-vectors) that
  have a case of an entry of `ipc`, in 345 cases, checks each output and writes
  them to `ipc-waits/ipc.results`. CI does not compare that file with the
  answers of the [specification](../../domains/ipc-waits/ipc/specification.md)
  yet ([vectors](../../domains/ipc-waits/ipc/contract.md#legacy-test-vectors)).
  Where a vector completes a revocation, the test itself makes the paused thread
  ready, since no code ends a pause yet. The vectors of `waits` are not
  replayed: they also need the entries that do not exist.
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
  results and the capability tables as they were.
- **Host, waits.** The tests of `waits` cover the fields that a wait takes;
  deadlines before, at and after the time of the call, 0 and $2^{64} - 1$;
  the delivery; each outcome, and every later completion without an effect;
  the pause; the generation $2^{64} - 1$; a slot that another thread
  occupies; the queue links; the registers of each outcome, and three
  contexts that `validate` refuses; each error of each entry, which changes
  and stages nothing; the items of each entry; write sets that are discarded
  or fail at the fault-injection point; and `ex1` to `ex5`. A property test
  with four fixed seeds compares the deadline table and every record with an
  independent model after each of 2,000 steps; it samples sequences and does
  not prove the order for all of them.
- **Compile-time guards.** The `subset` step of `cargo xtask check` builds
  eight compile-fail cases below `kernel/compile-fail/`: struct literals of
  `ReplyRecord`, `EndpointRecord`, `WaitRecord` and `DeadlineTable` outside
  their modules, which their private fields refuse, and a derive of `Clone`
  on each, which the guards of the modules refuse.
- **Proofs.** No theorem covers the code. The planned target `ipc` of
  `verification/targets.json` names the nine entries as its roots: the pinned
  tools translate them, and Lean accepts the definitions without a warning.
  The specification of the component and its statements are proved; the
  refinement of the entries is not stated yet. The planned target `waits`
  names 17 roots, 13 of which do not exist, so a run that names it fails; the
  target `ipc` translates the four entries that exist. The qualification
  crate has a case for each code shape that they use, but for the change of
  the copies of two or three records
  ([code shapes](../../domains/ipc-waits/waits/proof.md#code-shapes)).
- **QEMU.** The case `budget-schedule` of `cargo xtask qemu-boot` makes one
  call through the test composition, after its periods of scheduling: the
  control thread waits in a receive, the call of the interactive thread reaches
  it at once with the badge and the two words, the reply gives the caller its
  two words, and a second reply is refused with `NoCapability`. Two self-checks
  judge the results and the loan with the budgets of both
  ([testing](../../conventions/testing.md#entry-points)). The case runs the
  entries on the target at EL1, on capability tables in the storage that the
  boot carves; no thread enters or leaves EL0 for it. Deadlines, transfers,
  queued calls and the other ends of a call are left to the host tests.
- **Board.** None: no run on the Raspberry Pi 5 makes a call.

## Limitations

- No program can call, receive or reply: no operation of the ABI reaches the
  entries, since the modules that are to compose them are not implemented. For
  an image only the test composition composes them, and it creates an endpoint
  but drains none.
- A reply carries two words and no capability.
- No wait expires by itself: the module `waits` gives no first deadline yet,
  and no composer reads the time for it.
- A pause has no end: the entry that ends it at the removal of the capability
  does not exist.
- The records are kept for a thread pool and an endpoint pool of at most 256
  slots each; a slot beyond them reads as new or as cleared.
- One CPU: the order in which several CPUs take the tokens is not covered.
