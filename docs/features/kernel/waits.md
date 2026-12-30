---
id: krepi.kernel.waits
title: Waits
status: implemented
modules:
  - kernel/src/ipc_rig.rs
  - kernel/src/waits.rs
  - kernel/src/waits/copies.rs
  - kernel/src/waits/deadlines.rs
  - kernel/src/waits/notifications.rs
  - kernel/src/waits/queues.rs
  - kernel/src/waits/records.rs
  - kernel/src/waits/registrations.rs
operations:
  - sleep
tests:
  - kernel/src/ipc/tests/waits_results.rs
  - kernel/src/ipc/tests/waits_results/orders.rs
  - kernel/src/ipc_rig/tests.rs
  - kernel/src/waits/tests.rs
  - kernel/src/waits/tests/deadlines.rs
  - kernel/src/waits/tests/examples.rs
  - kernel/src/waits/tests/expiries.rs
  - kernel/src/waits/tests/registers.rs
  - kernel/src/waits/tests/releases.rs
  - kernel/src/waits/tests/reuse.rs
  - kernel/src/waits/tests/rules.rs
  - kernel/src/waits/tests/sets.rs
  - kernel/src/waits/tests/signals.rs
  - kernel/src/waits/tests/sources.rs
  - kernel/src/waits/tests/writes.rs
suites:
  - qemu-boot
theorems:
  - Krepi.Proofs.Waits.Refinement.Notifications.signal
  - Krepi.Proofs.Waits.Refinement.Notifications.wait
  - Krepi.Proofs.Waits.Refinement.Deadlines.sleep
  - Krepi.Proofs.Waits.Refinement.WaitSets.checkSource
  - Krepi.Proofs.Waits.Refinement.WaitSets.waitSetAdd
  - Krepi.Proofs.Waits.Refinement.WaitSets.waitSetRemove
  - Krepi.Proofs.Waits.Refinement.WaitSets.sources
  - Krepi.Proofs.Waits.Refinement.WaitSets.waitSetWait
  - Krepi.Proofs.Waits.Refinement.Records.begin
  - Krepi.Proofs.Waits.Refinement.Records.deliver
  - Krepi.Proofs.Waits.Refinement.Records.complete
  - Krepi.Proofs.Waits.Refinement.Deadlines.firstDeadline
  - Krepi.Proofs.Waits.Refinement.Records.sourceReady
  - Krepi.Proofs.Waits.Refinement.Release.drain
  - Krepi.Proofs.Waits.Refinement.Release.revoked
  - Krepi.Proofs.Waits.Refinement.Release.unpause
  - Krepi.Proofs.Waits.Refinement.Release.cancel
  - Krepi.Proofs.Waits.Refinement.Results.completionWrite
  - Krepi.Proofs.Waits.Refinement.Provided.waitsBegin
  - Krepi.Proofs.Waits.Refinement.Provided.waitsDeliver
  - Krepi.Proofs.Waits.Refinement.Provided.waitsComplete
  - Krepi.Proofs.Waits.Refinement.Provided.waitsSourceReady
  - Krepi.Proofs.Waits.Refinement.Provided.completionWriteReturns
  - Krepi.Proofs.Waits.Refinement.Settled.waitersSettled
  - Krepi.Proofs.Waits.Refinement.Settled.waitSetsLinked
  - Krepi.Proofs.Waits.Refinement.Notices.bootNoticesCurrent
  - Krepi.Proofs.Waits.Refinement.Notices.stepNoticesCurrent
  - Krepi.Proofs.Waits.Refinement.Notices.releaseKeepsNotices
  - Krepi.Proofs.Waits.Refinement.Notices.occupyKeepsNotices
related:
  - krepi.kernel.capabilities
  - krepi.kernel.context
  - krepi.kernel.ipc
  - krepi.kernel.object-table
  - krepi.kernel.scheduling
---

# Waits

## Summary

A thread that blocks has one wait, and the first event that ends its wait
gives it a result. The module `waits` of the core holds what this needs: the
wait record of each thread, with the generation of its waits; the completion
of a wait, whose results go into the saved context of the thread;
notifications, whose signals gather in a word that a wait takes whole; the
wait set of each thread, with which it waits for up to four notifications and
endpoints at once; the deadline table, which keeps the waits that have a
deadline in the order in which they expire; the sleep; the end of the waits on
an object before its release and of those through a revoked capability; and
the part of a kill that takes a thread out of its wait.

This is kernel state in EL1. A program can use one operation of it, `sleep`,
through the [dispatch](dispatch.md), which also ends the waits whose deadline
has passed. A program can create a notification,
but the operations on notifications and wait sets and
the destruction of a process do not exist yet (planned). The
module `ipc` composes four of the 17 entries for the waits of calls and receives
([IPC](ipc.md)). The test composition `ipc_rig` of the core composes seven, one
of the four among them, for a test image of QEMU virt, which makes three waits
at EL1. Host tests alone call six: `wait_set_remove`,
`sources`, `drain`, `revoked`, `unpause` and `cancel`.

So the status is `implemented` for the module, whose
[entries](../../domains/ipc-waits/waits/contract.md#entry-points) all exist and
answer the frozen vectors of the component. The rest of its composition
belongs to the features of the modules that compose it. The refinement of its
code is proved under the premises of the
[proof path](../../domains/ipc-waits/waits/proof.md)
([Verification](#verification)). The component belongs to the
[domain](../../domains/ipc-waits/README.md) IPC and waits.

## Interface

The module serves the operation `sleep` of the ABI. Every item of the module
`waits` of the core crate `krepi-kernel` is `pub(crate)`. The entries are rows
of the component's
[contract](../../domains/ipc-waits/waits/contract.md#entry-points). Those for
the modules `dispatch`, which calls `sleep`, `first_deadline` and `complete`,
and `lifecycle` (planned):

- `waits::signal(target, bits)`: the bits ORed into the word of a
  notification. The `SignalTarget` is the handle of a caller, with SIGNAL, or
  a reference, for the signals of the kernel. It gives the thread to make
  ready, or none.
- `waits::wait(caller, handle, deadline, now)`: the wait of the caller on a
  notification through a handle with WAIT.
- `waits::sleep(caller, deadline, now)`: the wait of the caller for the time
  `deadline` alone.
- `waits::check_source(caller, position, handle)`: the `Source` of a handle
  for a position of the wait set of the caller, a notification with WAIT or
  an endpoint with RECEIVE. The composer then asks `ipc::check_receiver`
  whether the caller is the bound thread of the endpoint.
- `waits::wait_set_add(caller, position, source)` and
  `waits::wait_set_remove(caller, position)`: the registration of the source
  at the position, and its removal.
- `waits::sources(caller)`: the live endpoints that the wait set registers, by
  position. The composer asks `ipc::has_call` whether a call is queued on
  each.
- `waits::wait_set_wait(caller, deadline, queued, now)`: the wait of the
  caller on its wait set, with these answers by position.
- `waits::first_deadline()`: the first wait of the deadline table, an `Expiry`
  with its thread, its generation, its deadline and its kind, or none.
- `waits::drain(target)`: the end of one wait on an object before its release.
  The `DrainTarget` is a notification, or an endpoint with its bound thread.
  It gives the thread to make ready, or none when no wait remains.
- `waits::revoked(thread, target)`: whether the pending wait of `thread` goes
  through a capability below the revoked one, a `Revocation` with the
  generation of the wait, the entry of the capability and the positions of a
  wait set, or none.
- `waits::unpause(thread, entry)`: the end of the pause of `thread` at the
  removal of the capability of `entry`. It gives the thread to make ready, or
  none.
- `waits::cancel(thread)`: the end of the wait or of the pause of a thread
  that is killed.

Those that the module `ipc` calls:

- `waits::begin(thread, kind, endpoint, entry, transfer, deadline, now)`:
  the wait of a call or of a receive that blocks its caller. `entry` is the
  reference of the capability of the operation, and `transfer` that of the
  source of the capability that a queued call sends, or none.
- `waits::deliver(thread)`: the delivery of the queued call of `thread`,
  whose wait no longer goes through the source of its transfer.
- `waits::complete(thread, generation, outcome)`: the end of the wait of
  `thread`. It gives the thread to make ready, or none. The expiry of a wait
  of this module is to use it as well.
- `waits::source_ready(endpoint, thread)`: a call has joined the queue of an
  endpoint whose bound thread is `thread`. It gives the thread when this ends
  its wait on its wait set, or none.

A `Party` is the running thread with its process, whose table holds its
handles, and `now` the time of the transition. `wait`, `sleep` and
`wait_set_wait` give a `WaitReturn`: `Results` with the outcome of a call that
returns at once, or `Blocked`. An `Outcome` is `Success` with five values,
`Timeout`, `PeerClosed`, `Refused` with the error of a refused delivery,
`Revoked` with the entry that is revoked and the positions of a wait set, or
`Cancelled`. The word that a wait takes is the first of the five values. The
report of a wait set takes two, the ready and the removed positions, with the
bit $i$ for position $i$, until the ABI inventory has the operation (planned)
and its encoding. Every error is one of `WaitsError`: `InvalidBits`,
`InvalidPosition`, the errors of a [lookup](capabilities.md#interface) with
their names, from `InvalidHandle` to `TransferPending`, `DuplicateSource`,
`PositionOccupied`, `PositionEmpty`, `EmptyWaitSet`, `GenerationExhausted` and
`InvalidState`; its variant `Capability` carries any other error of the
capability tables, which no lookup gives.

Every write entry also takes the state of the module, `Waits`, by `&`, and by
`&mut` its copies for the write set in progress, `WaitCopies`, the object
table, with which it resolves a reference, and the write-set buffer of the
executing CPU. `sources` and `revoked` take the state and the copies by `&`,
and no buffer; `first_deadline` these two alone; and `check_source` neither.
`signal`, `wait`, `check_source`, `wait_set_wait` and `revoked` take the
capability tables by `&` too. The functions beside the entries:

- `Waits::new` and `WaitCopies::new`: no wait, no registration, every
  notification cleared, and no copy.
- `Source::endpoint()`: the endpoint of a source, for `ipc::check_receiver`,
  or none for a notification.
- `WaitCopies::commit(waits)` and `WaitCopies::discard()`: the write-back and
  the drop of the copies, which the composer calls with those of its buffer.
  The commit gives the results of the wait that the write set completed, a
  `Completion`.
- `Completion::write(context, bounds, code)`: the write of the results into
  the saved context of the thread, with the code of the outcome.
- `Waits::waiting` and `Waits::queue`: the kind, the source and the
  generation of the wait of a thread, and its links in the queue of its
  source, which `WaitCopies::set_queue` writes without a check. The module
  `ipc` links the queues of its calls through them.

For the test image the module `ipc_rig` has five `pub` functions on these
entries ([IPC](ipc.md#the-module-ipc_rig)).

## Semantics

- **One wait.** A thread has at most one pending wait. `begin` refuses, with
  `InvalidState`, a thread that waits or is paused and a deadline that has
  passed: its caller makes these checks before it blocks a thread. That the
  caller of `wait`, `sleep` and the entries of its wait set runs, and so waits
  for nothing, is a premise that their composer keeps.
- **Generations.** Each wait that blocks takes the next 64-bit generation of
  its thread, from 1. At $2^{64} - 1$ no further wait blocks
  (`GenerationExhausted`), while a call that returns at once takes no
  generation and still succeeds.
- **The first completion.** `complete` ends the pending wait with the
  generation that it names. For a wait that has ended, or another
  generation, it changes nothing and gives none, which is no error.
- **Outcomes.** Every outcome but `Revoked` and `Cancelled` gives the thread
  to make ready. `Revoked` pauses the thread until the capability is removed,
  and `Cancelled`, the kill of the thread, leaves no result.
- **Results.** A completion writes `x0` to `x5`: the code of the outcome, and
  the five values of a success or zeros. A saved context that `validate`
  refuses gets no register, and the wait has ended all the same.
- **Signals.** The word of a notification is the OR of the bits signalled
  since a wait last took it. The bits 0 are refused (`InvalidBits`). A signal
  ends one wait at most. When threads wait on the notification with `wait`,
  the first that began to wait gets the whole word, which becomes 0, and the
  others keep waiting. Otherwise the bits stay in the word, and the first
  thread that waits on a wait set with the notification gets its report. A
  signal allocates nothing and never waits.
- **Waits on a notification.** `wait` looks up its handle and then takes the
  first case that holds: a deadline that has passed ends the call with
  `Timeout` and leaves the word as it is; a word that is not 0 ends it with
  that word, which becomes 0; and otherwise the thread blocks, behind every
  thread that waits on the notification. A notification belongs to no thread:
  any holder of WAIT may wait on it.
- **Registrations.** Each of the four positions of a thread holds one source
  or none. A position beyond them is refused (`InvalidPosition`), and so are
  an object that another position holds (`DuplicateSource`), a position that
  is taken (`PositionOccupied`) and the removal at a free one
  (`PositionEmpty`). A registration stays across waits until it is removed or
  a report gives its position as removed.
- **Waits on a wait set.** `wait_set_wait` needs a registration
  (`EmptyWaitSet`), and a deadline that has passed ends it with `Timeout`. It
  then looks up the capability of each registration again. A source whose
  lookup fails is removed; of the others, a notification is ready when its
  word is not 0, and an endpoint when a call is queued on it. With a removed
  or a ready source the call returns at once with the report. Otherwise the
  thread blocks, behind every thread that waits on each of its notifications.
- **Reports.** A report is a success, also the one that a drain or a
  revocation causes. It takes nothing: the word stays for a `wait`, and the
  call for a `receive`. The registrations of the removed positions are
  cleared.
- **Calls on a source.** A call that joins the queue of an endpoint ends the
  wait of its bound thread when that waits on its wait set with the endpoint
  registered, with the position as ready.
- **Deadlines.** A deadline is a time in ticks of the virtual counter, and 0
  is none; it has passed when it is not later than `now`. The deadline table
  holds the pending waits with a deadline, of whatever kind, the earliest
  first and equal ones in the order in which they began.
- **Sleeps.** A sleep until a time that is not later than `now`, 0 among
  them, returns at once with success. A later one blocks with that time as its
  deadline, and its end is a success, not a timeout.
- **Expiry.** No wait expires by itself. Before the operation of each
  transition the [dispatch](dispatch.md) settles the first wait of the table
  while its deadline has passed: with `complete` and `Timeout`, or success for a
  sleep, and with `ipc::settle` for a call or a receive.
- **Drains.** Before the release of an object its composer is to call `drain`
  until it gives none. Each call ends one wait, for a notification in the
  order in which the waits began: a wait on the notification itself with
  `PeerClosed`, and one on a wait set with the report of the position as
  removed. A bound thread that is not live has no wait to end.
- **Revocations.** `revoked` finds a pending wait through a live capability
  below the revoked one: of a call or a receive its own capability, or the
  source of a queued transfer; of a wait on a notification the one that it
  went through; and of a wait set those of its registrations. The composer
  ends the wait with what it gives, and the thread is paused. `unpause` ends
  the pause when the entry that is removed is the one that the pause names,
  and does nothing otherwise.
- **Kills.** `cancel` takes a thread out of a wait on a notification or on its
  wait set or out of a sleep, without a result, and clears a pause. It changes
  nothing for a call or a receive, which `ipc::settle` ends, and for a thread
  that neither waits nor is paused.
- **A slot used again.** A record and a wait set name the thread that they
  describe, and the fields of a notification name the notification. A thread
  that takes the slot of another has no wait, the generation 0, no pause and
  no registration, and a notification that takes the slot of another has the
  word 0 and no waiter.
- **Checks first.** Each entry makes all its checks before its first write,
  and a refused entry changes and stages nothing.
- **Bounds of work.** `begin`, `wait`, `sleep` and `wait_set_wait` walk the
  deadline table, at most 256 waits; no other entry loops over waits. `begin`
  and `sleep` write at most 3 items, `wait` 6, `source_ready` 9,
  `wait_set_wait`, `signal`, `drain`, `complete` and `cancel` 11, and
  `deliver`, `wait_set_add`, `wait_set_remove` and `unpause` 1; nothing is
  allocated.

## Examples

Each example calls the entries of the module, each call in a write set of its
own that is written back.

### ex1: A call times out once

A thread begins a call at 3 with the deadline 10: the wait has the generation
1, and the deadline table holds the thread. The completion of the generation 1
with `Timeout` gives the thread, with `Timeout` as its results, and empties
the table. A second completion of the generation 1, with `Success`, gives none
and no results.

### ex2: The order of the deadline table

Four threads A, B, C and D begin calls in this order with the deadlines 20,
10, 20 and 0. The table holds B, A and C; D waits without a deadline. After
the completion of A's wait it holds B and C.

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

### ex6: A wait takes the bits of earlier signals

A thread signals a notification through a handle with SIGNAL, first the bits 1
and then the bits 4. No thread waits, so the word is 5. The wait of another
thread, through a handle with WAIT, returns at once with 5, and the word is 0.
Its next wait blocks.

### ex7: A signal ends the first of two waits

The threads A and B wait on a notification, A first, and both block. The
kernel signals it, through its reference, with the bits 2: the signal gives A,
with 2 as the first value of its success, the word is 0 and B waits on. A
signal with the bits 4 gives B with 4.

### ex8: A signal at the deadline comes too late

A thread waits at 3 on a notification until 10. The first wait of the deadline
table is this one, with the generation 1 and the deadline 10. At 10 its
completion with `Timeout`, which comes before the operation of that time,
gives the thread. A signal with the bits 4 then finds no waiter, and the next
wait of the thread takes the 4 at once.

### ex9: A sleep ends with success

A sleep until 10 at 10 returns at once with success and takes no generation.
At 3 the same sleep blocks, and it is the first wait of the deadline table,
with the generation 1 and the deadline 10. Its completion with success gives
the thread, and the table is empty.

### ex10: A kill leaves the other waiter

The threads A, until 10, and B, without a deadline, wait on a notification.
The kill of A leaves no result: B alone is in the queues of the notification,
and the deadline table is empty. A signal with the bits 1 then gives B.

### ex11: A signal without bits or without the right is refused

The word of a notification is 4. A signal of the bits 0 through a handle with
SIGNAL is refused with `InvalidBits`, and one of the bits 1 through a handle
with WAIT alone with `PermissionDenied`. The word is still 4. These are
rejected inputs of the feature.

### ex12: A signal ends a wait on a wait set

A thread has the notifications A and B at the positions 0 and 2 of its wait set
and waits on it. The kernel signals B with the bits 8: the signal gives the
thread, whose report has the position 2 as ready, so its first value is 4 and
its second 0, and the word of B is still 8. The next wait on the wait set
returns at once with the same report. A wait on B then takes the 8, and after
it a wait on the wait set blocks.

### ex13: A refused registration changes nothing

A thread without a registration waits on its wait set and is refused with
`EmptyWaitSet`. It then has the notification A at the position 1. A
notification B at the position 4 is refused with `InvalidPosition`, A at the
position 0 with `DuplicateSource`, B at the position 1 with
`PositionOccupied`, and the removal at the position 2 with `PositionEmpty`. A
is still at the position 1, and the other positions are free. These are
rejected inputs of the feature.

### ex14: A call ends the wait of the bound thread

A server has a notification at the position 0 of its wait set and its endpoint
at the position 1, and waits on it until 10. A call joins the queue of the
endpoint: `source_ready` gives the server, whose report has the position 1 as
ready, so its first value is 2, and the deadline table is empty. For the next
call that joins the queue it gives none. While a call is queued, the next wait
of the server on its wait set returns at once with the same report.

### ex15: A closed capability is reported once

A thread has the notifications A and B at the positions 0 and 1 of its wait set
and does not wait. B is signalled, and the capability to A is closed. The next
wait on the wait set returns at once with the position 1 as ready and the
position 0 as removed: its first value is 2 and its second 1. The position 0
is free now, so the wait after it gives 2 and 0.

### ex16: A release ends the waits on its object

The thread S has a notification at the position 3 of its wait set and waits on
it, and after it the thread D waits on the notification itself. Before the
release of the notification the first drain gives S with the position 3 as
removed, so its second value is 8, and clears that registration. The second
drain gives D with `PeerClosed`, and the third gives none. After the release a
wait through the old handle is refused with `StaleReference`, and the next
notification of the slot has the word 0 and no waiter.

### ex17: A revocation pauses the thread until the removal

A thread has the notifications A and B at the positions 0 and 1 of its wait set
and waits on it until 10. Its capability to B is derived from another one,
whose revocation becomes pending. `revoked` gives the generation 1, the entry
of the derived capability and the position 1. The completion with these gives
no thread: the report has the position 1 as removed, so its second value is 2,
and that registration alone is cleared. The thread is in no queue and not in
the deadline table, and it is paused: `begin` is refused with `InvalidState`.
The step of the revocation removes the derived capability. `unpause` with the
entry of the capability to A gives none; with that of the removed one it gives
the thread, once. The next wait of the thread on its wait set blocks.

## Design

- **One record for each thread.** A wait allocates nothing and never fails
  for want of a record, and its generation tells a late event of an earlier
  wait from one of the pending wait. The completer writes the results into the
  saved context and the thread returns with them, so no wait is polled or
  taken.
- **A word for the signals.** The bits take a fixed size whatever the number
  of the signals, so an interrupt or the kernel itself can signal. The word
  says that there is something to look at; the queue that it points to counts
  the messages.
- **Tables beside the object table.** `Waits` holds 256 records and 256 wait
  sets by thread slot, each with the reference of its thread; the word and the
  queues of 256 notifications by notification slot, each with the reference of
  its notification; and the ends of the deadline table. The slots of the
  object table hold none of it, so the release of a slot clears nothing here
  and the creation of an object writes nothing. A wait set has a reference of
  its own, since a thread may register a source before its first wait writes
  its record.
- **Two queues for a notification.** The waiter queue holds every thread that
  waits on it, with `wait` or on a wait set, and the direct queue those that
  wait with `wait`. A signal takes its waiter from the direct queue first, so
  a thread that takes the bits wins against one that a wait set only tells of
  them. A drain takes them from the waiter queue, in the order of their
  waits.
- **Links only while a thread waits.** A registration is in the waiter queue
  of its notification only while its thread waits on the wait set. So a
  release and a revocation have no idle registration to find: the next wait
  finds the removed source by its lookup.
- **Lists by thread slot.** The two queues and the deadline table link the
  records of their waits in both directions, and one insertion and one removal
  serve the three. So the end of a wait is a fixed number of writes, wherever
  it is in its queues. The walk to the place of a new wait in the deadline
  table starts from the last one.
- **One end for every wait.** `signal`, `source_ready`, `drain`, `complete`
  and `cancel` end a wait through one function: the thread leaves its queues,
  the registrations that the report gives as removed are cleared, the kind
  becomes none and the copies take the results.
- **Copies.** The write entries change copies that the composer commits or
  discards with its write-set buffer. A copy is found by its slot number
  without a loop.
- **The layer.** `waits`, in layer 5, refers to `objects`, `context` and
  `capabilities`. It gives the thread to make ready, or that its caller
  blocks, as a value, and the composer calls the scheduler.
- **Several CPUs.** The
  [state fields](../../domains/ipc-waits/waits/contract.md#state-fields) name
  the owner or the token of each field; with one CPU the executing CPU holds
  every token.
- **Provable shapes.** The module follows the provable Rust subset in the
  [code shapes](../../domains/ipc-waits/waits/proof.md#code-shapes) of its
  proof path: an entry holds the object table by `&mut` and lends it by `&` in
  each call, so it may return early from its checks.

## References

- The [requirements](../../domains/ipc-waits/waits/requirements.md) and the
  [contract](../../domains/ipc-waits/waits/contract.md) of the component, with
  the prototype rules that they take.
- The [porting record](../../porting/waits.md) of the module `waits`.

## Implementation

- `kernel/src/waits.rs`: the types, the guards and the 17 entries, each of
  which makes its checks, stages its keys and lets a submodule write the
  copies; the check of the sources of a wait set and the scan of the entries
  of a wait; and the beginning of a wait, the append to a queue and the end
  of a wait that the entries share.
- `kernel/src/waits/records.rs`: the checks of the entries and the errors of
  the other modules as those of this one, the changes of a record at the
  beginning, the delivery and the end of a wait, and `Completion::write`.
- `kernel/src/waits/registrations.rs`: the positions of a wait set, their
  checks and their changes, the links of a thread in them, the entries of a
  wait and the report of a wait set, with the copies of the wait sets, the
  write-back and the drop of these.
- `kernel/src/waits/notifications.rs`: the word and the ends of the queues of
  a notification, with their copies, the write-back and the drop of these.
- `kernel/src/waits/queues.rs`: the insertion into the three queues and the
  removal from them, and the keys of the neighbours of a thread.
- `kernel/src/waits/deadlines.rs`: the place of a wait in the deadline table
  and the keys of the items that its beginning and its end write for it.
- `kernel/src/waits/copies.rs`: the state after boot, the reads and writes of
  the copies, their write-back and their drop.
- `kernel/src/ipc_rig.rs`: the test composition, with
  `create_notification`, `wait`, `signal`, `wait_set` and `expire` beside the
  functions of a call.

## Verification

- **Host.** The tests of the module run in the `test` and `test-release`
  steps of `cargo xtask check`. Those of `rules.rs` and `deadlines.rs` make
  the waits of calls and receives. They cover the fields that a wait takes;
  deadlines before, at and after the time of the call, 0 and $2^{64} - 1$;
  the delivery; each outcome, and every later completion without an effect;
  the pause; the generation $2^{64} - 1$; a slot that another thread
  occupies; and the queue links. A property test with four fixed seeds
  compares the deadline table and every record with an independent model after
  each of 2,000 steps; it samples sequences and does not prove the order for
  all of them. The others cover the waits on a notification and the sleeps
  too:
  - `registers.rs`: the registers of each outcome and of the report of a wait
    set, and three contexts that `validate` refuses.
  - `writes.rs`: the errors of the write entries and of the lookups, which
    change and stage nothing; the items of the write sets of the waits on a
    notification, of the sleeps and of the waits of calls and receives, against
    the numbers of the contract; entries that read what the earlier ones of
    their write set wrote, registrations included; the write-back and the
    discard of the copies, and a write-back that fails at the fault-injection
    point; and the 64 records and the 64 notifications that the copies hold,
    with the slots 255 and 256 of each table.
  - `examples.rs`: the examples above.
- **Host, notifications.** Where a deadline passes, these tests settle the
  first wait of the table before the operation, as a composer is to do:
  - `signals.rs`: signals before a wait, after it has blocked and after its
    end, through a handle and through the reference, with the bits 1, $2^{63}$
    and $2^{64} - 1$, and the refusal of the bits 0; signals that coalesce; a
    waiter that leaves the queues from the first place, the last and between,
    by the end of its wait, by a revocation and by its kill; a signal and the
    kill of the first waiter in both orders; and the kill of a thread that
    sleeps, that is paused, that waits in a call or a receive, and that waits
    for nothing.
  - `expiries.rs`: a wait that times out at its deadline and not before; a
    signal before the deadline and at it; waits and sleeps with a deadline
    before, at and after the time of the call, 0 and $2^{64} - 1$; three waits
    that expire together, two of them with the same deadline; the last
    generation, after which no wait blocks; and the same deadlines and the last
    generation for a wait on a wait set.
  - `reuse.rs`: a notification and a thread in the slot of an earlier one,
    which has none of its registrations and of its generations; a wait set
    whose sources have left their slots to another notification or another
    capability; and the completions that come after the end of their wait.
- **Host, wait sets, releases and revocations.** Three files cover these:
  - `sources.rs`: the check of a position and of a handle; the errors of a
    registration and of its removal, in their order; the endpoints that the
    composer reads; a wait that reports at once, one that blocks, and one whose
    deadline has passed; a source whose object has been released, whose
    capability has been closed, or whose capability a pending or a complete
    revocation withdraws, beside a ready one; a registration that has been
    removed, which is in no queue and no report; an empty wait set; and the
    last generation.
  - `sets.rs`: each outcome of a wait on a wait set; a signal, which a direct
    waiter takes before a wait set whose wait began earlier; two waiters of one
    kind, of which the first wins; a call on a registered endpoint; each of
    four waiters, two direct and two of wait sets, that leaves their queue
    first; the items of the write sets of the entries of a wait set, of the
    ends of a wait on one and of a drain, against the numbers of the contract;
    and the 64 wait sets that the copies hold, with the slots 255 and 256 of
    the table.
  - `releases.rs`: the drains of a notification with both kinds of waiters and
    of an endpoint; the waits that a revocation finds below its target, near
    and far, and those that it does not; and the end of a pause.
- **Host, compositions.** The tests of the module `ipc` compose the entries
  with those of `ipc`, the scheduler, the budget ledger and the steps of a
  revocation: a wait set with an endpoint, the releases, the revocations with
  their pauses, the write sets, and a property test of the single winner
  against an independent model ([IPC](ipc.md#verification)).
- **Write sets.** For every entry the tests reach the most items that the
  [contract](../../domains/ipc-waits/waits/contract.md#check-and-execute)
  allows: 11 for `signal`, `wait_set_wait`, `drain`, `complete` and `cancel`, 9
  for `source_ready`, 7 for the end of a wait on a notification, 6 for `wait`,
  3 for `begin` and `sleep`, and 1 for the others that write.
- **Not reached on the host.** Of the bounds of the composed write sets three
  are not reached: 17 of 20 items for a call that ends the wait of the bound
  thread on its wait set, 14 of 15 for the settlement of a pending revocation,
  and 8 of 9 for the ends of the pauses in one step; no order of the entries
  reaches them ([IPC](ipc.md#verification)). No lookup gives the error
  `WrongPool`: a test of the mapping of the errors alone covers it for the
  entries that look up a handle.
- **Vectors.** `kernel/src/ipc/tests/waits_results.rs` answers the 61 frozen
  [vectors](../../domains/ipc-waits/waits/contract.md#legacy-test-vectors) that
  have a case and three of the objects contract, in 799 cases, checks each
  output and writes them to `ipc-waits/waits.results`. It is a file of the
  module `ipc`, to which this one does not refer, since many vectors need calls
  or the scheduler. Two vectors run every order of eight and of seven actions
  against a model of one wait, 90,720 orders in all; its file `orders.rs` makes
  one order of each of the 984 different sequences of calls of the entries, and
  400 orders of a fixed seed whole. `cargo xtask formal vectors` compares the
  results with the answers of the
  [specification](../../domains/ipc-waits/waits/specification.md) ([test
  vectors](../../formal-verification.md#test-vectors)). The one wait on a wait
  set of the vectors is refused with `GenerationExhausted`, so none reports or
  blocks, and none revokes the source of a copied capability after its
  delivery: the tests above cover all three.
  The [porting record](../../porting/waits.md#tests-carried-over) gives the 32
  vectors without a case and what is left out of the 10 that are replayed in
  part.
- **Host, test composition.** The tests of `ipc_rig` make a wait that a signal
  ends, one that expires and one on a wait set, and see a refused operation
  leave the state and the copies as they were.
- **Compile-time guards.** The `subset` step of `cargo xtask check` builds
  nine compile-fail cases below `kernel/compile-fail/`: struct literals of
  `WaitRecord`, `WaitSet` and its `Registration`, `Notifications`,
  `DeadlineTable` and `Source` outside the module, which their private fields
  refuse, and a derive of `Clone` on `WaitRecord`, `WaitSet`, `Notifications`
  and `DeadlineTable`, which the guards of the module refuse.
- **Proofs.** The proof target `waits` of `verification/targets.json` has the
  17 entries and `Completion::write` as its roots. For each root, a theorem
  listed in `theorems` states that the function returns what the specification
  gives, for a write entry the state of the copies after it and the keys that
  it stages, or its error in the same order, and that a failure writes
  nothing, for every input of its machine widths, under the premises of the
  [proof path](../../domains/ipc-waits/waits/proof.md#premises). Five more
  state of `begin`, `deliver`, `complete`, `source_ready` and
  `Completion::write` what the proof target `ipc` ([IPC](ipc.md#verification))
  takes as [premises](../../domains/ipc-waits/ipc/proof.md#assumptions) on
  its own copies of them, two what the records of a state in which the
  invariants hold read as, and four that a premise of seven entries holds
  after the boot and stays after each write entry, a release of a
  notification with an empty waiter queue and an occupation of its slot. The
  gate builds and audits the theorems and runs the registered mutants of the
  target, which the proofs reject. The statements of the component are
  proved. The target `ipc` proves the function that reads a wait and those
  that write back and drop the copies. No theorem covers the constructors of
  the state and of the copies, `Waits::new` and `WaitCopies::new`;
  `Source::endpoint`; the functions of `ipc_rig`; or the
  composition of the entries by their callers, which are open obligations. The
  qualification crate has cases for the [code
  shapes](../../domains/ipc-waits/waits/proof.md#code-shapes) that the proof
  path lists.
- **QEMU.** After its call ([IPC](ipc.md#verification)) the case
  `budget-schedule` of `cargo xtask qemu-boot` makes three waits of the same two
  threads on one notification at EL1, through the test composition: a signal
  ends the first with its bits; the second ends at its deadline and not before;
  and a signal ends the third, on a wait set, with the position of the
  notification. Three self-checks judge them
  ([testing](../../conventions/testing.md#entry-points)). The case reaches
  eight entries: `begin`, `complete`, `signal`, `wait`, `check_source`,
  `wait_set_add`, `wait_set_wait` and `first_deadline`. It gives no evidence of
  the other nine, of an endpoint in a wait set or of the timer: no thread enters
  or leaves EL0 for a wait, and the image passes the time of the deadline as a
  value.
- **Board.** None: no run on the Raspberry Pi 5 reaches the module.

## Limitations

- A program can sleep and create a notification,
  but not signal, wait or register a source: the operations
  that are to call those entries do not exist yet (planned).
- Of the waits of programs only a sleep expires, since no program makes another.
  The test composition ends a wait at the time that its image
  passes.
- No revocation and no release ends a wait yet: host tests alone call
  `revoked`, `unpause` and `drain`, since the dispatch does not compose them
  with the steps of a revocation or the release of an object yet (planned). An
  operation can release a notification, on which no thread can wait yet.
- The tables are kept for a thread pool and a notification pool of at most 256
  slots each; a slot beyond them reads as new or as cleared. `KernelRoot::new`
  refuses an object table with more of either ([kernel root](root.md)); a
  wiring that does not build its tables with it checks no such bound.
- One CPU: the order in which several CPUs take the tokens is not covered.
