---
id: krepi.kernel.waits
title: Waits
status: partial
modules:
  - kernel/src/waits.rs
  - kernel/src/waits/copies.rs
  - kernel/src/waits/deadlines.rs
  - kernel/src/waits/notifications.rs
  - kernel/src/waits/queues.rs
  - kernel/src/waits/records.rs
tests:
  - kernel/src/waits/tests.rs
  - kernel/src/waits/tests/deadlines.rs
  - kernel/src/waits/tests/examples.rs
  - kernel/src/waits/tests/expiries.rs
  - kernel/src/waits/tests/registers.rs
  - kernel/src/waits/tests/reuse.rs
  - kernel/src/waits/tests/rules.rs
  - kernel/src/waits/tests/signals.rs
  - kernel/src/waits/tests/writes.rs
suites:
  - qemu-boot
theorems: none
related:
  - krepi.kernel.capabilities
  - krepi.kernel.context
  - krepi.kernel.ipc
  - krepi.kernel.object-table
  - krepi.kernel.scheduling
---

# Waits

## Summary

A thread that blocks waits for one thing, and the first event that ends its
wait gives it a result. The module `waits` of the core holds what this needs:
the wait record of each thread, with the generation of its waits; the
completion of a wait, whose results go into the saved context of the thread;
notifications, whose signals gather in a word that a wait takes whole; the
deadline table, which keeps the waits that have a deadline in the order in
which they expire; the sleep; and the part of a kill that takes a thread out
of its wait.

This is kernel state in EL1, and no program can use it yet. No system call
reaches the module: the modules that are to compose its entries into
operations, the dispatch of a system call and the destruction of a process, do
not exist, and neither does the creation of a notification. The module `ipc`
composes four of the nine entries for the waits of calls and receives
([IPC](ipc.md)). The other five, `signal`, `wait`, `sleep`, `first_deadline`
and `cancel`, are called by host tests alone: no image calls them.

The status is `partial`, since the other 8 functions of the
[entries](../../domains/ipc-waits/waits/contract.md#entry-points) are planned:
those of wait sets, with which a thread waits for several sources at once; the
drain, which ends the waits on an object before its release; and those that
find the waits through a revoked capability and end the pause of their
threads. The component belongs to the
[domain](../../domains/ipc-waits/README.md) IPC and waits.

## Interface

No ABI operation exists yet, and every item of the module `waits` of the core
crate `krepi-kernel` is `pub(crate)`. The entries are rows of the component's
[contract](../../domains/ipc-waits/waits/contract.md#entry-points). Those for
the modules `dispatch` and `lifecycle` (planned):

- `waits::signal(target, bits)`: the bits ORed into the word of a
  notification. The `SignalTarget` is the handle of a caller, with SIGNAL, or
  a reference, for the signals of the kernel. It gives the thread to make
  ready, or none.
- `waits::wait(caller, handle, deadline, now)`: the wait of the caller on a
  notification through a handle with WAIT.
- `waits::sleep(caller, deadline, now)`: the wait of the caller for the time
  `deadline` alone.
- `waits::first_deadline()`: the first wait of the deadline table, an `Expiry`
  with its thread, its generation, its deadline and its kind, or none.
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
  endpoint whose bound thread is `thread`. It gives the thread whose wait on
  its wait set this completes: none while no wait set exists.

A `Party` is the running thread with its process, whose table holds its
handles, and `now` the time of the transition. `wait` and `sleep` give a
`WaitReturn`: `Results` with the outcome of a call that returns at once, or
`Blocked`. An `Outcome` is `Success` with five values, `Timeout`,
`PeerClosed`, `Refused` with the error of a refused delivery, `Revoked` with
the entry that is revoked, or `Cancelled`; the word that a wait takes is the
first of the five values. Every error is one of `WaitsError`: `InvalidBits`,
the errors of a [lookup](capabilities.md#interface) with their names, from
`InvalidHandle` to `TransferPending`, `GenerationExhausted` and
`InvalidState`; its variant `Capability` carries any other error of the
capability tables, which no lookup gives.

Every write entry also takes the state of the module, `Waits`, by `&`, and by
`&mut` its copies for the write set in progress, `WaitCopies`, the object
table, with which it resolves a reference, and the write-set buffer of the
executing CPU; `signal` and `wait` take the capability tables by `&` too.
`first_deadline` takes the state and the copies alone, both by `&`. The
functions beside the entries:

- `Waits::new` and `WaitCopies::new`: no wait, every notification cleared,
  and no copy.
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

## Semantics

- **One wait.** A thread has at most one pending wait. `begin` refuses, with
  `InvalidState`, a thread that waits or is paused and a deadline that has
  passed: its caller makes these checks before it blocks a thread. That the
  caller of `wait` and of `sleep` runs, and so waits for nothing, is a premise
  that their composer keeps.
- **Generations.** Each wait that blocks takes the next 64-bit generation of
  its thread, from 1. At $2^{64} - 1$ no further wait blocks
  (`GenerationExhausted`), while a `wait` or a `sleep` that returns at once
  takes no generation and still succeeds.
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
  since a wait last took it. The bits 0 are refused (`InvalidBits`). When
  threads wait on the notification, the first that began to wait gets the
  whole word, which becomes 0, and the others keep waiting; otherwise the bits
  stay in the word. A signal allocates nothing and never waits.
- **Waits on a notification.** `wait` looks up its handle and then takes the
  first case that holds: a deadline that has passed ends the call with
  `Timeout` and leaves the word as it is; a word that is not 0 ends it with
  that word, which becomes 0; and otherwise the thread blocks, behind every
  thread that waits on the notification. A notification belongs to no thread:
  any holder of WAIT may wait on it.
- **Deadlines.** A deadline is a time in ticks of the virtual counter, and 0
  is none; it has passed when it is not later than `now`. The deadline table
  holds the pending waits with a deadline, of whatever kind, the earliest
  first and equal ones in the order in which they began.
- **Sleeps.** A sleep until a time that is not later than `now`, 0 among
  them, returns at once with success. A later one blocks with that time as its
  deadline, and its end is a success, not a timeout.
- **Expiry.** No wait expires by itself. Before the operation of each
  transition the composer is to settle the first wait of the table while its
  deadline has passed: with `complete` and `Timeout`, or success for a sleep,
  and with `ipc::settle` for a call or a receive.
- **Kills.** `cancel` takes a thread out of a wait on a notification or out of
  a sleep, without a result, and clears a pause. It changes nothing for a call
  or a receive, which `ipc::settle` ends, and for a thread that neither waits
  nor is paused.
- **A slot used again.** A record names the thread that it describes, and the
  fields of a notification name the notification. A thread that takes the slot
  of another has no wait, the generation 0 and no pause, and a notification
  that takes the slot of another has the word 0 and no waiter.
- **Checks first.** Each entry makes all its checks before its first write,
  and a refused entry changes and stages nothing.
- **Bounds of work.** `begin`, `wait` and `sleep` walk the deadline table, at
  most 256 waits; no other entry loops over waits. `begin` and `sleep` write
  at most 3 items, `wait` 6, `signal`, `complete` and `cancel` 7 and `deliver`
  1; nothing is allocated.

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
- **Tables beside the object table.** `Waits` holds 256 records by thread
  slot, each with the reference of its thread; the word and the queues of 256
  notifications by notification slot, each with the reference of its
  notification; and the ends of the deadline table. The slots of the object
  table hold none of it, so the release of a slot clears nothing here and the
  creation of an object writes nothing.
- **Two queues for a notification.** The waiter queue holds every thread that
  waits on it, and the direct queue those that wait with `wait`. Until wait
  sets exist both hold the same threads. A signal takes its waiter from the
  direct queue, so a thread that takes the bits will win against one that a
  wait set only tells of them.
- **Lists by thread slot.** The two queues and the deadline table link the
  records of their waits in both directions, and one insertion and one removal
  serve the three. So the end of a wait is a fixed number of writes, wherever
  it is in its queues. The walk to the place of a new wait in the deadline
  table starts from the last one.
- **One end for every wait.** `signal`, `complete` and `cancel` end a wait
  through one function: the thread leaves its queues, the kind becomes none
  and the copies take the results.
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

## Implementation

- `kernel/src/waits.rs`: the types, the guards and the nine entries, each of
  which makes its checks, stages its keys and lets a submodule write the
  copies; and the beginning of a wait, the append to a queue and the end of a
  wait that the entries share.
- `kernel/src/waits/records.rs`: the checks of the entries and the errors of
  the other modules as those of this one, the changes of a record at the
  beginning, the delivery and the end of a wait, and `Completion::write`.
- `kernel/src/waits/notifications.rs`: the word and the ends of the queues of
  a notification, with their copies, the write-back and the drop of these.
- `kernel/src/waits/queues.rs`: the insertion into the three queues and the
  removal from them, and the keys of the neighbours of a thread.
- `kernel/src/waits/deadlines.rs`: the place of a wait in the deadline table
  and the keys of the items that its beginning and its end write for it.
- `kernel/src/waits/copies.rs`: the state after boot, the reads and writes of
  the copies, their write-back and their drop.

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
  - `registers.rs`: the registers of each outcome, and three contexts that
    `validate` refuses.
  - `writes.rs`: the errors of each write entry, which change and stage
    nothing; the items of each write set, against the numbers of the
    contract; entries that read what the earlier ones of their write set
    wrote; the write-back and the discard of the copies, and a write-back
    that fails at the fault-injection point; and the 64 records and the 64
    notifications that the copies hold, with the slots 255 and 256 of each
    table.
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
    before, at and after the time of the call, 0 and $2^{64} - 1$; three
    waits that expire together, two of them with the same deadline; and the
    last generation, after which no wait blocks.
  - `reuse.rs`: a notification and a thread in the slot of an earlier one, and
    the completions that come after the end of their wait.
- **Host, compositions.** The tests of the module `ipc` compose the entries
  with the scheduler and the budget ledger ([IPC](ipc.md#verification)).
- **Not reached on the host.** Until wait sets exist, both queues of a
  notification hold the same threads. So no test shows that a signal prefers a
  direct waiter, and the largest write sets that the tests reach have 5 items,
  while the [contract](../../domains/ipc-waits/waits/contract.md#check-and-execute)
  allows 6 for `wait` and 7 for the end of a wait on a notification. No lookup
  gives the error `WrongPool`: a test of the mapping of the errors alone covers
  it for `signal` through a handle and for `wait`.
- **Vectors.** The frozen
  [vectors](../../domains/ipc-waits/waits/contract.md#legacy-test-vectors) of
  the component are not replayed yet: some of their cases release an object or
  revoke a capability, for which the entries do not exist.
- **Compile-time guards.** The `subset` step of `cargo xtask check` builds
  six compile-fail cases below `kernel/compile-fail/`: struct literals of
  `WaitRecord`, `Notifications` and `DeadlineTable` outside the module, which
  their private fields refuse, and a derive of `Clone` on each, which the
  guards of the module refuse.
- **Proofs.** No theorem covers the code. The specification of the component
  and its statements are proved; the refinement of the entries is not stated
  yet. The planned target `waits` of `verification/targets.json` names 17
  roots, 8 of which do not exist, so a run that names it fails. The planned
  target `ipc` translates the four entries that the module `ipc` calls; no run
  of the gate translates the other five yet. The qualification crate has a
  case for each code shape that the module uses
  ([code shapes](../../domains/ipc-waits/waits/proof.md#code-shapes)).
- **QEMU.** The case `budget-schedule` of `cargo xtask qemu-boot` makes one
  call through the test composition of the module `ipc`
  ([IPC](ipc.md#verification)), which calls `begin` and `complete`, writes the
  copies back and writes the results into saved contexts at EL1. It gives no
  evidence of the other seven entries, of a deadline or of a notification.
- **Board.** None: no run on the Raspberry Pi 5 reaches the module.

## Limitations

- No program can signal, wait or sleep: no operation of the ABI reaches the
  entries, since the modules that are to compose them are not implemented.
- A thread waits for one source: wait sets are planned, so `source_ready`
  completes no wait.
- No wait expires by itself: no composer reads the time for the first
  deadline yet.
- A pause ends only by a kill: the entry that ends it at the removal of the
  capability does not exist, and neither does the one that finds the waits
  through a revoked capability.
- The entry that ends the waits on a notification or an endpoint before its
  release does not exist.
- The tables are kept for a thread pool and a notification pool of at most 256
  slots each; a slot beyond them reads as new or as cleared. No boot wiring
  checks the notification pool against this bound.
- One CPU: the order in which several CPUs take the tokens is not covered.
