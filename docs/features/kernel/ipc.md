---
id: krepi.kernel.ipc
title: IPC
status: partial
modules:
  - kernel/src/waits.rs
  - kernel/src/waits/copies.rs
  - kernel/src/waits/deadlines.rs
  - kernel/src/waits/records.rs
tests:
  - kernel/src/waits/tests.rs
  - kernel/src/waits/tests/deadlines.rs
  - kernel/src/waits/tests/examples.rs
  - kernel/src/waits/tests/registers.rs
  - kernel/src/waits/tests/rules.rs
  - kernel/src/waits/tests/writes.rs
suites: none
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
This document covers so far what a call and a receive need of a blocked
thread: its wait record, which holds what it waits on, through which
capabilities, until when and as which wait of the thread; the beginning of a
wait; the delivery of a queued call; the first completion alone, with its
results in the saved context of the thread; and the deadline table, which
keeps the waits that have a deadline in the order in which they expire.

The records are kernel state in EL1, one for each thread. The endpoints with
their queues, calls, receives and replies, the transfer of a capability with
a message and the loan of a budget to a server do not exist yet, and no
operation of the ABI reaches the module `waits`, so the status is `partial`.
Notifications, sleeps, wait sets, the expiry of a deadline and the parts of a
revocation, of the release of an object and of a kill in a wait belong to the
same component of the [domain](../../domains/ipc-waits/README.md) and do not
exist yet either.

## Interface

The module `waits` of the core crate `krepi-kernel` has no ABI operation yet.
Its entries are rows of the component's
[contract](../../domains/ipc-waits/waits/contract.md#entry-points), called by
the module `ipc` (planned):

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

Every item is `pub(crate)`. Every entry also takes the state of the module,
`Waits`, by `&`, and by `&mut` its copies for the write set in progress,
`WaitCopies`, the object table, with which it resolves the thread, and the
write-set buffer of the executing CPU. The functions beside the entries:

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

## Semantics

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

Each example calls the entries as the module `ipc` is to call them, each in a
write set of its own that is written back.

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

## Design

- **One record for each thread.** A wait allocates nothing and never fails
  for want of a record, and its generation tells a late event of an earlier
  wait from one of the pending wait. The completer writes the results into the
  saved context and the thread returns with them, so no wait is polled or
  taken.
- **A table beside the object table.** `Waits` holds 256 records by thread
  slot, each with the reference of its thread, and the ends of the deadline
  table; the slots of the object table hold none of it. The budget ledger
  and the scheduler keep their records in the same way.
- **A list by thread slot.** The deadline table links the records of its
  waits in both directions, so the end of a wait is a fixed number of writes.
  The walk to the place of a new wait starts from the last one.
- **Copies.** The write entries change copies that the composer commits or
  discards with its write-set buffer. A copy is found by its slot number
  without a loop.
- **Layer 5.** The module refers to `objects`, `context` and `capabilities`.
  It gives the thread to make ready as a value, and the composer calls the
  scheduler.
- **Several CPUs.** The fields of a record are per-thread, and its queue and
  deadline links and the ends of the table shared under the tokens that the
  [state fields](../../domains/ipc-waits/waits/contract.md#state-fields)
  name; with one CPU the executing CPU holds every token.
- **Provable shapes.** The module follows the provable Rust subset in the
  code shapes of its
  [proof path](../../domains/ipc-waits/waits/proof.md#code-shapes): an entry
  holds the object table by `&mut` and lends it by `&` in each call, so it
  may return early from its checks.

## References

- The [requirements](../../domains/ipc-waits/waits/requirements.md) and the
  [contract](../../domains/ipc-waits/waits/contract.md) of the component,
  with the prototype rules that they take.

## Implementation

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

- **Host.** The tests of the module run in the `test` and `test-release`
  steps of `cargo xtask check`: the fields that a wait takes; deadlines
  before, at and after the time of the call, 0 and $2^{64} - 1$; the
  delivery; each outcome, and every later completion without an effect; the
  pause; the generation $2^{64} - 1$; a slot that another thread occupies;
  the queue links; the registers of each outcome, and three contexts that
  `validate` refuses; each error of each entry, which changes and stages
  nothing; the items of each entry; write sets that are discarded or fail at
  the fault-injection point; and the examples above. A property test with
  four fixed seeds compares the deadline table and every record with an
  independent model after each of 2,000 steps; it samples sequences and does
  not prove the order for all of them. No frozen vector is replayed yet: the
  [vectors](../../domains/ipc-waits/waits/contract.md#legacy-test-vectors) of
  the component also need the entries that do not exist.
- **Compile-time guards.** The `subset` step of `cargo xtask check` builds
  four compile-fail cases below `kernel/compile-fail/`: struct literals of
  `WaitRecord` and `DeadlineTable` outside the module, which their private
  fields refuse, and a derive of `Clone` on each, which the guards of the
  module refuse.
- **Proofs.** No theorem covers the code. The planned target `waits` of
  `verification/targets.json` names 17 roots, 13 of which do not exist, so a
  run that names it fails before it translates the four entries. The
  qualification crate has a case for each code shape that they use, but for
  the change of the copies of two or three records
  ([code shapes](../../domains/ipc-waits/waits/proof.md#code-shapes)).
- **QEMU and board.** None: no image holds the state of the module.

## Limitations

- No call, receive or reply exists: the module `ipc`, which is to compose the
  entries, is not implemented, and nothing calls them but the tests.
- No wait expires by itself: the module gives no first deadline yet, and no
  composer reads the time for it.
- A pause has no end: the entry that ends it at the removal of the capability
  does not exist.
- The records are kept for a thread pool of at most 256 slots; a slot beyond
  it reads as new.
- One CPU: the order in which several CPUs take the tokens is not covered.
