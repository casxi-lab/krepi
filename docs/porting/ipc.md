---
source: prototype@ec8305c618a8f4e84e0707fa56beac5673f4675e
paths:
  - src/abi/ipc.rs
  - src/abi/ipc/tests.rs
  - src/abi/ipc/tests/authority.rs
  - src/abi/ipc/tests/lifecycle.rs
  - src/abi/ipc/tests/validation.rs
  - src/ipc/admission.rs
  - src/ipc/budget.rs
  - src/ipc/completion.rs
  - src/ipc/mod.rs
  - src/ipc/state.rs
  - src/ipc/tests.rs
  - src/ipc/tests/admission.rs
  - src/ipc/tests/closure.rs
  - src/ipc/tests/lifetime.rs
  - src/ipc/tests/ordering.rs
destination:
  - kernel/src/ipc.rs
  - kernel/src/ipc
treatment: redesigned
features:
  - krepi.kernel.ipc
---

# Porting record: kernel/src/ipc.rs

## Summary

The module `ipc` of the provable core `krepi-kernel`, the code of the
[IPC contract](../domains/ipc-waits/ipc/contract.md): endpoints with the
thread that each binds, their queues of calls and their receivers; `call`,
`receive` and `reply`; the refusal of calls to oneself and of cycles; the
reply record of each thread and the one-shot reply capability; badges; the
transfer of a capability with a message; the loan of a budget with a call; the
settlement of a call and the drain of an endpoint. It is new code, written
from the contract in the
[provable Rust subset](../conventions/provable-subset.md) and the code shapes
of the [proof path](../domains/ipc-waits/ipc/proof.md#code-shapes); no code of
the prototype's registry is taken. What the prototype gives are the rules that
the contract takes as clauses of its own, with their
[references](../domains/ipc-waits/ipc/contract.md#references), and the host
tests of the seven files below that hold tests, 48 in all, which the contract
freezes as its
[legacy test vectors](../domains/ipc-waits/ipc/contract.md#legacy-test-vectors).

| Legacy path | krepi path |
| --- | --- |
| `src/ipc/mod.rs`: the registry of calls and receives, its errors, its completions and its counts | `kernel/src/ipc.rs` and `kernel/src/ipc/copies.rs`, from the contract |
| `src/ipc/state.rs`: the records, the expiry, the walk for a cycle, and the pairing of a call with a receive | `kernel/src/ipc/walk.rs` and `delivery.rs`, from the contract; the expiry is the composer's |
| `src/ipc/admission.rs`: the admission of a call and of a receive | `kernel/src/ipc.rs`, `kernel/src/ipc/checks.rs` and `waiting.rs`, from the contract |
| `src/ipc/completion.rs`: closure, reply, cancellation, expiry, and the take and the abandonment of a result | `kernel/src/ipc.rs` and `kernel/src/ipc/ending.rs`, from the contract; a result is not taken |
| `src/ipc/budget.rs`: the caller of a delivered call, for the owner of the budgets | `kernel/src/ipc/delivery.rs` and `ending.rs`, which lend and withdraw the budget themselves, from the contract |
| `src/abi/ipc.rs`: the operation numbers, the registers and the statuses | None: they belong to the [dispatch](../domains/runtime-sdk/dispatch/contract.md) component and the ABI inventory |
| `src/ipc/tests.rs` and `src/abi/ipc/tests.rs`: fixtures and module declarations | The fixtures of the contract, on the bench of `kernel/src/ipc/tests.rs` |
| `src/ipc/tests/admission.rs`: 7 tests | `kernel/src/ipc/tests/results.rs` |
| `src/ipc/tests/closure.rs`: 4 tests | `kernel/src/ipc/tests/results.rs` |
| `src/ipc/tests/lifetime.rs`: 6 tests | `kernel/src/ipc/tests/results.rs`, but the vector without a case, below |
| `src/ipc/tests/ordering.rs`: 7 tests | `kernel/src/ipc/tests/results.rs`, but the vector without a case, below |
| `src/abi/ipc/tests/authority.rs`: 7 tests | `kernel/src/ipc/tests/results.rs` |
| `src/abi/ipc/tests/lifecycle.rs`: 9 tests | `kernel/src/ipc/tests/results.rs`, but the vector without a case, below |
| `src/abi/ipc/tests/validation.rs`: 8 tests | `kernel/src/ipc/tests/results.rs`, but the vectors without a case, below |

## Changes

- **Design.** The module is written from the contract, not from the
  prototype's `Registry`: the contract's behaviour changes and its error table
  list what differs, among them records of threads and endpoints in place of a
  registry, a reply capability in place of a token, and a result in the saved
  context in place of a record that a thread takes.
- **Storage.** The registry held a fixed number of calls and of receives, and
  each operation searched them. Here `Ipc` holds the fields of each endpoint
  and the reply record of each thread by the number of its slot, and the queue
  of an endpoint is linked through the wait records of the module `waits`, so
  an operation finds each record without a search.
- **Transactions.** The prototype changed a copy of its whole registry and put
  it in the place of the old one. Here a write entry changes copies of the
  records that it writes, and the composer writes them back with its write-set
  buffer or discards them.
- **Other modules.** The prototype's IPC kept completions, which its owner
  applied to the scheduler and to the running dispatch. Here an entry
  composes `waits`, `scheduler`, `ledger` and `capabilities` in its own write
  set, so a message, its reply capability, its transfer and its loan become
  visible together.
- **Layout.** The types and the entries are in `kernel/src/ipc.rs`, and the
  files below `kernel/src/ipc` hold their bodies: the checks in `checks.rs`,
  the walk in `walk.rs`, the transfers in `transfers.rs`, the delivery in
  `delivery.rs`, the queue and the waits in `waiting.rs`, the ends of a call
  in `ending.rs`, the copies in `copies.rs` and the end of a write set in
  `transaction.rs`.
- **Per-CPU state.** The state of each module, the scheduler record, the
  ledger, the copies and the write-set buffer come in as arguments; the module
  has no global state.

## Tests carried over

The vector file `verification/vectors/ipc-waits/ipc.vectors` holds the 41 of
the 48 vectors that have a case of an entry of this component, in 345 cases;
each has a test in `kernel/src/ipc/tests/results.rs`, which replays them with
the expected outputs of the contract's rows. These differ from the prototype's
assertions where the contract's behaviour changes say so. The contract names
each vector with its legacy test.

Without a case, as the contract's rows state:

- `ipc-lifetime-5`: a result is written into the saved context of its thread
  at the end of its wait and never taken, so the prototype's early take
  (`NotCompleted`) and its takes with another handle do not exist.
- `ipc-ordering-6`: the time never decreases within a boot, a premise that no
  entry checks, so the prototype's refusals of an earlier time
  (`ClockReversed`) do not occur.
- `abi-ipc-lifecycle-8`: the same premise, and no operation closes an
  endpoint.
- `abi-ipc-validation-1`: the version and the operation number of a call are
  checks of the dispatch component, before any entry of this one.
- `abi-ipc-validation-2`: the reserved and unused argument registers are
  checks of the dispatch component as well.
- `abi-ipc-validation-7`: the prototype's second dispatcher, for its scalar
  operations, does not exist.
- `abi-ipc-validation-8`: the numbers of the operations and of the statuses
  belong to the ABI inventory.

## Behaviour changes

Each behaviour change of the contract that concerns an entry of the module is
listed with the tests of `kernel/src/ipc/tests` that fix it beside the replay
of the vectors:

- **A reply capability.** The right to answer is an entry of the server's own
  table with the generation of the caller's reply record as its badge, where
  the prototype took a token from one counter. A second reply finds no
  capability, and one after another end of the call is `ReplyGone`
  (`ex6_a_call_ends_with_its_one_reply` and
  `ex10_a_reply_after_the_timeout_is_too_late` of `examples.rs`, and
  `a_second_reply_with_the_same_handle_changes_nothing` and
  `a_reply_after_the_end_of_its_call_is_gone` of `replies.rs`).
- **Results in the saved context.** The end of a wait writes the results into
  the saved context of its thread, where the prototype kept a record that the
  thread took or abandoned
  (`a_wait_ends_once_with_the_result_of_its_outcome` of `endings.rs`).
- **No registry.** A queue has no capacity of its own, and the errors and
  counts of the registry do not exist
  (`ex7_a_receive_takes_the_first_call` of `examples.rs`, in which two calls
  queue).
- **No closure.** The release of an endpoint, with its drain when its owner or
  the process of its bound thread is destroyed, takes the place of the
  prototype's closure
  (`a_drain_ends_the_waits_on_its_endpoint_one_by_one` and
  `the_death_of_a_server_ends_every_call_to_it` of `endings.rs`).
- **References hold nothing.** A call and a binding hold no object back, so a
  queued call whose source has been released ends when a receive takes it
  (`a_receive_ends_a_call_whose_source_has_no_object_and_takes_the_next` of
  `transfers.rs`).
- **Cancellation is a kill.** The kill of a caller ends its call, and it
  observes no result, where the prototype's caller got the status `CANCELLED`
  (`the_kill_of_a_caller_ends_its_delivered_call_without_a_result` of
  `replies.rs`).
- **Revocation ends a call.** A call that waits through a capability in a
  revoked subtree ends with `Revoked`, where the prototype kept admitted calls
  (`the_revocation_of_the_source_of_a_queued_call_ends_it` of `transfers.rs`).
- **Expiry first.** The composer settles the deadlines that are due before the
  operation of a transition, where the prototype settled other waits at its
  next poll. The module gives `settle` for it
  (`a_timeout_withdraws_the_loans_after_its_call` of `endings.rs`).
- **The caller runs.** The caller of an operation is the thread that the
  dispatch passes, so the prototype's refusals of a caller that waits, runs
  elsewhere or is dead, and those of an earlier time, do not exist.
- **Kept.** The binding of an endpoint to its one receiver, the refusal of a
  call to oneself and of a cycle of queued and delivered calls, and the order
  of the calls are the prototype's
  (`an_endpoint_is_bound_to_one_live_thread` and
  `the_queue_keeps_the_order_of_the_calls_that_remain` of `calls.rs`,
  `a_ring_of_queued_and_delivered_calls_is_refused_at_every_length` of
  `cycles.rs`, and `ex8_a_call_that_closes_a_cycle_is_refused` of
  `examples.rs`).

## Hardware evidence to re-obtain

The prototype ran the QEMU suite of `tools/src/suites/kernel/ipc.rs`,
messages, replies, deadlines, cancellation, closure and isolation from EL0,
and that of `tools/src/suites/kernel/transfers.rs`, the copy and the move of
capabilities in messages.

- The QEMU tests that the contract's
  [testing obligations](../domains/ipc-waits/ipc/contract.md#testing-obligations)
  name, two processes that call, receive and reply from EL0 with deadlines and
  transfers, a copy and a move: the case `budget-schedule` of
  `cargo xtask qemu-boot`, in CI.
- The end of a receive at its deadline; the cancellation of a call and of a
  receive, by a forced kill, the closure of an endpoint, by the end of its owner,
  and the isolation of other processes from both: the case `process-end`, in CI.
- Still to be shown from EL0: the end of a call at its deadline (planned).

## Not carried over

- The prototype's registry itself, with its tokens, its capacities, its counts
  and its outbox of completions: the module is written from the contract,
  whose error table states what each of its errors became.
- The register form of the operations in `src/abi/ipc.rs` and the prototype's
  operation numbers and statuses: the ABI inventory gives those of krepi, with the
  registers ([dispatch](dispatch.md)).
- The composition of the prototype's IPC with its waits, transfers and budgets
  outside the paths above: its tests are vectors of the waits contract, which
  the host tests of the module replay ([waits](waits.md#tests-carried-over)),
  and of the
  [budget-ledger](../domains/scheduling/budget-ledger/contract.md#legacy-test-vectors)
  contract, whose parts on this component they are to replay as well.
