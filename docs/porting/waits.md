---
source: prototype@ec8305c618a8f4e84e0707fa56beac5673f4675e
paths:
  - src/abi/notification.rs
  - src/abi/notification/cancellation.rs
  - src/abi/notification/tests.rs
  - src/abi/notification/tests/cancellation.rs
  - src/abi/notification/tests/quotas.rs
  - src/abi/waits.rs
  - src/abi/waits/errors.rs
  - src/abi/waits/tests.rs
  - src/execution/tests/wait_capacity.rs
  - src/execution/tests/waits.rs
  - src/execution/waits.rs
  - src/notifications/admission.rs
  - src/notifications/cancellation.rs
  - src/notifications/completion.rs
  - src/notifications/mod.rs
  - src/notifications/quotas.rs
  - src/notifications/tests.rs
  - src/notifications/tests/cancellation.rs
  - src/notifications/tests/quotas.rs
  - src/objects/notifications.rs
  - src/objects/tests/wait_contract.rs
  - src/objects/tests/wait_resources.rs
  - src/objects/wait_state.rs
  - src/objects/waits.rs
  - src/verification/waits/backing.rs
  - src/verification/waits/mod.rs
  - src/verification/waits/model.rs
  - src/verification/waits/replay.rs
  - src/verification/waits/tests.rs
  - src/waits/admission.rs
  - src/waits/budgets.rs
  - src/waits/completion.rs
  - src/waits/execution.rs
  - src/waits/mod.rs
  - src/waits/parallel.rs
  - src/waits/parallel/budgets.rs
  - src/waits/tests.rs
  - src/waits/tests/admission.rs
  - src/waits/tests/budgets.rs
  - src/waits/tests/execution.rs
  - src/waits/tests/lifecycle.rs
  - src/waits/tests/reuse.rs
  - src/waits/tests/transfers.rs
  - src/waits/transfers.rs
destination:
  - kernel/src/waits.rs
  - kernel/src/waits
  - kernel/src/ipc/tests/waits_results.rs
  - kernel/src/ipc/tests/waits_results
treatment: redesigned
features:
  - krepi.kernel.waits
---

# Porting record: kernel/src/waits.rs

## Summary

The module `waits` of the provable core `krepi-kernel`, the code of the
[waits contract](../domains/ipc-waits/waits/contract.md): the wait record of
each thread, notifications, wait sets, the deadline table, and the ends of the
waits by a release, a revocation and a kill. It is new code, written from the
contract in the [provable Rust subset](../conventions/provable-subset.md) and
the code shapes of the
[proof path](../domains/ipc-waits/waits/proof.md#code-shapes); no code of the
prototype is taken. What the prototype gives are the rules that the contract
takes as clauses of its own, with their
[references](../domains/ipc-waits/waits/contract.md#references), and the 93
host tests of the 44 files above, which the contract freezes as its
[legacy test vectors](../domains/ipc-waits/waits/contract.md#legacy-test-vectors).
Three vectors of `src/objects/tests.rs`, a file of the record of the
[object table](objects.md), are replayed with them.

"The replay" is `kernel/src/ipc/tests/waits_results.rs` with its file
`waits_results/orders.rs`.

| Legacy path | krepi path |
| --- | --- |
| `src/waits/mod.rs`: the common owner of the waits, its identities and its errors | `kernel/src/waits.rs` and `kernel/src/waits/copies.rs`, from the contract |
| `src/waits/admission.rs`: the admission of processes and of exit records, and the beginning of a wait | `begin`, `wait` and `sleep` of `kernel/src/waits.rs`; nothing is admitted |
| `src/waits/completion.rs`: expiry, signal, reply, closure, cancellation, and the take of a result | `first_deadline`, `complete`, `signal`, `drain` and `cancel` of `kernel/src/waits.rs`; the ends of a call are in `kernel/src/ipc.rs`; a result is not taken |
| `src/waits/execution.rs`: the block of a thread and its resumption | None: the composer calls `scheduler::block` and `scheduler::enqueue` |
| `src/waits/budgets.rs`: the loan of a delivered call | `kernel/src/ipc/delivery.rs` and `ending.rs`, in the record of [IPC](ipc.md) |
| `src/waits/transfers.rs`: the call that transfers a capability, and its settlement | `kernel/src/ipc/transfers.rs` and `delivery.rs`, in the same record; `deliver`, `revoked` and `unpause` of `kernel/src/waits.rs` |
| `src/waits/parallel.rs` and `src/waits/parallel/budgets.rs`: the same while other CPUs run | None: they belong to the multicore kernel of a later release |
| `src/waits/tests.rs`: the fixture | The waits fixture of the contract, in the replay |
| `src/waits/tests/admission.rs`, `budgets.rs`, `execution.rs`, `lifecycle.rs`, `reuse.rs` and `transfers.rs`: 25 tests | The replay, but the vectors without a case, below |
| `src/notifications/mod.rs`: the registry of notification waits, its tickets and its errors | `kernel/src/waits.rs` and `kernel/src/waits/notifications.rs`, from the contract |
| `src/notifications/admission.rs`: the wait and the signal | `wait` and `signal` of `kernel/src/waits.rs` |
| `src/notifications/completion.rs`: expiry, closure, cancellation, and the take and the abandonment of a result | `first_deadline`, `complete`, `drain` and `cancel` of `kernel/src/waits.rs`; a result is not taken |
| `src/notifications/cancellation.rs`: the query and the cancellation of a wait by its identity | None: neither operation exists |
| `src/notifications/quotas.rs`: the admission, the ceilings and the classes of waits | None: every thread has its wait record |
| `src/notifications/tests.rs`, `tests/cancellation.rs` and `tests/quotas.rs`: 27 tests | The replay, but the vectors without a case, below |
| `src/objects/notifications.rs`: the notification with its owner, its bits, its references and its closure | The bits: `kernel/src/waits/notifications.rs`; the slot and its generation: the [object table](objects.md); its creation: the [creation](../domains/objects-capabilities/creation/contract.md) component |
| `src/objects/waits.rs` and `src/objects/wait_state.rs`: the wait of a thread as states of its object | `kernel/src/waits/records.rs`, from the contract |
| `src/objects/tests/wait_contract.rs` and `wait_resources.rs`: 4 tests | The replay, but the vector without a case, below |
| `src/execution/waits.rs`: the block, the wake and the termination of a domain | None: the scheduler blocks and readies a thread, and `cancel` of `kernel/src/waits.rs` ends the wait of a killed one |
| `src/execution/tests/waits.rs` and `wait_capacity.rs`: 8 tests | The replay, but the vectors without a case, below |
| `src/abi/notification.rs`, `src/abi/notification/cancellation.rs`, `src/abi/waits.rs` and `src/abi/waits/errors.rs`: the operations, their registers and their statuses | None: they belong to the [dispatch](../domains/runtime-sdk/dispatch/contract.md) component and the ABI inventory |
| `src/abi/notification/tests.rs`, `tests/cancellation.rs` and `tests/quotas.rs`, and `src/abi/waits/tests.rs`: 23 tests | The replay, but the vectors without a case, below |
| `src/verification/waits/mod.rs`, `model.rs`, `backing.rs` and `replay.rs`: a finite model of one wait, compared with the registries | The model and the orders of `waits_results/orders.rs`, from the contract |
| `src/verification/waits/tests.rs`: 6 tests | The replay, but the vector without a case, below |

Ten other files of the prototype's waits and notifications are no source of
this module:

- `src/execution/parallel_waits.rs` and `src/execution/tests/parallel/waits.rs`
  belong to the multicore kernel of a later release.
- `src/objects/joins/mod.rs`, `records.rs`, `waits.rs`, `tests.rs` and
  `tests/failures.rs`: joins belong to a later release. The 29 tests of the last
  two are vectors of the
  [lifecycle contract](../domains/objects-capabilities/lifecycle/contract.md#legacy-test-vectors).
- `src/objects/notifications/tests.rs`, `tests/admission.rs` and
  `tests/lifetime.rs`: the 11 tests of the last two are vectors of the
  [creation contract](../domains/objects-capabilities/creation/contract.md#legacy-test-vectors).

## Changes

- **Design.** The module is written from the contract, not from the
  prototype's registries: the contract's behaviour changes and its error table
  list what differs, among them a record of each thread in place of a registry,
  a generation in place of a ticket, and a result in the saved context in place
  of a record that a thread takes.
- **One module.** The prototype had a registry of notification waits, one of
  calls and one of joins, and an owner above them that kept a second record of
  each wait. Here the module holds the one record of a wait, and `ipc`, above
  it, begins and ends the waits of its calls and receives through it.
- **Storage.** The registries held a fixed number of records, which each
  operation searched. Here `Waits` holds the records and the wait sets by thread
  slot and the notifications by notification slot, each with the reference of
  its object, and links the waiters of a notification and the deadline table
  through them.
- **Transactions.** The prototype changed a copy of its whole registry and put
  it in the place of the old one. Here a write entry changes copies of the items
  that it writes, and the composer writes them back with its write-set buffer or
  discards them.
- **New.** Wait sets, the sleep, which was the prototype's scheduler's, the
  direct queue of a notification, the drain and the pause of a revoked thread
  come from the contract alone.
- **Layout.** The types and the entries are in `kernel/src/waits.rs`, and the
  files below `kernel/src/waits` hold their bodies, as the
  [feature document](../features/kernel/waits.md#implementation) lists them.
- **Per-CPU state.** The state of the module, the copies and the write-set
  buffer come in as arguments; the module has no global state.

## Tests carried over

The vector file `verification/vectors/ipc-waits/waits.vectors` holds 61 of the
93 vectors and the three of `src/objects/tests.rs`, in 799 cases. The replay has
a test for each, named after its vector, with the expected outputs of the
contract's rows. These differ from the prototype's assertions where the
contract's behaviour changes say so. All of them are tests of the module `ipc`,
since many vectors need its entries or the scheduler, to which `waits` does not
refer.

| Legacy file | Vectors | Replayed | In part | As a property | Without a case | Cases |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `src/waits/tests/admission.rs` | 5 | 3 | 1 | 0 | 1 | 27 |
| `src/waits/tests/budgets.rs` | 6 | 6 | 0 | 0 | 0 | 95 |
| `src/waits/tests/execution.rs` | 1 | 0 | 1 | 0 | 0 | 10 |
| `src/waits/tests/lifecycle.rs` | 7 | 6 | 0 | 0 | 1 | 82 |
| `src/waits/tests/reuse.rs` | 1 | 1 | 0 | 0 | 0 | 14 |
| `src/waits/tests/transfers.rs` | 5 | 3 | 1 | 0 | 1 | 109 |
| `src/notifications/tests.rs` | 12 | 11 | 0 | 0 | 1 | 97 |
| `src/notifications/tests/cancellation.rs` | 7 | 2 | 0 | 1 | 4 | 64 |
| `src/notifications/tests/quotas.rs` | 8 | 2 | 0 | 0 | 6 | 17 |
| `src/objects/tests/wait_contract.rs` | 3 | 3 | 0 | 0 | 0 | 31 |
| `src/objects/tests/wait_resources.rs` | 1 | 0 | 0 | 0 | 1 | 0 |
| `src/execution/tests/waits.rs` | 7 | 1 | 3 | 0 | 3 | 61 |
| `src/execution/tests/wait_capacity.rs` | 1 | 0 | 0 | 0 | 1 | 0 |
| `src/abi/notification/tests.rs` | 8 | 5 | 0 | 0 | 3 | 27 |
| `src/abi/notification/tests/cancellation.rs` | 6 | 1 | 1 | 0 | 4 | 23 |
| `src/abi/notification/tests/quotas.rs` | 2 | 1 | 0 | 0 | 1 | 3 |
| `src/abi/waits/tests.rs` | 7 | 2 | 1 | 0 | 4 | 28 |
| `src/verification/waits/tests.rs` | 6 | 1 | 2 | 2 | 1 | 45 |
| Together | 93 | 48 | 10 | 3 | 32 | 733 |
| `src/objects/tests.rs`: `objects-8`, its case of a wait, `objects-9` and `objects-12` | 3 | 3 | 0 | 0 | 0 | 66 |

The three vectors of a property run every order of their events:
`notifications-cancellation-6` in 48 cases, and `verification-waits-1` and `-2`
in two each, one for a notification and one for a call, against a model of one
wait.

Replayed in part. What is left out belongs to the component named, whose tests
are to replay it:

- `waits-admission-4`: the join, to the lifecycle component of a later release.
- `waits-execution-1`: the place of the thread in a run queue, to the scheduler.
- `waits-transfers-5`: the version, the reserved word and the encoding of the
  mode, to the dispatch component.
- `execution-waits-1`: the run queues, to the scheduler, and the address space,
  to the address-space component.
- `execution-waits-4`: that the killed thread leaves the scheduling and never
  runs again, to the scheduler and the lifecycle component, whose vectors
  `objects-lifecycle-3` and `objects-lifecycle-6` and whose tests `leaving.rs`,
  `calls.rs` and `random.rs` check it.
- `execution-waits-5`: the reclamation of the address space, with the
  invalidation of the TLB and its retry, to the address-space and lifecycle
  components. The vector `execution-lifecycle-4` and the tests `calls.rs` and
  `memory.rs` check the order of the plans; an invalidation does not fail, so
  nothing is tried again.
- `abi-notification-cancellation-3`: the query and the cancellation of a wait,
  to no component, since neither operation exists.
- `abi-waits-4`: the join with its exit value, to the lifecycle component of a
  later release.
- `verification-waits-3`: the second `scheduler::enqueue`, to the scheduler; the
  observer that rejects a wrong charge is here that of the property tests.
- `verification-waits-5`: the join of a thread that has exited, to the lifecycle
  component of a later release.

Without a case, as the contract's rows state:

- `waits-admission-1`: every thread has its wait record, and no ceiling and no
  admission of waits exists.
- `waits-lifecycle-5`: a join, its exit record and its exception to expiry first
  belong to the lifecycle component of a later release.
- `waits-transfers-2`: no pool of wait records can be full, and no class of
  waits exists.
- `notifications-5`: a wait has no ticket, and only the kill of its thread
  cancels it.
- `notifications-cancellation-1`: no operation queries or cancels a wait by its
  identity.
- `notifications-cancellation-2`: the same, for an old identity, another
  registry and another thread.
- `notifications-cancellation-3`: the same, with a full pool of records, which
  does not exist either.
- `notifications-cancellation-4`: the same, through a thread capability; the
  right that a kill needs is looked up by the lifecycle component.
- `notifications-quotas-1`: no registry of waits is configured, and no process
  is admitted to one.
- `notifications-quotas-3`: a process has one thread, so no two share a ceiling
  of waits.
- `notifications-quotas-4`: no pool of ordinary or of control records can be
  full.
- `notifications-quotas-5`: no class of waits has a limit or a reserve.
- `notifications-quotas-7`: no admission pins the generation of a process.
- `notifications-quotas-8`: no admission refuses a stale, a foreign or a dead
  process.
- `objects-wait-resources-1`: no count of the wait references of a process
  exists that could overflow.
- `execution-waits-2`: a wait begins only by a call of the running thread, whose
  saved context exists; a reference of another pool is a vector of the objects
  contract.
- `execution-waits-3`: every entry runs within the dispatch of the current
  thread, so no entry is refused because a thread runs.
- `execution-waits-6`: references go stale and hold back no destruction.
- `execution-wait-capacity-1`: no admission of waits holds back a destruction.
- `abi-notification-3`: the version, the reserved word and the unused arguments
  are checks of the dispatch component, before any entry of this one.
- `abi-notification-5`: a blocked thread cannot close the capability through
  which it waits, and references are not counted.
- `abi-notification-6`: a notification has no closure and no closed state.
- `abi-notification-cancellation-1`: no operation of EL0 queries or cancels a
  wait.
- `abi-notification-cancellation-2`: the same, for callers without the right.
- `abi-notification-cancellation-4`: the same, for callers that do not run,
  which do not exist: the caller of an operation is the running thread.
- `abi-notification-cancellation-5`: no operation takes the identity of a wait,
  and the reserved fields are checks of the dispatch component.
- `abi-notification-quotas-1`: no ceiling and no class of waits exists, and the
  unused arguments are checks of the dispatch component.
- `abi-waits-1`: no operation queries or cancels a wait by its identity, and
  joins belong to a later release.
- `abi-waits-2`: the same; the lookups that the test repeats are the
  capabilities component's.
- `abi-waits-3`: the version, the reserved word and the unused arguments are
  checks of the dispatch component.
- `abi-waits-6`: no operation closes a notification or an endpoint.
- `verification-waits-4`: it tests the model of the prototype's traces, and no
  entry.

## Behaviour changes

Each behaviour change of the contract that concerns an entry of the module is
listed with tests that fix it beside the replay, of `kernel/src/waits/tests`
where no other directory is named:

- **A record of each thread.** No registry, ceiling, class, admission or
  identity of waits exists
  (`a_wait_takes_its_fields_and_the_next_generation` of `rules.rs`).
- **Results in the saved context.** The completion writes the result and gives
  the thread to make ready, where the prototype kept a record until the thread
  took or abandoned it
  (`a_completion_writes_the_registers_of_its_form` of `registers.rs`).
- **One call.** A wait begins and blocks in one call, or returns at once and
  takes no generation, where the prototype registered a wait, blocked its thread
  and resumed it in steps
  (`a_signal_after_a_wait_completes_it_once` of `signals.rs` and
  `the_last_generation_ends_and_then_no_wait_blocks` of `expiries.rs`).
- **Cancellation is a kill.** It leaves no result
  (`ex10_a_kill_leaves_the_other_waiter` of `examples.rs`).
- **Any holder waits.** A notification has no recipient and no badge. Several
  threads may wait on it, and the first is served first
  (`waiters_of_one_kind_win_in_the_order_of_their_waits` of `sets.rs`).
- **No closure.** The drains before the release of a notification take its place
  (`a_drain_ends_the_waits_on_a_notification_in_their_order` of `releases.rs`).
- **References hold nothing.** What takes a slot reads no field of the object
  before it (`a_new_notification_of_a_slot_has_no_word_and_no_waiter` and
  `a_late_completion_ends_no_later_wait_and_no_wait_of_a_new_thread` of
  `reuse.rs`).
- **Deadlines.** 0 is no deadline, where the prototype refused it, and one that
  has passed is an outcome and no error
  (`a_wait_ends_at_once_when_its_deadline_has_passed` of `expiries.rs`).
- **The delivery commits a transfer.** No later event of the call undoes it
  (`a_delivery_drops_the_source_of_the_transfer` of `rules.rs`).
- **Revocation pauses.** It ends the waits through its subtree as revoked and
  pauses their threads, where the prototype cancelled them
  (`a_revocation_settles_the_waits_through_its_subtree` of
  `kernel/src/ipc/tests/revocations.rs`).
- **No counts.** Completions, wake-ups and references are not counted, so no
  test reads one.
- **Kept.** Signals coalesce, one wait takes them all, a deadline wins against
  an event at the same time, and a result never changes
  (`one_wait_takes_the_bits_of_every_signal_before_it` of `signals.rs`,
  `ex8_a_signal_at_the_deadline_comes_too_late` of `examples.rs` and
  `only_the_first_completion_of_a_wait_takes_effect` of `rules.rs`).

## Hardware evidence to re-obtain

The prototype ran the QEMU suites of `tools/src/suites/kernel/notifications.rs`,
signals, waits, deadlines, cancellation, closure and capacity from EL0, and of
`tools/src/suites/kernel/waits.rs`, waits of notifications, calls, receives and
joins together.

- The QEMU tests from EL0 that the contract's
  [testing obligations](../domains/ipc-waits/waits/contract.md#testing-obligations)
  name: the cases `dispatch`, a sleep, and `budget-schedule`, a sleep, a wait that
  times out, one that a signal ends and one on a wait set, and `process-faults`,
  a wait for the end of a process, of `cargo xtask qemu-boot`, in CI.
- The cancellation of a wait and of a sleep, by a forced kill: the case
  `process-end`, in CI.
- Still to be shown from EL0: the closure of a notification on which a thread
  waits, by the end of its owner (planned); and the
  capacity beyond the limit of notifications, which the case `creation` shows.

## Not carried over

- The registries themselves, with their identities, capacities, classes, counts
  and records of completed waits: the module is written from the contract, whose
  error table states what each of their errors became.
- The operation numbers, the registers and the statuses of `src/abi`: the ABI
  inventory gives those of krepi ([dispatch](dispatch.md)).
- The waits and loans while other CPUs run, and joins, as above.
