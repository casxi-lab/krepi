---
features:
  - krepi.kernel.waits
---

# Waits requirements

The observable behaviour of the `waits` component of the
[IPC and waits](../README.md) domain: the wait record of each thread and
its completion, notifications, deadlines, timeouts and sleeps, wait sets,
the single winner of an event, the cancellation of a wait by the kill of its
thread, and the settlement of waits when a revocation becomes pending and
when their object is released. The rules that its code and tests follow are
in the [contract](contract.md). The feature document
[Waits](../../../features/kernel/waits.md) describes what krepi provides of
the component.

The proof paths that the requirements name are those of the formal target
`waits`. Each of its refinement theorems holds under the
[premises](proof.md#premises) of its statement.

## Sources

- The word of pending bits that signals OR together and a wait consumes
  whole, a signal before and after the registration of a wait, results that
  never change once written, a deadline that wins against an event at the
  same time and keeps the bits, a wait whose deadline has passed when it is
  made, and the order of a timeout and a peer closure before a
  cancellation take the rules of the prototype's notifications and of its
  common wait owner, which the [references](contract.md#references) of the
  contract list, with their host tests and those of its object pool, its
  execution manager, its ABI of notifications and waits and its bounded
  model of waits as the frozen [vectors](contract.md#legacy-test-vectors).
- The wait record of each thread with a generation of its own,
  completion by continuation into the saved context, the deadline 0 as no
  deadline, wait sets of persistent registrations with level reports that
  consume nothing, the single winner with direct waiters first,
  cancellation by the kill of the thread, the settlement and pause of the
  waits through a revoked subtree, and the drain of the waiters of an
  object before its release are new, from the kernel's
  [IPC, notifications and waits](../../../architecture.md#ipc-notifications-and-waits)
  and its
  [execution model](../../../architecture.md#system-calls-and-the-abi); the
  [behaviour changes](contract.md#legacy-test-vectors) of the contract list
  where they differ from the prototype.
- The single winner, the order of several wake-ups, expiry first, the order
  of outcomes, the reports of wait sets and the order of errors follow the
  [security model](../../../security.md#internal-choices), the pause of
  affected execution its
  [effective revocation](../../../security.md#effective-revocation), and the
  time of a transition its entry [ND-01](../../../security.md#nd-01); the
  classes of state follow the
  [SMP design rules](../../../conventions/smp.md#s5-state-field-tables).
- The lookups, rights and revocation of capabilities are those of the
  [capabilities](../../objects-capabilities/capabilities/requirements.md)
  component; the references, write sets and errors of references are those
  of the [objects](../../objects-capabilities/objects/requirements.md)
  component; the calls, receives, replies and the bound thread of an
  endpoint are those of the [IPC](../ipc/requirements.md) component;
  blocking and readiness are those of the
  [scheduler](../../scheduling/scheduler/requirements.md) component.

## Configurations

- **QEMU virt.** The machine `virt-8.2` without EL2 and EL3, with GICv2, one
  Cortex-A76 and 128 MiB of RAM at `0x4000_0000`: the machine of
  `cargo xtask qemu`, with the QEMU version that `toolchains.toml` pins for
  the host, with its virtual timer.
- **Raspberry Pi 5.** Only the 8 GB model is run on a board in release 0.1,
  with one of its four Cortex-A76 cores running and its physical timer.
- **Host.** The host tests of the modules `waits` and `ipc` of the core run on
  the development host and in CI, with the tests that the
  [contract](contract.md#testing-obligations) adds, each with the times that
  it passes, and the frozen vectors.
- One CPU. The wait records are per-thread, and the notifications and the
  deadline table are shared state under their tokens, also while one CPU
  runs; no requirement here covers waits across CPUs, the division of the
  deadlines of several CPUs among their timers or the locks that provide
  the tokens.

## Requirements

### WAIT-R01

**One wait and one result.** A thread has at most one pending wait, which
only its own call begins while it runs. The first completion of the wait
writes its outcome into the saved context of the thread and makes the
thread ready, or pauses it, in one transaction; every later completion of
that wait, and every completion of an earlier wait of the thread, has no
effect and no error, and the outcome never changes. A completion leaves
every other thread, process and field of the slot as it was. The
criterion: for each completion of a wait, by a signal, a timeout, a peer
closure and a kill, a second completion and a completion of the previous
generation change nothing, and the vectors of completion hold.

- **Examples.**
  [ex1](../../../features/kernel/waits.md#ex1-a-call-times-out-once),
  [ex4](../../../features/kernel/waits.md#ex4-a-completion-of-an-earlier-wait-changes-nothing)
- **Entry points.** `waits::complete`, `waits::begin`, `waits::deliver`,
  `waits::wait`, `waits::sleep` and `waits::wait_set_wait`.
- **Contract.** [Wait records](contract.md#wait-records) and
  [Single winner](contract.md#single-winner).
- **Specification.** [WAIT-R01](specification.md#wait-r01) of the
  specification.
- **Proof path.** The formal target `waits`, whose obligations hold the
  refinement theorem of each of these entry points
  ([proof path](proof.md#waits)); that a wait begins only by a call of the
  running thread and that the thread of a completion is made ready are those
  of the dispatch and the scheduler ([not proved](proof.md#not-proved)).
- **Evidence.** The frozen vectors `waits-execution-1`,
  `waits-lifecycle-1`, `waits-reuse-1`, `notifications-2`,
  `objects-wait-contract-1`, `objects-wait-contract-2`,
  `execution-waits-1`, `execution-waits-7`, `verification-waits-3` and
  `verification-waits-6` as host tests, with `objects-8` and `objects-9` of
  the objects contract, and the host test of a completion whose saved
  context `validate` refuses of the
  [contract](contract.md#testing-obligations). They show the rule for the
  completions of the tests; that it holds for every order is a property that
  the property tests sample and do not prove.

### WAIT-R02

**Wait generations.** Each wait that blocks takes the next generation of
its thread, in 64 bits. A call that would block while the generation is
$2^{64} - 1$ is refused with `GenerationExhausted` and changes nothing; a
call that returns at once takes no generation. The criterion: a wait blocks
with the generation $2^{64} - 1$ and completes, and the next wait that
would block is refused, while one that a pending word satisfies at once
succeeds.

- **Examples.**
  [ex4](../../../features/kernel/waits.md#ex4-a-completion-of-an-earlier-wait-changes-nothing)
- **Entry points.** `waits::begin`, `waits::wait`, `waits::sleep` and
  `waits::wait_set_wait`.
- **Contract.** [Wait records](contract.md#wait-records).
- **Specification.** [WAIT-R02](specification.md#wait-r02) of the
  specification.
- **Proof path.** The formal target `waits`, whose obligations hold the
  refinement theorem of each of these entry points
  ([proof path](proof.md#waits)).
- **Evidence.** The frozen vectors `waits-admission-5`, `notifications-12`
  and `notifications-cancellation-7` as host tests, with `objects-12` of the
  objects contract, and the host test of generations of the
  [contract](contract.md#testing-obligations).

### WAIT-R03

**Signal and consumption.** A signal of a nonzero set of bits, through a
capability with SIGNAL or by the kernel, ORs them into the word of the
notification; repeated signals coalesce. A wait through a capability with
WAIT returns the whole word at once when it is not 0 and clears it, and
otherwise blocks until a signal, which completes it with the whole word. A
completed wait keeps its result, and later bits stay for the next wait.
Any holder of WAIT may wait; the bits are the argument of the signal; a
signal allocates nothing. The criterion: the signals 1, 1, 4 and $2^{63}$
before a wait give it $2^{63} + 5$; a signal after a wait that blocked
completes it; a signal after a completed wait is taken by the next wait;
and the vectors of signals hold.

- **Examples.**
  [ex6](../../../features/kernel/waits.md#ex6-a-wait-takes-the-bits-of-earlier-signals),
  [ex7](../../../features/kernel/waits.md#ex7-a-signal-ends-the-first-of-two-waits) and
  [ex8](../../../features/kernel/waits.md#ex8-a-signal-at-the-deadline-comes-too-late)
- **Entry points.** `waits::signal` and `waits::wait`.
- **Contract.** [Notifications](contract.md#notifications).
- **Specification.** [WAIT-R03](specification.md#wait-r03) of the
  specification.
- **Proof path.** The formal target `waits`, whose obligations hold the
  refinement theorem of each of these entry points
  ([proof path](proof.md#waits)).
- **Evidence.** The frozen vectors `notifications-1`, `notifications-3`,
  `notifications-11`, `notifications-quotas-2`, `waits-lifecycle-3`,
  `abi-notification-2`, `abi-notification-4`, `abi-notification-8`,
  `abi-notification-quotas-2`, `abi-waits-5` and `abi-waits-7` as host
  tests, and the host tests of signals of the
  [contract](contract.md#testing-obligations).

### WAIT-R04

**Deadlines and timeouts.** A deadline is an absolute time in ticks of the
virtual counter, and 0 is no deadline. Every wait whose deadline is not
later than the time of a transition settles as a timeout, a sleep with
success ([WAIT-R05](#wait-r05)), before the operation of that transition,
the earliest deadline first and equal deadlines in the order of
registration, so an event at the same time finds the wait settled; a wait
whose deadline has passed when it is made times out at once and consumes
nothing. A timeout only means that the caller
stopped waiting: it consumes no bits and undoes nothing. The criterion: a
signal at the deadline of a wait leaves its bits for the next wait; a wait
with the deadline 6 at 6 times out with the word 1 kept; a kill at the
deadline finds the wait timed out; and three waits whose deadlines pass
together time out in the order of the rule.

- **Examples.**
  [ex2](../../../features/kernel/waits.md#ex2-the-order-of-the-deadline-table) and
  [ex8](../../../features/kernel/waits.md#ex8-a-signal-at-the-deadline-comes-too-late)
- **Entry points.** `waits::complete`, `waits::first_deadline` and
  `waits::wait`.
- **Contract.** [Deadlines and sleep](contract.md#deadlines-and-sleep) and
  [Determinism](contract.md#determinism).
- **Specification.** [WAIT-R04](specification.md#wait-r04) of the
  specification.
- **Proof path.** The formal target `waits`, whose obligations hold the
  refinement theorem of each of these entry points
  ([proof path](proof.md#waits)); that every transition begins with the expiry
  is the order of the dispatch ([not proved](proof.md#not-proved)).
- **Evidence.** The frozen vectors `notifications-4`, `notifications-8`,
  `notifications-10`, `notifications-cancellation-5`,
  `waits-lifecycle-2`, `waits-budgets-6`, `abi-notification-7`,
  `abi-notification-cancellation-6`, `abi-waits-4` and
  `verification-waits-5` as host tests, and the host tests of deadlines of
  the [contract](contract.md#testing-obligations). The timer interrupt at a
  deadline is shown by the QEMU test of a wait that times out.

### WAIT-R05

**Sleep.** A sleep until a time not later than the time of its call, 0
among them, returns at once without blocking; a later one blocks its thread
until that time and then returns success. The criterion: sleeps until 0,
until the time of the call and until one tick later behave as the rule
states, and the vectors of sleeps of the scheduler hold.

- **Examples.**
  [ex9](../../../features/kernel/waits.md#ex9-a-sleep-ends-with-success)
- **Entry points.** `waits::sleep` and `waits::first_deadline`.
- **Contract.** [Deadlines and sleep](contract.md#deadlines-and-sleep).
- **Specification.** [WAIT-R05](specification.md#wait-r05) of the
  specification.
- **Proof path.** The formal target `waits`, whose obligations hold the
  refinement theorem of each of these entry points
  ([proof path](proof.md#waits)).
- **Evidence.** The frozen vector `waits-lifecycle-1` as a host test, with
  `scheduler-6` of the
  [scheduler contract](../../scheduling/scheduler/contract.md#legacy-test-vectors),
  and the host tests of sleeps of the
  [contract](contract.md#testing-obligations); the QEMU test of a sleep
  shows it from EL0.

### WAIT-R06

**Registrations of a wait set.** A thread registers at most
`WAIT_SET_SOURCES` = 4 sources, each at a position that it names: a
notification through a capability with WAIT, or an endpoint through a
capability with RECEIVE while it is the bound thread of that endpoint. A
position beyond the limit, a position that holds a registration, a source
that another position registers and the removal of an empty position are
refused, each with its error and without a change. A registration stays
across waits until it is removed or reported removed. The criterion: each
of these refusals, and a registration of each kind at each position, hold.

- **Examples.**
  [ex13](../../../features/kernel/waits.md#ex13-a-refused-registration-changes-nothing) and
  [ex15](../../../features/kernel/waits.md#ex15-a-closed-capability-is-reported-once)
- **Entry points.** `waits::check_source`, `waits::wait_set_add` and
  `waits::wait_set_remove`.
- **Contract.** [Wait sets](contract.md#wait-sets) and
  [Errors](contract.md#errors).
- **Specification.** [WAIT-R06](specification.md#wait-r06) of the
  specification.
- **Proof path.** The formal target `waits`, whose obligations hold the
  refinement theorem of each of these entry points
  ([proof path](proof.md#waits)).
- **Evidence.** The host tests of wait sets of the
  [contract](contract.md#testing-obligations); the refusal of a thread that
  is not the bound thread is shown with the tests of the IPC component.
  No frozen vector covers wait sets, which the prototype did not have.

### WAIT-R07

**Waiting on a wait set.** A wait on a wait set returns at once, with
success, when a source is ready, a notification with pending bits or an
endpoint with a queued call, or when a source has been removed, its
capability closed or removed, its object released or its capability under
revocation; it reports the ready and the removed positions as two sets in
the order of the positions, consumes nothing and clears the removed
registrations. Otherwise it blocks until a source becomes ready or is
removed, or its deadline passes. A wait set without a registration is
refused. The criterion: the reports of the tests hold, among them a source
removed while the thread does not wait and while it waits, and a report
after which a wait takes the word.

- **Examples.**
  [ex12](../../../features/kernel/waits.md#ex12-a-signal-ends-a-wait-on-a-wait-set),
  [ex13](../../../features/kernel/waits.md#ex13-a-refused-registration-changes-nothing),
  [ex14](../../../features/kernel/waits.md#ex14-a-call-ends-the-wait-of-the-bound-thread),
  [ex15](../../../features/kernel/waits.md#ex15-a-closed-capability-is-reported-once) and
  [ex16](../../../features/kernel/waits.md#ex16-a-release-ends-the-waits-on-its-object)
- **Entry points.** `waits::source_ready`, `waits::sources`,
  `waits::wait_set_wait` and `waits::drain`.
- **Contract.** [Wait sets](contract.md#wait-sets) and
  [Revocation and release](contract.md#revocation-and-release).
- **Specification.** [WAIT-R07](specification.md#wait-r07) of the
  specification.
- **Proof path.** The formal target `waits`, whose obligations hold the
  refinement theorem of each of these entry points
  ([proof path](proof.md#waits)); that the answers about queued calls are
  those of the IPC component is the composition of the dispatch
  ([not proved](proof.md#not-proved)).
- **Evidence.** The host tests of wait sets of the
  [contract](contract.md#testing-obligations), and the QEMU test of a wait
  set over a notification and an endpoint once the operations exist. No
  frozen vector covers wait sets.

### WAIT-R08

**Single winner.** Each event completes at most one waiter: of the waiters
of a notification, the first that began to wait directly, and only when no
thread waits on it directly the first of its wait-set waiters; of a call
queued on an endpoint, its bound thread when that waits on its wait set.
The other waiters keep waiting, and a direct waiter never blocks while the
word is not 0. The criterion: the property test of the single winner holds
against an independent model, and so do the vectors of orders of events.

- **Examples.**
  [ex7](../../../features/kernel/waits.md#ex7-a-signal-ends-the-first-of-two-waits) and
  [ex14](../../../features/kernel/waits.md#ex14-a-call-ends-the-wait-of-the-bound-thread)
- **Entry points.** `waits::source_ready`, `waits::complete` and
  `waits::signal`.
- **Contract.** [Single winner](contract.md#single-winner).
- **Specification.** [WAIT-R08](specification.md#wait-r08) of the
  specification.
- **Proof path.** The formal target `waits`, whose obligations hold the
  refinement theorem of each of these entry points
  ([proof path](proof.md#waits)); that the IPC component calls `source_ready`
  for every call that joins a queue is the composition
  ([not proved](proof.md#not-proved)).
- **Evidence.** The frozen vectors `notifications-7`,
  `notifications-cancellation-6`, `verification-waits-1` and
  `verification-waits-2` as host tests, with `objects-9` of the objects
  contract, and the property test of the single winner of the
  [contract](contract.md#testing-obligations). They show the rule for the
  orders that the tests generate; that it holds for every order is not
  proved here.

### WAIT-R09

**Cancellation.** The wait of a thread is cancelled only by its kill: the
kill takes the thread out of every queue of its wait, writes no result and
leaves no pending wait, and the thread never runs again. A timeout whose
deadline passes in the transition of the kill wins against the kill. No
operation cancels or interrupts the wait of another thread. The criterion:
the kill of a thread blocked in each kind of wait leaves no queue naming it,
and the vectors of kills hold.

- **Examples.**
  [ex10](../../../features/kernel/waits.md#ex10-a-kill-leaves-the-other-waiter)
- **Entry points.** `waits::cancel`.
- **Contract.** [Cancellation](contract.md#cancellation).
- **Specification.** [WAIT-R09](specification.md#wait-r09) of the
  specification.
- **Proof path.** The formal target `waits`, whose obligations hold the
  refinement theorem of `waits::cancel` ([proof path](proof.md#waits)); the
  kill itself, and that the killed thread never runs again, are those of the
  lifecycle component and the scheduler ([not proved](proof.md#not-proved)).
- **Evidence.** The frozen vectors `waits-lifecycle-4`, `notifications-9`,
  `execution-waits-4`, `execution-waits-5`, `waits-budgets-3` and
  `waits-budgets-4` as host tests; the kill itself is shown by the tests of
  the lifecycle component.

### WAIT-R10

**Revocation.** When a revocation becomes pending, every wait through a
capability of its subtree settles in that transition: a wait on a
notification as revoked, a wait set with the positions of the subtree
reported removed; its thread is paused, in no run queue, until the step of
the revocation that removes that capability, which makes it ready. No
paused thread remains once the revocation is complete. The criterion: for
each kind of wait, the settlement, the pause and its end at its step hold,
with at most four ends of pauses in one step, and the vectors of
revocation hold.

- **Examples.**
  [ex5](../../../features/kernel/waits.md#ex5-a-revocation-pauses-the-thread) and
  [ex17](../../../features/kernel/waits.md#ex17-a-revocation-pauses-the-thread-until-the-removal)
- **Entry points.** `waits::complete`, `waits::revoked` and
  `waits::unpause`.
- **Contract.** [Revocation and release](contract.md#revocation-and-release).
- **Specification.** [WAIT-R10](specification.md#wait-r10) of the
  specification.
- **Proof path.** The formal target `waits`, whose obligations hold the
  refinement theorem of each of these entry points
  ([proof path](proof.md#waits)); the scan of the threads and the steps of the
  revocation are the composition of the dispatch and the capabilities
  component ([not proved](proof.md#not-proved)).
- **Evidence.** The frozen vectors `waits-transfers-3` and
  `waits-transfers-4` as host tests, and the host tests of revocation of
  the [contract](contract.md#testing-obligations). The revocation itself is
  shown by the tests of the capabilities component.

### WAIT-R11

**Release of a source.** When a notification or an endpoint is released by
the destruction of its owner, every wait on it completes first, in the order
of registration: a direct wait on a notification with peer closed, a wait set
with the position of the source reported removed. A notification has no
closed state: after its release a capability to it fails its lookup, and the
next notification of its slot has no pending bit and no waiter. At the
deletion of the last capability no thread waits on the object. The criterion:
the drain of a notification with direct and wait-set waiters in mixed order
completes them in the order of registration, and the vectors of release hold.

- **Examples.**
  [ex16](../../../features/kernel/waits.md#ex16-a-release-ends-the-waits-on-its-object)
- **Entry points.** `waits::drain`.
- **Contract.** [Revocation and release](contract.md#revocation-and-release).
- **Specification.** [WAIT-R11](specification.md#wait-r11) of the
  specification.
- **Proof path.** The formal target `waits`, whose obligations hold the
  refinement theorem of `waits::drain` ([proof path](proof.md#waits)); the
  release and its order after the drains are those of the lifecycle component
  ([not proved](proof.md#not-proved)).
- **Evidence.** The frozen vectors `notifications-6`,
  `notifications-quotas-6`, `execution-waits-1` and `abi-waits-7` as host
  tests, and the host tests of release of the
  [contract](contract.md#testing-obligations). The destruction of the
  owner is shown by the tests of the lifecycle component.

### WAIT-R12

**Time as an argument.** Every entry that depends on time takes the time of
its transition as an argument; no entry reads a counter or a clock. The
time is the virtual counter of the board in ticks, which does not decrease
within a boot and stays below $2^{63}$. The criterion: every host test
passes its times, the results do not depend on the speed of the host or on
a fixed instruction count, and the same calls with the same times give the
same results.

- **Examples.**
  [ex3](../../../features/kernel/waits.md#ex3-a-deadline-that-has-passed-begins-no-wait) and
  [ex9](../../../features/kernel/waits.md#ex9-a-sleep-ends-with-success)
- **Entry points.** `waits::begin`, `waits::wait`, `waits::sleep` and
  `waits::wait_set_wait`.
- **Contract.** [Deadlines and sleep](contract.md#deadlines-and-sleep) and
  [Determinism](contract.md#determinism).
- **Specification.** [WAIT-R12](specification.md#wait-r12) of the
  specification.
- **Proof path.** The formal target `waits`, whose obligations hold the
  refinement theorem of each of these entry points
  ([proof path](proof.md#waits)).
- **Evidence.** Every frozen vector as a host test, with the times of the
  test, and the host tests of the
  [contract](contract.md#testing-obligations), each run twice with the same
  inputs. The reading of the counter on entry is the architecture crate's
  and is shown by its QEMU tests.

### WAIT-R13

**No change on failure.** Every error of the component leaves the kernel
state as it was: a refused signal, wait, sleep or change of a wait set
writes nothing, consumes no bits and begins no wait, and no refusal is
counted. The errors follow the order of the security model. The criterion:
for each error of the contract, a call that gives it leaves every field
compared before and after unchanged, and the frozen vectors of refusals
hold.

- **Examples.**
  [ex3](../../../features/kernel/waits.md#ex3-a-deadline-that-has-passed-begins-no-wait),
  [ex11](../../../features/kernel/waits.md#ex11-a-signal-without-bits-or-without-the-right-is-refused) and
  [ex13](../../../features/kernel/waits.md#ex13-a-refused-registration-changes-nothing)
- **Entry points.** Every row of the
  [entry table](contract.md#entry-points).
- **Contract.** [Errors](contract.md#errors) and
  [Check and execute](contract.md#check-and-execute).
- **Specification.** [WAIT-R13](specification.md#wait-r13) of the
  specification.
- **Proof path.** The formal target `waits`, whose obligations hold the
  refinement theorem of each of these entry points
  ([proof path](proof.md#waits)).
- **Evidence.** The frozen vectors `waits-admission-3`, `notifications-10`,
  `objects-wait-contract-3`, `waits-transfers-5`, `abi-notification-1`,
  `abi-notification-3` and `abi-waits-3` as host tests, and the host test of
  each error of the [contract](contract.md#testing-obligations).

## Liveness, time and performance

- Every entry of the component runs to its end within the bounds of the
  [contract](contract.md#work-bounds); none waits, retries or takes a lock
  of its own, and the component has no long operation.
- The expiry of the deadlines that pass in one transition, the scan of a
  revocation that becomes pending and the drain of a released object each
  take at most as many settlements as the thread capacity, in one
  transition; a signal and the queueing of a call complete at most one wait
  in a fixed number of steps.
- A wait with a deadline ends no later than the first transition whose time
  is not earlier than its deadline; the scheduler arms the timer for the
  earliest deadline. A wait without a deadline ends only by an event, a
  kill, a revocation or a release; no requirement bounds when that happens.
- No requirement bounds the time that a step takes.

## Scope

- One CPU. Waits across CPUs, the division of the deadlines among the
  timers of several CPUs, the tokens and their locks are not covered.
- The calls, receives and replies, their queues, the binding of the receive
  thread of an endpoint, the transfer of capabilities, the loans of budgets
  and the settlement of calls are not covered; they are the
  [IPC requirements](../ipc/requirements.md), whose waits this component
  holds.
- Joins and death notifications, the kill of a thread and the destruction
  of a process are not covered; the lifecycle component composes the entries
  of this component and has its own requirements. The binding and the
  acknowledgement of interrupts belong to the device-authority rules.
- Futex-style waits and futex keys as sources of a wait set, upcalls and the
  interrupt of a wait belong to later releases.
- A process has one thread; further threads of a process are not covered.
- The operation numbers, the registers of arguments and results and the
  numeric codes of errors and outcomes of the ABI inventory are not
  covered.

## Contract sections without a requirement

- [Terms](contract.md#terms): definitions only.
- [Extractability](contract.md#extractability) states the module, its layer
  and the modules that it does not refer to, which no requirement observes.
- [State fields](contract.md#state-fields) binds the code without an
  observable behaviour of its own.
- [Work bounds](contract.md#work-bounds) states the bounds that
  [Liveness, time and performance](#liveness-time-and-performance) relies
  on.
- [Open obligations](contract.md#open-obligations) lists the functions that
  no proof covers yet.
