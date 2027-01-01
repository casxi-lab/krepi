---
specifications:
  - Krepi.Spec.Waits.Basic
  - Krepi.Spec.Waits.State
  - Krepi.Spec.Waits.Record
  - Krepi.Spec.Waits.Notification
  - Krepi.Spec.Waits.Deadline
  - Krepi.Spec.Waits.WaitSet
  - Krepi.Spec.Waits.Release
  - Krepi.Spec.Waits.Tokens
  - Krepi.Spec.Waits.Align
  - Krepi.Spec.Waits.Witnesses
---

# Waits specification

The Lean specification of the `waits` component, written from its
[requirements](requirements.md) and [contract](contract.md) and never from
an implementation. It is an executable model: every definition is computable
and public (`@[expose]`), none is `noncomputable` or chooses with
`Classical.choice`, and none loops: the walk of a queue and the expiry of
the deadline table are structural on the thread capacity, and every other
repetition runs over a queue so walked, over the `WAIT_SET_SOURCES` = 4
positions of a wait set or over the queues that hold one thread. The modules
lie below
[`verification/Krepi/Spec/Waits/`](../../../../verification/Krepi/Spec/Waits/)
and import Lean core, the capabilities specification up to its `Lookup`
module, with the object table of the objects specification below it, the
validation of the context specification, and the earlier modules of the
component. Two modules import one more: `Align` two modules of the
specification of the `ipc` component, and `Witnesses` the transfers of the
capabilities specification, for its inputs ([Dependencies](#dependencies)).
The [proof path](proof.md) gives the proof of the code against this
specification, the formal target `waits`, whose refinement theorems hold
under the [premises](proof.md#premises) of their statements.

This page describes the modules of the state machine: the errors, the
outcomes, the results and the reports; the notifications, the wait records,
the registrations and the queues; the beginning and the end of a wait; the
signal and the wait on a notification; the sleep, the first deadline and the
expiry; the wait sets; the ready sources, the releases, the revocations and
the kills; the shared fields of the [state fields](contract.md#state-fields)
as transactions that hold a token; and the alignment of the wait records
with those that the [IPC specification](../ipc/specification.md) keeps on
its local abstraction. The 17 functions of the 12 rows of the
[entry table](contract.md#entry-points) are stated in the five modules from
`Record` to `Release`. The invariants, the properties and the statements of
the alignment are stated in
[`verification/Krepi/SpecProperties/Waits/`](../../../../verification/Krepi/SpecProperties/Waits/),
`Invariants`, `Properties` and `Align`, and the specification tests in `Stp`
below
[`verification/Krepi/SpecTests/Waits/`](../../../../verification/Krepi/SpecTests/Waits/),
all on the statement side. Each proposition that a theorem is to prove is a
definition there, registered in
[`verification/statements.json`](../../../../verification/statements.json)
with its theorem below
[`verification/Krepi/Proofs/Waits/`](../../../../verification/Krepi/Proofs/Waits/),
which proves it, 166 in all
([statements and proofs](../../../formal-verification.md#statements-and-proofs)).
The witnesses that the specification is not vacuous are proved in
`Witnesses` and, for the tokens and the alignment, at the end of `Tokens`
and `Align` ([Witnesses](#witnesses)).
[`Krepi.SpecTests.Waits.Replay`](../../../../verification/Krepi/SpecTests/Waits/Replay.lean)
replays the cases of the
[vector file](../../../../verification/vectors/ipc-waits/waits.vectors)
through the specification ([vector notation](#vector-notation)).

## Widths and quantifiers

The state of the component, `State`, is the state of the capabilities
specification, whose object table is the one on which every reference
resolves and whose capability tables hold the handles and the entries of the
waits; the fields of this component in each notification slot and in each
thread slot, by slot number; the first and the last wait of the deadline
table, which the kernel root holds; and the bounds of the EL0 window, with
which a completer checks a saved context. Whether a thread runs, is ready or
is blocked is not in it: an entry gives the thread that a completion makes
ready, or that its caller blocks, and the composer calls the scheduler
([extractability](contract.md#extractability)). An entry that writes
returns, on success, the state after it with its result, and a failure
returns one error and nothing else, since a result is an
`Except WaitsError α`: a refused call changes no word, queue, wait record or
registration, and no counter of failures exists. The entries act on the
state as on the copies of the write set of their caller; the write-set
buffer, its staging, its commit and its discard belong to the objects
component and to the composing operation. The modification set of each
entry, whose keys `Key` names ([State](#state)):

| Entry | Writes |
| --- | --- |
| `State.signal` | The notification slot; with a completion, the items of the end of that wait (`signalKeys`) |
| `State.wait` | Nothing for a `Timeout` at once; the notification slot when it takes the word at once; when it blocks, the slot of the caller with its neighbours in the deadline table, the notification slot and the last thread of each of its queues (`waitKeys`, `blockWaitKeys`) |
| `State.sleep` | Nothing when it returns at once; the slot of the caller with its neighbours in the deadline table when it blocks (`sleepKeys`) |
| `State.waitSetAdd`, `State.waitSetRemove` | The slot of the caller (`waitSetAddKeys`, `waitSetRemoveKeys`) |
| `State.waitSetWait` | Nothing for a `Timeout` at once or a report without a removed position; the slot of the caller for a report with one; when it blocks, the slot of the caller with its neighbours in the deadline table and, for each notification source, its slot and the last thread of its waiter queue (`waitSetWaitKeys`, `blockSourcesKeys`) |
| `State.begin` | The slot of the thread with its neighbours in the deadline table (`beginKeys`, `startKeys`) |
| `State.deliver` | The slot of the caller of the call (`deliverKeys`) |
| `State.complete`, `State.sourceReady`, `State.drain` | Nothing when they end no wait; otherwise the items of the end of the wait: the slot of its thread and its neighbours in each queue that holds it (`completeKeys`, `sourceReadyKeys`, `drainKeys`, `endKeys`) |
| `State.unpause` | The slot of the thread when its pause ends, nothing otherwise (`unpauseKeys`) |
| `State.cancel` | The items of the end of a wait of this page; the slot of a paused thread; nothing for a wait of the IPC component and for a thread without a wait or a pause (`cancelKeys`) |
| `State.checkSource`, `State.sources`, `State.firstDeadline`, `State.revoked` | Nothing: they give no state |
| The transactions of `Tokens.lean` | Those of the entry that each holds the tokens of ([Tokens](#tokens)) |

A neighbour of a thread in a queue is the thread before or after it, or,
where there is none, the item that holds the ends of the queue, the
notification slot or the deadline table. `State.SameOutside keys s s'`
states that `s'` equals `s` outside the items of `keys`: the whole state of
the capabilities component, the bounds of the EL0 window and the saved
context of every thread but for its result registers, none of which an entry
of this component writes; the number of notification and thread slots; every
notification slot and thread slot outside `keys`; and the ends of the
deadline table unless it is among them. Each entry is stated for all of its
inputs at their machine widths:

| Value | Lean type | Range |
| --- | --- | --- |
| A handle | `UInt64` | $[0, 2^{64})$: also the slots at and beyond `capability_slots`, and handles of any slot and generation |
| The bits of a signal, a position | `UInt64` | $[0, 2^{64})$: also the bits 0 and the positions from 4 |
| A deadline, the time `now` | `UInt64` | $[0, 2^{64})$; the deadline 0 is none, and a deadline passes when it is not 0 and not later than `now`; the premises of time of the contract are not used |
| A wait generation | `UInt64` | $[0, 2^{64})$; the entries refuse to raise a generation of $2^{64} - 1$ |
| A caller | `Party`: two `ObjectRef` | The thread and the process of the running thread, as the composer passes them: every value, also a stale or foreign one |
| The target of a signal | `SignalTarget` | A caller with a handle, or a reference |
| An object reference, a thread, a notification or an endpoint that an entry takes | `ObjectRef` of the objects specification | Every value, also one of another pool, of a slot beyond the pool or of another generation |
| An entry reference | `EntryRef` of the capabilities specification | Every value |
| The source that `wait_set_add` registers | `Source`: a kind, an object and an entry | Every value; the statements of preservation take the one that `check_source` gives |
| The answers of `ipc::has_call` | `List Bool`, by position | Every list; a missing answer reads as false |
| The kind of a wait of the IPC component | `IpcWait` | A call or a receive |
| An outcome | `Outcome` | Success with any values, `Timeout`, `PeerClosed`, the two errors of a refused delivery, `Revoked` with any entry and positions, and `Cancelled` |
| The object of a drain | `DrainTarget` | A notification, or an endpoint with a bound thread |
| The notification slots and the thread slots | `List Notification`, `List ThreadSlot` | Every list, also one shorter or longer than its pool; a slot beyond its list reads as cleared or fresh, and a write there changes nothing |
| The capabilities state, the bounds of the EL0 window | `Capabilities.State`, `Context.Bounds` | Every value |

Every rule that compares with a power of two compares the exact value, on
`Nat`: a generation below $2^{64} - 1$, a position below 4 and a deadline
not later than a time. A wait generation is raised by one on `UInt64`, only
after the check of `GenerationExhausted`, so it does not wrap. The functions
are total, so "for every input the entry returns" holds of the specification
by construction. The results that the contract fixes are those on states
that the invariants describe ([Invariants](#invariants)), which the
statements take as hypotheses.

## Model

### Basic

[`Basic.lean`](../../../../verification/Krepi/Spec/Waits/Basic.lean): the
shared values. `WAIT_SET_SOURCES` = 4 with `positions`, its positions in
ascending order, and `GENERATION_LIMIT` = $2^{64} - 1$. `WaitsError`, the
errors of the [error table](contract.md#errors) in its order, those of a
lookup of the capabilities component and of a reference of the objects
component in their places, with `capability`, which carries any other error
of those components and which no entry gives, since a lookup and a
resolution, the only entries of theirs that this component calls, give none
of the others; `WaitsError.name` gives the name of the contract, and
`ofCapability` and `ofObject` map the errors of those components.
`NotReceiver` of the IPC component is not among them: only the composed
operation `wait_set_add` returns it ([Align](#align)). `WaitKind`, the six
kinds of a wait, with `IpcWait`, the two of the IPC component; `Form`, the
two or six result registers that a completion writes, and `WaitKind.form`,
six for every wait, and two only for a record without a wait, which no
completion reads; and `passed`, whether a deadline has passed at `now`.

A result is a status with its values: `Status`, success, `Timeout`,
`PeerClosed`, `Revoked` or the error of a refused delivery, a
`DeliveryError`; `Values`, none, the bits of a wait on a notification, the
`Report` of a wait set, two lists of positions in ascending order, or the
five values that the IPC component gives; and `Results`, both together.
`Outcome` is what a composer passes to `complete`, `Outcome.pause` the entry
that it records as a pause and `Outcome.wakes` whether the thread is given
to be made ready. `Source` with its `SourceKind` is what `check_source`
gives and a registration records. `Party` is the running thread with its
process, `SignalTarget` the two targets of a signal and `DrainTarget` the
two objects of a drain; `WaitReturn` is the result of a call at once or its
block, `Expiry` what `first_deadline` gives and `Revocation` what `revoked`
gives.

### State

[`State.lean`](../../../../verification/Krepi/Spec/Waits/State.lean): the
fields, the state and its queues. A `Notification` holds the word and the
ends of the waiter queue and of the direct queue of a notification slot, and
`Notification.cleared` is a new one. A `WaitRecord` holds the ten fields of
[Wait records](contract.md#wait-records), and `WaitRecord.fresh` is the
record of a new thread. A `Registration` is a source with the links of its
thread in the waiter queue of a notification source, and `Written` the
result registers that a completion has written, their form with the results.
A `ThreadSlot` holds the wait record, the registrations by position, the
saved context with which the thread entered the kernel, and what the last
completion that wrote its result wrote into it, none before the first.
`State.init` is the state after `ObjectTable::new` and `Tables::new`, every
notification slot cleared, every thread slot fresh and the deadline table
empty.

The waiter queue and the direct queue of a notification and the deadline
table are one shape, `Queue`: its ends, `Ends`, name the first and the last
thread by thread slot, and the links of a thread, `Links`, its neighbours.
The links of a thread in a waiter queue are the `queue` links of its record
for a direct waiter and those of the registration of the notification for a
wait-set waiter; in a direct queue its `direct` links; and in the deadline
table its `deadlines` links (`State.links`). `State.queue` is a queue in its
order, from its first thread along `next`, at most the thread capacity of
threads; `State.insertAfter` puts a thread after another or at the front,
`State.append` at the tail, and `State.unlink` takes one out between its
neighbours, each with its keys. `State.placeOf` is the wait after which a
wait with a deadline joins the deadline table, the last one whose deadline
is not later, and `State.joinDeadlines` joins it there, and not at all
without a deadline.

`State.resolveThread` and `State.resolveNotification` resolve a reference in
the object table with `WrongPool` and `StaleReference`, and
`State.threadRef` is the reference of a thread slot at the generation of its
slot. `Key` names the items of a write set: a thread slot, with its wait
record, its registrations and its saved context; a notification slot; and
the deadline table. `State.SameOutside` is the frame
([widths and quantifiers](#widths-and-quantifiers)).

### Record

[`Record.lean`](../../../../verification/Krepi/Spec/Waits/Record.lean): the
beginning and the end of a wait, with rows 7 and 8. `State.startWait` is the
beginning that `begin`, `wait`, `sleep` and `wait_set_wait` share: it writes
the record of the thread, with the kind, the source, the entries, the next
generation, the deadline and the form of the kind, without a pause and in no
queue, and joins the deadline table. `State.endWait` is the end that
`complete`, `signal`, `source_ready`, `drain` and `cancel` share: the thread
leaves every queue of this page that holds it (`State.queuesOf`,
`State.leaveQueues`), the registrations of the positions that are reported
removed are cleared, the results are written, and the kind becomes none with
the pause of the outcome. The source, the entries, the generation, the
deadline and the form keep their values. `State.writeResults` writes the
results in the form of the record when `validate` of the context component
accepts the saved context with the bounds of the EL0 window, and leaves the
registers as they were otherwise. `State.reportOf` is the report of a
completion, of the registered positions: the removed ones, and as ready the
position of the event and every other notification source with pending bits.

`State.begin thread kind endpoint entry transfer deadline now` resolves the
thread, gives `InvalidState` for a thread with a pending wait or a pause and
for a deadline that has passed, then `GenerationExhausted`, and begins the
wait with the endpoint as its source and at most two entries.
`State.deliver thread` gives `InvalidState` for a thread that waits in no
call and removes the source of its transfer.
`State.complete thread generation outcome` resolves the thread and, when a
wait with that generation is pending, ends it with the results of the
outcome (`State.resultsOf`) and gives the thread unless the outcome is
`Revoked` or `Cancelled`; for `Revoked` a wait on a wait set gets, with
success, the report of the positions that the outcome names as removed
(`State.removedOf`), and every other wait the status `Revoked`. A completion
of a wait that has ended or that has another generation gives none and
changes nothing.

### Notification

[`Notification.lean`](../../../../verification/Krepi/Spec/Waits/Notification.lean):
rows 1 and 2. `State.signal target bits` checks the bits (`InvalidBits`),
then looks up the handle of the caller for a notification with SIGNAL or
resolves the reference (`State.resolveSignal`); it ORs the bits into the
word and completes the first direct waiter with the whole word, which
becomes 0, or without one the first thread of the waiter queue, a wait-set
waiter, with its report, the word kept.
`State.wait caller handle deadline now` looks up the handle for a
notification with WAIT; a deadline that has passed ends it at once with
`Timeout`, a word that is not 0 with the whole word, which becomes 0, and
otherwise it blocks, unless the generation is exhausted, at the tails of
both queues of the notification (`State.blockWait`).

### Deadline

[`Deadline.lean`](../../../../verification/Krepi/Spec/Waits/Deadline.lean):
rows 3 and 9, and the expiry. `State.sleep caller deadline now` gives
success at once for a time not later than `now`, 0 among them, and blocks
until a later one. `State.firstDeadline` gives the first wait of the
deadline table with its thread, generation, deadline and kind.
`State.expire now` is not an entry but the loop that the dispatch composes
from `first_deadline` and `complete` at the start of every transition
([deadlines and sleep](contract.md#deadlines-and-sleep)): while the deadline
of the first wait of the table has passed, it completes that wait with
`Timeout`, a sleep with success, one transaction each (`State.expireOne`),
at most the thread capacity of them, and gives the threads to make ready in
their order. For a wait of the IPC component the composer calls
`ipc::settle`, which composes the same `complete`; the expiry here makes the
part of this page alone.

### WaitSet

[`WaitSet.lean`](../../../../verification/Krepi/Spec/Waits/WaitSet.lean):
rows 4, 5 and 6. `State.checkSource caller position handle` checks the
position (`InvalidPosition`) and makes one lookup, for a notification with
WAIT when the slot that the handle names holds a notification capability and
otherwise for an endpoint with RECEIVE, and gives the source.
`State.waitSetAdd caller position source` checks the position, that no other
position registers the same object (`DuplicateSource`) and that the position
is free (`PositionOccupied`), and registers the source in no queue.
`State.waitSetRemove caller position` clears a registration
(`InvalidPosition`, `PositionEmpty`). `State.sources caller` gives, by
position, the registered endpoints that are live.
`State.waitSetWait caller deadline queued now`, with the answers of
`ipc::has_call` by position, gives `EmptyWaitSet` without a registration; a
deadline that has passed ends it at once with `Timeout`; then
`State.checkSources` looks every registration up again and gives the report,
the positions whose lookup fails as removed and, of the others, the
notifications whose word is not 0 and the endpoints with a queued call as
ready. A report that names a position is the result at once, with the
removed registrations cleared; otherwise the wait blocks, unless the
generation is exhausted, at the tail of the waiter queue of each
notification source (`State.blockSources`). An answer at a position that
registers a notification or whose lookup fails is not read.

### Release

[`Release.lean`](../../../../verification/Krepi/Spec/Waits/Release.lean):
rows 10, 11 and 12. `State.sourceReady endpoint thread` resolves the bound
thread and, when it waits on its wait set with the endpoint registered, ends
its wait with that position ready. `State.drain target` ends one wait on the
object, the first of the waiter queue of a notification, a direct wait with
`PeerClosed` and a wait-set waiter with that position reported removed, or
the wait of the bound thread of an endpoint on its wait set, with the
position reported removed, and gives none when no wait on the object
remains; it gives none as well for a bound thread that is not live
(`State.drained`). `State.revoked thread target` gives, for a pending wait
with an entry in the subtree of the target, the generation of the wait, the
first such entry, in the order of the entries of the record and then of the
positions of the wait set, and the positions of a wait set whose entries lie
in it; an entry lies in the subtree when it is live and its path holds the
reference of the target (`State.inSubtree`). `State.unpause thread entry`
clears a pause that names the entry and gives the thread, and none
otherwise. `State.cancel thread` ends a wait of this page without a result,
or clears a pause, and does nothing for a wait of the IPC component, which
`ipc::settle` ends, and for a thread without a wait or a pause.

### Tokens

[`Tokens.lean`](../../../../verification/Krepi/Spec/Waits/Tokens.lean): the
three shared rows of the [state fields](contract.md#state-fields) as
transactions that hold a token, in the way of the
[objects](../../objects-capabilities/objects/specification.md#tokens) and
[capabilities](../../objects-capabilities/capabilities/specification.md#tokens)
specifications. A `TokenKey` is the token of a notification slot or of the
deadline table; `Tokens` gives the keys that a CPU holds, `Tokens.executing`
every key and `Tokens.empty` none. The word and both queues of a
notification, with the links of its waiters, are under the token of the
notification, and the deadline table with its links under its own; the links
of a queued call are in the queue of an endpoint, under the token of that
endpoint, which is a token of the IPC specification. The other fields of a
wait record and the registrations are per-thread, and while the thread waits
the token of the object that it waits on covers them; the record of a paused
thread is covered by the token of the capability table of its process, which
the steps of the revocation hold, so `unpause` takes no token of this page.
The ten entries that read or write a word or a queue are transactions,
`State.signalUnder` and the others, that take the tokens of their keys and
give none when one is not held: `signal`, `wait`, `sleep`, `wait_set_wait`,
`begin`, `complete`, `first_deadline`, `source_ready`, `drain` and `cancel`.
The other seven, `check_source`, `wait_set_add`, `wait_set_remove`,
`sources`, `deliver`, `revoked` and `unpause`, take none. With one CPU the
executing CPU holds every token, so every transaction is the entry itself.

### Align

[`Align.lean`](../../../../verification/Krepi/Spec/Waits/Align.lean): the
projection of the wait records on the
[local abstraction](../ipc/specification.md#local-abstraction) of the IPC
specification, which keeps in each thread slot a wait record of its own with
the fields of a call and of a receive and, of the other waits, their kind
alone. It is the only module of the specification that imports that of the
`ipc` component, which it does not change. `State.ipcWait` is the record of
a thread as that specification has it: the kind, where a wait on a wait set
names its registered endpoints in the order of their positions and a wait on
a notification and a sleep are `other`; the source, the entries, the
generation, the deadline and the pause; and the `queue` links, none for a
direct waiter, whose links are in the waiter queue of a notification.
`State.Aligned s i` holds when the IPC state `i` holds that record for every
thread slot of `s`. The projection holds the wait records alone: the results
that a completion writes, the readiness of threads and the order of the
operations of different components within a transition are not in it. The
statements that the entries of both sides agree on it are in
[Alignment statements](#alignment-statements).

`State.addSource` is the operation `wait_set_add` as the dispatch composes
it: `check_source`; for an endpoint, `ipc::check_receiver` with the thread
of the caller, whose `NotReceiver` so comes before `DuplicateSource`; then
the entry `wait_set_add`. Its error, `ComposedError`, is one of either
component.

### Invariants

[`Invariants.lean`](../../../../verification/Krepi/SpecProperties/Waits/Invariants.lean):
the invariants of the state of the component and the statements of their
establishment and of their preservation. The definitions of the invariants,
`State.Boot`, `WriteEntry`, `State.PartyRuns` and `State.Step` extend the
namespace of the specification, so that they read as fields of its values;
the statements are in `Krepi.SpecProperties.Waits`. A structural invariant
states the shape of the values that the entries write; a functional
invariant states what the state means. Every invariant quantifies over the
slots of the pools, so it is decidable in the specification, and the
definitions are reducible, so that `decide` finds the instances of their
quantifiers. The column "Boot check" says whether the kernel can check the
invariant at boot, or at any time, on the state of this component.

The three queues are linked in one sense, `State.linked`: the threads of the
queue, from its first along `next`, are distinct and end at its last, which
has no `next`; each has the thread before it as `prev`; and the queue holds
exactly the threads whose pending wait has it among its queues
(`State.queuesOf`).

| Invariant | Kind | States | Established by | Preserved by | Read by | Boot check |
| --- | --- | --- | --- | --- | --- | --- |
| `State.WellFormed` | Structural | At most $2^{16}$ slots in a capability table, so that the slot numbers of handles and entry references name them all; one notification slot for each slot of the notification pool and one thread slot for each slot of the thread pool; the links and the ends of every queue below the thread capacity; `WAIT_SET_SOURCES` positions in every thread slot, at most two entries in its record, and in every registration an entry whose generation a handle holds, at most $2^{48} - 1$ | The boot (`BootWellFormed`), whose capacities hold at most $2^{16}$ slots for a table | Each write entry, none of which writes the capacities (`<Entry>WellFormed`) | Every entry that writes a slot by its number, whose write then takes effect; `wait_set_wait`, which looks the entries of the registrations up by their handles; the functional invariants | Yes, on the capacities and the slots of this component |
| `State.WaiterQueuesLinked` | Functional | The waiter queue of every notification slot is linked, so it holds exactly the direct waiters and the wait-set waiters of the notification; every wait of this page is on notification slots of the pool | `BootWaiterQueuesLinked` | Each write entry, `wait` and `wait_set_wait` appending at the tail and the end of a wait unlinking wherever the thread is | `signal` and `drain`, which take the first thread; the end of a wait, which unlinks it between its neighbours | Yes, quadratic in the thread slots |
| `State.DirectQueuesLinked` | Functional | The direct queue of every notification slot is linked and holds the direct waiters of its waiter queue in the same order; a thread that is no direct waiter has no `direct` links | `BootDirectQueuesLinked` | Each write entry, `wait` appending to both queues and the end of a direct wait unlinking from both | `signal`, whose winner is then the direct waiter that began first | Yes, quadratic in the thread slots |
| `State.DeadlinesLinked` | Functional | The deadline table is linked, so it holds exactly the pending waits with a deadline, those of the IPC component among them; the deadlines do not fall along it; a thread that is not in it has no `deadlines` links | `BootDeadlinesLinked` | Each write entry, the beginning of a wait inserting it after every wait whose deadline is not later and the end of a wait unlinking it | `first_deadline`, whose wait is then one with the earliest deadline; the place of a new wait; the end of a wait | Yes, quadratic in the thread slots |
| `State.RegistrationsLinked` | Functional | A registration has links only while its thread waits on its wait set, and then only that of a notification; its object is the object of its capability, of its kind, as long as the table holds a capability at both generations of its entry (`State.sourceNamed`) | `BootRegistrationsLinked`, where every position is free | Each write entry, `wait_set_add` writing the source that `check_source` gave without links, `wait_set_wait` linking it as it blocks and the end of the wait unlinking it | `wait_set_wait`, whose lookup finds the capability of a registration and whose queues are those of its object | Yes, on the thread slots and the capability tables |
| `State.KindsMatch` | Functional | A thread that waits is live, its form is that of its kind, and its source, its entries and its links are those of the kind: a wait on a notification has its source and one entry; a call and a receive their endpoint and an entry or more; a wait on a wait set and a sleep neither, and a sleep a deadline; and of the threads that wait only those that wait on a notification or in a call have `queue` links | `BootKindsMatch`, where no thread waits | Each write entry, the beginning of a wait writing the whole record of a live thread and `deliver` keeping the first entry of a call | The expiry, whose completions resolve the thread of the first wait of the deadline table; the end of a direct wait, which leaves the queues of its source; the completion, which writes the result in the form of the record | Yes, on the thread slots and the thread pool |
| `State.SourcesDistinct` | Functional | No two positions of the wait set of a thread register the same object, and those of a thread that waits on its wait set are of different notification slots | `BootSourcesDistinct` | Each write entry, `wait_set_add` refusing an object that another position registers and `wait_set_wait` blocking only when every source is live | The links of a wait-set waiter in a waiter queue, those of the one position that registers the notification; the end of its wait, which leaves each queue once | Yes, on the thread slots |
| `State.DirectWaitsOnZero` | Functional | The word of a notification with a direct waiter is 0 | `BootDirectWaitsOnZero`, where every word is 0 | Each write entry, `wait` blocking only on the word 0 and `signal` giving the whole word to the first direct waiter | No other statement: it is the rule of [WAIT-R08](requirements.md#wait-r08) that a direct waiter never blocks while the word is not 0, by which `signal` gives a direct waiter exactly its own bits | Yes, on the notification slots |
| `State.PausesSettled` | Functional | A paused thread has no pending wait | `BootPausesSettled` | Each write entry, a completion with `Revoked` recording the pause as it ends the wait and the beginning of a wait finding no pause | `unpause` and `cancel`, whose pause is then that of a thread that has left every queue | Yes, on the thread slots |

`State.Holds` is the conjunction of the eight functional invariants, the
hypothesis of their preservation by the write entries. A wait-set waiter may
wait while the word of one of its notifications is not 0, since a signal
that completes the first wait-set waiter keeps the word and the others keep
waiting ([single winner](contract.md#single-winner)): that no waiter waits
beside a word that is not 0 holds of the direct waiters alone and is no
invariant of the wait sets. No invariant says anything of the `queue` links
of a thread that waits in a call or that does not wait: those of a queued
call are the IPC component's, and a completion leaves them as they are.

`State.Boot` is a state after `ObjectTable::new`, `Tables::new` and
`State.init` with any bounds of the EL0 window; the boot of the root then
occupies the slots of its process and of its thread, a transition of the
objects component that leaves the fields of this one as they are.
`State.Step` is a successful call of a write entry, `WriteEntry`, with any
arguments and any answers of `ipc::has_call`, under the premises that its
composer checks: for `wait`, `sleep`, `wait_set_add`, `wait_set_remove` and
`wait_set_wait`, `State.PartyRuns`, that the thread of the party is live,
has no pending wait and no pause, and that every registration of the thread
was made through the table of the party's process; and for `wait_set_add`
also that its source is the one that `check_source` gives on the same state.
The last part of `State.PartyRuns` is a premise and no invariant, since no
field of the state of this specification holds the process of a thread: the
owner of a thread slot is the process that created the thread
([object kinds](../../objects-capabilities/objects/contract.md#object-kinds-and-pools)),
and no definition of the specification and no invariant here reads it. The
premise holds of the calls that the dispatch makes, whose party is the
running thread with its own process, since a process has one thread; without
it the statement that `wait_set_wait` keeps `State.SourcesDistinct` is
false. The 126 statements of the module are in two groups:

- **Establishment**, 9: one statement for each invariant, that every state
  after the boot holds it, `Boot<Invariant>`, such as `BootDeadlinesLinked`.
- **Write entries**, 117: for each of the thirteen write entries, `signal`,
  `wait`, `sleep`, `wait_set_add`, `wait_set_remove`, `wait_set_wait`,
  `begin`, `deliver`, `complete`, `source_ready`, `drain`, `unpause` and
  `cancel`, one statement that it keeps the state well-formed,
  `<Entry>WellFormed`, and one for each functional invariant that it keeps
  it, `<Entry><Invariant>`, such as `DrainWaiterQueuesLinked`, each on a
  well-formed state where all of them hold.

A refused entry gives an error and no state, and the read entries
`check_source`, `sources`, `first_deadline` and `revoked` give no state at
all, so none of them needs a statement: the caller keeps the state that it
had. The expiry composes completions, so the statements of `complete` cover
each of its transactions. The invariants are those of this component. The
transitions of the other components on the same state, the occupation and
the release of object slots, after which the fields of this component read as
cleared for the next object, the entries of the capabilities component and
the links that the IPC component writes into the `queue` field of a queued
call, are their composers' to state ([dependencies](#dependencies)).

### Properties

[`Properties.lean`](../../../../verification/Krepi/SpecProperties/Waits/Properties.lean):
the cross-cutting properties, each a registered statement. The module
imports `Invariants`, whose invariants the properties take as premises where
they read the queues, with `State.Step` or `State.PartyRuns` where they read
the slot of the thread of a party: on a state where the invariants hold,
every queue holds exactly the threads that wait on it, so the thread that an
entry takes from a queue waits, is live and is in the slot that its
reference names. A result that a completion writes is stated where
`validate` accepts the saved context, and where it refuses it, that the
results stay as they were.

| Property | States | Requirements | Contract |
| --- | --- | --- | --- |
| `OneResult` | A completion of a wait that is pending with its generation ends it with the results that the contract gives its outcome, records the pause of `Revoked`, gives the thread unless the outcome is `Revoked` or `Cancelled`, and clears only the registrations that it reports removed; one of a wait that has ended or has another generation changes nothing and gives none, and so does any completion with the same generation after either. `complete`, `source_ready`, `drain`, `revoked`, `unpause` and `cancel` have no error for a live reference. The report of a wait on a wait set that `Revoked` ends has removed exactly the registered positions that the outcome names, and ready every other notification source whose word is not 0. `wait`, `sleep` and `wait_set_wait` begin a wait, with their deadline, exactly when they block, and its record has the kind of the operation and, for `wait` alone, a source and one entry, the object and the entry that the lookup of the handle gives. `check_source` gives a source exactly for a position below `WAIT_SET_SOURCES` and a handle whose lookup, for a notification with WAIT or for an endpoint with RECEIVE, gives its object and its entry; `sources` gives exactly the registered endpoints that are live, each at its position; and a wait on a wait set whose deadline has not passed returns at once with exactly the removed and the ready positions that it finds, the registrations of the removed ones alone cleared, and blocks with every registration kept when it finds none. `wait_set_add` writes its source at its position alone, and `wait_set_remove` clears its position alone. A step of any write entry leaves the results of a thread without a pending wait, or whose saved context `validate` refuses, and `cancel` those of every thread; a wait that is pending before the step and after it is the same wait, its entries changed by `deliver` alone; each wait that begins has the form of six registers and exactly the next generation of its thread; and no other entry but a completion and a drain changes the source of a registration | [WAIT-R01](requirements.md#wait-r01), [WAIT-R02](requirements.md#wait-r02), [WAIT-R06](requirements.md#wait-r06), [WAIT-R07](requirements.md#wait-r07) | [Wait records](contract.md#wait-records), [Wait sets](contract.md#wait-sets), [Errors](contract.md#errors) |
| `SingleWinner` | A step of any write entry ends at most one wait. A signal ends exactly the wait of the thread that it gives by its live reference, the first of the direct queue of its notification or, when that is empty, the first of its waiter queue; `source_ready` gives its bound thread exactly when that waits on its wait set with the endpoint registered, and none otherwise; the report of the thread then has no position removed, and ready that of the endpoint and every notification source whose word is not 0, and no other wait ends; and each step keeps the order of the threads of both queues that keep waiting and puts at most one behind them, a thread whose wait has begun in the step | [WAIT-R08](requirements.md#wait-r08) | [Single winner](contract.md#single-winner) |
| `ExpiryFirst` | After the expiry at `now` no thread has a pending wait whose deadline has passed: each has ended with `Timeout`, a sleep with success, and its thread keeps its registrations; every other thread has the wait that it had, and no word changes. At its own call a wait on a notification or on a wait set whose deadline has passed gives `Timeout`, and a sleep whose time has come success, each on the state as it was; a sleep until a later time blocks | [WAIT-R04](requirements.md#wait-r04), [WAIT-R05](requirements.md#wait-r05) | [Deadlines and sleep](contract.md#deadlines-and-sleep) |
| `ExpiryOrdered` | `first_deadline` gives the first wait of the deadline table, with the live reference of its thread, its generation, its deadline and its kind, and none for an empty table; the expiry gives the threads whose deadlines have passed, by their live references, in the order of the table and leaves the others in theirs, so it ends within the thread capacity of transactions; and a wait with a deadline that begins joins the table after every wait whose deadline is not later and before every other | [WAIT-R04](requirements.md#wait-r04) | [Deadlines and sleep](contract.md#deadlines-and-sleep), [Determinism](contract.md#determinism) |
| `BitsDeliveredOnce` | A signal ORs its bits into the word and leaves them there, unless a direct waiter gets the whole word, which becomes 0; without one, the first wait-set waiter gets a report with no position removed and ready the position of the notification and every other notification source whose word is not 0. A wait that finds a word that is not 0 gives the whole word, which becomes 0; one whose deadline has passed times out and one on the word 0 blocks, and both leave it; and no other write entry changes any word, so every bit is in the word until one wait takes it | [WAIT-R03](requirements.md#wait-r03), [WAIT-R07](requirements.md#wait-r07) | [Notifications](contract.md#notifications), [Wait sets](contract.md#wait-sets) |
| `DrainInOrder` | A drain of a notification gives the first thread of its waiter queue, by its live reference, and leaves the rest, a direct waiter with `PeerClosed`, which keeps its registrations, and a wait-set waiter with that position alone reported removed and cleared, and every other notification source whose word is not 0 ready, so at most the thread capacity of drains end every wait on it in the order of the queue; one that gives none changes nothing. A drain of an endpoint gives its bound thread, with the report of the position of the endpoint in the same way, exactly when it is live and waits on its wait set with the endpoint registered, and otherwise gives none and changes nothing; and a second one gives none | [WAIT-R11](requirements.md#wait-r11) | [Revocation and release](contract.md#revocation-and-release) |
| `PausesNamed` | `revoked` gives none only when no entry of the pending wait, of whichever kind it is, lies in the subtree of the target; a wait that it names goes through the entry that it gives, the first in the subtree of the entries of its record and then of its registrations by position, with exactly the positions of a wait set whose entries lie in it, and a completion with `Revoked`, that entry and those positions pauses its thread with that entry and gives none; a step of any write entry sets a pause only when it is a `complete` with `Revoked` and that entry, which gives no thread, and ends one only by an `unpause` that names its entry or by a `cancel` of its thread, which leaves it no pause and no wait of this page | [WAIT-R09](requirements.md#wait-r09), [WAIT-R10](requirements.md#wait-r10) | [Cancellation](contract.md#cancellation), [Revocation and release](contract.md#revocation-and-release) |
| `WritesWithinKeys` | Each write entry that succeeds leaves every item outside the keys of its write set as it was (`State.SameOutside`) | [WAIT-R13](requirements.md#wait-r13) | [Check and execute](contract.md#check-and-execute) |

That a failure changes nothing holds in the specification by the type of a
result: an entry that fails returns an error and no state, and the read
entries return values and no state. That a result depends on the time only
through the argument `now` holds by the types too, since each entry is a
function of its state and its arguments
([WAIT-R12](requirements.md#wait-r12)). The keys of `WritesWithinKeys` are
read on the state before the entry, so that the neighbours of a thread in
one queue are those that it has when it leaves or joins the next rests on
the invariants. In the code, the refinement theorems of the target `waits`
state that a write entry which fails returns nothing else and writes nothing
([obligations](proof.md#waits)), under the [premises](proof.md#premises) of
their statements.

### Alignment statements

[`Align.lean`](../../../../verification/Krepi/SpecProperties/Waits/Align.lean):
the statements that the projection of the wait records (`State.Aligned`,
[Align](#align)) follows the functions that the IPC specification writes for
the entries of this component, `State.begin`, `State.deliverWait`,
`State.complete` and `State.sourceReady` of `Krepi.Spec.Ipc`. They
discharge, for the wait records, what that specification leaves to this one
([local abstraction](../ipc/specification.md#local-abstraction)); no
definition of it changes.

| Statement | States |
| --- | --- |
| `BeginAligned` | From aligned states, `begin` here and `State.begin` there, with the endpoint, the entries and the deadline of the wait, give aligned states |
| `DeliverAligned` | So do `deliver` here and `State.deliverWait` there |
| `CompleteAligned` | On a well-formed state where the invariants hold, so do `complete` of a pending call or receive and `State.complete` there with the pause of the outcome, for any results; a call has left the queue of its endpoint, whose links the completion does not write |
| `SourceReadyAligned` | On such a state, so do `source_ready` here and `State.sourceReady` there |
| `DeadlinesAligned` | Both specifications decide alike whether a deadline has passed |
| `OwnEntriesAligned` | On such a state, a step of any write entry but `begin`, `deliver` and `complete` leaves the projection of every thread that waits in a call or a receive before it or after it as it was, and a completion that of every such thread but its own, so the IPC specification may leave those entries out |

The statements say nothing of results: `State.complete` of the IPC
specification writes the results of every completion, and `complete` here
none when `validate` refuses the saved context
([wait records](contract.md#wait-records)). Nor do they say anything of the
readiness of the thread that `source_ready` completes, which the IPC
function sets and which is the scheduler's here.

### Specification tests

[`Stp.lean`](../../../../verification/Krepi/SpecTests/Waits/Stp.lean): for
each requirement, one input that the specification must accept, with the
result that it must give, and one that it must reject, with the error or the
outcome that it must give. Each test is a proposition, registered in
`statements.json` with its theorem in `Krepi.Proofs.Waits.Stp`, and quotes
the words of its requirement that it instantiates. The expected results are
literals written from the requirements and the contract; none is computed by
the specification. A case runs its steps on a fixture of
[`Builder.lean`](../../../../verification/Krepi/SpecTests/Waits/Builder.lean),
on a state of this component joined with a state of the IPC component over
one state of the capabilities component: every step ends with the check that
both hold the same capabilities and that the IPC part holds the projection
of every wait record. The record of a call or a receive is so computed by
both specifications and compared, but for its endpoint, its entries and its
deadline, which the builder passes to `begin` from the IPC part. `F` is the
notification fixture, with the threads T and U in thread slots 1 and 2 and
the notifications N and N2 and the endpoint E, bound to U, of the process of
U; `F4` is the waits fixture, with the threads T0 to T3 in thread slots 1 to
4 and for each its notification and its endpoint. An entry by a thread first
makes it the current thread. The steps that are not entries, the expiry, a
kill, a release and a call of `revoke`, are the compositions that the
contract gives to its composers. That one step of a revocation ends at most
four pauses is the bound of the capabilities that a step removes, which the
tests of the
[capabilities specification](../../objects-capabilities/capabilities/specification.md#specification-tests)
hold.

| Requirement | Test | Input | Result |
| --- | --- | --- | --- |
| [WAIT-R01](requirements.md#wait-r01) | Accepted: `CompletionsAccepted` | T's wait on N with the deadline 10, ended by a signal of 1, by the expiry at 10, by the release of N and by the kill of T; T0's queued call that transfers its capability to N3, which is released before T1 receives | The bits 1, `Timeout`, `PeerClosed` and no result, T ready but for the kill; the call ends with `StaleReference` and T1 waits |
| [WAIT-R01](requirements.md#wait-r01) | Rejected: `CompletionsRejected` | A completion of the first generation after each of the four ends, and while T's next wait is pending | None, and the state as it was |
| [WAIT-R02](requirements.md#wait-r02) | Accepted: `GenerationsAccepted` | T's wait with the generation $2^{64} - 1$, a signal of 1, a signal of 2 and T's next wait; T's sleep, wait on a wait set and call with that last generation; T's wait, sleep and wait on a wait set from the fixture | The wait blocks and gets the bits 1, and the next one returns at once with the bits 2 and takes no generation; the three block with it; the three records at the generation 1, with their source, entries, deadline and form, alone in their queues |
| [WAIT-R02](requirements.md#wait-r02) | Rejected: `GenerationsRejected` | After the generation $2^{64} - 1$, a wait, a sleep, a wait on a wait set and the beginning of a call | `GenerationExhausted` four times |
| [WAIT-R03](requirements.md#wait-r03) | Accepted: `SignalsAccepted` | The signals 1, 1, 4 and $2^{63}$ before a wait; a signal of 2 after a wait that blocked; a signal of 8 after a completed wait, then a wait | The bits $2^{63} + 5$ and the word 0; the bits 2; the first result stays and the next wait takes the bits 8 |
| [WAIT-R03](requirements.md#wait-r03) | Rejected: `SignalsRejected` | On the word 1, a signal of the bits 0, a signal through a capability with WAIT alone and a wait through one with SIGNAL alone | `InvalidBits` and `PermissionDenied` twice; the word stays 1 |
| [WAIT-R04](requirements.md#wait-r04) | Accepted: `DeadlinesAccepted` | A signal of 4 and a kill at the deadline 10 of T's wait, after the expiry; the expiry at 8 of the waits of T2 until 8, T1 until 5, T0 until 8 and T3 until 9, begun in this order | `Timeout` stays, the next wait takes the bits 4 and the kill ends nothing; T1, T2 and T0 in this order, T3 keeps waiting |
| [WAIT-R04](requirements.md#wait-r04) | Rejected: `DeadlinesRejected` | T's wait at 6 with the deadline 6 on the word 1 | `Timeout` at once, the word 1 and no wait begun |
| [WAIT-R05](requirements.md#wait-r05) | Accepted: `SleepsAccepted` | T's sleep until 6 at 5, with the expiry at 5 and at 6 | It blocks, still at 5, and ends with success at 6, T ready |
| [WAIT-R05](requirements.md#wait-r05) | Rejected: `SleepsRejected` | T's sleeps until 0, 4 and 5 at 5 | Success at once, and no wait begun |
| [WAIT-R06](requirements.md#wait-r06) | Accepted: `RegistrationsAccepted` | U's registration of N2 and of E, each at each position; both, with a wait on the wait set that a signal ends, and with the removal of one; a removal at each position | Each at its position; both stay across the wait, and the removal leaves the other; no registration is left |
| [WAIT-R06](requirements.md#wait-r06) | Rejected: `RegistrationsRejected` | An addition and a removal at the position 4; N2 at a second position through another capability; at the position of N2, N2 itself and E; the removal at a free one; T's registration of E, bound to U; U's of E through a capability with SEND alone and of N2 through one with SIGNAL alone | `InvalidPosition` twice, `DuplicateSource`, `PositionOccupied` twice, `PositionEmpty`, `NotReceiver` and `PermissionDenied` twice |
| [WAIT-R07](requirements.md#wait-r07) | Accepted: `ReportsAccepted` | T0's wait set of N0, E0 and, at position 3, N3: with N3 released and N0 signalled before the wait; with a call queued on E0; with N3 released during the wait; with a signal of 4 during it, then a wait on N0; and with E0 released before the wait. T0's wait set of N0 and, at position 1, N1 through a copy of a capability whose revocation is pending, and through a capability of its own that it has closed | Position 0 ready and 3 removed and cleared, the word kept, and at the next wait 0 alone; 1 ready; 3 removed; 0 ready, and then the bits 4; no endpoint from `sources`, and 1 removed and alone cleared; 1 removed twice |
| [WAIT-R07](requirements.md#wait-r07) | Rejected: `ReportsRejected` | A wait on a wait set without a registration; one whose deadline has passed when it is made, and one whose deadline passes while it blocks | `EmptyWaitSet`; `Timeout` twice, with no report and the registrations as they were |
| [WAIT-R08](requirements.md#wait-r08) | Accepted: `WinnersAccepted` | Three signals of N3, on which T0 waits through its wait set from 1, T2 from 2 and T1 from 3 directly; T3's call to E0 while T0 waits on its wait set | T2, T1 and then T0, whose report keeps the word 4; T0 with position 1 ready, and the call queued |
| [WAIT-R08](requirements.md#wait-r08) | Rejected: `WinnersRejected` | The other waiters after the first of these signals; T3's call to E0 while T0 waits on N0 | T0 and T1 keep waiting in their order, without a result, and the word is 0; T0 keeps waiting |
| [WAIT-R09](requirements.md#wait-r09) | Accepted: `CancellationsAccepted` | The kill at 2 of T0, blocked on N0, on its wait set, in a sleep, in a call and in a receive | The wait ends without a result and no queue names T0, five times |
| [WAIT-R09](requirements.md#wait-r09) | Rejected: `CancellationsRejected` | The expiry at 10 and then the kill at 10 of each of these waits; `cancel` of a thread without a wait; the kill of a paused thread | The kill ends nothing: `Timeout`, for the sleep success; the state as it was; the pause cleared and the result `Revoked` kept |
| [WAIT-R10](requirements.md#wait-r10) | Accepted: `RevocationsAccepted` | T1's revocation of its capability to N1, through copies of which T0 waits on N1 and T2 on a wait set; its next step; a call of T0 through a copy of a revoked capability to E1; and a receive of T0 through one to E0, with the next step | T0's result `Revoked` and T2's report with position 1 removed and cleared, each paused with its entry; both ready; the call ended with `Revoked` and T0 paused; the receive so too, and then T0 ready |
| [WAIT-R10](requirements.md#wait-r10) | Rejected: `RevocationsRejected` | T3's wait on N1 through a capability outside the subtree; `unpause` of T0 with another entry | T3 keeps waiting without a pause; none, and the state as it was |
| [WAIT-R11](requirements.md#wait-r11) | Accepted: `ReleasesAccepted` | The release of N3 with the three waiters of WAIT-R08; the release of E0 while T0, its bound thread, waits on its wait set | T0, T2 and T1 in this order: position 3 reported removed, and `PeerClosed` twice; T0 with position 1 reported removed and alone cleared, and ready |
| [WAIT-R11](requirements.md#wait-r11) | Rejected: `ReleasesRejected` | A drain of N without a waiter, and one of E while U, its bound thread, waits on a wait set without it; after the release of N with the word 1, a signal and a wait through T's capability and a signal by the reference | None twice, and the state as it was; `StaleReference` three times and the word 0 |
| [WAIT-R12](requirements.md#wait-r12) | Accepted: `TimesAccepted` | T's wait with the deadline 10 at 9 after a call at 1 and after one at 8 that begin no wait; its wait with the deadline $2^{64} - 1$ at $2^{63} - 1$, and the expiry then | The same state twice; T keeps waiting |
| [WAIT-R12](requirements.md#wait-r12) | Rejected: `TimesRejected` | With the deadline 10, a wait, a sleep, a wait on a wait set and the beginning of a call, each at 9 and at 10 | Each blocks or begins at 9; at 10 `Timeout`, success, `Timeout` and `InvalidState` |
| [WAIT-R13](requirements.md#wait-r13) | Accepted: `NoChangeAccepted` | Five refused calls of T and of U, alone and between the steps of a case | The fixture as it was; T's wait and its completion as without them |
| [WAIT-R13](requirements.md#wait-r13) | Rejected: `NoChangeRejected` | One refused call for each of `InvalidBits`, `InvalidHandle`, `NoCapability`, `StaleHandle`, `WrongType`, `WrongPool`, `StaleReference`, `PermissionDenied`, `RevocationPending`, `TransferPending` and `InvalidState`; the other errors are those of the tests above | Each error with no state |

### Witnesses

[`Witnesses.lean`](../../../../verification/Krepi/Spec/Waits/Witnesses.lean):
the 105 theorems that witness that the specification is not vacuous
([specifications](../../../formal-verification.md#specifications)). For each
of the 17 functions of the entry table, one input on which it succeeds, with
the values that it gives (`<function>Ok`); and for each error that the
contract gives a function, one input on which it fails with that error
(`<function><Error>`), 59 in all: 11 of `signal`, 9 with a handle and 2 with
a reference, 9 of `wait`, 1 of `sleep`, 9 of `check_source`, those that
depend on the capability with one of each kind of source, 3 of
`wait_set_add`, 2 of `wait_set_remove`, 2 of `wait_set_wait`, 6 of `begin`,
whose `InvalidState` has one for each of its three reasons, 3 of `deliver`,
3 of `drain`, and 2 of each of `complete`, `source_ready`, `revoked`,
`unpause` and `cancel`; `sources` and `first_deadline` have none. Twelve
witnesses give the order of the checks: for each pair of consecutive checks
of `signal`, `wait`, `sleep`, `check_source`, `wait_set_add`,
`wait_set_wait` and `begin` whose results differ, an input that meets both,
with the result of the earlier, such as `waitTimeoutBeforeWord` and
`waitSetAddDuplicateBeforeOccupied`. Three rejections are such witnesses
themselves: that of `wait_set_remove` at the position 4, which holds no
registration either, and those of `begin` and `deliver` with a stale
reference whose slot `InvalidState` would refuse. Every pair can hold
together on one input, so no witness of the order is dropped.
`notAlwaysRejecting` and `notAlwaysSucceeding` refute the two variants that
reject or accept every input. The last 15 witness the forms of the effects
that the contract tells apart: the direct waiter that wins against a
wait-set waiter that began first, and the wait-set waiter whose report keeps
the word; the word that coalesces without a waiter; a report with ready and
removed positions; the expiry in the order of the deadline table, and before
a signal; a completion of an old generation, one with `Revoked`, which
pauses, and one whose saved context `validate` refuses, which writes no
result; a drain of waiters in mixed order; and a drain of an endpoint whose
bound thread is not live, which gives none. Four of them hold the rules of
the wait sets that no vector reaches: the drain of an endpoint whose bound
thread waits on it (`drainEndpointOk`); an endpoint released before the
wait, which `sources` does not give and `wait_set_wait` reports removed
(`sourcesReleasedGivesNone`); a source whose capability is marked for
revocation, reported removed as well (`waitSetWaitMarkedRemoved`); and the
other notification with pending bits, which the report of a signal, of a
queued call, of both drains and of a revocation names beside its own
position, while the drain of that notification itself reports it removed and
not ready (`reportNamesOtherReady`).

Some witnesses of a success give the forms of its effect as well: a
completion with the values of a call, with the error of a refused delivery,
which gives the thread, and with `Cancelled`, which gives none
(`completeOk`); a drain that ends the direct wait of a thread with a wait set
and keeps its registrations (`drainOk`); the thread that a signal and a drain
give, by its reference when its slot is at generation 2 (`signalOk`,
`drainOk`); the endpoints of a wait set at each position that holds one, also
while the capability of one fails its lookup (`sourcesOk`); a wait through a
capability of generation 2, whose entry the record has (`waitOk`), and one on
a wait set registered through it, whose lookup finds it again; a wait on a
wait set with an endpoint alone (`waitSetWaitOk`); the first wait of the
deadline table, of each kind (`firstDeadlineOk`); and a revocation whose
subtree holds both entries of a call, which names the first, and one that
goes through no entry of a wait, which names none (`revokedOk`).

The inputs are a state of four threads A to D with their processes, two
notifications and an endpoint bound to A, and states that entries of this
component make from it; every caller is a thread with its own process, as
the dispatch of its system calls passes it. Some inputs change one of these
states into one that no sequence of entries makes but that the entries take:
a generation of $2^{64} - 1$, a saved context that `validate` refuses, a
capability marked for revocation, the source of a pending move, of
generation 2 or with SEND alone, a thread slot of generation 2, a released
notification or endpoint, a wait set with one endpoint at two positions, a
call whose two entries are copies of one capability, and the record of a
call with another kind.

The 2 theorems at the end of `Tokens.lean`, in
`Krepi.Spec.Waits.TokenWitnesses`, show that with the tokens of the
executing CPU each of the ten transactions is the entry itself, on every
state and input, and that without a token none is enabled on an input on
which it reads or writes a word or a queue.
The 2 at the end of `Align.lean`, in `Krepi.Spec.Waits.Align`, show the
registration of an endpoint by its bound thread through `State.addSource`,
and that another thread with RECEIVE is refused with `NotReceiver`, also
where `DuplicateSource` holds. They are registered with their modules. Every
witness is proved in its module, by `decide +kernel` or, for the tokens, by
their cases, and its expected values are literals worked out from the
contract.

## Design decisions

### Readings of the contract

Where the contract leaves a rule open, the specification takes the reading
below.

| Reading | Contract | Basis |
| --- | --- | --- |
| The entries by a thread take a `Party`, the reference of the running thread and of its process, which the composer passes. No definition reads the owner of a thread slot, which is the process that created the thread: a resolution reads only whether a slot is occupied and its generation, and a lookup the table that the party names | [Entry points](contract.md#entry-points); [Terms](contract.md#terms) | The dispatch of a system call names the running thread and its process; the [objects contract](../../objects-capabilities/objects/contract.md#object-kinds-and-pools) gives a thread slot its creator as owner |
| `wait_set_wait` looks the registrations of its caller up in the table of the caller's process, which is the table through which they were made. The specification takes this as a premise, the last part of `State.PartyRuns` | [Wait sets](contract.md#wait-sets) | "it looks up the capability of the registration again"; the requirements' [scope](requirements.md#scope): "A process has one thread" |
| The results of a call that returns at once are a value that the entry gives, and no write of its write set: the dispatch writes them. Those of a wait that blocked are written by its completion | [Check and execute](contract.md#check-and-execute); [Wait records](contract.md#wait-records), the result registers | The [results](../../runtime-sdk/dispatch/contract.md#results) of the dispatch contract |
| A result is a status with its values, and a report two lists of positions in ascending order; the numeric values of the statuses, the registers of the values and the encoding of the two sets belong to the ABI inventory. `WaitKind.form` gives the form of the registers, six for every wait, which `OneResult` states of each wait that begins | [Wait records](contract.md#wait-records), `form` | "two, `x0` and `x1`, or six, `x0` to `x5`, as the ABI inventory gives the operation" |
| Every wait writes the six result registers `x0` to `x5`, those that its outcome does not use 0, and leaves the other registers of the saved context. The form two of the record is that of no operation of release 0.1 | [Wait records](contract.md#wait-records), the result registers | "the result registers that the outcome does not use are 0"; the row of `abi-notification-2`, "its other result registers 0"; the [results](../../runtime-sdk/dispatch/contract.md#results) of the dispatch contract for a call that returns at once |
| When `validate` refuses the saved context, the completion writes no register, and what an earlier completion wrote stays; the wait ends and its thread is given as otherwise | [Wait records](contract.md#wait-records), the result registers | "the completer writes no register, and the completion still takes effect and makes the thread ready" |
| The end of a wait writes the kind, the pause, the links of the queues of this page and the registrations that it reports removed; the source, the entries, the generation, the deadline and the form keep their values, and so do the `queue` links of a wait of the IPC component, which that component writes | [Wait records](contract.md#wait-records), completion | "sets the kind to none"; "The IPC component, for a wait of the IPC component, takes the thread out of its own queues in the same transaction" |
| A success takes the values that the composer passes: for a sleep none, for a call or a receive the five values of the IPC component. No entry checks that they fit the kind of the wait | [Wait records](contract.md#wait-records), completion | The composers pass the results of their own operations |
| "No effect" and "gives no thread" are one result, none; whether the wait ended is read from the state after the call | [Wait records](contract.md#wait-records), the first only | "has no effect and no error: `complete` gives none"; "gives no thread" for `Revoked` and `Cancelled` |
| The place of a wait in the deadline table is after the last wait whose deadline is not later, one place whichever way a walk looks for it; the specification states the place and no walk | [Deadlines and sleep](contract.md#deadlines-and-sleep), the deadline table | "that place is one, whichever end of the table the walk starts from, and this page fixes no direction" |
| The expiry is a composition, `State.expire`, and no entry: the statements that name it hold of the part of this page, `complete`, also for the waits of the IPC component. It stops at a completion that fails, which the invariants exclude | [Deadlines and sleep](contract.md#deadlines-and-sleep), expiry first | "settles it as `Timeout`, or completes a sleep with `ok`, in a transaction of its own" |
| The premises of time, that the time does not decrease and stays below $2^{63}$, are not used: every entry is stated for every value of `now` | [Terms](contract.md#terms), time | "no entry checks them" |
| `sources` gives no endpoint that has been released, so the dispatch makes no `has_call` for it, and `wait_set_wait` reports the position as removed by its own lookup without reading an answer | [Wait sets](contract.md#wait-sets), wait | "it gives none at a position whose endpoint has been released, and the entry reads no answer there" |
| `drain` of an endpoint gives none for a bound thread that is not live; a reference of another pool is `WrongPool` | [Revocation and release](contract.md#revocation-and-release), release by the destruction of the owner | "a thread that is not live has no wait on the endpoint, so `drain` gives none for it" |
| A registration names the reference of its object, so an idle thread may hold one of a released notification beside one of a later notification of the same slot; `DuplicateSource` compares references, and the next `wait_set_wait` reports the released one as removed. So a thread that blocks on its wait set has its sources in different slots (`State.SourcesDistinct`) | [Wait sets](contract.md#wait-sets), add | "no other position registers the same object" |
| `check_source` asks for a notification when the slot that the handle names, as the caller sees it, is filled with a notification capability, whatever the generation of the handle, and for an endpoint otherwise. It is one lookup here, where an implementation may make two, whose result is the same | [Wait sets](contract.md#wait-sets), add | "for a notification with WAIT when the slot that the handle names holds a notification capability and otherwise for an endpoint with RECEIVE"; "`check_source` makes at most two lookups" |
| `deliver` checks that the thread waits in a call; whether the call is queued or delivered is in the reply record of the IPC component, which calls it for a queued one | [Wait records](contract.md#wait-records) | "which the reply record of the IPC component tells apart" |
| An entry lies in the subtree of a revocation when it is live and its path holds the reference of the target. `Revoked` reports the registered positions among those that its outcome names, in ascending order, and leaves the registrations of a thread that waits elsewhere | [Revocation and release](contract.md#revocation-and-release), the scan and the settlement | "An entry lies in the subtree when the entry reference of the target is among the references of its path" |
| The number of items of each write set, which the contract bounds, has no statement and no guard: the keys name the items, `WritesWithinKeys` states that nothing outside them changes, and that the largest write set of each entry stays within its count is a host test of the contract | [Check and execute](contract.md#check-and-execute); [Testing obligations](contract.md#testing-obligations) | "the largest write set of each entry [...] is reached and stays within its count" |
| With one CPU, the check of the revocation marks of a wait before its completion always passes, and is not modelled | [Revocation and release](contract.md#revocation-and-release), several CPUs | "With one CPU the check always passes" |
| The feature document `krepi.kernel.waits` covers the component, and the statements name it | [Requirements](requirements.md) | The key `features` of the page |

### Vector notation

The vector file holds the cases of
[legacy test vectors](contract.md#legacy-test-vectors): one line for each
step of a test and each value that its row asserts, with the output that it
asserts, in the order of the test. An input holds the whole test up to the
case, fields separated by single spaces:

| Field | Meaning |
| --- | --- |
| `fixture=` | A fixture of the builder, below |
| `do=` | The earlier steps of the test, `-` for none, joined by `;`, run in order, their outputs dropped |
| `call=` | The step of the case |

| Fixture | State |
| --- | --- |
| `waits` | The threads T0 to T3 in thread and process slots 1 to 4, each with 4 of the class interactive, with tables of 12 slots; for each T$i$ the notification N$i$ and the endpoint E$i$ in pool slot $i$, owned by its process, E$i$ bound to it; in its table `0@1` to N$i$ with SIGNAL and WAIT, `1@1` to E$i$ with RECEIVE, `3@1` to the next thread's endpoint, that of T0 after T3, with SEND and GRANT, and `2@1` derived from it with SEND and the badge 9 |
| `transfer` | The same, where T0 also holds `6@1` to the thread T2 with every right and `7@1` to E1 with SEND and the badge 17 |
| `budget` | The same objects for the threads T0 to T2, T0 in control with 20 and T1 and T2 in background with 10 and the ceiling control |
| `notification`, `object`, `execution`, `model` | One state: the threads T and U in slots 1 and 2, with the notifications N and N2 and the endpoint E, bound to U, all owned by the process of U; `0@1` of T to N with SIGNAL and WAIT and `1@1` to E with SEND; `0@1` of U to N2 with SIGNAL and WAIT, `1@1` to E with RECEIVE and `2@1` to N with every right |
| `dispatch` | The threads H and Q in slots 1 and 2, in interactive with 40 each under the caps 5/80/5, and the notification N, `0@1` of H with WAIT |
| `abi-notification` | The threads R and P in slots 1 and 2 and the notification N; `0@1` of R to N with WAIT and `1@1` to R with every right; `2@1` of P to N with every right |
| `abi-waits` | The threads T0 to T2 in slots 1 to 3, the notification N and the endpoints E0 to E2 bound to them; `0@1` of T0 to N with WAIT, `2@1` to E1 with SEND and the badge 77, `1@1` to E0 with RECEIVE and `3@1` to E1 with SEND and GRANT; `1@1` of T1 to E1 with RECEIVE; `0@1` of T2 to N with every right |

The root's thread is in thread slot 0 of every fixture, and every saved
context holds 5 in each general register. A step is `<name>(<arguments>)`,
the arguments joined by `,`. A thread is a name of its fixture, which names
the thread that its slot holds, or a reference `<pool>:<slot>:<generation>`,
with the pool numbers 1 to 4 of the process, thread, endpoint and
notification pools; an object is a name or a reference; a handle is
`<slot>@<generation>`; a rights mask is decimal, and so is every number. The
steps, those by a thread at a time `<t>`, which they first make the current
thread:

| Step | Entry or composition |
| --- | --- |
| `wait(X,<handle>,<deadline>,<t>)`, `sleep(X,<deadline>,<t>)` | `wait`, `sleep` |
| `signal(X,<handle>,<bits>,<t>)`, `signal(kernel,<object>,<bits>,<t>)` | `signal` through a handle, and of the kernel through the reference |
| `add_source(X,<position>,<handle>)`, `wait_set_wait(X,<deadline>,<t>)` | The operations `wait_set_add` and `wait_set_wait` as the dispatch composes them |
| `complete(X,<generation>,<outcome>)`, `cancel(X)` | `complete`, with `timeout`, `peer-closed` or `bits:<n>`, and `cancel` |
| `call(X,<handle>,<w0>,<w1>,<deadline>,<t>)`, or with `,<handle>,<rights>,<mode>` for a transfer | `ipc::call`, the mode `copy` or `move` |
| `receive(X,<handle>,<deadline>,<t>)`, `reply(X,<handle>,<w0>,<w1>,<t>)` | `ipc::receive`, into the reply slot 4 and the transfer slot 5, and `ipc::reply` |
| `expire(<t>)` | The expiry at the start of the transition at `<t>` |
| `kill(X,<t>)` | The part of a kill in the wait of X, `cancel` or `ipc::settle` with `Cancelled`, and the end of its dispatch |
| `release(<object>,<t>)` | The drains and the release of a notification or an endpoint |
| `revoke(X,<handle>,<t>)` | One call of `revoke`, with the scan and the settlements of the pending transition or the ends of the pauses of a step |
| `reap(X,<t>)`, `respawn(X)` | The teardown of the table of X with the release of its slots, after the releases of the objects of its process; a new process and thread in them |
| `run(X,<t>)`, `stop(<t>)` | X the current thread from `<t>`; the end of the current dispatch |
| `install(X,<slot>,<object>,<rights>)`, `derive(X,<handle>,<rights>,<slot>,<badge>)`, `send(X,<handle>,<rights>,Y,<slot>)`, `lookup(X,<handle>,<object>,<rights>)` | The entries of the capabilities component, a copy for `send`, and the lookup for the kind of the object |
| `add_endpoint(X)`, `add_notification(X)` | A new object of the process of X |
| `set_generation(X,<n>)` | The wait generation of X, which a test sets |

The reads of a test: `result(X)`, the result that the last completion of a
wait of X wrote, and `received(X)`, the same of a receive; `registers(X)`,
all its result registers, and `register(X,<n>)`, one register of its saved
context; `record(X)`, the kind and the generation of its wait record;
`pause(X)`; `state(X)`, that of its call; `scheduled(X)`; `cpu(X)`,
`budget(X)`, `class(X)` and `source(X)` of its budget record; and
`word(<object>)` and `queues(<object>)`.

The output of a call that returns is `ok`; `ok bits=<n>` for a wait; an
outcome `timeout`, `peer-closed` or `revoked`;
`ok ready=<positions> removed=<positions>` for a wait set;
`ok reply=<handle> badge=<n> words=[<w0>, <w1>] transfer=<handle>` for a
receive, the handle 0 written `0`; or `err=<error>`; and `blocks` for a call
that blocks its thread. `complete`, `cancel` and `kill` give `settled` when
they end a wait or a pause and `none` otherwise; `expire` and `release` give
`settled=<threads>`, the threads whose waits they end in their order, `-`
for none; `revoke` gives `again` or `complete` with ` threads=<threads>`,
those that it settles or makes ready; `install`, `derive` and `send` give
`handle=<handle>`; `add_endpoint` and `add_notification`
`object=<reference>`; `lookup` `ok` or its error; and the other steps `ok`.
The reads give `ok words=[<w0>, <w1>]` for a call that its reply ended and
otherwise the forms above, `none` before a completion wrote one;
`x0=<result> x1=<n> ...`; `x<n>=<value>`; `kind=<kind> generation=<n>`, with
`none`, `notification`, `call`, `receive`, `wait-set` or `sleep`;
`pause=<process slot>:<slot>@<generation>` or `pause=none`; `none`, `queued`
or `delivered`; `running`, `ready` or `blocked`; `cpu=<n>`;
`spent=<n> remaining=<n>`; `class=<class>`; `source=<thread> depth=<n>` or
`source=none`; `word=<n>`; and `waiters=<threads> direct=<threads>`.

The three vectors of a property have other fields. With `deadline=` and
`events=`, the four events of one order joined by `,`, T waits on N at 1 and
the events follow at 2 to 5, each after the expiry at its time: `signal` of
8, `cancel` and `die`, both the kill of T, and `release` of N. The output is
the one outcome that is found after every event, with no wait of T pending
and no queue naming T, or `fails`. With `family=`, `notification` or `call`,
and `actions=`, every order of the actions is driven against an independent
model of one wait, written in the replay module from the contract, and after
each action the entries must show the outcome, the queues, the readiness,
the CPU time, the word and the loan of the model; an action that the model
refuses at its place in an order is passed over. The output is `holds`, with
the outcomes that occurred for `check=property+outcomes`, or `fails` with
the first order that fails.

An input whose fixture cannot be built, or that names an unknown step,
thread, object or handle, or a step of the other components that fails,
gives `malformed`, and a step after which the two parts of the joint state
disagree `misaligned`. The replay writes each output in this canonical form,
so that the driver compares it with the expected output as text.

Five readings of the rows. The destruction of a process is a kill of its
thread, the releases of the endpoints and then of the notifications that it
owns, and its reap, in the order of the
[destruction](../../objects-capabilities/lifecycle/contract.md#destruction).
A step that an earlier run of a vector has as a case is not repeated as a
case. The wait of `verification-waits-3` blocks before its signal, since a
signal before it would make it return at once. A lookup that a row calls
failed gives the error of the order of the
[lookup](../../objects-capabilities/capabilities/contract.md#lookup): the
handle 0 of `waits-lifecycle-7` is `StaleHandle`, and T1's handle in the
table of T2 `NoCapability`. And the `spent` 50 of `waits-budgets-5` leaves
`remaining` 0, since the ledger carries the excess as a debt.

### Vector disposition

Of the 93 vectors of [legacy test vectors](contract.md#legacy-test-vectors),
the vector file holds 61, in 733 cases, and names the 32 that do not apply
with their reasons; it also holds the part of this page of 3 vectors of the
[objects contract](../../objects-capabilities/objects/contract.md#legacy-test-vectors),
in 66 cases, which the count of 93 leaves out: 799 cases in all.

| Disposition | Vectors | Reason |
| --- | --- | --- |
| Replayed, 48 | `waits-admission-2`, `-3` and `-5`; `waits-budgets-1` to `-6`; `waits-lifecycle-1` to `-4`, `-6` and `-7`; `waits-reuse-1`; `waits-transfers-1`, `-3` and `-4`; `notifications-1` to `-4` and `-6` to `-12`; `notifications-cancellation-5` and `-7`; `notifications-quotas-2` and `-6`; `objects-wait-contract-1` to `-3`; `execution-waits-7`; `abi-notification-1`, `-2`, `-4`, `-7` and `-8`; `abi-notification-cancellation-6`; `abi-notification-quotas-2`; `abi-waits-5` and `-7`; `verification-waits-6` | Every case of an entry of this component or of the IPC component is a line |
| Replayed in part, 10 | `waits-admission-4`; `waits-execution-1`; `waits-transfers-5`; `execution-waits-1`, `-4` and `-5`; `abi-notification-cancellation-3`; `abi-waits-4`; `verification-waits-3` and `-5` | The parts of other components have no line: joins, of a later release (`waits-admission-4`, `abi-waits-4`, `verification-waits-5`); the run queues and a second `scheduler::enqueue`, the scheduler's (`waits-execution-1`, `execution-waits-1` and `-4`, `verification-waits-3`); the address space, its component's (`execution-waits-1` and `-5`); the version, the reserved word and the encoding of a mode, the dispatch component's (`waits-transfers-5`); and the prototype's query and cancellation, which do not exist (`abi-notification-cancellation-3`) |
| Replayed as a property, 3 | `notifications-cancellation-6`; `verification-waits-1` and `-2` | The 24 orders of four events, a line for each order with each of two deadlines, 48 cases; and the 40,320 orders of eight actions and the 5,040 of seven, one line for each of two families, 4 cases |
| Not applicable, 32 | `waits-admission-1`; `waits-lifecycle-5`; `waits-transfers-2`; `notifications-5`; `notifications-cancellation-1` to `-4`; `notifications-quotas-1`, `-3` to `-5`, `-7` and `-8`; `objects-wait-resources-1`; `execution-waits-2`, `-3` and `-6`; `execution-wait-capacity-1`; `abi-notification-3`, `-5` and `-6`; `abi-notification-cancellation-1`, `-2`, `-4` and `-5`; `abi-notification-quotas-1`; `abi-waits-1` to `-3` and `-6`; `verification-waits-4` | No registry of waits, no ceiling, class, admission or ticket of a wait and no query or cancellation through an identity exists; joins belong to a later release; references are not counted and hold back no reclamation; a notification has no closure; the version, the reserved words and the unused arguments are refused by the [dispatch component](../../runtime-sdk/dispatch/contract.md#vectors-of-other-pages) before any entry; and `verification-waits-4` tests the model of the property tests alone. The comments of the vector file give the reason of each |
| Of the objects contract, 3 | `objects-8`, its case of a wait; `objects-9`; `objects-12` | Their rules are on this page |

None of the 93 vectors reaches a wait set, which the prototype did not have;
of the objects contract, four cases of `objects-12` register a notification
and make one wait on it, refused with `GenerationExhausted`. The witnesses
and the tests of WAIT-R06, WAIT-R07, WAIT-R08, WAIT-R10 and WAIT-R11 cover
the entries of the wait sets, and those of the registration of an endpoint
through `ipc::check_receiver`. The comments of the vector file name the
source of each vector and its number of cases. The replay module checks one
case of each of the 61 vectors that are no properties and every case of the
three that are, in guards, which add about 30 s to its build on a Darwin
host; the whole file is replayed through the same `replay` by the driver of
`cargo xtask formal vectors`, which compares each answer with the result
that the host tests write
([host results](../../../formal-verification.md#host-results)).

## Contract correspondence

Each row of the [entry table](contract.md#entry-points) and the Lean
definitions that state its functions, below `Krepi.Spec.Waits`:

| Line | Entry | Lean |
| ---: | --- | --- |
| 115 | `waits::signal` | `State.signal` with `State.resolveSignal`, `State.addBits`, `State.endWait` and `State.reportOf` |
| 116 | `waits::wait` | `State.wait` with `State.blockWait` and `State.startWait` |
| 117 | `waits::sleep` | `State.sleep` with `State.startWait` |
| 118 | `waits::check_source`, `waits::wait_set_add` | `State.checkSource` with `State.sourceKind`; `State.waitSetAdd` |
| 119 | `waits::wait_set_remove` | `State.waitSetRemove` |
| 120 | `waits::sources`, `waits::wait_set_wait` | `State.sources`; `State.waitSetWait` with `State.checkSources`, `State.clearPositions` and `State.blockSources` |
| 121 | `waits::begin`, `waits::deliver` | `State.begin` with `State.startWait`; `State.deliver` |
| 122 | `waits::complete` | `State.complete` with `State.pending`, `State.resultsOf`, `State.removedOf` and `State.endWait` |
| 123 | `waits::first_deadline` | `State.firstDeadline` |
| 124 | `waits::source_ready`, `waits::drain` | `State.sourceReady` with `State.waitsOnEndpoint`; `State.drain` with `State.drained` and `State.endRemoved` |
| 125 | `waits::revoked`, `waits::unpause` | `State.revoked` with `State.waitEntries` and `State.inSubtree`; `State.unpause` |
| 126 | `waits::cancel` | `State.cancel` with `State.endWait` |

The rules of the contract and the definitions that state them:

| Contract | Lean |
| --- | --- |
| [Terms](contract.md#terms): wait record, kind, source, entries, generation, deadline, outcome, completion, pause, notification, registration, report, deadline table | `WaitRecord`, `WaitKind`, its fields, `passed`, `Outcome` and `Status`, `State.complete`, `Notification`, `Registration`, `Report`, `Queue` |
| [Wait records](contract.md#wait-records) | `WaitRecord`, `ThreadSlot`, `State.startWait`, `State.endWait`, `State.writeResults`; `State.KindsMatch`, `OneResult` |
| [Notifications](contract.md#notifications) | `Notification`, `State.signal`, `State.wait`; `State.DirectWaitsOnZero`, `BitsDeliveredOnce` |
| [Deadlines and sleep](contract.md#deadlines-and-sleep) | `passed`, `State.sleep`, `State.firstDeadline`, `State.placeOf`, `State.expire`; `State.DeadlinesLinked`, `ExpiryFirst`, `ExpiryOrdered` |
| [Wait sets](contract.md#wait-sets) | `Registration`, `State.checkSource`, `State.waitSetAdd`, `State.waitSetRemove`, `State.sources`, `State.waitSetWait`, `State.reportOf`, `State.addSource`; `State.RegistrationsLinked`, `State.SourcesDistinct` |
| [Single winner](contract.md#single-winner) | `State.winner`, `State.append`, `State.leaveQueues`, `State.sourceReady`; `State.WaiterQueuesLinked`, `State.DirectQueuesLinked`, `SingleWinner` |
| [Cancellation](contract.md#cancellation) | `State.cancel`; `PausesNamed` |
| [Revocation and release](contract.md#revocation-and-release) | `State.revoked`, `Revocation.outcome`, `State.unpause`, `State.drain`; `State.PausesSettled`, `PausesNamed`, `DrainInOrder` |
| [Errors](contract.md#errors) | `WaitsError` with `ofCapability` and `ofObject`; the order of each entry is that of its definition; the order witnesses; `OneResult` for the totality |
| [Check and execute](contract.md#check-and-execute) | Each entry checks every rule before it returns a state; `Key`, the key lists of the entries and `State.SameOutside`; `WritesWithinKeys` |
| [Work bounds](contract.md#work-bounds) | `WAIT_SET_SOURCES`, the fuel of the queues and of the expiry; `SingleWinner`, `ExpiryOrdered`, `DrainInOrder` |
| [Determinism](contract.md#determinism) | Every definition is a function of its arguments, the time and the answers of `ipc::has_call` among them; the order of the queues, of the expiry and of a drain |
| [State fields](contract.md#state-fields) | The transactions of `Tokens.lean` |

## Requirement correspondence

Each requirement, the definitions that state it, its registered statements,
its specification tests and its vectors. "The composition" is the proof of
object lifetimes, waits and sequential composition, which carries by release
0.2 what the last column names. The last row is the section of liveness,
time and performance of the requirements, which has no ID.

| Requirement | Stated by | Registered statements | Specification tests | Vectors | Not stated by the specification |
| --- | --- | --- | --- | --- | --- |
| [WAIT-R01](requirements.md#wait-r01) | `State.complete`, `State.endWait`, `State.writeResults` | `OneResult`, `WritesWithinKeys`; the statements of `complete` | `CompletionsAccepted`, `CompletionsRejected` | `waits-execution-1`, `waits-lifecycle-1`, `waits-reuse-1`, `notifications-2`, `objects-wait-contract-1` and `-2`, `execution-waits-1` and `-7`, `verification-waits-3` and `-6`, `objects-8` and `-9` | That a wait begins only by a call of the thread while it runs, and that the thread that a completion gives is then made ready: the dispatch and the scheduler, the composition |
| [WAIT-R02](requirements.md#wait-r02) | `State.startWait`, the check of the generation in `wait`, `sleep`, `wait_set_wait` and `begin` | `OneResult` | `GenerationsAccepted`, `GenerationsRejected` | `waits-admission-5`, `notifications-12`, `notifications-cancellation-7`, `objects-12` | - |
| [WAIT-R03](requirements.md#wait-r03) | `State.signal`, `State.wait` | `BitsDeliveredOnce` | `SignalsAccepted`, `SignalsRejected` | `notifications-1`, `-3` and `-11`, `notifications-quotas-2`, `waits-lifecycle-3`, `abi-notification-2`, `-4` and `-8`, `abi-notification-quotas-2`, `abi-waits-5` and `-7` | - |
| [WAIT-R04](requirements.md#wait-r04) | `passed`, `State.expire`, `State.placeOf` | `ExpiryFirst`, `ExpiryOrdered`; `State.DeadlinesLinked` and its statements | `DeadlinesAccepted`, `DeadlinesRejected` | `notifications-4`, `-8` and `-10`, `notifications-cancellation-5`, `waits-lifecycle-2`, `waits-budgets-6`, `abi-notification-7`, `abi-notification-cancellation-6`, `abi-waits-4`, `verification-waits-5` | That the dispatch makes the expiry before the operation of every transition, and ends the waits of the IPC component in it through `ipc::settle`: the composition |
| [WAIT-R05](requirements.md#wait-r05) | `State.sleep`, `Expiry.outcome` | `ExpiryFirst` | `SleepsAccepted`, `SleepsRejected` | `waits-lifecycle-1` | - |
| [WAIT-R06](requirements.md#wait-r06) | `State.checkSource`, `State.waitSetAdd`, `State.waitSetRemove`, `State.addSource` | `OneResult`; `State.RegistrationsLinked` and `State.SourcesDistinct` with their statements | `RegistrationsAccepted`, `RegistrationsRejected` | None of the 93: the prototype had no wait set; `objects-12` registers a notification | - |
| [WAIT-R07](requirements.md#wait-r07) | `State.sources`, `State.waitSetWait`, `State.reportOf` | `OneResult`, `BitsDeliveredOnce`, `SingleWinner`, `DrainInOrder`; the statements of `wait_set_wait`, `source_ready` and `drain` | `ReportsAccepted`, `ReportsRejected` | None of the 93, as above; `objects-12` makes one wait on a wait set, which is refused | That the dispatch passes the answers of `ipc::has_call` as they are, where the specification takes any: the composition |
| [WAIT-R08](requirements.md#wait-r08) | `State.signal`, `State.sourceReady`, `State.append` | `SingleWinner`; `State.WaiterQueuesLinked`, `State.DirectQueuesLinked` and `State.DirectWaitsOnZero` with their statements | `WinnersAccepted`, `WinnersRejected` | `notifications-7`, `notifications-cancellation-6`, `verification-waits-1` and `-2`, `objects-9` | That the IPC component calls `source_ready` whenever a call joins a queue: the composition |
| [WAIT-R09](requirements.md#wait-r09) | `State.cancel` | `PausesNamed`; the statements of `cancel` | `CancellationsAccepted`, `CancellationsRejected` | `waits-lifecycle-4`, `notifications-9`, `execution-waits-4` and `-5`, `waits-budgets-3` and `-4` | The kill, which composes `cancel` or `ipc::settle` with `scheduler::remove`, that the killed thread never runs again, and that no operation cancels the wait of another thread: the composition |
| [WAIT-R10](requirements.md#wait-r10) | `State.revoked`, `State.complete` with `Revoked`, `State.unpause` | `PausesNamed`; `State.PausesSettled` and its statements | `RevocationsAccepted`, `RevocationsRejected` | `waits-transfers-3` and `-4` | The scan of the thread pool in the pending transition, `unpause` for each capability that a step removes, at most four, and that no thread is paused once the revocation is complete: the composition |
| [WAIT-R11](requirements.md#wait-r11) | `State.drain` | `DrainInOrder` | `ReleasesAccepted`, `ReleasesRejected` | `notifications-6`, `notifications-quotas-6`, `execution-waits-1`, `abi-waits-7` | The release after the drains in one transition, that the next notification of the slot has another generation, by which its fields read as cleared, and that no thread waits on an object at its last capability: the composition |
| [WAIT-R12](requirements.md#wait-r12) | The argument `now` of every entry that depends on time | Holds by the types | `TimesAccepted`, `TimesRejected` | Every case passes its times | The reading of the counter on entry, the architecture crate's |
| [WAIT-R13](requirements.md#wait-r13) | Every entry, whose failure returns its error alone | `WritesWithinKeys` | `NoChangeAccepted`, `NoChangeRejected` | `waits-admission-3`, `notifications-10`, `objects-wait-contract-3`, `waits-transfers-5`, `abi-notification-1` | The discard of the buffer and the fault-injection points, those of the objects component's [write-set transactions](../../objects-capabilities/objects/contract.md#write-set-transactions) |
| [Liveness, time and performance](requirements.md#liveness-time-and-performance) | Every definition is total and no entry loops; the expiry and the drains are bounded | `ExpiryOrdered`, `DrainInOrder` | None | Every case returns | The time of an entry, and the timer that the scheduler arms for the earliest deadline |

### WAIT-R01

[WAIT-R01](requirements.md#wait-r01), one wait and one result, is
`State.complete`, which ends only a pending wait with its generation and
gives none otherwise, with the write of the result by `State.endWait`, the
one definition through which `complete`, `signal`, `source_ready`, `drain`
and `cancel` end a wait. A thread has one wait record, so one pending wait.
`OneResult` states that a completion gives its thread unless its outcome is
`Revoked` or `Cancelled`, that a later completion changes nothing and that
every other pending wait stays the same wait, and `WritesWithinKeys` that a
completion writes only its thread and the neighbours in its queues. That the
thread begins its wait while it runs is the premise `State.PartyRuns` for
the entries of this page, and that the thread that an entry gives is made
ready in the same transaction is the composer's
([not proved](proof.md#not-proved)).

### WAIT-R02

[WAIT-R02](requirements.md#wait-r02), wait generations, is
`State.startWait`, the only write of a generation, and the check of
`GenerationExhausted` in the four entries that begin a wait, after which the
generation $2^{64} - 1$ is the last. `OneResult` states that `wait`, `sleep`
and `wait_set_wait` begin a wait exactly when they block, that a wait that
begins has exactly the next generation of its thread and that no other step
changes it. So a call that returns at once begins no wait and takes no
generation.

### WAIT-R03

[WAIT-R03](requirements.md#wait-r03), signal and consumption, is
`State.signal` with both of its targets and `State.wait`.
`BitsDeliveredOnce` states that a bit stays in the word until one wait takes
the whole word.

### WAIT-R04

[WAIT-R04](requirements.md#wait-r04), deadlines and timeouts, is `passed`,
the order of the deadline table, which `State.placeOf` keeps, and the
composition `State.expire`. `ExpiryFirst` states that no wait whose deadline
has passed is pending after it, so that an event at the same time finds
none, and that no word changes; `ExpiryOrdered` states what `first_deadline`
gives, the order of the expiry and that of the table. A sleep whose time has
come ends with success. That the dispatch makes the expiry before each
operation, and ends a wait of the IPC component through `ipc::settle`, is the
composition
([not proved](proof.md#not-proved)).

### WAIT-R05

[WAIT-R05](requirements.md#wait-r05), sleep, is `State.sleep`, which returns
at once for a time not later than `now`, 0 among them, and `Expiry.outcome`,
with which the expiry ends a sleep with success. `ExpiryFirst` states both,
and that a sleep until a later time blocks.

### WAIT-R06

[WAIT-R06](requirements.md#wait-r06), registrations of a wait set, is
`State.checkSource`, `State.waitSetAdd` and `State.waitSetRemove`, and for
an endpoint the composition `State.addSource` with `ipc::check_receiver`.
`OneResult` states that `check_source` gives exactly the notifications that
the caller holds with WAIT and the endpoints that it holds with RECEIVE, for a
position within the limit; that an addition writes and a removal clears its
position alone, that a wait on the wait set that blocks keeps every
registration and one that returns at once clears those that it reports
removed, and that no other entry but a completion and a drain changes one; and
`OneResult` and `DrainInOrder` state that these two clear exactly the positions
that they report removed. So a registration keeps its source until it is removed
or reported removed. None of the 93 vectors registers a source: the
witnesses and the tests cover the refusals, that of the object that the
position itself registers among them, and both kinds at every position.

### WAIT-R07

[WAIT-R07](requirements.md#wait-r07), waiting on a wait set, is
`State.waitSetWait`, which looks every registration up again and returns at
once with a report that names a position, and `State.reportOf`, the report
of a completion. `OneResult` states that the call returns at once with
exactly the positions whose lookup fails removed, their registrations alone
cleared, and exactly the others with pending bits or a queued call ready,
and blocks when there is no such position; and that `sources` gives exactly
the registered endpoints that are live. The report of a completion is
exact in the same way, the position of its event with every other
notification source whose word is not 0 ready: `BitsDeliveredOnce` states it
of a signal, `SingleWinner` of `source_ready`, `DrainInOrder` of a drain and
`OneResult` of a completion with `Revoked`. `BitsDeliveredOnce` states that
a report consumes no bit. The answers of `ipc::has_call` are an argument,
quantified over every value.

### WAIT-R08

[WAIT-R08](requirements.md#wait-r08), the single winner, is the first of the
direct queue and otherwise the first of the waiter queue in `State.signal`,
and the bound thread alone in `State.sourceReady`. `SingleWinner` states it
with the order of both queues, and `State.DirectWaitsOnZero` that a direct
waiter never blocks while the word is not 0. The three vectors of a property
drive every order of the ends of one wait against an independent model.

### WAIT-R09

[WAIT-R09](requirements.md#wait-r09), cancellation, is `State.cancel`.
`PausesNamed` states that it leaves no pause and no wait of this page, and
`OneResult` that it writes no result; that it leaves the thread in no queue
follows from the statements that `cancel` keeps the three queues linked,
since a linked queue holds only threads that wait. The kill itself is the
lifecycle component's ([not proved](proof.md#not-proved)).

### WAIT-R10

[WAIT-R10](requirements.md#wait-r10), revocation, is `State.revoked`, the
completion with `Revoked` and `State.unpause`. `PausesNamed` states that
`revoked` names every wait that goes through the subtree, of whichever kind,
with exactly the positions of a wait set that lie in it, that the completion
of a wait that it names pauses its thread with the entry that it gives, and
that the pause ends only at that entry or with a kill.
The scan of the threads, the `unpause` for each capability that a step
removes and the end of every pause with the revocation are the composition
of the dispatch and the capabilities component
([not proved](proof.md#not-proved)).

### WAIT-R11

[WAIT-R11](requirements.md#wait-r11), release of a source, is `State.drain`.
`DrainInOrder` states that the drains of a notification end its waits in the
order of its waiter queue, which `SingleWinner` states to be the order in
which they began, until none is left, and that a drain of an endpoint ends
the wait of its bound thread exactly when that is live and waits on its wait
set with the endpoint registered. A wait set has the position of the object
reported removed and its registration alone cleared, and a direct waiter
keeps its registrations. The release itself, its order after the drains and
the premise that no thread waits on an object at its last capability are the
composition ([not proved](proof.md#not-proved)).

### WAIT-R12

[WAIT-R12](requirements.md#wait-r12), time as an argument, holds by the
types: every entry is a function of its arguments, and the time is one. The
premises of time are not used.

### WAIT-R13

[WAIT-R13](requirements.md#wait-r13), no change on failure, holds by the
type of every result; `WritesWithinKeys` states that a success changes only
its write set. The witnesses give each error of each entry and the order of
the checks.

## Dependencies

- Lean core and the specifications of other components. `Basic.lean` imports
  `Krepi.Spec.Capabilities.Basic`, and through it the objects modules
  `Basic`, `Capacities`, `Quota` and `Table`; `State.lean` imports
  `Basic.lean`, `Krepi.Spec.Capabilities.Lookup`, and through it the
  capabilities module `Table`, and `Krepi.Spec.Context.Validate`, and
  through it the context module `Basic`; `Record.lean` imports `State.lean`,
  `Notification.lean`, `Deadline.lean` and `WaitSet.lean` `Record.lean`,
  `Release.lean` `WaitSet.lean`, and `Tokens.lean` `Notification.lean`,
  `Deadline.lean` and `Release.lean`. `Witnesses.lean` imports `Tokens.lean`
  and `Krepi.Spec.Capabilities.Transfer`, for the copies and the pending
  move of its inputs. No module imports Mathlib, the Aeneas library or a
  generated module. A change of those specifications changes the meaning of
  the references, the lookups, the subtree of a revocation and the check of
  a saved context.
- The specification of the `ipc` component. `Align.lean` alone imports
  `Krepi.Spec.Ipc.State` and `Krepi.Spec.Ipc.Receive`, and through them the
  budget-ledger specification; the statements of the alignment import it,
  and the builder of the tests drives both specifications. That
  specification leaves the alignment of its wait records to this one
  ([dependencies](../ipc/specification.md#dependencies)): the
  [alignment statements](#alignment-statements) state it for the records,
  and the results, the readiness and the queue of an endpoint stay outside
  it.
- The composing operations. The dispatch calls the six operations with the
  premise `State.PartyRuns`, `ipc::check_receiver` before the registration
  of an endpoint and `ipc::has_call` before a wait on a wait set, makes the
  expiry at the start of every transition and the scan of a pending
  revocation, and writes the results of a call at once. The IPC component
  calls `begin`, `deliver`, `complete` and `source_ready`, writes the links
  of its queued calls and takes a call out of its queue before the
  completion. The lifecycle component calls `drain` before a release,
  `cancel` for a kill and `unpause` in a teardown, and the release of a slot
  ends its fields, which read as cleared for its next object; the creation
  component gives a new thread its saved context. The
  [lifecycle specification](../../objects-capabilities/lifecycle/specification.md)
  states the order of its calls and takes the invariants of this one as a
  premise. That its steps and those of the creation component keep them,
  and the sequential composition, are the proof of object lifetimes, waits
  and sequential composition, by release 0.2
  ([not proved](proof.md#not-proved)).
- The scheduler, which has no specification in this release: the readiness
  and the block of the threads that the entries give are its own.
- The objects component for the object table and the write sets in which the
  composers stage the items of these entries.
