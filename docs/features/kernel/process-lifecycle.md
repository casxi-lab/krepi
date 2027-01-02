---
id: krepi.kernel.process-lifecycle
title: Process lifecycle
status: partial
modules:
  - kernel/src/lifecycle.rs
  - kernel/src/lifecycle/destruction.rs
  - kernel/src/lifecycle/drains.rs
  - kernel/src/lifecycle/errors.rs
  - kernel/src/lifecycle/faults.rs
  - kernel/src/lifecycle/leaving.rs
  - kernel/src/lifecycle/memory.rs
  - kernel/src/lifecycle/observing.rs
  - kernel/src/lifecycle/reaping.rs
  - kernel/src/lifecycle/records.rs
  - kernel/src/lifecycle/table.rs
  - kernel/src/lifecycle/transaction.rs
tests:
  - kernel/src/lifecycle/states.rs
  - kernel/src/lifecycle/tests.rs
  - kernel/src/lifecycle/tests/bounds.rs
  - kernel/src/lifecycle/tests/children.rs
  - kernel/src/lifecycle/tests/faults.rs
  - kernel/src/lifecycle/tests/leaving.rs
  - kernel/src/lifecycle/tests/memory.rs
  - kernel/src/lifecycle/tests/notices.rs
  - kernel/src/lifecycle/tests/pauses.rs
  - kernel/src/lifecycle/tests/phases.rs
  - kernel/src/lifecycle/tests/reaping.rs
  - kernel/src/lifecycle/tests/refusals.rs
  - kernel/src/lifecycle/tests/world.rs
  - kernel/src/creation/tests/checks.rs
suites:
  - qemu-boot
theorems: none
related:
  - krepi.kernel.creation
  - krepi.kernel.dispatch
  - krepi.kernel.ipc
  - krepi.kernel.root
  - krepi.kernel.waits
---

# Process lifecycle

## Summary

The kernel records for each process whether it is alive, dying or dead, why it
ended, and which processes it created. This feature has the record, its start
with a new process, the question whether a process is alive, and the entries
that make a process dying by its exit, a fault or a kill, destroy it in steps,
reap it, query it and register a notification for its death. No system call and
no fault reaches these eight yet (planned), so every process stays alive and the
status is `partial`.

The records are kernel state in EL1, one for each process slot, in the
[kernel root](root.md).

## Interface

The feature has no operation of the ABI: `exit`, `kill`, `query`, `reap` and
`watch` have no number yet (planned). Ten entries of the module `lifecycle` of
the core crate `krepi-kernel`, all `pub(crate)`, are rows of the
[contract](../../domains/objects-capabilities/lifecycle/contract.md#entry-points):

- `lifecycle::init(records, process, owner)`: writes the record of a new
  process, whose owner is its creator or, for the root, the kernel. The commit
  of a child and the boot of the root call it.
- `lifecycle::is_alive(objects, records, process)`: whether a reference names a
  live process whose state is alive. `create_endpoint` and the dispatch call it.
- `lifecycle::exit(caller, code, now)`: ends the process of the caller. Above
  $2^{32} - 1$ the code is `InvalidExitCode`.
- `lifecycle::fault(process, record, now)`: ends the process of the current
  thread with the fault record, which `lifecycle::fault_record` makes of an
  exception. It has no error.
- `lifecycle::kill(caller, process, now)`: one execution of a kill: the end of
  an alive process, or one step of the destruction of a dying one.
- `lifecycle::destroy_step(target, now)` and `lifecycle::acknowledge(target)`:
  such a step by a reference, and what follows its executed plan.
- `lifecycle::reap(caller, process, now)`: the release of a dead process.
- `lifecycle::query(caller, process, selector)`: for the selector 0 the state,
  the exit reason, the exit code and the CPU time; for 1 the fault record.
- `lifecycle::watch(caller, process, notification, bits, now)`: registers the
  bits for the death of the process, or signals them at once after it.

No composer calls the last eight, which take the
[kernel root](root.md) and the records of the CPU. The
[contract](../../domains/objects-capabilities/lifecycle/contract.md#errors)
lists their errors.

`lifecycle::chain_end`, no entry, gives the commit the slot of the last child.
`lifecycle::end_pause`, none either, ends the pause of a thread at a capability
that a step of a revocation removes; the [dispatch](dispatch.md) calls it too.

## Semantics

- **A new process** is alive, without an exit reason, a registration for its
  death or a child. It becomes the last child of its creator, so the children
  are in the order of their creation, whatever their slots. The root is the
  child of none.
- **The write.** The commit of a child stages the at most three slots whose
  records change in its first write set, and `init` writes them after the
  write-back. So a commit that fails changes no record.
- **Alive.** `is_alive` gives false for a process that is dying or dead, a stale
  reference and a reference to an object of another kind. The record of a slot
  without a process reads as dead. The entry writes nothing.
- **Who asks.** `create_endpoint` refuses a thread whose process is not alive
  with `ProcessNotAlive`. An endpoint is served while its owner and the process
  of its bound thread are alive; a call or a receive on another one ends at once
  with `PEER_CLOSED`. No program meets either yet.
- **Leaving alive.** Exit, fault and kill end the wait of the thread, take it
  out of scheduling and make the process dying, in one transaction. The first
  cause decides: a later one changes nothing. For the root, all give the halt
  of the system and write nothing. What the process holds stays with it.
- **The kill** needs `CONTROL` on the process. Each call makes one step and is
  made again until the process is dead. The steps end the calls and waits on its
  endpoints and notifications and release these, close its capability table,
  return its address space and its frames, and then destroy its children. What a
  step plans is executed before the next. The progress is in the process, so any
  holder of `CONTROL` goes on with a kill.
- **The reap** needs `CONTROL`, and is of the owner (`NotOwner`) of a dead
  process (`InvalidState`), to which the limits and the holdings return.
- **The query** needs `OBSERVE` on the process and writes nothing.
- **The watch** needs `OBSERVE` on the process and `SIGNAL` on the notification.
  A process takes four registrations, the first place for its owner alone
  (`WatchCapacity`). A second watch with the same notification adds its bits. A
  registration lapses when its notification is released.
- **The death notification.** After that transaction each registration is
  signalled once, in the order of the places, in a transaction of its own.
- **Failure.** An error leaves every state as it was. An error that no contract
  allows, of `fault` or once a step has begun to write, is the step `Failed`,
  for the dispatch to halt the system (planned)
  ([rule](../../domains/objects-capabilities/lifecycle/contract.md#check-and-execute)).

## Examples

The root has created the process A and then the process B.

### ex1: A new process is alive and the last child of its creator

A and B are alive, the first child of the root is A and its last one B, and each
is the neighbour of the other, A before B.

### ex2: Only the reference of an alive process is alive

`is_alive` gives true for the reference of A. It gives false for the slot of A
with another generation, for the thread of A, for a free slot, and for A once
its record says dying or dead.

### ex3: A thread of a process that is not alive gets no endpoint

With the record of A set to dying, `create_endpoint` for the thread of A is
refused with `ProcessNotAlive`, a rejected input, and nothing changes.

### ex4: The first cause to arrive decides

A exits with 7, and a fault of A follows. A query gives dying, exited and 7, the
fault record is empty, and an observer of A was signalled once. In the other
order the query gives faulted, the code 0 and the record of the fault.

### ex5: An exit ends the current thread and keeps its code

A runs for 3 ticks and exits with 255. Its thread does not return, no thread is
current, and a query gives 255 and the 3 ticks. The code $2^{32}$ is refused with
`InvalidExitCode`, a rejected input, and A stays alive.

### ex6: A fault leaves its record

After a translation fault of a data access of A, the selector 1 gives the cause
1, the flags 3, the class bits `0x24` and the address. After a `BRK` it gives 8,
1, `0x3c` and no address.

### ex7: A death signals each registration once

Four notifications are registered for A. A fault of A signals each with its
bits, in the order of the places, and readies their waiters in that order. What
follows signals none of them again.

### ex8: A kill goes through its phases in steps

A has an object of each kind, capabilities, frames and a child. The first kill
makes it dying, and each later one makes one step, in the order of the phases,
until the last gives the result. One more gives it again and changes nothing.
Two callers in turn need the same steps.

### ex9: Children are destroyed first, in the order of their creation

A process T has created C, D and E, and C has created F and G; D has exited. A
kill of T ends C, F, G and E in this order and reaps F, G, C, D and E. D keeps
its exit and its code until then, and only the death of T gives the result.

### ex10: A reap returns the limits and the slots

While A is dying, a reap by its owner is refused with `InvalidState`, a rejected
input. Once A is dead, its owner gets back its five limits, one child process
and the holdings of its thread, both slots are free, and the handles to them are
stale.

## Design

The records are beside the object table, whose slots hold none of this state.
Their fields are private to the module and no record can be copied, so only the
module changes the state of a process. The empty record is 0 in every byte, so
the records take no room in the image file. The links keep the order of the
creations, in which the children are destroyed.

## References

The [requirements](../../domains/objects-capabilities/lifecycle/requirements.md)
of the component and the [porting record](../../porting/lifecycle.md).

## Implementation

`kernel/src/lifecycle.rs` has the record, the value types, `init`, `is_alive` and
`chain_end`, `end_pause`, and the eight other entries, whose bodies are below
`lifecycle/`: `leaving.rs` for `exit`, `fault` and `kill`, `observing.rs` for
`query` and `watch`, `reaping.rs` for `reap`, and `destruction.rs` for the
steps, with `drains.rs`, `table.rs` and `memory.rs` for those of the endpoints
and notifications, of the capability table and of the address space.
`records.rs` reads and writes a record, `faults.rs` makes the fault record,
`transaction.rs` ends a write set and signals, and `errors.rs` maps the errors of
the components below. `states.rs` sets and reads a record for the host tests.

## Verification

Host tests cover the record of a new process over a slot with other contents,
the chain of children, each answer of `is_alive` and the refusal of
`create_endpoint`; those of the [creation](creation.md) cover the slots that a
commit stages, and those of the [dispatch](dispatch.md) an endpoint that is not
served; these write the state dying or dead themselves. Those of the eight other
entries call them directly, for a thread in each of its states: the order of the
causes, the records, the places and signals of the registrations, the steps of a
destruction, the order of the children, what a reap returns, each error,
each fault-injection point and the items of each write set. On QEMU virt the cases
`creation` and `budget-schedule` create processes; no case has one that is not
alive. No board run covers the feature. The statements of the
[specification](../../domains/objects-capabilities/lifecycle/specification.md)
are proved; that the code refines it is not: the target `lifecycle` is planned.

## Limitations

- No process ends: a child gives nothing back, and a user fault of any process
  halts the system (planned). Only host tests reach the last eight entries.
- A dying process keeps what it holds until a holder of `CONTROL` kills it, and
  no destruction drains a device grant (planned).
- One CPU runs.
