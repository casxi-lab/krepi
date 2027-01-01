---
id: krepi.kernel.process-lifecycle
title: Process lifecycle
status: partial
modules:
  - kernel/src/lifecycle.rs
tests:
  - kernel/src/lifecycle/states.rs
  - kernel/src/lifecycle/tests.rs
  - kernel/src/creation/tests/checks.rs
suites:
  - qemu-boot
theorems: none
related:
  - krepi.kernel.creation
  - krepi.kernel.dispatch
  - krepi.kernel.ipc
  - krepi.kernel.root
---

# Process lifecycle

## Summary

The kernel records for each process whether it is alive, dying or dead, why it
ended, and which processes it created. This feature has the record, its start
with a new process, and the question whether a process is alive. No operation
and no fault ends a process yet (planned), so every process stays alive and the
status is `partial`.

The records are kernel state in EL1, one for each process slot, in the
[kernel root](root.md).

## Interface

The feature has no operation of the ABI: `exit`, `kill`, `query`, `reap` and
`watch` have no number yet (planned). Two entries of the module `lifecycle` of
the core crate `krepi-kernel`, both `pub(crate)`, are rows of the
[contract](../../domains/objects-capabilities/lifecycle/contract.md#entry-points):

- `lifecycle::init(records, process, owner)`: writes the record of a new
  process, whose owner is its creator or, for the root, the kernel. The commit
  of a child and the boot of the root call it.
- `lifecycle::is_alive(objects, records, process)`: whether a reference names a
  live process whose state is alive. `create_endpoint` and the dispatch call it.

`lifecycle::chain_end`, no entry, gives the commit the slot of the last child.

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

## Design

The records are beside the object table, whose slots hold none of this state.
Their fields are private to the module and no record can be copied, so only the
module changes the state of a process. The empty record is 0 in every byte, so
the records take no room in the image file. The links keep the order of the
creations, in which the children are to be destroyed (planned).

## References

The [requirements](../../domains/objects-capabilities/lifecycle/requirements.md)
of the component.

## Implementation

`kernel/src/lifecycle.rs` has the record, the two entries and `chain_end`;
`lifecycle/states.rs` beside it sets and reads a record for the host tests.

## Verification

Host tests cover the record of a new process over a slot with other contents,
the chain of children, each answer of `is_alive` and the refusal of
`create_endpoint`; those of the [creation](creation.md) cover the slots that a
commit stages, and those of the [dispatch](dispatch.md) an endpoint that is not
served. They write the state dying or dead themselves. On QEMU virt the cases
`creation` and `budget-schedule` create processes; no case has one that is not
alive. No board run covers the feature. The statements of the
[specification](../../domains/objects-capabilities/lifecycle/specification.md)
are proved; that the code refines it is not: the target `lifecycle` is planned.

## Limitations

- No process ends: a child gives nothing back, and a user fault of any process
  halts the system (planned). Only `init` writes the fields of a record for the
  exit reason, the fault, the observers and the progress of a destruction.
- One CPU runs.
