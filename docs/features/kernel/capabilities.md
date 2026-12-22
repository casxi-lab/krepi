---
id: krepi.kernel.capabilities
title: Capabilities
status: partial
modules:
  - kernel/src/capabilities.rs
  - kernel/src/capabilities/counts.rs
  - kernel/src/capabilities/entry.rs
  - kernel/src/capabilities/lookup.rs
  - kernel/src/capabilities/placing.rs
  - kernel/src/capabilities/reads.rs
  - kernel/src/capabilities/removal.rs
tests:
  - kernel/src/capabilities/tests.rs
  - kernel/src/capabilities/tests/close.rs
  - kernel/src/capabilities/tests/examples.rs
  - kernel/src/capabilities/tests/filling.rs
  - kernel/src/capabilities/tests/handles.rs
  - kernel/src/capabilities/tests/links.rs
  - kernel/src/capabilities/tests/results.rs
  - kernel/src/capabilities/tests/sources.rs
  - kernel/src/capabilities/tests/writes.rs
suites: none
theorems: none
related:
  - krepi.kernel.object-table
---

# Capabilities

## Summary

A process names a kernel object only through a capability: a slot of its
own capability table that holds the kind and the reference of the object, a
mask of rights and, for an endpoint, a badge. The process passes a handle,
the slot number with the generation of the slot, and the kernel looks it up
for the kind and the rights that the operation needs. This document covers
so far the module `capabilities` of the core: the tables, the lookup of a
handle, the installation of the first capability of an object, derivation
with fewer rights and a badge, copy, `close`, and the count of the
capabilities of each object, whose last one releases an endpoint or a
notification.

The tables are kernel state in EL1, one for each process slot, in storage
that the boot carves. The revocation of the descendants of a capability,
the reservation, commit and abort of a transfer and the teardown of the
table of a dying process are parts of the same component that do not exist
yet, and no operation of the ABI reaches the module, so the status is
`partial`. Creating objects, the messages that carry capabilities and the
lifetimes of processes belong to other components.

## Interface

The module `capabilities` of the core crate `krepi-kernel` has no ABI
operation yet. Its entries are rows of the component's
[contract](../../domains/objects-capabilities/capabilities/contract.md#entry-points):

- `Tables::new(capacities, entries)`: writes every entry of the carved
  storage empty and gives the tables, or `InvalidConfiguration` for storage
  of another size.
- `Tables::lookup(table, caller, handle, kind, rights)`: the entry reference
  of the capability with the reference of its object and its badge.
- `Tables::install(table, buffer, process, slot, kind, reference, rights,
  record)`: the capability to a live object without a source; `record` is
  the generation of a reply record for a reply and 0 otherwise.
- `Tables::derive(table, buffer, caller, source, rights, slot, badge)` and
  `Tables::copy(table, buffer, caller, source, slot)`: a child of the
  source in a slot of the caller's table. `install`, `derive` and `copy`
  give the handle of the new capability.
- `Tables::close(table, buffer, caller, handle)`: deletes a capability.
- `Tables::count(table, reference)`: the count of the capabilities of a live
  object.

The composer of a write set also calls `Tables::write_counts(table)` right
after the commit of its buffer, which writes the changed counts in place,
and `Tables::drop_counts()` when it discards the buffer.

`Tables`, `Tables::new` and the error type `CapabilityError` are `pub`, for
the boot wiring; every other item is `pub(crate)`. `table` is the object
table, which holds the entries of the capability tables, by `&` for every
entry and by `&mut` for `write_counts`; `buffer` is the write-set buffer of
the executing CPU, by `&mut`. A handle is a `Handle` of 64 bits, a lookup
takes its rights as `Rights`, and masks, slots, badges and records are `u64`
values that the entries check.
An entry returns one error of `CapabilityError`, whose names are those of
the
[errors](../../domains/objects-capabilities/capabilities/contract.md#errors)
of the contract.

## Semantics

- **Handles.** A handle is the slot number in its low 16 bits and the
  generation of the slot in its high 48 bits. A slot starts at generation 1
  for each process that occupies the process slot and gains one when its
  capability is deleted; a deletion at $2^{48} - 1$ retires the slot for
  that process. So 0 is never a handle, and a stale handle never names a
  capability again.
- **Lookup.** A lookup checks the range of the slot number, the presence of
  a usable capability, its generation, its kind, the liveness of its object,
  the rights, the revocation marks of the capability and its ancestors and
  a pending move, in this order, and gives the first error: `InvalidHandle`,
  `NoCapability`, `StaleHandle`, `WrongType`, `StaleReference`,
  `PermissionDenied`, `RevocationPending` or `TransferPending`. No entry
  sets a mark or a move yet.
- **Rights.** Each of the seven kinds defines up to five bits: a process
  OBSERVE, CONTROL, GRANT, REVOKE and CREATE; a thread the first four; an
  endpoint SEND, RECEIVE, GRANT and REVOKE; a notification SIGNAL, WAIT,
  GRANT and REVOKE; a reply REPLY; the device directory OBSERVE and ISSUE;
  a device grant MAP, INTERRUPT, GRANT and REVOKE. A mask of 0 or with a
  bit above bit 4 is `InvalidRights`.
- **Derivation.** `derive` and `copy` need GRANT on the source. `derive`
  gives rights that the source holds, and `copy` its rights; no operation
  adds a right. A badge is set once, by a derivation from an endpoint
  capability without one with SEND among the rights, and every child keeps
  it (`InvalidBadge` otherwise). The caller names the slot, which must be in
  the table, empty and not retired: `InvalidSlot`, `SlotOccupied` or
  `GenerationExhausted`.
- **Links.** A new capability records the references of its source and of
  the live ancestors of the source, at most `MAX_DEPTH` = 16
  (`DepthExceeded`), and joins the end of the chain of the children of its
  source, through every table.
- **Close.** `close` needs no right and no live object. It empties the slot,
  credits the process one capability slot, and puts the children of the
  capability in its place in the chain of its siblings, with their rights.
- **Counts.** A filled entry other than a reply counts for its object, and
  the last capability of an endpoint or a notification releases it and
  credits its owner, in the write set of the close.
- **Checks first.** Each entry makes all its checks before its first write.
  A refused call changes no copy and no count, though the buffer may hold
  keys that it staged; the write entries change only the copies of the
  write set, which the composer commits or discards.
- **Bounds of work.** A lookup reads at most 17 entries, `derive` and
  `copy` write 5 items, `install` 3 and `close` 10; nothing is allocated.

## Examples

Each example has a process with a table of 20 slots.

### ex1: A handle is a slot and its generation

The first capability in slot 2 has the handle `0x1_0002`, generation 1 and
slot 2. After its close, the next capability in slot 2 has the handle
`0x2_0002`.

### ex2: A derivation gives fewer rights and a badge

Slot 0 holds an endpoint with every right. `derive` with the rights SEND
and GRANT, the mask 5, and the badge 71 puts a send capability into slot 1,
and `copy` of that one puts another into slot 2. A lookup of the copy for an
endpoint with SEND gives the endpoint and the badge 71, and the endpoint has
the count 3.

### ex3: A right that the source lacks is refused

Slot 0 holds an endpoint with SEND and GRANT. `derive` with the mask 7,
which adds RECEIVE, is refused with `PermissionDenied`, and so is a lookup
of the capability with RECEIVE. This is a rejected input of the feature.

### ex4: Bad handles are refused

Slot 0 has been closed and holds its second capability, `0x2_0000`; the
other slots are empty. A lookup of `0x1_0005`, an empty slot, gives
`NoCapability`; of `0x1_0014`, slot 20, `InvalidHandle`; of the earlier
handle `0x1_0000`, and of 0, `StaleHandle`.

### ex5: The descendants of a closed capability stay

Slot 0 holds a thread with every right, slot 1 a capability with OBSERVE and
GRANT derived from it, and slot 2 one with OBSERVE derived from slot 1.
After the close of slot 1, a lookup of slot 2 with OBSERVE still gives the
thread, slot 2 is the first child of slot 0, and the thread has the count 2.

### ex6: The last capability releases its endpoint

Slot 0 holds an endpoint with every right and slot 1 a capability with SEND
derived from it. After the close of slot 0 the endpoint has the count 1.
The close of slot 1 releases the endpoint: its count and an installation of
its reference then give `StaleReference`.

## Design

- **Generations in the slot.** Each slot of each table counts its own
  generations, for one process, so the value of a handle depends only on
  the history of the caller's table and tells it nothing about others.
- **Links in the entries.** The children of a capability form a chain
  through all tables, and each entry holds the references of its ancestors.
  A close leaves them as they are: the reference of a closed entry goes
  stale, so the nearest live ancestor of each descendant follows without a
  write to it, and a close writes a bounded number of items. The
  capability derivation tree of seL4 is the model of these links
  ([references](#references)).
- **Words in the object table.** The object table holds the storage of the
  entries, 736 bytes each, as words, and the write-set buffer their copies.
  The module `capabilities` alone gives the words a meaning; it refers to
  the module `objects` and to no other module of the core.
- **Counts beside the write set.** The buffer copies no count, so `Tables`
  keeps the counts that a write set changes until the composer writes them
  in place after the commit, where nothing can fail, or drops them.
- **Several CPUs.** The entries and counts are shared under the tokens of
  the processes and pools that the
  [state fields](../../domains/objects-capabilities/capabilities/contract.md#state-fields)
  name; with one CPU the executing CPU holds every token.
- **Provable shapes.** The module follows the provable Rust subset in the
  code shapes of its
  [proof path](../../domains/objects-capabilities/capabilities/proof.md#code-shapes):
  an entry that takes the object table holds no branch, a function without
  the table makes the checks and gives a plan, and the walks over the
  references of ancestors are index loops of 16 turns.

## References

- G. Klein, J. Andronick, K. Elphinstone, T. Murray, T. Sewell, R. Kolanski,
  G. Heiser, "Comprehensive Formal Verification of an OS Microkernel", ACM
  Transactions on Computer Systems 32(1), 2014,
  <https://trustworthy.systems/publications/nicta_full_text/7371.pdf>: the
  capability derivation tree.
- The [requirements](../../domains/objects-capabilities/capabilities/requirements.md)
  and the
  [contract](../../domains/objects-capabilities/capabilities/contract.md) of
  the component, with the prototype rules that they take.

## Implementation

- `kernel/src/capabilities.rs`: the types `Handle`, `EntryRef`, `Rights`,
  `Entry`, `Found`, `Tables` and `CapabilityError`, the constants, and the
  entries, each of which reads its facts, gets its plan from a submodule,
  stages the keys and lets a submodule write the copies.
- `kernel/src/capabilities/entry.rs`: the words of an entry, read and
  written as its fields.
- `kernel/src/capabilities/reads.rs`: the entry of a slot as its process
  sees it, the live ancestors and the object slots, from the table or
  through the copies.
- `kernel/src/capabilities/lookup.rs`: the format of a handle and the checks
  of a lookup, of the source of a derivation and of a close.
- `kernel/src/capabilities/placing.rs`: the checks, the plan and the writes
  of `install`, `derive` and `copy`.
- `kernel/src/capabilities/removal.rs`: the plan and the writes of the
  deletion of an entry, with the release at the last capability.
- `kernel/src/capabilities/counts.rs`: the changed counts of a write set,
  their write and the query.

## Verification

- **Host.** The tests of the module run in the `test` and `test-release`
  steps of `cargo xtask check`: the format of a handle, slots that retire at
  the largest generation and a process slot that a later process occupies;
  the order of the checks of a lookup for every set of its broken checks,
  and that of `install`, `derive`, `copy` and `close`; the 32 masks of each
  kind; badges; a chain of 16 derivations, a further one refused, and the
  chain extended after a close in its middle; `close` with every
  combination of siblings, children and ancestor over three tables, and
  the release at the last capability; each error, a charge beyond the limit
  and a fault at the fault-injection point of the commit, which change
  nothing; the items that each entry stages; the examples above; and the 12
  frozen
  [vectors](../../domains/objects-capabilities/capabilities/contract.md#legacy-test-vectors)
  whose calls are entries of the module, 91 cases, whose outputs the results
  test writes to `objects-capabilities/capabilities.results`. The contract
  names no replay of the specification yet, so no comparison of those
  results runs. A property test with fixed seeds drives sequences of
  installations, derivations, copies and closes over three tables, with
  injected faults, and compares every entry, count and quota record after
  each write set with an independent model of the derivation trees; it
  samples sequences and does not prove the rules for all of them. A test
  that reads the sources holds that no module of the core but `objects` and
  `capabilities` names the words of an entry or the functions that replace
  a copy or a count. The tests establish the rules on tables in host
  memory.
- **Compile-time guards.** The `subset` step of `cargo xtask check` builds
  three compile-fail cases below `kernel/compile-fail/`: a struct literal of
  `Tables` and one of `Entry` outside the module, which their private
  fields refuse, and a derive of `Clone` on `Tables`, which the guard of
  the module refuses.
- **Proofs.** The planned target `capabilities` of
  `verification/targets.json` names twelve functions as its roots, five of
  which do not exist, so a run that names it fails. No theorem covers the
  code: the refinement proof of the target is an open obligation of the
  module.
- **QEMU and board.** None: no board builds the capability tables.

## Limitations

- Revocation, the reservation, commit and abort of a transfer, and the
  teardown of a table are not implemented, so no entry gives a capability
  to another process or withdraws one from it.
- No module of the core composes the entries: the creation, IPC, lifecycle
  and dispatch components are not implemented, and no board calls
  `Tables::new`.
- One CPU: the order in which several CPUs take the tokens of tables is not
  covered.
