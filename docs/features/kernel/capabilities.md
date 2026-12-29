---
id: krepi.kernel.capabilities
title: Capabilities
status: implemented
modules:
  - kernel/src/capabilities.rs
  - kernel/src/capabilities/counts.rs
  - kernel/src/capabilities/entry.rs
  - kernel/src/capabilities/lookup.rs
  - kernel/src/capabilities/placing.rs
  - kernel/src/capabilities/reads.rs
  - kernel/src/capabilities/removal.rs
  - kernel/src/capabilities/revocation.rs
  - kernel/src/capabilities/transfer.rs
  - kernel/src/capabilities_rig.rs
operations:
  - copy
  - derive
  - close
  - revoke
tests:
  - kernel/src/capabilities/tests.rs
  - kernel/src/capabilities/tests/close.rs
  - kernel/src/capabilities/tests/examples.rs
  - kernel/src/capabilities/tests/filling.rs
  - kernel/src/capabilities/tests/handles.rs
  - kernel/src/capabilities/tests/links.rs
  - kernel/src/capabilities/tests/results.rs
  - kernel/src/capabilities/tests/revocation.rs
  - kernel/src/capabilities/tests/sources.rs
  - kernel/src/capabilities/tests/teardown.rs
  - kernel/src/capabilities/tests/transfer.rs
  - kernel/src/capabilities/tests/writes.rs
  - kernel/src/capabilities_rig/tests.rs
suites:
  - qemu-boot
theorems:
  - Krepi.Proofs.Capabilities.Refinement.Tables.tablesNew
  - Krepi.Proofs.Capabilities.Refinement.Tables.tablesLookup
  - Krepi.Proofs.Capabilities.Refinement.Derivation.tablesDerive
  - Krepi.Proofs.Capabilities.Refinement.Derivation.tablesCopy
  - Krepi.Proofs.Capabilities.Refinement.Deletion.tablesClose
  - Krepi.Proofs.Capabilities.Refinement.Deletion.tablesRevoke
  - Krepi.Proofs.Capabilities.Refinement.Derivation.tablesInstall
  - Krepi.Proofs.Capabilities.Refinement.Transfer.tablesReserve
  - Krepi.Proofs.Capabilities.Refinement.Transfer.tablesCommit
  - Krepi.Proofs.Capabilities.Refinement.Transfer.tablesAbort
  - Krepi.Proofs.Capabilities.Refinement.Deletion.tablesTeardownStep
  - Krepi.Proofs.Capabilities.Refinement.Tables.tablesCount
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
the module `capabilities` of the core: the tables, the lookup of a
handle, the installation of the first capability of an object, derivation
with fewer rights and a badge, copy, `close`, the revocation of everything
derived from a capability, the reservation, commit and abort of a transfer
to another process, the teardown of the table of a dying process, and the
count of the capabilities of each object, whose last one releases an
endpoint or a notification.

The tables are kernel state in EL1, one for each process slot, in storage
that the boot carves; the default images of QEMU virt and of the Raspberry
Pi 5 build them, empty, at boot. The operations `copy`, `derive`, `close` and
`revoke` reach the module through the [dispatch](dispatch.md). The boot of the
root ([kernel root](root.md)) installs the root's two
capabilities, and the test composition `capabilities_rig` of the core composes
the entries for three test images of QEMU virt, of which one derives and revokes
capabilities at EL1. So the status is `implemented`; the composition in the
creation of objects, in messages and in the end of a process belongs to the
features of the modules that do these.

## Interface

The module `capabilities` of the core crate `krepi-kernel` serves the four
operations `copy`, `derive`, `close` and `revoke` of the ABI, which the
[dispatch](dispatch.md) decodes. Its entries are rows of the component's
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
- `Tables::revoke(table, buffer, caller, handle)`: one call of the
  revocation of the descendants of the capability. It gives `RevokeResult`:
  `Again` until the revocation is over, and then `Complete`.
- `Tables::reserve(table, buffer, sender, source, rights, mode, receiver,
  slot)`: a reserved child of the source in a slot of the table of the
  receiver, for a transfer of the `TransferMode` `Copy` or `Move`. It gives
  the entry reference of the reservation, never a handle.
- `Tables::check_source`, `Tables::check_depth` and `Tables::check_slot`:
  the checks of `reserve` on its source, on the length of the new path and
  on the target slot, each without a write.
- `Tables::commit(table, buffer, reservation)`: makes the reservation usable
  and gives the receiver's handle of it; for a move it deletes the source.
- `Tables::abort(table, buffer, reservation)`: deletes the reservation. It
  gives `AbortResult`: `Aborted`, or `Gone` when the reservation no longer
  exists.
- `Tables::teardown_step(table, buffer, process, next)`: one step of the
  closing of the table of a process that is destroyed, from the slot
  `next`. It gives `TeardownResult`: `Next` with the slot of the next step,
  or `Complete`.
- `Tables::count(table, reference)`: the count of the capabilities of a live
  object.
- `Tables::in_subtree(table, target, entry)`: whether the capability of an
  entry reference is live and descends from that of `target`. With it the
  module [`waits`](waits.md#semantics) finds the waits that a revocation of
  `target` ends.

The composer of a write set also calls `Tables::write_counts(table)` right
after the commit of its buffer, which writes the changed counts in place,
and `Tables::drop_counts()` when it discards the buffer.

`Tables`, `Tables::new` and the error type `CapabilityError` are `pub`, for
the boot wiring; every other item is `pub(crate)`. `table` is the object
table, which holds the entries of the capability tables, by `&` for every
entry and by `&mut` for `write_counts`; `buffer` is the write-set buffer of
the executing CPU, by `&mut`. A handle is a `Handle` of 64 bits, a lookup
takes its rights as `Rights`, a reservation is named by its `EntryRef`, and
masks, slots, badges, records and the progress of a teardown are `u64`
values that the entries check.
An entry returns one error of `CapabilityError`, whose names are those of
the
[errors](../../domains/objects-capabilities/capabilities/contract.md#errors)
of the contract.

The module `capabilities_rig` of the core is a test composition, which no
production code calls. For the test image `object-table` of QEMU virt it has
`root`, a process with the capability to itself in slot 0 of its table;
`lookup`; `derive`, with every right of a process; `close`; and `revoke`,
one call of a revocation. Each that writes ends with the write-back or the
discard of its write set. For the test images `root-boot` and `dispatch` it has
`lookup_root`, which looks up the root's two capabilities, `0@1` and `1@1`, on
the kernel root, each with every right of its kind. Its value types are
`Buffers`, the write-set buffer and the audit counters of the CPU, and
`Process`; handles and slots are `u64` values.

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
  `PermissionDenied`, `RevocationPending` or `TransferPending`.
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
- **Revocation.** `revoke` needs REVOKE and withdraws every descendant of
  the capability, in every table, and not the capability itself. A
  capability without a child is `Complete` at once. Otherwise the first call
  sets the mark of the capability, the pending transition, and gives
  `Again`: from then on every use of a descendant, and every use of the
  capability but a further `revoke`, fails with `RevocationPending`. Each
  further call deletes at most `REVOKE_BATCH` = 4 descendants, children
  before parents and siblings in the order of their derivation, and the one
  that leaves none clears the mark and gives `Complete`. The mark and the
  descendants that remain are the whole progress, so any later call goes on.
- **Transfer.** `reserve` checks the source as `derive` does, without a
  badge, and fills a slot of the receiver with a reserved child that no
  lookup reaches, charged to the receiver. A move also hides its source
  (`TransferPending`). A commit makes the child usable; that of a move
  deletes the source, whose place the child takes. An abort deletes the
  child and makes the source of a move usable again. A commit is refused
  with `TransferGone` once the reservation, or the source of its move, is
  gone, and with `RevocationPending` below a pending revocation; an abort is
  never refused. A revocation removes a reservation as any descendant. No
  call restores a source that has been deleted.
- **Teardown.** A step takes the next 4 slots of the table, deletes their
  capabilities as `close` does, without its refusals, and their
  reservations as an abort does, and leaves the capabilities derived from
  them in other tables. When one of the slots holds the target of a pending
  revocation, the step is one of that revocation instead, and the next step
  takes the same slots. A slot beyond the table is `InvalidSlot`.
- **Counts.** A filled entry other than a reply counts for its object, and
  the last capability of an endpoint or a notification releases it and
  credits its owner, in the write set that deletes the capability.
- **Checks first.** Each entry makes all its checks before its first write.
  A refused call changes no copy and no count, though the buffer may hold
  a key that it staged; the write entries change only the copies of the
  write set, which the composer commits or discards. A later error can
  leave the first deletions of a step on the copies, so the composer
  discards the write set after any error.
- **Bounds of work.** A lookup reads at most 17 entries. `derive`, `copy`
  and `reserve` write at most 5 items, `install` 3, `close` 10, `commit` 9,
  `abort` 8, a step of a revocation 32 and one of a teardown 37; nothing is
  allocated.

## Examples

Each example has a process with a table of 20 slots; those of a transfer and
ex11 have a second one.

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

### ex7: A revocation withdraws the descendants in steps

Slot 0 holds a thread with every right, and slots 1 to 6 a chain, each
capability derived from the one before it. The first `revoke` of slot 0
gives `Again` and deletes nothing: a lookup of slot 6 and a derivation from
slot 0 are refused with `RevocationPending`. The second deletes slots 6, 5,
4 and 3 and gives `Again`, and the third deletes slots 2 and 1 and gives
`Complete`. Slot 0 is then usable, a derivation from it succeeds, and before
that derivation the thread has the count 1.

### ex8: A moved capability is reserved, then received

Slot 0 of the first process holds an endpoint with SEND and GRANT. `reserve`
puts a move of it, with the right SEND, into slot 3 of the second process.
Until the commit a lookup of slot 0 gives `TransferPending`, and a lookup of
`0x1_0003` by the second process `NoCapability`. The commit gives the handle
`0x1_0003`, which then names the endpoint; slot 0 of the first process is
empty, and the endpoint has the count 1.

### ex9: An aborted move gives the capability back

Slot 0 of the first process holds a thread with every right, reserved as a
move for slot 3 of the second. An abort gives `Aborted`, and slot 0 is
usable again with every right. A second abort of the same reservation gives
`Gone`, and its commit is refused with `TransferGone`.

### ex10: A revocation ends a pending transfer

A copy of a thread capability is reserved for the second process. The first
`revoke` of the source gives `Again`, and a commit of the reservation is
refused with `RevocationPending`. The second deletes the reservation and
gives `Complete`; an abort then gives `Gone`.

### ex11: A teardown closes a table in steps

Slot 0 of a process holds a thread with every right, from which the second
process received a capability with OBSERVE. Steps of `teardown_step` from
slot 0 give `Next` with 4, 8, 12 and 16, and the fifth gives `Complete`. The
table of the process is then empty, and the second process still looks up
the thread, which has the count 1.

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
- **Two phases.** The mark of the target makes a revocation effective in one
  transaction, since a lookup reads the marks of the ancestors of its
  capability, while the deletions proceed in steps of bounded work. A step
  finds each entry that it deletes by the first children below the target,
  so no cursor is kept that a close or a teardown between two steps could
  make stale.
- **Reservations as entries.** A capability on its way is a child of its
  source in the slot of its receiver, so a revocation, a close and a
  teardown treat it as any other descendant.
- **One deletion.** `close`, a step of a revocation or of a teardown, an
  abort and the commit of a move delete an entry through one function, so
  the release at the last capability has one place.
- **Words in the object table.** The object table holds the storage of the
  entries, 736 bytes each, as words, and the write-set buffer their copies.
  The module `capabilities` alone gives the words a meaning; it refers to
  the module `objects` and to no other module of the core.
- **Counts beside the write set.** The buffer copies no count, so `Tables`
  keeps the counts that a write set changes until the composer writes them
  in place after the commit, where nothing can fail, or drops them.
- **A test composition.** `capabilities_rig` stands in for the composers of
  the core for calls of test images at EL1. Its `root` occupies a process slot
  and installs one capability in one write set; it is not the boot of the root
  of the creation contract, which among other steps makes the root's thread and
  writes its starting limits. The module goes once these images make their calls
  through `creation` and `dispatch` (planned).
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
  `Entry`, `Found`, `TransferMode`, `RevokeResult`, `AbortResult`,
  `TeardownResult`, `Tables` and `CapabilityError`, the constants, and the
  entries, each of which reads its facts, gets its plan from a submodule,
  stages the keys and lets a submodule write the copies.
- `kernel/src/capabilities/entry.rs`: the words of an entry, read and
  written as its fields.
- `kernel/src/capabilities/reads.rs`: the entry of a slot as its process
  sees it, the live ancestors and the object slots, from the table or
  through the copies; and whether an entry is in the subtree of a target.
- `kernel/src/capabilities/lookup.rs`: the format of a handle and the checks
  of a lookup, of the source of a derivation, of a close and of a
  revocation.
- `kernel/src/capabilities/placing.rs`: the checks, the plan and the writes
  of `install`, `derive`, `copy` and `reserve`.
- `kernel/src/capabilities/removal.rs`: the plan and the writes of the
  deletion of an entry, with the release at the last capability.
- `kernel/src/capabilities/revocation.rs`: the plan of a call of `revoke`
  and of a step of a teardown, with every entry that the step deletes.
- `kernel/src/capabilities/transfer.rs`: the checks of `commit`, what an
  `abort` deletes, and the state of a reservation.
- `kernel/src/capabilities/counts.rs`: the changed counts of a write set,
  their write and the query.
- `kernel/src/capabilities_rig.rs`: the test composition, `Buffers` and
  `Process`, and `root`, `lookup`, `derive`, `close`, `revoke` and
  `lookup_root`.
- The board crates: `image::object_storage` in the `main.rs` of each forms
  the slice of the entries on the pages that the boot wiring of the object
  table carves, and `kernel_main` calls `Tables::new` on it before it hands
  it to the object table. An error stops the boot with
  `capabilities: InvalidConfiguration`.

## Verification

- **Host.** The tests of the module run in the `test` and `test-release`
  steps of `cargo xtask check`, on tables in host memory: the format of a
  handle, slots that retire at the largest generation and a process slot
  that a later process occupies; the order of the checks of a lookup for
  every set of its broken checks, and that of each write entry; the 32 masks
  of each kind; badges; a chain of 16 derivations, a further one refused,
  and the chain extended after a close in its middle; `close` with every
  combination of siblings, children and ancestor over three tables, and the
  release at the last capability; the steps of a revocation in post-order
  over two tables, which goes on after refused calls, a fault or a restart
  between two steps, and one revocation inside another; the entries in the
  subtree of a target, also after one between them is gone; copies and moves,
  committed and aborted, after the close, the revocation or the teardown of
  either side; the teardown of a table with descendants in another and with
  targets of pending revocations; each error, a charge beyond the limit and
  a fault at the fault-injection point of the commit, which change nothing;
  the items that each entry stages, at their largest number; and the
  examples above. The tests of `capabilities_rig` make processes until the
  ordinary range of the pool is full, revoke a chain of ten call by call,
  see each refused call leave its write set empty, and see each fixed handle
  of the root refused when its capability lacks one right.
- **Vectors.** `kernel/src/capabilities/tests/results.rs` answers the 39
  frozen
  [vectors](../../domains/objects-capabilities/capabilities/contract.md#legacy-test-vectors)
  whose rules are those of the module, in 389 cases, checks each output and
  writes them to `objects-capabilities/capabilities.results`, which
  `cargo xtask formal vectors` compares line by line with the answers of the
  [specification](../../domains/objects-capabilities/capabilities/specification.md).
- **Property test.** With fixed seeds, sequences of installations,
  derivations, copies, closes, transfers and steps of revocations and of
  teardowns run over three tables, with injected faults, and every entry,
  count and quota record is compared after each write set with an
  independent model of the derivation trees. The test samples sequences and
  does not prove the rules for all of them.
- **Sources.** A test that reads the sources holds that no module of the
  core but `objects` and `capabilities` names the words of an entry or the
  functions that replace a copy or a count.
- **Compile-time guards.** The `subset` step of `cargo xtask check` builds
  three compile-fail cases below `kernel/compile-fail/`: a struct literal of
  `Tables` and one of `Entry` outside the module, which their private
  fields refuse, and a derive of `Clone` on `Tables`, which the guard of
  the module refuses.
- **Proofs.** The proof target `capabilities` of
  `verification/targets.json` has the twelve entries of lines 86 to 96 of
  the contract's
  [entry table](../../domains/objects-capabilities/capabilities/contract.md#entry-points)
  as its roots. For each root, a theorem listed in `theorems` states that
  the function returns what the specification gives, for a write entry the
  state of the copies after it, or its error in the same order, and that a
  failure changes no copy and no count, for every input of its machine
  widths, under the premises of the
  [proof path](../../domains/objects-capabilities/capabilities/proof.md#premises);
  the gate builds and audits them and runs the registered mutants of the
  target, which the proofs reject. The specification of the component and
  its statements are proved. The proof target `ipc`
  ([IPC](ipc.md#verification)) proves the write-back of the changed counts,
  `Tables::write_counts` with the function `write` of `counts.rs`, their
  discard, `Tables::drop_counts`, and the checks of a reservation made apart,
  `Tables::check_source`, `Tables::check_depth` and `Tables::check_slot`,
  with the functions of the same names in `lookup.rs` and `placing.rs`; the
  proof target `waits` ([Waits](waits.md#verification)) proves the test of a
  subtree, `Tables::in_subtree`, with the functions `in_subtree` and `holds`
  of `reads.rs`. No theorem covers the functions of `capabilities_rig` or the
  composition of the entries by their callers, which are open obligations.
- **QEMU.** The default image of `cargo xtask qemu-boot` builds the tables
  at each of its boots. The case `object-table` boots its test image three
  times. The image builds them on the default record, 64 processes with 256
  slots each, and then, through the test composition and at EL1, installs
  the first capability of a process, sees a handle of an empty slot, one
  beyond the table and one of an earlier generation refused with
  `NoCapability`, `InvalidHandle` and `StaleHandle`, and revokes a chain of
  ten derivations in one table. The revocation takes four calls, of which
  three give `Again`, and they leave 10, 6, 2 and 0 of the ten, the last
  derived going first ([testing](../../conventions/testing.md#entry-points)).
  The case covers one process at EL1. The cases `root-boot` and `dispatch` look
  up the two capabilities of the root at EL1, and the root of `dispatch` makes
  copies, derivations, closes and a revocation of three steps from EL0. The case
  `object-table` does not show what `Tables::new` writes, since zeroed storage
  already reads as empty tables, nor the counts, the charges or the order of the
  deletions within a step: the host tests alone show these, as they do several
  tables, transfers and teardowns.
- **Board.** None: CI builds the default image of the Raspberry Pi 5 with
  the tables, and no check of a run on the board covers them.

## Limitations

- The dispatch composes `copy`, `derive`, `close` and `revoke`, and the boot of
  the root ([kernel root](root.md)) installs the root's two capabilities. The
  lifecycle component is not implemented, and no operation reaches the module
  `ipc`, which composes the entries of a transfer and of a reply capability. So
  the tables of the default images stay empty, no message of a
  program carries a capability, no destruction of a process runs a teardown,
  and no revocation settles the calls that wait through a withdrawn
  capability or drains a device grant.
- One CPU: the order in which several CPUs take the tokens of tables is not
  covered.
