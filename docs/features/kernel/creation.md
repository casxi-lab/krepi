---
id: krepi.kernel.creation
title: Creation of objects and child processes
status: partial
modules:
  - kernel/src/creation.rs
  - kernel/src/creation/checks.rs
  - kernel/src/creation/create.rs
  - kernel/src/creation/spawn.rs
  - kernel/src/creation/staging.rs
operations:
  - create_endpoint
  - create_notification
  - spawn_begin
  - spawn_grant
  - spawn_abort
tests:
  - kernel/src/creation/staging/tests.rs
  - kernel/src/creation/tests.rs
  - kernel/src/creation/tests/handles.rs
  - kernel/src/creation/tests/objects.rs
  - kernel/src/creation/tests/results.rs
  - kernel/src/creation/tests/staged.rs
suites:
  - qemu-boot
theorems: none
related:
  - krepi.kernel.capabilities
  - krepi.kernel.dispatch
  - krepi.kernel.ipc
  - krepi.kernel.root
---

# Creation of objects and child processes

## Summary

A process creates endpoints and notifications, and stages the creation of a
child process call by call, all in the kernel at EL1. No operation commits what
is staged yet (planned). The segments of a child are part of the
[dispatch](dispatch.md), and the boot of the root of the [kernel root](root.md).

## Interface

| Operation | Number | Arguments from `x0` on | Result in `x1` |
| --- | --- | --- | --- |
| `create_endpoint` | `0x0020` | `create`, `thread`, `slot` | The first capability |
| `create_notification` | `0x0021` | `create`, `slot` | The first capability |
| `spawn_begin` | `0x0022` | `create`, `slots_and_masks`, `page_shares`, `object_shares`, `image` | None |
| `spawn_grant` | `0x0024` | `source`, `rights`, `slot` | None |
| `spawn_abort` | `0x0026` | None | None |

`kernel/abi/inventory.toml` has the errors of each in the order of its checks,
and the [contract](../../domains/objects-capabilities/creation/contract.md#child-processes)
the fields of the three packed registers.

## Semantics

- **Authority.** `create` names the process of the caller with CREATE, `thread`
  a thread of any process with CONTROL, and `source` a capability with GRANT and
  the rights of the grant. The caller owns the new object and is charged for it,
  and the first capability has every right of the kind.
- **Refusal.** Every check comes before the first write, so a refused call
  changes nothing. The life of the process of `thread` is unchecked (planned).
- **Staging.** A process stages one child at a time, with at most 4 grants. A
  begin compares the shares with what the caller has left and charges nothing.
  An abort empties the record and takes no handle, so it needs no right.
- **Bounds.** The write set of a creation has 4 items, that of the others 1.

## Examples

### ex1: A creation makes an object with its first capability

With `create_endpoint(0@1, 3@1, 9)` the root gets `9@1`, with every right to an
endpoint that is bound to the thread of `3@1`, here of another process; with
`create_notification(0@1, 9)` it gets `9@1` to a notification with the word 0.

### ex2: Three rounds of creations give back what they took

With 16 slots the root creates 8 endpoints, or 8 notifications, and closes them.
After each of three rounds the counts and the usage are as before the first.

### ex3: A failed check refuses a creation

A slot beyond the table (`InvalidSlot`), one that holds a capability
(`SlotOccupied`), a `create` without CREATE (`PermissionDenied`) or to another
process (`NotOwnProcess`), and an object beyond the quota (`QuotaExceeded`) are
refused, and nothing changes. These are rejected inputs of the feature.

### ex4: A begin stages what its registers ask for

The staging record gets the slots 13 and 12, the masks 21 and 11, the shares and
a plan of the image without a segment. Nothing else changes.

## Design

The dispatch ends the write set of a creation. A staging call ends its own: the
record is no part of a write set, and is written after the write-back.

## References

The [requirements](../../domains/objects-capabilities/creation/requirements.md)
of the component and the [porting record](../../porting/creation.md).

## Implementation

`creation.rs` has the entries, `create.rs` the creations, `spawn.rs` the other
operations, `checks.rs` what they share, and `staging.rs` the staging record.

## Verification

Host tests cover each error, the order of adjacent checks, the write sets with a
fault at their end, and 145 of the 155 frozen vectors. On QEMU virt the case
`creation` creates both kinds of object from EL0, and stages a child from an image
of its bundle and discards it; a begin without the right or beyond the quota and a
segment that overlaps are refused. No board run and no theorem covers the feature
yet (planned).

## Limitations

The operations that commit a child, send a message or signal are planned.
