---
id: krepi.kernel.creation
title: Creation of objects and child processes
status: implemented
modules:
  - kernel/src/creation.rs
  - kernel/src/creation/checks.rs
  - kernel/src/creation/commit.rs
  - kernel/src/creation/create.rs
  - kernel/src/creation/plans.rs
  - kernel/src/creation/spawn.rs
  - kernel/src/creation/staging.rs
operations:
  - create_endpoint
  - create_notification
  - spawn_begin
  - spawn_grant
  - spawn_commit
  - spawn_abort
tests:
  - kernel/src/creation/commit/old.rs
  - kernel/src/creation/staging/tests.rs
  - kernel/src/creation/tests.rs
  - kernel/src/creation/tests/children.rs
  - kernel/src/creation/tests/commit.rs
  - kernel/src/creation/tests/handles.rs
  - kernel/src/creation/tests/objects.rs
  - kernel/src/creation/tests/quotas.rs
  - kernel/src/creation/tests/results.rs
  - kernel/src/creation/tests/round_trip.rs
  - kernel/src/creation/tests/staged.rs
suites:
  - qemu-boot
theorems: none
related:
  - krepi.kernel.capabilities
  - krepi.kernel.dispatch
  - krepi.kernel.ipc
  - krepi.kernel.private-memory
  - krepi.kernel.process-lifecycle
  - krepi.kernel.root
---

# Creation of objects and child processes

## Summary

A process creates endpoints and notifications, and creates a child process from
an image of the boot bundle: it stages the child call by call and commits it,
all in the kernel at EL1. The segments of a child are part of the
[dispatch](dispatch.md), and the boot of the root of the
[kernel root](root.md).

## Interface

| Operation | Number | Arguments from `x0` on | Result in `x1` |
| --- | --- | --- | --- |
| `create_endpoint` | `0x0020` | `create`, `thread`, `slot` | The first capability |
| `create_notification` | `0x0021` | `create`, `slot` | The first capability |
| `spawn_begin` | `0x0022` | `create`, `slots_and_masks`, `page_shares`, `object_shares`, `image` | None |
| `spawn_grant` | `0x0024` | `source`, `rights`, `slot` | None |
| `spawn_commit` | `0x0025` | `create`, `entry`, `class_and_ceiling`, `amount_control`, `amount_interactive`, `amount_background` | The capability to the child, and in `x2` that to its thread |
| `spawn_abort` | `0x0026` | None | None |

`kernel/abi/inventory.toml` has the errors of each in the order of its checks,
and the [contract](../../domains/objects-capabilities/creation/contract.md#child-processes)
the fields of the four packed registers.

## Semantics

- **Authority.** `create` names the process of the caller with CREATE, `thread`
  a thread of any process with CONTROL, and `source` a capability with GRANT and
  the rights of the grant. The caller owns the new object and is charged for it,
  and the first capability has every right of the kind.
- **Refusal.** Every check comes before the first write, so a refused call
  changes nothing, and a refused commit keeps what is staged. A `thread` whose
  process is no longer alive is refused (`ProcessNotAlive`).
- **Staging.** A process stages one child at a time, with at most 4 grants. A
  begin compares the shares with what the caller has left and charges nothing.
  An abort empties the record and takes no handle, so it needs no right.
- **Commit.** The child gets the shares, the class and the ceiling with the
  amounts, a zeroed private page for each page of its RW segments and its
  stack, its segments at their addresses, and a copy of each granted
  capability. Its thread is ready with the stack pointer at the top of the
  image window and every general register 0. It starts without a region of
  [private memory](private-memory.md). The call returns the two handles
  once the last page is mapped; no thread runs before that.
- **Bounds.** The write set of a creation has 4 items, that of a staging call
  1, and the two of a commit have at most 27 and 5. A commit gives one plan at a
  time: one that copies the kernel tables, and then at most two for each page.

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
process (`NotOwnProcess`), a `thread` whose process is not alive
(`ProcessNotAlive`), and an object beyond the quota (`QuotaExceeded`) are
refused, and nothing changes. These are rejected inputs of the feature.

### ex4: A begin stages what its registers ask for

The staging record gets the slots 13 and 12, the masks 21 and 11, the shares and
a plan of the image without a segment. Nothing else changes.

### ex5: A commit creates the child with its first capabilities

With the masks 21 and 11 and three grants for the slots 7, 2 and 39, a commit
gives the root `4@1` and `5@1`, with every right to the child and to its
thread. The child holds itself with the rights 21 in `0@1`, its thread with 11
in `1@1`, and the grants with the rights of each. The thread starts at the
entry, and nothing is staged any more.

## Design

The dispatch ends the write set of a creation. A staging call ends its own: the
record is no part of a write set, and is written after the write-back. A commit
has two, since the budget ledger and the scheduler find the new thread only
once it is written back. Its checks leave nothing to refuse after the first, so
an error there halts the system. It then gives its plans one at a time, with a
cursor in the staging record.

A child is staged in several calls because every argument is in a register: no
operation here reads user memory. A commit spread over several transitions is
excluded, since other entries would then meet a child without its address space.
With one CPU the executing CPU holds every token of the
[state fields](../../domains/objects-capabilities/creation/contract.md#state-fields);
with several an entry is to hold those of the slots and pools that it changes
(planned).

## References

The [requirements](../../domains/objects-capabilities/creation/requirements.md)
of the component and the [porting record](../../porting/creation.md).

## Implementation

`creation.rs` has the entries, `create.rs` the creations, `spawn.rs` the
staging calls, `commit.rs` the checks and the write sets of a commit,
`plans.rs` its plans and its end, `checks.rs` what they share, and `staging.rs`
the staging record.

## Verification

Host tests cover each error, the order of adjacent checks, the write sets with
a fault at the end of the first, the plans of a commit against a list from the
contract, the quotas of random trees of processes against a model, and the 170
frozen vectors. On QEMU virt the case `creation` creates both kinds of object
from EL0 and two children, which check their registers, segments, stack and
capabilities at EL0, call their endpoint for their start information and exit;
the root then reaps them.
Refused there are a begin without the right or beyond the quota, a segment that
overlaps, an image whose segments are writable and executable, and a commit
into a slot that is taken. The case runs once, on `virt-8.2` with one Cortex-A76
and 128 MiB under TCG and with the caches off. So it shows nothing of the
maintenance of the instruction cache or of several CPUs, and of the page pool
only what the page on [kernel memory](kernel-memory.md#verification) states; and a
child reads zeros in the three lower pages of its stack, not in the top one,
which it uses. The case relies on the board code that executes the plans, whose
`unsafe` sites are [open
obligations](../../domains/memory/address-space/contract.md#open-obligations).
No board run and no theorem covers the feature yet (planned).

## Limitations

A child gives back what it holds only when its owner kills and reaps it
([process lifecycle](process-lifecycle.md)).
