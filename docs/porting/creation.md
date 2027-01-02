---
source: prototype@ec8305c618a8f4e84e0707fa56beac5673f4675e
paths:
  - src/execution/tests/context.rs
  - src/execution/tests/layouts.rs
  - src/objects/endpoints/tests/admission.rs
  - src/objects/endpoints/tests/lifetime.rs
  - src/objects/notifications/tests/admission.rs
  - src/objects/notifications/tests/lifetime.rs
destination:
  - kernel/src/creation.rs
  - kernel/src/creation
treatment: redesigned
features:
  - krepi.kernel.creation
  - krepi.kernel.root
  - krepi.kernel.dispatch
---

# Porting record: kernel/src/creation.rs

## Summary

The module `creation` of the provable core `krepi-kernel` holds the boot of the
root and the round trip of its plans, `boot_root` and `acknowledge` of the
[creation contract](../domains/objects-capabilities/creation/contract.md),
the creation of endpoints and notifications, and the staging and the commit of
a child, with the checks of a segment in the module `loader`
([porting record](loader.md)). It is new code, written from that
contract in the [provable Rust subset](../conventions/provable-subset.md); no
code of the prototype is taken. The prototype gives two things:

- **Rules.** The contract takes them as clauses of its own and lists their
  sources, with their lines, in its
  [references](../domains/objects-capabilities/creation/contract.md#references).
  Those of the boot of the root are in three documents of the prototype:
  `docs/features/services/static-bootstrap.md`, the root as the first process,
  with a page of boot information and the boot bundle;
  `docs/features/kernel/foundations.md`, a creation that checks its capacities
  and quotas first and gives a process together with its first thread; and
  `docs/features/kernel/user-execution.md`, the charge of the pages of a
  process.
- **Tests.** Those of the endpoint pool and of the notification
  pool are vectors of the contract. `cx-12`, the first
  test of `src/execution/tests/context.rs`, is a vector of the
  [context contract](../domains/boot-platform/context/contract.md#legacy-test-vectors)
  whose rule on the initial context of a thread is on the page of the creation
  contract ([vectors of other
  pages](../domains/objects-capabilities/creation/contract.md#vectors-of-other-pages)).

## Changes

- **One boot, not a diagnostic.** The prototype built a root for each run of a
  diagnostic, started by a byte on the serial line, in `src/user/bootstrap`,
  and freed it at the end. Here the boot creates the root once, and it is never
  destroyed.
- **Plans in place of callbacks.** The prototype's execution manager,
  `src/execution/creation.rs`, called back into the board to allocate, zero and
  map the memory of a domain before it published the process. Here every check
  comes first, the process and its thread are written, and the lower tables
  follow as plans that the caller executes one at a time.
- **Storage.** The prototype allocated the tables, a user stack and a kernel
  stack for each domain. Here the lower tables lie in the segment of the
  process slot, the root's private pages are carved at boot, and a thread has no
  kernel stack of its own.
- **Context.** The prototype created a thread without a context, which a later
  call configured once. Here the last step of a creation writes the initial
  context, so no thread that can run lacks one.
- **Admission.** The root's thread is admitted to the budget ledger and to the
  scheduler in a write set of its own, after the one that occupies its slot,
  since both look the thread up in the object table as it was last written
  back.

## Tests carried over

The frozen vectors of the page are the 170 lines of
`verification/vectors/objects-capabilities/creation.vectors`, 82 of the
prototype's endpoint pool and 72 of its notification pool.
`the_vectors_of_the_entries_give_their_expected_outputs`
of `kernel/src/creation/tests/results.rs` replays 153 with their expected
outputs: 73 and 64 of these pools, the 12 of `as-12` and `as-16`, and the four
of `cx-12`:

| Case | Input | Expected output |
| --- | --- | --- |
| `cx-12.1` | The boot of the root | `ok` |
| `cx-12.2` | The saved context of the root's thread after it | The initial context of the root entry and the top of the stack |
| `cx-12.3` | The commit of a child of two segments | `ok 2@1 3@1`, the handles to it and to its thread |
| `cx-12.4` | The saved context of the child's thread after it | The initial context of its entry and the top of its image window |

Of the 170 lines of the file 153 are replayed; the 17 that need the end of a
process follow (planned): `endpoints-admission-2.6` and `.7`,
`endpoints-lifetime-2.6` to `.12` and `notifications-lifetime-2.4` to
`.11`.

## Behaviour changes

- **No thread without a context.** The refusals of the prototype for a thread
  without a context, `InvalidState`, and for a second configuration have no
  counterpart (`cx-12.2` and
  `ex4_the_end_writes_the_context_of_the_thread_and_empties_the_record` of
  `kernel/src/creation/tests/steps.rs`).
- **One root.** A second boot of the root is refused with `AdmissionRejected`
  (`ex6_a_second_boot_is_refused` of `kernel/src/creation/tests/checks.rs`),
  where the prototype built a new root for each run.

## Hardware evidence to re-obtain

The prototype ran its bootstrap diagnostic on QEMU virt, on its own execution
manager. The test image `root-boot` of krepi boots its root through this module
on QEMU virt, in CI, and the test images `dispatch`, `creation`, `vm`,
`budget-schedule` and `process-faults` have
the same boot; a boot on the 8 GB Raspberry Pi 5 is still to be shown.

## Not carried over

- The execution manager and the controller of the bootstrap diagnostic: their
  layouts, page allocations, kernel stacks, preparation callbacks and release of
  a failed creation. The
  [current deviations](../domains/objects-capabilities/creation/contract.md#current-deviations)
  of the contract say what is there in their place.
- The other eight tests of `src/execution/tests/context.rs`, `cx-13` to `cx-20`,
  which belong to the context component ([porting record](context.md)).
