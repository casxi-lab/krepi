---
source: prototype@ec8305c618a8f4e84e0707fa56beac5673f4675e
paths:
  - src/abi/mod.rs
destination:
  - kernel/src/dispatch.rs
  - kernel/src/dispatch
  - kernel/abi/inventory.toml
  - kernel/abi/src/lib.rs
treatment: redesigned
features:
  - krepi.kernel.dispatch
---

# Porting record: kernel/src/dispatch.rs

## Summary

The module `dispatch` of the provable core `krepi-kernel` decodes a system call,
makes its operation, gives each error its status and composes the return to EL0;
the inventory of the operations and the crate `krepi-abi` hold the numbers for
both sides. They are written from the
[dispatch contract](../domains/runtime-sdk/dispatch/contract.md) in the
[provable Rust subset](../conventions/provable-subset.md). Of the path above
only this is taken:

- **The statuses.** Fourteen of its fifteen keep their name and value.
- **The rules.** `validate` is the source of the checks of the version, of the
  reserved register and of the unused argument registers, at the full width of
  each. Its code is written again, so the treatment is redesigned.

## Changes

- **Numbers.** The operations have new numbers, in groups of 16 from an
  inventory; the prototype had them as constants of its ABI module.
- **One table.** The prototype had a dispatcher for each group of operations,
  which decoded the call and made it. Here one `match` gives an operation with
  its arguments, and another makes it with the entries of the components.
- **Statuses.** The value 12, of a cancelled wait, is not used, and `REVOKED`,
  15, is new. The errors are those of the components of krepi, so their
  mapping to the statuses is new.

## Tests carried over

The 11 tests of the scalar ABI below `src/abi/tests` are frozen as
[vectors](../domains/runtime-sdk/dispatch/contract.md#legacy-test-vectors) of
the contract.
`the_vectors_of_the_loader_and_of_calls_give_their_expected_outputs` of
`kernel/src/dispatch/tests/vectors.rs` replays 78 of the 158 system calls of
their file; the others, with an operation on a process, follow (planned).

## Behaviour changes

The tests named here are in `kernel/src/dispatch/tests.rs` and in
`kernel/src/dispatch/tests/statuses.rs`.

- **The version.** The version 1 is served, and the prototype's 0 is refused;
  an immediate other than 0, which the scalar ABI did not see, is refused first
  (`ex5_an_immediate_a_version_or_a_high_bit_of_the_number_is_refused`).
- **The order of the checks.** The number comes before the reserved register
  (`ex7_of_two_checks_that_follow_one_another_the_first_gives_the_status`).
- **The quota of the caller.** It gives `OVERFLOW`, where the prototype gave
  `NO_CAPACITY` (`an_error_of_objects_has_its_status_wherever_it_is_carried`).

## Hardware evidence to re-obtain

The calls of processes at EL0 on QEMU virt, which the cases `dispatch` and
`budget-schedule` of `cargo xtask qemu-boot` check for a root and for its children,
and on the Raspberry Pi 5 (planned).

## Not carried over

- The operations that the path made on threads and capabilities, with `Request`,
  `Response` and the states of a thread: an operation is an entry of its own
  component.
- The operation numbers of the prototype and its version 0.
