---
source: prototype@ec8305c618a8f4e84e0707fa56beac5673f4675e
paths:
  - src/execution/tests/lifecycle.rs
  - src/objects/joins/tests.rs
  - src/objects/joins/tests/failures.rs
  - src/objects/tests.rs
destination:
  - kernel/src/lifecycle.rs
  - kernel/src/lifecycle
treatment: redesigned
features:
  - krepi.kernel.process-lifecycle
---

# Porting record: kernel/src/lifecycle.rs

## Summary

The module `lifecycle` of the provable core `krepi-kernel` holds the end of a
process, its destruction in steps, its reap, and the query and the watch of
other processes. It is new code, written from the
[lifecycle contract](../domains/objects-capabilities/lifecycle/contract.md) in
the [provable Rust subset](../conventions/provable-subset.md); no code of the
prototype is taken. The contract takes the rules of the prototype as clauses of
its own and lists their sources in its
[references](../domains/objects-capabilities/lifecycle/contract.md#references).

## Changes

- **Plans in place of a backend.** The execution manager called its backend to
  retire, invalidate and scrub, and kept every charge for a retry when that
  failed. Here each step gives a plan that cannot fail, and the destruction
  waits for its acknowledgement.
- **No join registry.** The reason, the code and the fault record stay in the
  slot of the process until its reap, and a death is a signal of a notification.
- **No counts of references.** The state Dead alone is the gate of the reap.

The contract has the whole list in its
[current deviations](../domains/objects-capabilities/lifecycle/contract.md#current-deviations).

## Tests carried over

The 47 tests of these paths are frozen as
[vectors](../domains/objects-capabilities/lifecycle/contract.md#legacy-test-vectors)
of the contract: 11, 16, 13 and 7, in the order above. The specification replays
their cases, and so does `kernel/src/lifecycle/tests/results.rs`: 210 lines of 30
tests, and 34 more of tests of other pages. The other 17 have no case, for what
krepi does not have:

- `execution-lifecycle-7` and `-8`: an activation, which a running process refuses
  to others. An entry runs to its end, and the scheduler chooses the thread.
- `execution-lifecycle-11`: several threads of a process, which come in release 0.2.
- `joins-16`, `joins-failures-7` and `-8`: joins, which come in release 0.2.
- `joins-7` and `-8`: the cancellation of the wait of another thread.
- `joins-9`, `-11` and `joins-failures-1`, `-4`, `-5`, `-11`: a registry of joins
  with its records, tickets, waiters and generations.
- `joins-15` and `joins-failures-12`: deadlines of its own, which belong to the
  [waits](waits.md) component.
- `joins-failures-10`: a time that decreases, which the counter excludes.

## Behaviour changes

The tests named here are in the files of `kernel/src/lifecycle/tests`.

- An exit or a fault leaves a process dying, and kills take it to dead, one step
  for each call (`ex8_a_kill_goes_through_its_phases_in_the_steps_of_the_contract`).
- A capability to a dead process holds back no reap and is stale after it
  (`ex10_a_reap_returns_the_five_limits_the_holdings_and_the_two_slots`).
- A failed invalidation is no case: the ASID, the tables and the frames return
  each after the acknowledgement of its plan
  (`the_four_sub_steps_in_order_for_a_working_process`).
- A watch of a process that has left its alive state is signalled at once
  (`a_watch_after_the_death_signals_at_once`), and a second one with the same
  notification joins its bits (`the_registrations_take_their_positions`).
- An exit code has 32 bits without a sign
  (`ex5_an_exit_ends_the_current_thread_and_charges_its_dispatch`).
- The end of the root halts the system
  (`the_end_of_the_root_halts_and_writes_nothing`).
- A wait that a kill ends gives its thread no result, where it ended as
  `Terminated` (`a_thread_is_taken_out_of_each_of_its_states`).
- A watch needs `OBSERVE` on its process, where it needed every right, and
  `SIGNAL` on the notification (`each_error_of_a_lookup_refuses_the_call`).
- Every thread has FP/SIMD access, so no process ends for want of that access:
  `CPACR_EL1.FPEN` is `0b11` at EL0, and each entry saves and each return
  restores the registers ([FP/SIMD and TLS
  state](../domains/boot-platform/context/contract.md#fpsimd-and-tls-state)).
  An `EC` of `0x07` from EL0 would end its process with the cause `Other`
  (`a_user_fault_ends_its_process_and_no_other`).

## Hardware evidence to re-obtain

The cases `process-faults` and `process-end` of `cargo xtask qemu-boot` show exits,
ten faults, kills in each state of a thread, death notifications, the destruction of
children and reaps at EL0 on QEMU virt, in CI. The 8 GB Raspberry Pi 5 is still to
show them (planned): it boots no root yet, which it needs first.

## Not carried over

- The registry of `src/objects/joins`, its records, receipts and tickets, and
  the order of its outcomes: a later release adds joins.
- The states of the several threads of a process: a process has one.
