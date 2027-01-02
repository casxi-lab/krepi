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
their cases, and the host tests are to do so as well (planned).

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

## Hardware evidence to re-obtain

An exit, a fault, a kill and a reap at EL0 on QEMU virt and on the 8 GB
Raspberry Pi 5 (planned): no system call and no fault reaches these entries yet.
On QEMU virt every process that the core creates stays alive, and the board
boots no root yet, which it needs first.

## Not carried over

- The registry of `src/objects/joins`, its records, receipts and tickets, and
  the order of its outcomes: a later release adds joins.
- The states of the several threads of a process: a process has one.
