---
source: prototype@ec8305c618a8f4e84e0707fa56beac5673f4675e
paths:
  - src/abi/clock/tests.rs
  - src/objects/tests.rs
  - src/objects/tests/activations.rs
  - src/scheduler/budget/scopes/tests.rs
  - src/scheduler/budget/scopes/tests/admission.rs
  - src/scheduler/budget/scopes/tests/lifecycle.rs
  - src/scheduler/budget/tests.rs
  - src/scheduler/budget/tests/failures.rs
  - src/scheduler/budget/tests/lifecycle.rs
  - src/scheduler/budget/tests/waits.rs
  - src/scheduler/tests.rs
  - src/scheduler/tests/failures.rs
  - src/scheduler/tests/waits.rs
destination:
  - kernel/src/scheduler.rs
  - kernel/src/scheduler
treatment: redesigned
features:
  - krepi.kernel.scheduling
---

# Porting record: kernel/src/scheduler.rs

## Summary

The module `scheduler` of the provable core `krepi-kernel`, the code of the
[scheduler contract](../domains/scheduling/scheduler/contract.md): the
scheduler record of each CPU with a FIFO run queue for each class, the
scheduling state of each thread, the selection of the thread that runs
with the deadline of its dispatch, time slices, preemption at the deadline
and by the reschedule flag, the stops of a dispatch that the budget ledger
charges, blocking, readiness and removal, and the checks of admission and
of the time slice. It is new code, written from the contract in the
[provable Rust subset](../conventions/provable-subset.md) with the one
exception that the contract's
[extractability](../domains/scheduling/scheduler/contract.md#extractability)
states; no code of the prototype's round robin, `src/scheduler/mod.rs` and
`run.rs`, or of its budget scheduler is taken. What the prototype gives
are the rules that the contract takes as clauses of its own, with their
[references](../domains/scheduling/scheduler/contract.md#references), and
the host tests of the thirteen paths above: 86 of them, which the contract
freezes as its
[legacy test vectors](../domains/scheduling/scheduler/contract.md#legacy-test-vectors),
and `objects-13` of the objects contract, which it replays. The 52 that
have a case of this component are replayed in
`kernel/src/scheduler/tests/vectors.rs` and
`kernel/src/scheduler/tests/budget.rs`, and the scheduler's part of 14 rows
of the budget-ledger contract in the second.

| Legacy path | krepi path |
| --- | --- |
| `src/scheduler/tests.rs`: 14 tests | `kernel/src/scheduler/tests/vectors.rs`, but the vector without a case, below |
| `src/scheduler/tests/failures.rs`: 11 tests | `kernel/src/scheduler/tests/vectors.rs`, but the vectors without a case, below |
| `src/scheduler/tests/waits.rs`: 5 tests | `kernel/src/scheduler/tests/vectors.rs`, but the vector without a case, below |
| `src/scheduler/budget/tests.rs`: 5 tests | `kernel/src/scheduler/tests/budget.rs` |
| `src/scheduler/budget/tests/failures.rs`: 8 tests | `kernel/src/scheduler/tests/budget.rs`, but the vectors without a case, below |
| `src/scheduler/budget/tests/lifecycle.rs`: 6 tests | `kernel/src/scheduler/tests/budget.rs`, but the vector without a case, below |
| `src/scheduler/budget/tests/waits.rs`: 6 tests | `kernel/src/scheduler/tests/budget.rs`, but the vector without a case, below |
| `src/scheduler/budget/scopes/tests.rs`: 2 tests | None: the vectors without a case, below |
| `src/scheduler/budget/scopes/tests/admission.rs`: 8 tests | `kernel/src/scheduler/tests/budget.rs`, but the vectors without a case, below |
| `src/scheduler/budget/scopes/tests/lifecycle.rs`: 4 tests | `kernel/src/scheduler/tests/budget.rs`, but the vector without a case, below |
| `src/objects/tests.rs`: `objects-13` of the objects contract | `kernel/src/scheduler/tests/vectors.rs` |
| `src/objects/tests/activations.rs`: 7 tests | `kernel/src/scheduler/tests/vectors.rs`, but the vectors without a case, below |
| `src/abi/clock/tests.rs`: 10 tests | `kernel/src/scheduler/tests/budget.rs` and `vectors.rs`, but the vectors without a case, below |

## Changes

- **Design.** The module is written from the contract, not from the
  prototype's round robin or its `BudgetScheduler`: the contract's
  behaviour changes and its error table list what differs, among them one
  scheduler for both, a preempted thread that keeps the rest of its slice,
  stops that act on the current dispatch, no terminal state, no sleep and
  no deadline of a thread, no counts, no scopes and no activation.
- **Scheduler and ledger.** The prototype held the budgets with its run
  queues. Here the budget ledger holds the budgets alone, and the
  scheduler reads the dispatch credit of a thread with `ledger::available`
  and charges each stop with `ledger::charge_if`.
- **Scheduling state.** The prototype kept the state of a thread with its
  object and its activation. Here the scheduler record keeps a table of
  the scheduling states by slot number, each with the reference of the
  thread that it describes, and the thread slots hold none.
- **Layout.** The types and the entries are in `kernel/src/scheduler.rs`,
  and the files below `kernel/src/scheduler` hold their bodies: the check
  of the time slice in `parameters.rs`, the copies of the write set in
  progress in `copies.rs`, the links of the run queues in `queues.rs`, the
  admission, readiness, removal and requeue in `readiness.rs`, the
  selection and the deadline in `selection.rs` and the stops in
  `stops.rs`.
- **Per-CPU state.** The scheduler record and the ledger of the executing
  CPU, the object table and the write-set buffer come in as arguments; the
  module has no global state, and a write entry changes copies that the
  composer commits or discards with its buffer. The per-CPU record `Cpu`
  of the module `percpu` of `krepi-arch` holds the two records of the CPU
  and lends them with the interrupts of the CPU masked.

## Tests carried over

The vectors are not in a file of the repository yet. Each of the 52 that
have a case of this component has a test of its own, named after the
prototype's test, which asserts the expected outputs of the contract's row
and writes no results; the part of a row that is the ledger's is driven
through the entries of the ledger. The expected outputs are those of the
contract's rows, which differ from the prototype's assertions where its
behaviour changes say so.

| Vector | Test | File in `kernel/src/scheduler/tests` |
| --- | --- | --- |
| `scheduler-1` | `two_noncooperative_peers_rotate_on_each_expired_quantum` | `vectors.rs` |
| `scheduler-2` | `three_peers_rotate_after_short_and_zero_duration_yields` | `vectors.rs` |
| `scheduler-3` | `a_ready_thread_prevents_idle_even_while_another_thread_sleeps` | `vectors.rs` |
| `scheduler-4` | `all_sleepers_idle_until_earliest_deadline_and_wake_once` | `vectors.rs` |
| `scheduler-5` | `simultaneous_expiration_wakes_every_peer_before_cyclic_selection` | `vectors.rs` |
| `scheduler-6` | `past_and_immediate_sleep_requests_do_not_block_or_create_phantom_wakes` | `vectors.rs` |
| `scheduler-7` | `ready_and_sleeping_termination_remove_waits_and_keep_accounting` | `vectors.rs` |
| `scheduler-8` | `terminal_outcomes_are_retained_until_explicit_removal` | `vectors.rs` |
| `scheduler-9` | `elapsed_accounting_includes_overrun_but_excludes_time_between_dispatches` | `vectors.rs` |
| `scheduler-10` | `direct_syscall_time_cannot_reset_the_active_quantum` | `vectors.rs` |
| `scheduler-11` | `duplicate_identity_is_rejected_even_with_restricted_rights` | `vectors.rs` |
| `scheduler-12` | `reused_object_and_policy_slots_do_not_match_old_generations` | `vectors.rs` |
| `scheduler-14` | `snapshot_partitions_all_admitted_slots_without_counting_removed_entries` | `vectors.rs` |
| `scheduler-failures-1` | `empty_capacity_and_zero_quantum_are_rejected` | `vectors.rs` |
| `scheduler-failures-3` | `a_wrong_or_repeated_stop_cannot_advance_clock_or_charge_another_thread` | `vectors.rs` |
| `scheduler-failures-4` | `running_removal_and_termination_are_rejected_without_losing_ownership` | `vectors.rs` |
| `scheduler-failures-5` | `an_early_preemption_does_not_mutate_the_running_quantum` | `vectors.rs` |
| `scheduler-waits-1` | `external_wait_never_auto_wakes_and_retains_charged_service` | `vectors.rs` |
| `scheduler-waits-2` | `repeated_wake_and_sleep_wake_are_rejected_without_mutation` | `vectors.rs` |
| `scheduler-waits-3` | `active_peer_prevents_external_wake_but_waiting_termination_is_allowed` | `vectors.rs` |
| `scheduler-waits-5` | `removed_generation_cannot_complete_a_new_external_wait` | `vectors.rs` |
| `scheduler-budget-1` | `strict_classes_preserve_background_capacity_and_nominal_kernel_slack` | `budget.rs` |
| `scheduler-budget-2` | `peers_rotate_independently_of_lower_class_cursor` | `budget.rs` |
| `scheduler-budget-3` | `sleeping_control_thread_preempts_lower_class_at_its_wake_deadline` | `budget.rs` |
| `scheduler-budget-5` | `quantum_budget_and_period_boundaries_independently_limit_dispatch` | `budget.rs` |
| `scheduler-budget-7` | `zero_class_caps_disable_admission_without_disabling_other_classes` | `budget.rs` |
| `scheduler-budget-failures-1` | `invalid_configuration_and_sum_overflow_are_rejected` | `budget.rs` |
| `scheduler-budget-failures-2` | `zero_budget_capacity_and_admission_overflow_leave_no_reservation` | `budget.rs` |
| `scheduler-budget-failures-4` | `direct_syscalls_cannot_refresh_an_active_quantum_or_period` | `budget.rs` |
| `scheduler-budget-failures-5` | `early_wrong_and_repeated_stops_cannot_charge_any_account` | `budget.rs` |
| `scheduler-budget-failures-6` | `active_removal_and_termination_preserve_ownership_and_reservations` | `budget.rs` |
| `scheduler-budget-lifecycle-1` | `admission_sums_class_reservations_and_failure_keeps_all_state` | `budget.rs` |
| `scheduler-budget-lifecycle-2` | `rights_aliases_cannot_duplicate_an_admission_or_change_its_class` | `budget.rs` |
| `scheduler-budget-lifecycle-5` | `ready_and_sleeping_termination_remove_waits_without_spending_changes` | `budget.rs` |
| `scheduler-budget-lifecycle-6` | `stale_generation_cannot_change_reused_policy_slot` | `budget.rs` |
| `scheduler-budget-lifecycle-8` | `all_sleepers_are_woken_before_throttle_and_priority_selection` | `budget.rs` |
| `scheduler-budget-waits-4` | `external_event_clamps_running_deadline_and_allows_preemption_at_event` | `budget.rs` |
| `scheduler-budget-waits-5` | `external_deadline_and_sleep_period_and_credit_use_the_earliest_limit` | `budget.rs` |
| `scheduler-budget-waits-6` | `invalid_external_deadline_never_advances_period_wakes_sleepers_or_moves_cursor` | `budget.rs` |
| `scheduler-budget-waits-7` | `failed_external_wakes_are_atomic_including_overflow_after_period_advancement` | `budget.rs` |
| `scheduler-budget-waits-8` | `waiting_termination_releases_reservation_only_on_remove_without_erasing_debt` | `budget.rs` |
| `scheduler-budget-scopes-admission-1` | `nested_reservations_charge_the_class_once_and_inherit_priority` | `budget.rs` |
| `scheduler-budget-scopes-admission-4` | `admission_requires_ready_controlled_thread_from_the_exact_owner` | `budget.rs` |
| `scheduler-budget-scopes-admission-6` | `parent_and_class_excesses_do_not_consume_capacity_or_generations` | `budget.rs` |
| `scheduler-budget-scopes-admission-7` | `zero_capacity_and_generation_errors_leave_all_reservations_unchanged` | `budget.rs` |
| `scheduler-budget-scopes-lifecycle-2` | `release_requires_no_children_no_bindings_and_no_spending` | `budget.rs` |
| `scheduler-budget-scopes-lifecycle-5` | `dead_and_reaped_owners_keep_accounting_but_cannot_admit_or_delegate` | `budget.rs` |
| `scheduler-budget-scopes-lifecycle-6` | `process_slot_reuse_does_not_rebind_old_scope_or_erase_debt` | `budget.rs` |
| `activation-1` | `simultaneous_claims_preserve_unique_thread_and_cpu_ownership` | `vectors.rs` |
| `activation-3` | `serialized_and_parallel_claims_cannot_bypass_each_other` | `vectors.rs` |
| `abi-clock-1` | `frequency_is_nonzero_bounded_and_fixed_for_the_boot` | `budget.rs` |
| `abi-clock-10` | `queried_ticks_and_frequency_construct_an_exact_notification_deadline` | `vectors.rs` |

`objects-13` of the
[objects contract](../domains/objects-capabilities/objects/contract.md#legacy-test-vectors)
is replayed by
`activation_is_single_owner_and_never_schedules_a_blocked_or_dead_thread`
of `kernel/src/scheduler/tests/vectors.rs`, as the contract's
[vectors of other pages](../domains/scheduling/scheduler/contract.md#vectors-of-other-pages)
state.

The 14 rows of the
[budget-ledger contract](../domains/scheduling/budget-ledger/contract.md#legacy-test-vectors)
that the ledger's tests replay in part, as its
[porting record](ledger.md#tests-carried-over) lists, have their deadlines
and selections replayed here, each by a test of
`kernel/src/scheduler/tests/budget.rs` named after the prototype's test.

| Vector | Test |
| --- | --- |
| `scheduler-budget-scopes-accounting-1` | `a_cross_period_stop_matches_independent_credit_at_every_ancestor` |
| `scheduler-budget-scopes-accounting-3` | `sleep_wait_and_yield_cannot_refill_parent_credit` |
| `scheduler-budget-scopes-accounting-4` | `parent_debt_throttles_replacement_threads_without_harming_other_roots` |
| `scheduler-budget-scopes-accounting-5` | `ancestor_credit_clamps_a_fresh_threads_timer_deadline` |
| `scheduler-budget-6` | `no_positive_credit_accumulates_after_many_idle_periods` |
| `scheduler-budget-8` | `epoch_offsets_align_replenishment_to_one_shared_period` |
| `scheduler-budget-accounting-1` | `same_period_overrun_is_charged_and_repaid_before_full_credit_returns` |
| `scheduler-budget-accounting-2` | `stop_across_many_boundaries_matches_explicit_split_charges` |
| `scheduler-budget-accounting-6` | `sleeping_preserves_spending_and_period_debt_before_waking` |
| `scheduler-budget-lifecycle-3` | `termination_and_removal_preserve_class_spending_for_new_threads` |
| `scheduler-budget-lifecycle-4` | `removed_thread_debt_remains_in_class_ledger_until_repaid` |
| `scheduler-budget-loans-1` | `one_context_bills_caller_and_keeps_service_credit_separate` |
| `scheduler-budget-loans-4` | `exhausted_loan_cannot_fall_back_to_own_credit_or_duplicate_refill` |
| `scheduler-budget-loans-10` | `class_pairs_never_double_bill_or_move_consumption_to_inherited_priority` |

Without a case, as the contract's rows state:

- `scheduler-13`: a kernel has one thread pool, so the threads of the run
  queues never share a slot, and a reference of another pool is
  `WrongPool` of `ObjectTable::resolve`, which the vectors of the objects
  contract test.
- `scheduler-failures-2`: `now` never decreases within a boot, a premise,
  so a `choose` or a stop at an earlier time than the last does not occur.
- `scheduler-failures-6`: `now` stays below $2^{63}$ within a boot, so a
  `choose` at $2^{64} - 6$ does not occur; a sleep until $2^{64} - 7$ is a
  deadline that the waits component only compares.
- `scheduler-failures-7`: the scheduler keeps no count of dispatches.
- `scheduler-failures-8`: the scheduler keeps no count of wake-ups.
- `scheduler-failures-9`: the scheduler keeps no count of ticks; the CPU
  time of the budget ledger counts the ticks of one boot, below $2^{63}$.
- `scheduler-failures-10`: the scheduler keeps no counts of preemptions,
  yields or sleeps.
- `scheduler-failures-11`: `now` stays below $2^{63}$ and never decreases
  within a boot, so neither a `choose` at $2^{64} - 1$ nor one at 0 after
  it occurs.
- `scheduler-waits-4`: the scheduler keeps no counts of waits and wake-ups.
- `scheduler-budget-failures-3`: `now` never decreases within a boot, a
  premise.
- `scheduler-budget-failures-9`: the scheduler keeps no counts of wake-ups
  and dispatches, and the budget ledger none of replenishments.
- `scheduler-budget-failures-10`: the scheduler keeps no counts of yields
  and sleeps.
- `scheduler-budget-lifecycle-7`: a kernel has one thread pool, as for
  `scheduler-13`.
- `scheduler-budget-waits-9`: the scheduler keeps no count of waits.
- `scheduler-budget-scopes-1`: there are no scopes; the budget of a child
  is carved from its creator's holding when it is created, so the
  prototype's registry identity of 0, its scope capacity below the thread
  capacity and its admission without a scope do not exist.
- `scheduler-budget-scopes-2`: that observation never gains control is a
  rule of the rights of the
  [capabilities](../domains/objects-capabilities/capabilities/contract.md#rights)
  component, whose vectors test it; the scopes and their receipts do not
  exist.
- `scheduler-budget-scopes-admission-2`: the right CREATE of the creator
  is a rule of the capabilities component, which the creation component
  checks; a reference of another pool is `WrongPool` of
  `ObjectTable::resolve`; and a terminated creator runs no thread, so it
  makes no creation, a state of the lifecycle component.
- `scheduler-budget-scopes-admission-3`: there are no scopes, and the
  budget of a process is the record of its one thread.
- `scheduler-budget-scopes-admission-5`: there are no scopes and no
  receipts of scopes.
- `scheduler-budget-scopes-admission-8`: every operation runs within the
  dispatch of its caller, whose stop charges the interval, so no admission
  or removal discards a charge, and the prototype's refusals during a
  dispatch (`Busy`) do not exist.
- `scheduler-budget-scopes-lifecycle-4`: each CPU has one scheduler record,
  and there are no scopes and no receipts (`WrongRegistry`, `StaleScope`).
- `activation-2`: migration between CPUs belongs to the multicore
  components; on one CPU the stops act on the current dispatch, so a stop
  with a stale receipt does not exist.
- `activation-4`: there is no activation serial and no receipt of an
  activation.
- `activation-legacy-11` and `activation-legacy-12`: there is no activation
  serial.
- `activation-5`: the order of the lookup of a thread capability and of
  its rights is the capabilities and objects components', whose vectors
  test it, and with no activation the dispatch of another thread makes no
  entry refuse with `Busy`.
- `abi-clock-2`: there is no query of the clock; that `now` stays below
  $2^{63}$ and never decreases is a premise.
- `abi-clock-3`: there is no query of the clock, and time that goes
  backwards does not occur, a premise.
- `abi-clock-4`: there is no such operation; the form of the arguments of
  an operation belongs to the ABI dispatch.
- `abi-clock-5`: there is no such operation; versions and operation
  numbers belong to the ABI dispatch.
- `abi-clock-6`: there is no such operation, and the caller of an
  operation is the running thread, not a handle.
- `abi-clock-7`: there is no such operation.
- `abi-clock-8`: there is no such operation, and EL0 reads the counter
  without a call.
- `abi-clock-9`: there is no query and no guard of the last sample; that
  `now` never decreases within a boot is a premise of the architecture
  crate, which reads the counter.

## Behaviour changes

Each behaviour change of the contract is fixed by the vectors that it
changes and by the tests of the module:

- **One scheduler.** The round robin and the budget scheduler are one
  scheduler, and the vectors of the round robin run in one class with
  budgets that do not limit them
  (`two_noncooperative_peers_rotate_on_each_expired_quantum` and the other
  tests of `scheduler-1` to `scheduler-14`).
- **The rest of a slice.** A thread preempted with time slice and credit
  left returns to the head of its queue with the rest of its slice, where
  the prototype gave every dispatch a whole quantum
  (`a_ready_thread_prevents_idle_even_while_another_thread_sleeps`,
  `external_event_clamps_running_deadline_and_allows_preemption_at_event`
  and ex8 of `kernel/src/scheduler/tests/examples.rs`).
- **Stops of the current dispatch.** The stops act on the current
  dispatch, and a preemption needs the deadline or the reschedule flag,
  where the prototype stopped a named thread with a reason and refused an
  early preemption with `InvalidDeadline`
  (`an_early_preemption_does_not_mutate_the_running_quantum` and
  `a_wrong_or_repeated_stop_cannot_advance_clock_or_charge_another_thread`).
- **No terminal state.** `remove` takes a thread out in any state but new
  and removed, and the terminal states are the lifecycle component's
  (`terminal_outcomes_are_retained_until_explicit_removal` and
  `ready_and_sleeping_termination_remove_waits_and_keep_accounting`).
- **No sleep.** A blocked thread becomes ready only by `enqueue`, and the
  earliest deadline of the waits is the external deadline of `choose`
  (`external_wait_never_auto_wakes_and_retains_charged_service` and
  `all_sleepers_idle_until_earliest_deadline_and_wake_once`).
- **Changes while another runs.** A thread can be made ready, admitted or
  removed while another runs, where the prototype refused it with `Busy`
  (`a_higher_class_made_ready_by_a_call_runs_at_its_return` of
  `kernel/src/scheduler/tests/rules.rs` and
  `active_peer_prevents_external_wake_but_waiting_termination_is_allowed`).
- **No counts and no clock.** The scheduler keeps no counts and has no
  query of the clock, and time is an input that never decreases and stays
  below $2^{63}$: the assertions on counts are dropped, and the vectors of
  their overflow and of such times have no case (above).
- **References, not handles.** The scheduler has no capacity and no
  registry and takes references: a second admission is `InvalidState`, and
  a reference of an older generation is `StaleReference`
  (`a_thread_is_admitted_once_and_a_new_thread_is_never_chosen`,
  `duplicate_identity_is_rejected_even_with_restricted_rights` and
  `reused_object_and_policy_slots_do_not_match_old_generations`).
- **Admission by class.** Admission takes the budget of a thread and its
  holdings of the lower classes from its creator's holdings of the same
  classes, with a class and a ceiling not above the creator's, where the
  prototype's child scopes took the class of their parent
  (`nested_reservations_charge_the_class_once_and_inherit_priority`,
  `parent_and_class_excesses_do_not_consume_capacity_or_generations` and
  `the_composed_admission_reports_its_errors_in_order`).
- **Parameters in microseconds.** The time slice is given in microseconds
  and converted at boot, where the prototype took a quantum in ticks
  (`the_time_slice_is_at_least_one_tick_and_below_the_period` and
  `frequency_is_nonzero_bounded_and_fixed_for_the_boot`).
- **`yield` in the ABI.** `yield` is an operation of the production range
  of the ABI inventory, where the prototype encoded it in `SVC` immediates
  for diagnostics; the dispatch component, which composes `yield_now`,
  provides it.
- **No activation.** The current thread of a CPU is the one that `choose`
  takes, and there is no activation serial
  (`activation_is_single_owner_and_never_schedules_a_blocked_or_dead_thread`
  and `simultaneous_claims_preserve_unique_thread_and_cpu_ownership`).

## Hardware evidence to re-obtain

The prototype ran the QEMU suites of
`tools/src/suites/kernel/scheduler.rs`, preemptive round robin with sleeps,
wake-ups, exits and terminations, of `tools/src/suites/kernel/budget.rs`,
priority budgets, reserved capacity and throttling, and of
`tools/src/suites/kernel/runtime_clock.rs`, the clock under UART load.

- The QEMU tests from EL0 on QEMU virt that the contract's
  [testing obligations](../domains/scheduling/scheduler/contract.md#testing-obligations)
  name, a thread with an exhausted budget not running before its
  replenishment, a thread of a higher class made ready by the timer
  preempting at the timer interrupt, and a control thread running on its
  credit in every period under full load, through the dispatch of the core: the
  case `budget-schedule` of `cargo xtask qemu-boot`, in CI.
- The rest of those suites: the exits and the terminations of threads that run,
  in the case `process-faults`, and of those that wait or sleep, in the case
  `process-end`, both in CI; and, still to be shown, the clock under UART load.

## Not carried over

- The prototype's schedulers themselves, `src/scheduler/mod.rs`,
  `src/scheduler/run.rs` and the code of `src/scheduler/budget`: the
  module is written from the contract, whose error table states what each
  of the prototype's errors became.
- The CPU-local record of `src/arch/aarch64/local.rs`, which `TPIDR_EL1`
  addresses: the module belongs to the ported `src/arch`, but krepi runs on
  one CPU, so the per-CPU record of `percpu` is one static of the image,
  and the binding of a record to each CPU through `TPIDR_EL1` belongs to
  the multicore kernel with its merged image, in release 0.2.
- The foreground transaction adapter of
  `src/arch/aarch64/transaction.rs`: it depends on the transactions of the
  redesigned `src/smp`, and the write entries here change copies that the
  composer commits or discards with its write-set buffer.
- `src/cpu_local.rs`, the integrated state of the prototype that
  `TPIDR_EL1` selects: an area that the porting table does not list, which
  this record classifies as redesigned, and of which nothing is taken.
- The tests of the paths above that are not vectors of this component:
  those of `src/scheduler/budget` that the
  [budget-ledger contract](../domains/scheduling/budget-ledger/contract.md#legacy-test-vectors)
  freezes, which its [record](ledger.md) lists; those of
  `src/objects/tests.rs` and `src/objects/tests/activations.rs` that the
  [objects contract](../domains/objects-capabilities/objects/contract.md#legacy-test-vectors)
  freezes; and the other 15 tests of `src/objects/tests/activations.rs`, of
  activation on several CPUs, of owners that are dying or dead and of
  rejections that another check decides, as the contract's
  [legacy test vectors](../domains/scheduling/scheduler/contract.md#legacy-test-vectors)
  state.
