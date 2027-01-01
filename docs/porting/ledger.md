---
source: prototype@ec8305c618a8f4e84e0707fa56beac5673f4675e
paths:
  - src/scheduler/budget/credit.rs
  - src/scheduler/budget/scopes/tests/accounting.rs
  - src/scheduler/budget/scopes/tests/lifecycle.rs
  - src/scheduler/budget/tests.rs
  - src/scheduler/budget/tests/accounting.rs
  - src/scheduler/budget/tests/failures.rs
  - src/scheduler/budget/tests/lifecycle.rs
  - src/scheduler/budget/tests/loan_scopes.rs
  - src/scheduler/budget/tests/loans.rs
  - src/scheduler/budget/tests/waits.rs
destination:
  - kernel/src/ledger.rs
  - kernel/src/ledger
treatment: redesigned
features:
  - krepi.kernel.scheduling
---

# Porting record: kernel/src/ledger.rs

## Summary

The module `ledger` of the provable core `krepi-kernel`, the code of the
[budget-ledger contract](../domains/scheduling/budget-ledger/contract.md):
the ledger of each CPU with its period, its class caps and its class
ledgers, the budget record of each thread slot, the charge, the
replenishment, the admission and release with the holdings of each class,
the loans and their withdrawal, the dispatch credit and the CPU time. It is
new code, written from the contract in the
[provable Rust subset](../conventions/provable-subset.md) and the code
shapes of the [proof path](../domains/scheduling/budget-ledger/proof.md);
no code of the prototype's budget scheduler is taken. What the prototype
gives are the rules that the contract takes as clauses of its own, with
their [references](../domains/scheduling/budget-ledger/contract.md#references),
and the host tests of the ten paths above, 45 of which the contract
freezes as its
[legacy test vectors](../domains/scheduling/budget-ledger/contract.md#legacy-test-vectors);
those that have a case of this component are replayed in
`kernel/src/ledger/tests/results.rs`.

| Legacy path | krepi path |
| --- | --- |
| `src/scheduler/budget/credit.rs`: the arithmetic of a record and its 2 tests | `kernel/src/ledger/accounts.rs`, from the contract; the tests in `kernel/src/ledger/tests/results.rs` |
| `src/scheduler/budget/scopes/tests/accounting.rs`: 8 tests | `kernel/src/ledger/tests/results.rs`, but the vectors without a case, below |
| `src/scheduler/budget/scopes/tests/lifecycle.rs`: 3 tests | `kernel/src/ledger/tests/results.rs` |
| `src/scheduler/budget/tests.rs`: 3 tests | `kernel/src/ledger/tests/results.rs` |
| `src/scheduler/budget/tests/accounting.rs`: 9 tests | `kernel/src/ledger/tests/results.rs` |
| `src/scheduler/budget/tests/failures.rs`: 2 tests | None: the vectors without a case, below |
| `src/scheduler/budget/tests/lifecycle.rs`: 2 tests | `kernel/src/ledger/tests/results.rs` |
| `src/scheduler/budget/tests/loan_scopes.rs`: 2 tests | `kernel/src/ledger/tests/results.rs`, but the vector without a case, below |
| `src/scheduler/budget/tests/loans.rs`: 11 tests | `kernel/src/ledger/tests/results.rs`, but the vector without a case, below |
| `src/scheduler/budget/tests/waits.rs`: 3 tests | `kernel/src/ledger/tests/results.rs` |

## Changes

- **Design.** The module is written from the contract, not from the
  prototype's `BudgetScheduler`: the contract's behaviour changes and its
  error table list what differs from the prototype, among them holdings
  carved class by class in place of CPU scopes, records without counts,
  loans without identities, and the time as an argument that does not
  decrease, which no entry checks.
- **Ledger and scheduler.** The prototype held the budgets with the run
  queues and the states of its threads in one structure. Here the ledger
  holds the budgets alone, and the selection, the time slices, the states
  and the deadlines belong to the scheduler.
- **Layout.** The types and the entries are in `kernel/src/ledger.rs`, and
  the files below `kernel/src/ledger` hold their bodies: the conversion,
  the period and the closed forms in `accounts.rs`, the admission and the
  release in `admission.rs`, the charge, the replenishment and the reads
  in `charging.rs`, the loans in `lending.rs` and the copies of the write
  set in progress in `copies.rs`.
- **Arithmetic.** The prototype's `refill` of `credit.rs` multiplied in
  `u128`, and its `charge` checked each step and returned
  `ClockWentBackwards` or `Overflow`. Here the conversion of a parameter is
  computed in `u128` and narrowed after a comparison, and the charge and
  the replenishment are 64-bit closed forms whose bounds the premises of
  time keep, so they have no error.
- **Per-CPU state.** The ledger of the executing CPU, the object table and
  the write-set buffer come in as arguments; the module has no global
  state, and a write entry changes copies that the composer commits or
  discards with its buffer.

## Tests carried over

The vector file `verification/vectors/scheduling/budget-ledger.vectors`
holds the 39 vectors that this component replays, in 38,918 cases; each has
a test of its own in `kernel/src/ledger/tests/results.rs`, named after the
prototype's test, which asserts the expected output of each case and
writes the results for the comparison with the specification. The expected
outputs are those of the contract's rows, which differ from the
prototype's assertions where its behaviour changes say so.

| Vector | Test |
| --- | --- |
| `scheduler-budget-credit-1` | `active_accounting_matches_independent_tick_oracle` |
| `scheduler-budget-credit-2` | `idle_refill_matches_repeated_capped_credit_without_banking` |
| `scheduler-budget-scopes-accounting-1` | `a_cross_period_stop_matches_independent_credit_at_every_ancestor` |
| `scheduler-budget-scopes-accounting-2` | `sibling_service_charges_the_shared_ancestor_once_per_elapsed_interval` |
| `scheduler-budget-scopes-accounting-3` | `sleep_wait_and_yield_cannot_refill_parent_credit` |
| `scheduler-budget-scopes-accounting-4` | `parent_debt_throttles_replacement_threads_without_harming_other_roots` |
| `scheduler-budget-scopes-accounting-5` | `ancestor_credit_clamps_a_fresh_threads_timer_deadline` |
| `scheduler-budget-scopes-accounting-7` | `huge_idle_gaps_repay_empty_scope_debt_without_banking_credit` |
| `scheduler-budget-scopes-lifecycle-1` | `removing_a_thread_preserves_its_scope_spending_and_reservation_root` |
| `scheduler-budget-scopes-lifecycle-3` | `partial_period_spending_prevents_scope_recreation_before_replenishment` |
| `scheduler-budget-scopes-lifecycle-7` | `maximum_tree_depth_has_bounded_charging_and_cleanup` |
| `scheduler-budget-4` | `a_high_class_cannot_borrow_unused_lower_class_capacity` |
| `scheduler-budget-6` | `no_positive_credit_accumulates_after_many_idle_periods` |
| `scheduler-budget-8` | `epoch_offsets_align_replenishment_to_one_shared_period` |
| `scheduler-budget-accounting-1` | `same_period_overrun_is_charged_and_repaid_before_full_credit_returns` |
| `scheduler-budget-accounting-2` | `stop_across_many_boundaries_matches_explicit_split_charges` |
| `scheduler-budget-accounting-3` | `first_boundary_does_not_forget_service_in_the_final_period` |
| `scheduler-budget-accounting-4` | `exact_boundary_replenishes_after_charging_the_old_period` |
| `scheduler-budget-accounting-5` | `short_yields_and_immediate_sleeps_never_refresh_credit` |
| `scheduler-budget-accounting-6` | `sleeping_preserves_spending_and_period_debt_before_waking` |
| `scheduler-budget-accounting-7` | `every_stop_reason_charges_even_when_before_the_timer_deadline` |
| `scheduler-budget-accounting-8` | `another_thread_and_class_refill_as_idle_while_active_thread_carries_debt` |
| `scheduler-budget-accounting-9` | `trillion_period_active_gap_is_accounted_without_period_iteration` |
| `scheduler-budget-lifecycle-3` | `termination_and_removal_preserve_class_spending_for_new_threads` |
| `scheduler-budget-lifecycle-4` | `removed_thread_debt_remains_in_class_ledger_until_repaid` |
| `scheduler-budget-loan-scopes-1` | `borrowed_execution_debits_caller_ancestors_and_retains_debt_after_recreation` |
| `scheduler-budget-loans-1` | `one_context_bills_caller_and_keeps_service_credit_separate` |
| `scheduler-budget-loans-2` | `nested_priority_is_clipped_at_each_hop_but_charges_original_class` |
| `scheduler-budget-loans-3` | `withdrawal_of_outer_call_detaches_downstream_without_automatic_relending` |
| `scheduler-budget-loans-4` | `exhausted_loan_cannot_fall_back_to_own_credit_or_duplicate_refill` |
| `scheduler-budget-loans-5` | `late_stop_keeps_all_cross_period_debt_on_original_context` |
| `scheduler-budget-loans-7` | `exact_receipts_and_attached_lifecycle_reject_without_mutation` |
| `scheduler-budget-loans-8` | `self_cycles_and_unauthorized_services_fail_atomically` |
| `scheduler-budget-loans-9` | `depth_is_bounded_and_all_downstream_edges_are_withdrawn` |
| `scheduler-budget-loans-10` | `class_pairs_never_double_bill_or_move_consumption_to_inherited_priority` |
| `scheduler-budget-loans-11` | `second_donor_cannot_reuse_an_existing_recipient_or_identity` |
| `scheduler-budget-waits-1` | `external_wait_keeps_credit_and_cannot_launder_repeated_short_dispatches` |
| `scheduler-budget-waits-2` | `waiting_spans_periods_without_auto_wake_or_accumulating_unused_credit` |
| `scheduler-budget-waits-3` | `waiting_wake_after_one_period_keeps_unpaid_debt_and_reservation` |

A name keeps the prototype's words for what the contract's row restates:
an ancestor or a scope of the name is the record or the class ledger of
the row, and a reservation is the holding of the creator.

Replayed in part, as the contract's rows state: the deadlines and the
selections of a row are the scheduler's, and the records, the class
ledgers, the dispatch credits and the CPU times of the row are replayed
here; the scheduler's tests replay the rest of the same rows, as its
[porting record](scheduler.md#tests-carried-over) lists.

- `scheduler-budget-scopes-accounting-1`, `-3`, `-4` and `-5`;
- `scheduler-budget-6` and `scheduler-budget-8`;
- `scheduler-budget-accounting-1`, `-2` and `-6`;
- `scheduler-budget-lifecycle-3` and `-4`;
- `scheduler-budget-loans-1`, `-4` and `-10`.

Without a case, as the contract's rows state:

- `scheduler-budget-scopes-accounting-6`: the test sets the spending of a
  scope to $2^{64} - 1$; there is no scope, and the `spent` of a record
  and of a class stays below $2^{63}$, so a charge does not overflow.
- `scheduler-budget-scopes-accounting-8`: a time before the last, the
  prototype's `ClockWentBackwards`, and a time of $2^{64} - 1$, its
  `Overflow`, lie outside the premises of time, which no entry checks.
- `scheduler-budget-failures-7`: the selection at $2^{64} - 2$, the
  prototype's `Overflow`, lies outside the premise that a time stays below
  $2^{63}$, under which the end of every period is representable.
- `scheduler-budget-failures-8`: the test sets a count to $2^{64} - 1$;
  the `spent` and `cpu` of a record and the `spent` of a class stay below
  $2^{63}$, and the prototype's counts of preemptions, late stops and
  replenishments are not kept.
- `scheduler-budget-loan-scopes-2`: the test sets the prototype's count of
  charged ticks, which no record keeps, to $2^{64} - 1$; the `spent` of a
  record stays below $2^{63}$.
- `scheduler-budget-loans-6`: a dispatch is charged to the context that it
  had at its start, and `requeue` of the scheduler charges it up to a
  change of its loan, so no change erases a charge and the prototype's
  refusals during an unsettled dispatch, `Busy` for a withdrawal, a
  reconciliation, a change of the ceiling and a loan, do not exist; the
  ceiling is set at admission.

The two cases of `scheduler-budget-credit-2` with `spent`, budget and
boundaries of $2^{64} - 1$ lie outside the premises of time and the bounds
of a record, and have no line.

## Behaviour changes

Each behaviour change of the contract is fixed by the vectors that it
changes, in `kernel/src/ledger/tests/results.rs`, and by the tests of the
module:

- **Holdings by class.** An admission carves the budget of a thread and
  its holdings of the lower classes from its creator's holdings of the
  same classes, and the release returns them, where the prototype's scopes
  took the class of their parent and charged every ancestor
  (`admission_carves_each_class_from_its_holding` and
  `holdings_and_unallocated_holdings_add_up_to_the_caps` of
  `kernel/src/ledger/tests/admission.rs`, and ex4 of
  `kernel/src/ledger/tests/examples.rs`).
- **The root once.** The root's thread is admitted once, with every cap,
  also when every cap is 0 (`the_root_is_admitted_once`).
- **A change within a dispatch.** An admission or a release by the thread
  that runs, and a loan or a withdrawal during a dispatch, follow the
  charge of `requeue`, where the prototype refused a change during an
  unsettled dispatch with `Busy`
  (`a_change_of_the_budget_within_a_dispatch_is_charged_in_parts` of
  `kernel/src/ledger/tests/admission.rs` and
  `a_loan_within_a_dispatch_charges_each_part_to_its_context` of
  `kernel/src/ledger/tests/lending.rs`).
- **Loans without identities.** A withdrawal without a source gives
  `none`, where the prototype refused a stale loan identity
  (`scheduler-budget-loans-3`); a loan back to the lender or to the owner
  of its context is `OutstandingLoan`, where the prototype gave
  `LoanCycle` (`scheduler-budget-loans-8`).
- **Time and counts.** The time is an argument that no entry checks, and a
  record keeps no count, so the prototype's `ClockWentBackwards` and its
  overflows of counts and times have no case (the vectors without a case,
  above); `outcomes_depend_on_the_times_passed_alone` of
  `kernel/src/ledger/tests/arithmetic.rs` fixes that an outcome depends on
  the times and parameters passed alone.
- **Caps up to the period.** The caps and the margin may add up to the
  period, where the prototype required the caps to be below it
  (`the_caps_and_the_margin_fit_the_period`).
- **No change on failure.** Every error leaves every record, class ledger
  and holding as before, compared field by field
  (`every_error_changes_nothing` of `kernel/src/ledger/tests/writes.rs`).

## Hardware evidence to re-obtain

The prototype ran the QEMU suites of `tools/src/suites/kernel/budget.rs`,
priority budgets, reserved capacity, replenishment, throttling and overrun
debt, and of `tools/src/suites/kernel/lending.rs`, loans along delivered
call chains.

- The QEMU test that the contract's
  [testing obligations](../domains/scheduling/budget-ledger/contract.md#testing-obligations)
  name, the boot with the platform parameters of QEMU virt and a thread
  that spins from EL0, charged by the scheduler's preemption, through the
  dispatch of the core: the case `budget-schedule` of `cargo xtask qemu-boot`,
  in CI, which also shows the loan of a call by its effect, a server that runs
  beyond its own budget in a period.
- The rest of those suites, exact credit, longer chains and overrun debt: host
  tests alone show them.

## Not carried over

- The prototype's budget scheduler itself, `src/scheduler/budget/mod.rs`,
  `admission.rs`, `loans.rs`, `run.rs`, `scopes.rs` and the code of
  `scopes/` and of `credit.rs`: the module is written from the contract,
  whose error table states what each of the prototype's errors became.
- The tests of the ten paths that the contract does not freeze here and
  the other tests of `src/scheduler`: 69 tests, which are vectors of the
  [scheduler contract](../domains/scheduling/scheduler/contract.md#legacy-test-vectors).
