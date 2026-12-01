module

public import Krepi.SpecProperties.BudgetLedger.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.BudgetLedger.ComposedInitLemmas
import Krepi.Proofs.BudgetLedger.ComposedBootLemmas
import Krepi.Proofs.BudgetLedger.ComposedSpawnLemmas
import Krepi.Proofs.BudgetLedger.ComposedReapLemmas
import Krepi.Proofs.BudgetLedger.DeliverLemmas
import Krepi.Proofs.BudgetLedger.FinishLemmas
import Krepi.Proofs.BudgetLedger.AccountLemmas

/-!
# Budget ledger: the reachable states of the composed layer

Lemmas about `Composed.Reachable` of the specification of the
`budget-ledger` component:

- `composedReachable_step_keeps`: a successful transition, any of the six,
  keeps the state well-formed and every invariant of the composed layer
  (`Composed.Holds`, which contains those of the state), from the lemma of
  each transition;
- `composedReachable_keeps`: every reachable state is well-formed and holds
  every invariant of the composed layer, by induction over
  `Composed.Reachable`, from the state after `ObjectTable::new` and
  `Ledger::new` (`composedInit_keeps`) and the step.

The induction invariant is `Composed.WellFormed ∧ Composed.Holds` as the
specification states it; no other invariant is needed.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.BudgetLedger

open Krepi.Spec.BudgetLedger

/-- A successful transition of the composed layer keeps the state
well-formed and every invariant of the composed layer. -/
theorem composedReachable_step_keeps {c c' : Composed} (hw : c.WellFormed) (hh : c.Holds)
    (h : Composed.Step c c') : c'.WellFormed ∧ c'.Holds := by
  obtain ⟨a, ha⟩ := h
  cases a with
  | bootRoot => exact bootRoot_step_keeps hw hh ha
  | spawn => exact spawn_step_keeps hw hh ha
  | reap => exact reap_step_keeps hw hh ha
  | deliver => exact deliver_step_keeps hw hh ha
  | finish => exact finish_step_keeps hw hh ha
  | account => exact account_step_keeps hw hh ha

/-- Every reachable state of the composed layer is well-formed and holds
every invariant of the composed layer. -/
theorem composedReachable_keeps {c : Composed} (h : Composed.Reachable c) :
    c.WellFormed ∧ c.Holds := by
  induction h with
  | init ht hl => exact composedInit_keeps ht hl
  | step _ hst ih => exact composedReachable_step_keeps ih.1 ih.2 hst

end Krepi.Proofs.BudgetLedger
