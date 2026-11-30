module

public import Krepi.SpecProperties.BudgetLedger.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.BudgetLedger.InitLemmas

/-!
# Budget ledger: the initial state of the composed layer

The state of the composed layer of the specification of the `budget-ledger`
component after `ObjectTable::new` and `Ledger::new`: every record is
cleared, and no thread slot has a creator or a loan entry. It is
well-formed, and every invariant of the composed layer holds on it
(`composedInit_keeps`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.BudgetLedger

open Krepi.Spec.BudgetLedger
open Krepi.Spec.Objects (ObjectTable)

/-- An entry of a list of `none` entries. -/
theorem composedInit_getD_replicate {α : Type} (n j : Nat) :
    (List.replicate n (none : Option α)).getD j none = none := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

/-- No thread slot of the initial state has a creator. -/
theorem composedInit_creatorAt (t : ObjectTable) (l : Ledger) (j : Nat) :
    (Composed.init t l).creatorAt j = none :=
  composedInit_getD_replicate _ j

/-- No thread slot of the initial state has lent its context. -/
theorem composedInit_lentAt (t : ObjectTable) (l : Ledger) (j : Nat) :
    (Composed.init t l).lentAt j = none :=
  composedInit_getD_replicate _ j

/-- Every record of the initial state is cleared. -/
theorem composedInit_recordAt (t : ObjectTable) (l : Ledger) (j : Nat) :
    (Composed.init t l).state.recordAt j = Record.cleared :=
  init_recordAt l t j

/-- The state after `ObjectTable::new` and `Ledger::new` is well-formed, and
every invariant of the composed layer holds on it. -/
theorem composedInit_keeps {caps : Krepi.Spec.Objects.Capacities} {first : UInt64}
    {st : Krepi.Spec.Objects.Storage} {t : ObjectTable} {p : Parameters} {f now : UInt64}
    {l : Ledger} (_ht : ObjectTable.new caps first st = .ok t) (hl : Ledger.new p f now = .ok l) :
    (Composed.init t l).WellFormed ∧ (Composed.init t l).Holds := by
  obtain ⟨hw, hh, -⟩ := new_init hl t
  refine ⟨⟨hw, by simp [Composed.init, Composed.slots], by simp [Composed.init, Composed.slots]⟩,
    hh, fun j _ _ => ⟨composedInit_recordAt t l j, composedInit_creatorAt t l j,
      composedInit_lentAt t l j⟩, fun j _ => ?_, fun j _ => ⟨?_, ?_, ?_⟩⟩
  · simp [Composed.creatorOk, composedInit_creatorAt]
  · simp [Composed.loanOk, composedInit_lentAt]
  · simp [Composed.lendersOf, composedInit_lentAt, composedInit_recordAt]
  · simp [Composed.sourceLive, composedInit_recordAt]

end Krepi.Proofs.BudgetLedger
