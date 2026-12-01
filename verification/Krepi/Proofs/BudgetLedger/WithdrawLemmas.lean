module

public import Krepi.SpecProperties.BudgetLedger.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.BudgetLedger.FrameLemmas

/-!
# Budget ledger: withdrawal

`withdraw` of the specification of the `budget-ledger` component, for
general states:

- `withdraw_ok` takes a withdrawal that succeeds apart: the borrower
  resolves to `bi`, and either its record has no source, the result is
  `none` and the state is unchanged, or it has one, the result is
  `withdrawn` and the state is the one with the record `withdrawnRecord` in
  `bi`, without a source and with its own class as effective class;
- `withdraw_eq`: where the loans have their shape, the state after a
  withdrawal is in both cases the one with `withdrawnRecord` in `bi`
  (`setRecord_recordAt_self` writes a slot with its own record);
- `withdraw_wellFormed` and `withdraw_keeps` export that a withdrawal keeps
  the state well-formed, and every invariant that holds at every time on a
  well-formed state where all of them hold;
- `withdraw_bounded` keeps the bounds at every time.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.BudgetLedger

open Krepi.Spec.BudgetLedger
open Krepi.Spec.Objects (ObjectRef)

/-- The record of a borrower after a withdrawal: no source, and its own
class as effective class. -/
abbrev withdrawnRecord (r : Record) : Record := { r with source := none, effective := r.cls }

/-- A withdrawal that succeeds: the borrower resolves to `bi`; without a
source the result is `none` and the state is unchanged, and with one the
result is `withdrawn` and the state has `withdrawnRecord` in `bi`. -/
theorem withdraw_ok {s s' : State} {b : ObjectRef} {w : Withdrawal}
    (h : s.withdraw b = .ok (w, s')) :
    ∃ bi, s.resolve b = .ok bi ∧
      ((s.recordAt bi).source = none ∧ w = .none ∧ s' = s ∨
        (s.recordAt bi).source ≠ none ∧ w = .withdrawn ∧
          s' = s.setRecord bi (withdrawnRecord (s.recordAt bi))) := by
  unfold State.withdraw at h
  rw [exc_bind_ok] at h
  obtain ⟨bi, hbi, h⟩ := h
  refine ⟨bi, hbi, ?_⟩
  simp only at h
  split at h
  · rename_i hs
    rw [exc_pure_ok, Prod.mk.injEq] at h
    exact Or.inl ⟨hs, h.1.symm, h.2.symm⟩
  · rename_i src hs
    rw [exc_pure_ok, Prod.mk.injEq] at h
    exact Or.inr ⟨by rw [hs]; simp, h.1.symm, h.2.symm⟩

/-- Writing a slot with its own record changes nothing. -/
theorem setRecord_recordAt_self (s : State) (i : Nat) : s.setRecord i (s.recordAt i) = s := by
  by_cases hi : i < s.records.length
  · rw [recordAt_of_lt hi]
    simp only [State.setRecord, List.set_getElem_self]
  · exact setRecord_of_le (by omega) _

/-- Where the loans have their shape, a withdrawal gives the state with
`withdrawnRecord` in the slot of the borrower, whether it had a source or
not. -/
theorem withdraw_eq {s s' : State} {b : ObjectRef} {w : Withdrawal} (hl : s.LoansShaped)
    (h : s.withdraw b = .ok (w, s')) :
    ∃ bi, s.resolve b = .ok bi ∧ s' = s.setRecord bi (withdrawnRecord (s.recordAt bi)) := by
  obtain ⟨bi, hbi, hc⟩ := withdraw_ok h
  refine ⟨bi, hbi, ?_⟩
  rcases hc with ⟨hs, -, he'⟩ | ⟨-, -, rfl⟩
  · have he := loansShaped_recordAt hl bi
    simp only [Record.loanShaped, hs, beq_iff_eq] at he
    have hr : withdrawnRecord (s.recordAt bi) = s.recordAt bi := by
      generalize s.recordAt bi = r at hs he
      cases r
      simp_all
    rw [he', hr, setRecord_recordAt_self]
  · rfl

theorem withdraw_wellFormed {s s' : State} {b : ObjectRef} {w : Withdrawal} (hw : s.WellFormed)
    (h : s.withdraw b = .ok (w, s')) : s'.WellFormed := by
  obtain ⟨bi, -, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩⟩ := withdraw_ok h
  · exact hw
  · exact wellFormed_setRecord hw _ _

/-- A withdrawal keeps the state well-formed and every invariant that holds
at every time: the borrower has no source and its own class as effective
class again. -/
theorem withdraw_keeps {s s' : State} {b : ObjectRef} {w : Withdrawal} (hw : s.WellFormed)
    (hh : s.Holds) (h : s.withdraw b = .ok (w, s')) : s'.WellFormed ∧ s'.Holds := by
  refine ⟨withdraw_wellFormed hw h, ?_⟩
  obtain ⟨bi, -, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩⟩ := withdraw_ok h
  · exact hh
  · exact holds_setRecord hh (fun _ => rfl) rfl (loanShaped_withdrawn _)
      (pendingZero_recordAt hh.2.2.2.2 bi)

/-- A withdrawal keeps the bounds at every time: it writes no `spent`, `cpu`
or stamp. -/
theorem withdraw_bounded {s s' : State} {b : ObjectRef} {w : Withdrawal} {t : Nat}
    (hb : s.Bounded t) (h : s.withdraw b = .ok (w, s')) : s'.Bounded t := by
  obtain ⟨bi, -, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩⟩ := withdraw_ok h
  · exact hb
  · exact bounded_setRecord hb (r := withdrawnRecord (s.recordAt bi)) (bounded_recordAt hb bi) bi

end Krepi.Proofs.BudgetLedger
