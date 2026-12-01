module

public import Krepi.SpecProperties.BudgetLedger.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.BudgetLedger.ChargeLemmas
import Krepi.Proofs.BudgetLedger.ReplenishLemmas
import Krepi.Proofs.BudgetLedger.SameTableLemmas

/-!
# Budget ledger: the step that moves no holding

`account` of the composed layer of the `budget-ledger` component, for
general states:

- `account_state` takes a step that succeeds apart: it keeps the creators,
  the loan entries and the object table; it keeps the state well-formed
  and every invariant of the state that holds at every time; it keeps the
  class and the source of every record, and the record of every slot that
  holds no thread, since the charge and the replenishment write only the
  records of slots that their references resolve to;
- `account_step_wellFormed` and `account_step_keeps` export that the step
  keeps the composed state well-formed and every invariant of the composed
  layer, those of its state included; `account_stepBy` gives the action of
  a step of the transition `account`.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.BudgetLedger

open Krepi.Spec.BudgetLedger
open Krepi.Spec.Objects (ObjectRef)

/-- A step that moves no holding, taken apart. -/
theorem account_state {c c' : Composed} {a : Accounting}
    (h : c.apply (.account a) = some (.ok c')) :
    c'.creator = c.creator ∧ c'.lentTo = c.lentTo ∧ c'.state.table = c.state.table ∧
      (c.state.WellFormed → c'.state.WellFormed) ∧
      (c.state.WellFormed → c.state.Holds → c'.state.Holds) ∧
      (∀ i, (c'.state.recordAt i).cls = (c.state.recordAt i).cls ∧
        (c'.state.recordAt i).source = (c.state.recordAt i).source) ∧
      (∀ i, c.allocatedAt i = false → c'.state.recordAt i = c.state.recordAt i) := by
  simp only [Composed.apply] at h
  split at h
  · simp only [Option.some.injEq] at h
    unfold Composed.account at h
    obtain ⟨s, h1, h⟩ := exc_bind_ok.1 h
    rw [exc_mapError_ok] at h1
    rw [exc_pure_ok] at h
    subst h
    refine ⟨rfl, rfl, ?_⟩
    cases a with
    | charge t o since now =>
      simp only at h1
      obtain ⟨ti, oi, hti, hoi, -⟩ := charge_ok h1
      obtain ⟨rfl, -⟩ := resolve_ok hti
      obtain ⟨rfl, -⟩ := resolve_ok hoi
      refine ⟨(charge_frame h1).1, fun hw => charge_wellFormed hw h1,
        fun hw hh => (charge_keeps hw hh h1).2,
        fun i => ⟨(charge_recordAt_fields h1 i).1, (charge_recordAt_fields h1 i).2.2.2.1⟩,
        fun i ha => charge_recordAt_ne h1 ?_ ?_⟩
      · rintro rfl
        rw [sameTable_resolve_allocated (c := c) hti] at ha
        exact absurd ha (by simp)
      · rintro rfl
        rw [sameTable_resolve_allocated (c := c) hoi] at ha
        exact absurd ha (by simp)
    | replenish target now =>
      simp only at h1
      refine ⟨(replenish_frame h1).1, fun hw => replenish_wellFormed hw h1,
        fun hw hh => (replenish_keeps hw hh h1).2,
        fun i => ⟨(replenish_recordAt_fields h1 i).1,
          (replenish_recordAt_fields h1 i).2.2.2.2.1⟩,
        fun i ha => ?_⟩
      cases target with
      | thread r =>
        obtain ⟨ri, hri, -⟩ := replenish_thread_ok h1
        obtain ⟨rfl, -⟩ := resolve_ok hri
        refine replenish_recordAt_ne h1 ?_
        rintro rfl
        rw [sameTable_resolve_allocated (c := c) hri] at ha
        exact absurd ha (by simp)
      | cls k =>
        simp only [State.recordAt, replenish_cls_records h1]
  · exact absurd h (by simp)

/-- The action of a step of the transition `account`. -/
theorem account_stepBy {c c' : Composed} (h : c.StepBy .account c') :
    ∃ a, c.apply (.account a) = some (.ok c') := by
  obtain ⟨act, ha, h⟩ := h
  cases act <;> simp only [Action.transition, reduceCtorEq] at ha
  exact ⟨_, h⟩

theorem account_step_wellFormed {c c' : Composed} {a : Accounting} :
    c.WellFormed → c.apply (.account a) = some (.ok c') → c'.WellFormed := by
  intro hw h
  obtain ⟨hcr, hl, ht, hwf, -⟩ := account_state h
  exact sameTable_wellFormed hw (hwf hw.1) ht (by rw [hcr]) (by rw [hl])

/-- A step that moves no holding keeps the composed state well-formed and
every invariant of the composed layer. -/
theorem account_step_keeps {c c' : Composed} {a : Accounting} :
    c.WellFormed → c.Holds → c.apply (.account a) = some (.ok c') →
      c'.WellFormed ∧ c'.Holds := by
  intro hw hh h
  obtain ⟨hcr, hl, ht, -, hho, hf, hr⟩ := account_state h
  exact ⟨account_step_wellFormed hw h, hho hw.1 hh.1, sameTable_freeCleared ht hcr hl hr hh.2.1,
    sameTable_creatorsLive ht hcr (fun i => (hf i).1) hh.2.2.1,
    sameTable_loansMatch ht hl (fun i => (hf i).2) hh.2.2.2⟩

/-- A step of the transition `account` keeps the composed state well-formed. -/
theorem account_stepBy_wellFormed {c c' : Composed} (hw : c.WellFormed)
    (hs : c.StepBy .account c') : c'.WellFormed := by
  obtain ⟨_, h⟩ := account_stepBy hs
  exact account_step_wellFormed hw h

/-- A step of the transition `account` keeps the composed state well-formed and
every invariant of the composed layer. -/
theorem account_stepBy_keeps {c c' : Composed} (hw : c.WellFormed) (hh : c.Holds)
    (hs : c.StepBy .account c') : c'.WellFormed ∧ c'.Holds := by
  obtain ⟨_, h⟩ := account_stepBy hs
  exact account_step_keeps hw hh h

end Krepi.Proofs.BudgetLedger
