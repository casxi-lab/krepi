module

public import Krepi.SpecProperties.BudgetLedger.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.BudgetLedger.FrameLemmas
import Krepi.Proofs.BudgetLedger.LendLemmas
import Krepi.Proofs.BudgetLedger.SameTableLemmas

/-!
# Budget ledger: the delivery of a call

`deliver` of the composed layer of the `budget-ledger` component, for
general states:

- `deliver_ok` takes a delivery that succeeds apart: the loan succeeds on
  the state, neither the lender nor the borrower has lent its context, and
  the loan of the lender to the borrower is recorded;
- `deliver_lentContext`: the context that the composed layer says a lender
  lends is the one that `lend` gives the borrower;
- `deliver_step_wellFormed` and `deliver_step_keeps` export that a delivery
  keeps the composed state well-formed and every invariant of the composed
  layer, those of its state included; `deliver_stepBy` gives the action of
  a step of the transition `deliver`.

The loan changes only the record of the borrower, which had no source and
no lender, and the loan entry of the lender, which was empty: the borrower
gets its one lender, and no other count of lenders changes.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.BudgetLedger

open Krepi.Spec.BudgetLedger
open Krepi.Spec.Objects (ObjectRef)

/-- A delivery that succeeds, taken apart. -/
theorem deliver_ok {c c' : Composed} {a b : ObjectRef}
    (h : c.apply (.deliver a b) = some (.ok c')) :
    ∃ s, c.state.lend a b = .ok s ∧ c.lentAt a.slot.toNat = none ∧
      c.lentAt b.slot.toNat = none ∧
      c' = { c with state := s, lentTo := c.lentTo.set a.slot.toNat (some b.slot.toNat) } := by
  simp only [Composed.apply] at h
  split at h
  · simp only [Option.some.injEq] at h
    unfold Composed.deliver at h
    obtain ⟨s, h1, h⟩ := exc_bind_ok.1 h
    rw [exc_mapError_ok] at h1
    simp only at h
    split at h
    · exact absurd h (exc_throw_bind_ne _ _ _)
    rename_i hc
    simp only [Bool.or_eq_true, not_or, Option.isSome_iff_ne_none, ne_eq, Decidable.not_not] at hc
    rw [exc_pure_ok] at h
    exact ⟨s, h1, hc.1, hc.2, h.symm⟩
  · exact absurd h (by simp)

/-- The context that the composed layer says the thread of a slot lends is
the one that `lend` lends for a reference that resolves to that slot. -/
theorem deliver_lentContext {c : Composed} {a : ObjectRef} {li : Nat}
    (h : c.state.resolve a = .ok li) :
    c.lentContext li =
      ⟨(lentContext a (c.state.recordAt li)).1, (lentContext a (c.state.recordAt li)).2⟩ := by
  unfold Composed.lentContext lentContext
  cases (c.state.recordAt li).source with
  | none => simp only [threadRef_of_resolve h]
  | some src => rfl

/-- The action of a step of the transition `deliver`. -/
theorem deliver_stepBy {c c' : Composed} (h : c.StepBy .deliver c') :
    ∃ a b, c.apply (.deliver a b) = some (.ok c') := by
  obtain ⟨act, ha, h⟩ := h
  cases act <;> simp only [Action.transition, reduceCtorEq] at ha
  exact ⟨_, _, h⟩

theorem deliver_step_wellFormed {c c' : Composed} {lender borrower : ObjectRef} :
    c.WellFormed → c.apply (.deliver lender borrower) = some (.ok c') → c'.WellFormed := by
  intro hw h
  obtain ⟨s, hs, -, -, rfl⟩ := deliver_ok h
  have hws := lend_wellFormed hw.1 hs
  obtain ⟨li, bi, oi, -, -, -, -, -, -, -, rfl⟩ := lend_ok hs
  exact sameTable_wellFormed hw hws rfl rfl (List.length_set ..)

/-- A delivery keeps every free slot holding nothing: the lender and the
borrower hold threads. -/
private theorem deliver_freeCleared {c : Composed} {a b : ObjectRef} {r : Record}
    (hh : c.Holds) (ha : c.state.resolve a = .ok a.slot.toNat)
    (hb : c.state.resolve b = .ok b.slot.toNat) :
    ({ c with
        state := c.state.setRecord b.slot.toNat r
        lentTo := c.lentTo.set a.slot.toNat (some b.slot.toNat) } : Composed).FreeCleared := by
  intro i hi hfree
  have hfree' : c.allocatedAt i = false := hfree
  have hia : i ≠ a.slot.toNat := by
    rintro rfl
    rw [sameTable_resolve_allocated ha] at hfree'
    exact absurd hfree' (by simp)
  have hib : i ≠ b.slot.toNat := by
    rintro rfl
    rw [sameTable_resolve_allocated hb] at hfree'
    exact absurd hfree' (by simp)
  obtain ⟨h1, h2, h3⟩ := hh.2.1 i hi hfree'
  refine ⟨by rw [recordAt_setRecord_ne _ _ hib]; exact h1, h2, ?_⟩
  simp only [Composed.lentAt, sameTable_getD_set, hia, false_and, ↓reduceIte]
  exact h3

/-- A delivery keeps the loans matching the sources. -/
private theorem deliver_loansMatch {c : Composed} {a b : ObjectRef} {oi : Nat}
    (hw : c.WellFormed) (hh : c.Holds) (ha : c.state.resolve a = .ok a.slot.toNat)
    (hb : c.state.resolve b = .ok b.slot.toNat)
    (ho : c.state.resolve (lentContext a (c.state.recordAt a.slot.toNat)).1 = .ok oi)
    (hsrc : (c.state.recordAt b.slot.toNat).source = none) (hba : b.slot.toNat ≠ a.slot.toNat)
    (hla : c.lentAt a.slot.toNat = none) (hlb : c.lentAt b.slot.toNat = none) :
    ({ c with
        state := c.state.setRecord b.slot.toNat
          (lendRecord (c.state.recordAt b.slot.toNat) a (c.state.recordAt a.slot.toNat))
        lentTo := c.lentTo.set a.slot.toNat (some b.slot.toNat) } : Composed).LoansMatch := by
  generalize hc' : ({ c with
      state := c.state.setRecord b.slot.toNat
        (lendRecord (c.state.recordAt b.slot.toNat) a (c.state.recordAt a.slot.toNat))
      lentTo := c.lentTo.set a.slot.toNat (some b.slot.toNat) } : Composed) = c'
  generalize hL : a.slot.toNat = L at *
  generalize hB : b.slot.toNat = B at *
  have ht : c'.state.table = c.state.table := by rw [← hc']; rfl
  have hBl : B < c.state.records.length := resolve_lt hw.1 hb
  have hLl : L < c.lentTo.length := by rw [hw.2.2]; exact (resolve_ok ha).2.1
  have hrec : ∀ x, x ≠ B → c'.state.recordAt x = c.state.recordAt x := fun x hx => by
    rw [← hc']; exact recordAt_setRecord_ne _ _ hx
  have hrecB : c'.state.recordAt B =
      lendRecord (c.state.recordAt B) a (c.state.recordAt L) := by
    rw [← hc']; exact recordAt_setRecord_self hBl _
  have hlent : ∀ x, c'.lentAt x = if x = L then some B else c.lentAt x := fun x => by
    rw [← hc']
    simp only [Composed.lentAt, sameTable_getD_set, hLl, and_true]
  have hctx : c'.lentContext L = c.lentContext L :=
    sameTable_lentContext ht (by rw [hrec L (Ne.symm hba)])
  intro i hi
  rw [sameTable_slots ht] at hi
  obtain ⟨h1, h2, h3⟩ := hh.2.2.2 i hi
  refine ⟨?_, ?_, ?_⟩
  · -- the loan of slot `i`
    unfold Composed.loanOk
    rw [hlent]
    by_cases hiL : i = L
    · subst hiL
      simp [hrecB, hctx, deliver_lentContext ha, hba]
    · simp only [hiL, ite_false]
      unfold Composed.loanOk at h1
      cases hx : c.lentAt i with
      | none => rfl
      | some j =>
        simp only [hx, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h1 ⊢
        have hjB : j ≠ B := by
          rintro rfl
          rw [hsrc] at h1
          exact absurd h1.2 (by simp)
        have hiB : i ≠ B := by
          rintro rfl
          rw [hlb] at hx
          exact absurd hx (by simp)
        rw [hrec j hjB, sameTable_lentContext ht (by rw [hrec i hiB])]
        exact h1
  · -- the lenders of slot `i`
    unfold Composed.lendersOf at h2 ⊢
    rw [sameTable_slots ht]
    by_cases hiB : i = B
    · subst hiB
      rw [hrecB]
      simp only [hsrc, Option.isSome_none, Bool.false_eq_true, ite_false] at h2
      simp only [Option.isSome_some, ite_true]
      refine sameTable_countP_range_one (by rw [← hw.2.2]; exact hLl) fun x => ?_
      rw [hlent]
      by_cases hxL : x = L
      · simp [hxL]
      · simp only [hxL, ite_false, beq_iff_eq, iff_false]
        intro hxi
        have hx := sameTable_lentAt_lt hxi
        rw [hw.2.2] at hx
        exact absurd h2 (Nat.ne_of_gt
          (List.countP_pos_iff.2 ⟨x, List.mem_range.2 hx, by simp [hxi]⟩))
    · rw [hrec i hiB, ← h2]
      refine List.countP_congr fun x _ => ?_
      rw [hlent]
      by_cases hxL : x = L
      · subst hxL
        simp [hla, Ne.symm hiB]
      · simp [hxL]
  · -- the owner of the source of slot `i` lives
    by_cases hiB : i = B
    · subst hiB
      simp only [Composed.sourceLive, hrecB, lendRecord, resolve_of_table ht, ho]
    · rw [sameTable_sourceLive ht (by rw [hrec i hiB])]
      exact h3

/-- A delivery keeps the composed state well-formed and every invariant of
the composed layer. -/
theorem deliver_step_keeps {c c' : Composed} {lender borrower : ObjectRef} :
    c.WellFormed → c.Holds → c.apply (.deliver lender borrower) = some (.ok c') →
      c'.WellFormed ∧ c'.Holds := by
  intro hw hh h
  refine ⟨deliver_step_wellFormed hw h, ?_⟩
  obtain ⟨s, hs, hla, hlb, rfl⟩ := deliver_ok h
  have hst := (lend_keeps hw.1 hh.1 hs).2
  obtain ⟨li, bi, oi, hli, hbi, hoi, hsrc, hbl, -, -, rfl⟩ := lend_ok hs
  obtain ⟨rfl, -⟩ := resolve_ok hli
  obtain ⟨rfl, -⟩ := resolve_ok hbi
  refine ⟨hst, deliver_freeCleared hh hli hbi, ?_,
    deliver_loansMatch hw hh hli hbi hoi hsrc hbl hla hlb⟩
  refine sameTable_creatorsLive (c := c) rfl rfl (fun i => ?_) hh.2.2.1
  rw [recordAt_setRecord]
  split
  · rename_i hi
    rw [hi.1]
  · rfl

/-- A step of the transition `deliver` keeps the composed state well-formed. -/
theorem deliver_stepBy_wellFormed {c c' : Composed} (hw : c.WellFormed)
    (hs : c.StepBy .deliver c') : c'.WellFormed := by
  obtain ⟨_, _, h⟩ := deliver_stepBy hs
  exact deliver_step_wellFormed hw h

/-- A step of the transition `deliver` keeps the composed state well-formed and
every invariant of the composed layer. -/
theorem deliver_stepBy_keeps {c c' : Composed} (hw : c.WellFormed) (hh : c.Holds)
    (hs : c.StepBy .deliver c') : c'.WellFormed ∧ c'.Holds := by
  obtain ⟨_, _, h⟩ := deliver_stepBy hs
  exact deliver_step_keeps hw hh h

end Krepi.Proofs.BudgetLedger
