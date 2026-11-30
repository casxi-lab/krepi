module

public import Krepi.SpecProperties.BudgetLedger.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.BudgetLedger.FrameLemmas

/-!
# Budget ledger: lending

`lend` of the specification of the `budget-ledger` component, for general
states:

- `lend_ok` takes a loan that succeeds apart: the lender resolves to `li`,
  the borrower to `bi` and the owner of the lent context to `oi` (the lender
  itself when it has no source); the borrower has no source and is neither
  the lender nor that owner; the depth is at most `MAX_LOAN_DEPTH`; and the
  state is the one with the borrowed record `lendRecord` in `bi`;
- `lentContext_depth_pos`: the depth of a lent context is at least 1;
- `lend_wellFormed` and `lend_keeps` export that a loan keeps the state
  well-formed, and every invariant that holds at every time on a
  well-formed state where all of them hold;
- `lend_bounded` keeps the bounds at every time.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.BudgetLedger

open Krepi.Spec.BudgetLedger
open Krepi.Spec.Objects (ObjectRef)

/-- The record of a borrower `b` after a loan from the lender `lender` whose
record is `lrec`: the lent context as its source, and the effective class of
a borrower. -/
abbrev lendRecord (b : Record) (lender : ObjectRef) (lrec : Record) : Record :=
  { b with source := some ⟨(lentContext lender lrec).1, (lentContext lender lrec).2⟩,
           effective := borrowedEffective b lrec.effective }

/-- The depth of a lent context is at least 1. -/
theorem lentContext_depth_pos (lender : ObjectRef) (r : Record) : 1 ≤ (lentContext lender r).2 := by
  unfold lentContext
  split <;> simp

/-- Without a source the lender lends its own context at depth 1. -/
theorem lentContext_of_none {lender : ObjectRef} {r : Record} (h : r.source = none) :
    lentContext lender r = (lender, 1) := by
  simp [lentContext, h]

/-- With a source the lender lends the context of its source one level
deeper. -/
theorem lentContext_of_some {lender : ObjectRef} {r : Record} {src : Source}
    (h : r.source = some src) : lentContext lender r = (src.owner, src.depth + 1) := by
  simp [lentContext, h]

/-- A loan that succeeds: the lender resolves to `li`, the borrower to `bi`
and the owner of the lent context to `oi`; the borrower has no source and is
neither the lender nor that owner; the depth is at most `MAX_LOAN_DEPTH`;
and the state is the one with the borrowed record in `bi`. -/
theorem lend_ok {s s' : State} {a b : ObjectRef} (h : s.lend a b = .ok s') :
    ∃ li bi oi, s.resolve a = .ok li ∧ s.resolve b = .ok bi ∧
      s.resolve (lentContext a (s.recordAt li)).1 = .ok oi ∧
      (s.recordAt bi).source = none ∧ bi ≠ li ∧ bi ≠ oi ∧
      (lentContext a (s.recordAt li)).2 ≤ MAX_LOAN_DEPTH ∧
      s' = s.setRecord bi (lendRecord (s.recordAt bi) a (s.recordAt li)) := by
  unfold State.lend at h
  rw [exc_bind_ok] at h
  obtain ⟨li, hli, h⟩ := h
  rw [exc_bind_ok] at h
  obtain ⟨bi, hbi, h⟩ := h
  simp only at h
  generalize hp : lentContext a (s.recordAt li) = p at h
  obtain ⟨o, d⟩ := p
  simp only at h
  split at h <;>
  · rename_i hn
    rw [exc_bind_ok] at h
    obtain ⟨oi, hoi, h⟩ := h
    have hres : s.resolve o = .ok oi := by
      first
      | exact hoi
      | have hsrc : (s.recordAt li).source = none := by simpa using hn
        rw [lentContext_of_none hsrc, Prod.mk.injEq] at hp
        obtain ⟨rfl, -⟩ := hp
        rw [exc_pure_ok] at hoi
        rw [← hoi]
        exact hli
    split at h
    · exact absurd h (exc_throw_bind_ne _ _ _)
    rename_i hs
    split at h
    · exact absurd h (exc_throw_bind_ne _ _ _)
    rename_i hd
    simp only [Bool.or_eq_true, not_or] at hs
    rw [exc_pure_ok] at h
    refine ⟨li, bi, oi, hli, hbi, by rw [hp]; exact hres, by simpa using hs.1.1,
      by simpa using hs.1.2, by simpa using hs.2, by rw [hp]; omega, ?_⟩
    rw [← h, lendRecord, hp]

theorem lend_wellFormed {s s' : State} {a b : ObjectRef} (hw : s.WellFormed)
    (h : s.lend a b = .ok s') : s'.WellFormed := by
  obtain ⟨li, bi, oi, -, -, -, -, -, -, -, rfl⟩ := lend_ok h
  exact wellFormed_setRecord hw _ _

/-- A loan keeps the state well-formed and every invariant that holds at
every time: it moves no holding, and the depth of the new source is from 1
to `MAX_LOAN_DEPTH`. -/
theorem lend_keeps {s s' : State} {a b : ObjectRef} (hw : s.WellFormed) (hh : s.Holds)
    (h : s.lend a b = .ok s') : s'.WellFormed ∧ s'.Holds := by
  refine ⟨lend_wellFormed hw h, ?_⟩
  obtain ⟨li, bi, oi, -, -, -, -, -, -, hd, rfl⟩ := lend_ok h
  have h1 := lentContext_depth_pos a (s.recordAt li)
  refine holds_setRecord hh (fun _ => rfl) rfl ?_ (pendingZero_recordAt hh.2.2.2.2 bi)
  rw [lendRecord, loanShaped_borrowed]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨h1, hd⟩

/-- A loan keeps the bounds at every time: it writes no `spent`, `cpu` or
stamp. -/
theorem lend_bounded {s s' : State} {a b : ObjectRef} {t : Nat} (hb : s.Bounded t)
    (h : s.lend a b = .ok s') : s'.Bounded t := by
  obtain ⟨li, bi, oi, -, -, -, -, -, -, -, rfl⟩ := lend_ok h
  have hr := bounded_recordAt hb bi
  exact bounded_setRecord hb (r := lendRecord (s.recordAt bi) a (s.recordAt li)) hr bi

end Krepi.Proofs.BudgetLedger
