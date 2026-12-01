module

public import Krepi.SpecProperties.BudgetLedger.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.BudgetLedger.ArithLemmas
import Krepi.Proofs.BudgetLedger.FrameLemmas

/-!
# Budget ledger: replenishment and its termination

`replenish` of the specification of the `budget-ledger` component, for
general states, and the two measures of termination of `Replenishment`:

- `replenish_thread_ok` and `replenish_cls_ok` take a replenishment that
  succeeds apart: for a thread, it resolves to `i` and the state is the one
  with its record and the class ledger of its class brought up to date; for
  a class, the state with its class ledger brought up to date;
- `replenish_recordAt_ne`, `replenish_cls_records`,
  `replenish_recordAt_fields` and `replenish_frame` say what it leaves as it
  was: every record but the one of the slot of the thread, every field of a
  record but `spent` and `stamp`, the object table, the number of records
  and every field of the ledger but the class ledgers;
- `replenish_wellFormed` and `replenish_keeps` export that it keeps the state
  well-formed, and every invariant that holds at every time on a
  well-formed state where all of them hold;
- `replenish_bounded` keeps the bounds from a time to the time of the entry;
- `replenished_eq_boundaries` (one step equals one boundary at a time) and
  `debtOf_oneBoundary_lt`, `debtOf_boundaries_ceil` (the debt falls at each
  boundary and is 0 after $\lceil d / b \rceil$ of them).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.BudgetLedger

open Krepi.Spec.BudgetLedger
open Krepi.Spec.Objects (ObjectRef)

/-- The state after the replenishment of the thread of slot `i`: its record
and the class ledger of its class brought up to date at `now`. -/
abbrev replenishThread (s : State) (i : Nat) (now : Nat) : State :=
  (s.setRecord i (s.ledger.upToDate (s.recordAt i) now)).setClass (s.recordAt i).cls
    (s.ledger.classUpToDate (s.recordAt i).cls (s.ledger.classes.get (s.recordAt i).cls) now)

/-- The replenishment of a thread that succeeds: the thread resolves to `i`
and the state is `replenishThread s i now`. -/
theorem replenish_thread_ok {s s' : State} {r : ObjectRef} {now : UInt64}
    (h : s.replenish (.thread r) now = .ok s') :
    ∃ i, s.resolve r = .ok i ∧ s' = replenishThread s i now.toNat := by
  simp only [State.replenish] at h
  rw [exc_bind_ok] at h
  obtain ⟨i, hi, h⟩ := h
  rw [exc_pure_ok] at h
  exact ⟨i, hi, h.symm⟩

/-- The replenishment of a class: its class ledger brought up to date. -/
theorem replenish_cls_ok {s s' : State} {k : Class} {now : UInt64}
    (h : s.replenish (.cls k) now = .ok s') :
    s' = s.setClass k (s.ledger.classUpToDate k (s.ledger.classes.get k) now.toNat) := by
  simp only [State.replenish] at h
  rw [exc_pure_ok] at h
  exact h.symm

/-- The replenishment of a thread leaves the record of every other slot as it
was. -/
theorem replenish_recordAt_ne {s s' : State} {r : ObjectRef} {now : UInt64}
    (h : s.replenish (.thread r) now = .ok s') {j : Nat} (hj : j ≠ r.slot.toNat) :
    s'.recordAt j = s.recordAt j := by
  obtain ⟨i, hi, rfl⟩ := replenish_thread_ok h
  rw [← (resolve_ok hi).1] at hj
  rw [setClass_recordAt, recordAt_setRecord_ne _ _ hj]

/-- The replenishment of a class leaves every record as it was. -/
theorem replenish_cls_records {s s' : State} {k : Class} {now : UInt64}
    (h : s.replenish (.cls k) now = .ok s') : s'.records = s.records := by
  rw [replenish_cls_ok h]
  rfl

/-- A replenishment keeps every field of every record but `spent` and
`stamp`. -/
theorem replenish_recordAt_fields {s s' : State} {target : Target} {now : UInt64}
    (h : s.replenish target now = .ok s') (j : Nat) :
    (s'.recordAt j).cls = (s.recordAt j).cls ∧ (s'.recordAt j).ceiling = (s.recordAt j).ceiling ∧
      (s'.recordAt j).holdings = (s.recordAt j).holdings ∧
      (s'.recordAt j).cpu = (s.recordAt j).cpu ∧
      (s'.recordAt j).source = (s.recordAt j).source ∧
      (s'.recordAt j).effective = (s.recordAt j).effective ∧
      (s'.recordAt j).pending = (s.recordAt j).pending := by
  cases target with
  | thread r =>
    obtain ⟨i, -, rfl⟩ := replenish_thread_ok h
    rw [setClass_recordAt, recordAt_setRecord]
    split
    · rename_i hj
      obtain ⟨rfl, -⟩ := hj
      simp
    · simp
  | cls k =>
    rw [replenish_cls_ok h]
    simp

/-- A replenishment keeps the object table, the records but that of the
thread, and every field of the ledger but the class ledgers. -/
theorem replenish_frame {s s' : State} {target : Target} {now : UInt64}
    (h : s.replenish target now = .ok s') :
    s'.table = s.table ∧ s'.records.length = s.records.length ∧
      s'.ledger = { s.ledger with classes := s'.ledger.classes } := by
  cases target with
  | thread r =>
    obtain ⟨i, -, rfl⟩ := replenish_thread_ok h
    exact ⟨rfl, by simp, rfl⟩
  | cls k =>
    rw [replenish_cls_ok h]
    exact ⟨rfl, rfl, rfl⟩

theorem replenish_wellFormed {s s' : State} {target : Target} {now : UInt64} (hw : s.WellFormed)
    (h : s.replenish target now = .ok s') : s'.WellFormed := by
  cases target with
  | thread r =>
    obtain ⟨i, -, rfl⟩ := replenish_thread_ok h
    exact wellFormed_setClass (wellFormed_setRecord hw _ _) _ _
  | cls k =>
    rw [replenish_cls_ok h]
    exact wellFormed_setClass hw _ _

/-- A replenishment keeps the state well-formed and every invariant that
holds at every time: it moves no holding and writes no class, source,
effective class or pending tick. -/
theorem replenish_keeps {s s' : State} {target : Target} {now : UInt64} (hw : s.WellFormed)
    (hh : s.Holds) (h : s.replenish target now = .ok s') : s'.WellFormed ∧ s'.Holds := by
  refine ⟨replenish_wellFormed hw h, ?_⟩
  cases target with
  | thread r =>
    obtain ⟨i, -, rfl⟩ := replenish_thread_ok h
    refine holds_setClass.2 ?_
    exact holds_setRecord hh (fun _ => rfl) rfl
      (by rw [upToDate_loanShaped]; exact loansShaped_recordAt hh.2.2.1 i)
      (by rw [upToDate_pending]; exact pendingZero_recordAt hh.2.2.2.2 i)
  | cls k =>
    rw [replenish_cls_ok h]
    exact hh

/-- A replenishment keeps the bounds from `t` to its time: it lowers `spent`
and writes stamps of the time. -/
theorem replenish_bounded {s s' : State} {target : Target} {now : UInt64} {t : Nat}
    (hb : s.Bounded t) (ht : t ≤ now.toNat) (h : s.replenish target now = .ok s') :
    s'.Bounded now.toNat := by
  have hb' := bounded_mono hb ht
  cases target with
  | thread r =>
    obtain ⟨i, -, rfl⟩ := replenish_thread_ok h
    have hr := bounded_recordAt hb' i
    have hc := bounded_classes hb' (s.recordAt i).cls
    refine bounded_setClass (bounded_setRecord hb' ?_ i) ?_
    · exact ⟨Nat.le_trans (upToDate_spent_le s.ledger (s.recordAt i) now.toNat) hr.1,
        by rw [upToDate_cpu]; exact hr.2.1, upToDate_stamp_le s.ledger (s.recordAt i) now.toNat⟩
    · exact ⟨Nat.le_trans (classUpToDate_spent_le _ _ _ _) hc.1, classUpToDate_stamp_le _ _ _ _⟩
  | cls k =>
    rw [replenish_cls_ok h]
    have hc := bounded_classes hb' k
    exact bounded_setClass hb'
      ⟨Nat.le_trans (classUpToDate_spent_le _ _ _ _) hc.1, classUpToDate_stamp_le _ _ _ _⟩

/-! ## Termination -/

/-- Bringing a `spent` across `k` boundaries in one step equals `k`
applications of the rule of one boundary. -/
theorem replenished_eq_boundaries (s b k : Nat) : replenished s b k = boundaries s b k := by
  induction k generalizing s with
  | zero => simp [replenished, boundaries]
  | succ k ih =>
    rw [boundaries, ← ih]
    simp only [replenished, oneBoundary, Nat.sub_sub, Nat.succ_mul]
    rw [Nat.add_comm b]

/-- For a budget or a cap above 0, a positive debt falls strictly at a
boundary. -/
theorem debtOf_oneBoundary_lt {s b : Nat} (hb : 0 < b) (hd : 0 < debtOf s b) :
    debtOf (oneBoundary s b) b < debtOf s b := by
  simp only [debtOf, oneBoundary] at hd ⊢
  omega

/-- For a budget or a cap above 0, the debt is 0 after $\lceil d / b \rceil$
boundaries. -/
theorem debtOf_boundaries_ceil {s b : Nat} (hb : 0 < b) :
    debtOf (boundaries s b ((debtOf s b + b - 1) / b)) b = 0 := by
  rw [← replenished_eq_boundaries]
  simp only [debtOf, replenished]
  have h := Nat.lt_div_mul_add (a := s - b + b - 1) hb
  generalize (s - b + b - 1) / b * b = X at *
  omega

end Krepi.Proofs.BudgetLedger
