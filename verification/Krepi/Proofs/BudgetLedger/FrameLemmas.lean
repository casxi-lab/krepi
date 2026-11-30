module

public import Krepi.SpecProperties.BudgetLedger.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.BudgetLedger.ArithLemmas

/-!
# Budget ledger: the fields that each invariant reads

Frame lemmas for the invariants of the state of the `budget-ledger`
component, for general states: which fields each invariant reads, and that a
state that agrees with one where it holds on those fields keeps it.

| Invariant | Reads |
| --- | --- |
| `State.WellFormed` | the period, the caps and the margin of the ledger, the number of records and the capacity of the thread pool |
| `State.Conserved` | the holdings of every record, the unallocated holdings and the caps |
| `State.HoldingsByClass` | the class and the holdings of every record |
| `State.LoansShaped` | the source, the effective class, the class and the ceiling of every record |
| `State.UnallocatedShaped` | the root flag, the unallocated holdings and the caps |
| `State.PendingZero` | the pending ticks of every record |
| `State.Bounded` | the `spent`, `cpu` and stamp of every record, the epoch and the period, and the `spent` and stamp of every class ledger |

None of them reads the object table, and only `State.Bounded` reads the class
ledgers: `setClass` and a new table keep `State.Holds` as it is
(`holds_setClass`, `holds_withTable`). For each invariant over the records
there is a lemma for the record of a slot (`<inv>_recordAt`, which also
covers a slot beyond the list, the cleared record), and one for `setRecord`
with a new record that has the property (`<inv>_setRecord`) or agrees with
the old one on the fields read (`<inv>_setRecord_same`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.BudgetLedger

open Krepi.Spec.BudgetLedger
open Krepi.Spec.Objects (ObjectTable)

/-! ## Well-formedness -/

theorem ledger_wellFormed_frame {l l' : Ledger} (h : l.WellFormed) (hp : l'.period = l.period)
    (hc : l'.caps = l.caps) (hm : l'.margin = l.margin) : l'.WellFormed := by
  simp only [Ledger.WellFormed, Ledger.P, Ledger.cap, hp, hc, hm] at h ⊢
  exact h

theorem wellFormed_frame {s s' : State} (h : s.WellFormed) (hp : s'.ledger.period = s.ledger.period)
    (hc : s'.ledger.caps = s.ledger.caps) (hm : s'.ledger.margin = s.ledger.margin)
    (hn : s'.records.length = s.records.length)
    (ht : s'.table.capacity .thread = s.table.capacity .thread) : s'.WellFormed :=
  ⟨ledger_wellFormed_frame h.1 hp hc hm, by rw [hn, ht]; exact h.2⟩

theorem wellFormed_setRecord {s : State} (h : s.WellFormed) (i : Nat) (r : Record) :
    (s.setRecord i r).WellFormed :=
  ⟨h.1, by rw [length_setRecord]; exact h.2⟩

theorem wellFormed_setClass {s : State} (h : s.WellFormed) (k : Class) (c : ClassLedger) :
    (s.setClass k c).WellFormed := h

theorem wellFormed_withTable {s : State} (h : s.WellFormed) {t : ObjectTable}
    (ht : t.capacity .thread = s.table.capacity .thread) : ({ s with table := t } : State).WellFormed :=
  ⟨h.1, by rw [ht]; exact h.2⟩

/-! ## Conservation -/

theorem conserved_frame {s s' : State} (h : s.Conserved)
    (hh : ∀ k, s'.holdingsOf k = s.holdingsOf k) (hu : s'.ledger.unallocated = s.ledger.unallocated)
    (hc : s'.ledger.caps = s.ledger.caps) : s'.Conserved := by
  intro k hk
  rw [hh, hu, Ledger.cap, hc]
  exact h k hk

theorem conserved_setRecord_same {s : State} (h : s.Conserved) {i : Nat} {r : Record}
    (hr : ∀ k, r.holding k = (s.recordAt i).holding k) : (s.setRecord i r).Conserved :=
  conserved_frame h (holdingsOf_setRecord_same hr) rfl rfl

theorem conserved_setClass {s : State} (h : s.Conserved) (k : Class) (c : ClassLedger) :
    (s.setClass k c).Conserved := h

/-- Under Conservation no record holds more of a class than its cap. -/
theorem holding_le_cap {s : State} (h : s.Conserved) (i : Nat) (k : Class) :
    (s.recordAt i).holding k ≤ s.ledger.cap k := by
  have := h k (mem_class_all k)
  have := holding_le_holdingsOf s i k
  omega

/-! ## Holdings by class -/

theorem holdingsByClass_recordAt {s : State} (h : s.HoldingsByClass) (i : Nat) :
    ∀ k ∈ Class.all, k.above (s.recordAt i).cls = true → (s.recordAt i).holding k = 0 :=
  forall_recordAt (P := fun x => ∀ k ∈ Class.all, k.above x.cls = true → x.holding k = 0) h
    (fun k _ _ => cleared_holding k) i

theorem holdingsByClass_setRecord {s : State} (h : s.HoldingsByClass) {r : Record}
    (hr : ∀ k ∈ Class.all, k.above r.cls = true → r.holding k = 0) (i : Nat) :
    (s.setRecord i r).HoldingsByClass :=
  forall_setRecord (P := fun x => ∀ k ∈ Class.all, k.above x.cls = true → x.holding k = 0) h hr i

theorem holdingsByClass_setRecord_same {s : State} (h : s.HoldingsByClass) {i : Nat} {r : Record}
    (hc : r.cls = (s.recordAt i).cls) (hh : ∀ k, r.holding k = (s.recordAt i).holding k) :
    (s.setRecord i r).HoldingsByClass := by
  refine holdingsByClass_setRecord h ?_ i
  intro k hk ha
  rw [hh]
  rw [hc] at ha
  exact holdingsByClass_recordAt h i k hk ha

theorem holdingsByClass_setClass {s : State} (h : s.HoldingsByClass) (k : Class) (c : ClassLedger) :
    (s.setClass k c).HoldingsByClass := h

/-! ## Loans -/

theorem loansShaped_recordAt {s : State} (h : s.LoansShaped) (i : Nat) :
    (s.recordAt i).loanShaped = true :=
  forall_recordAt (P := fun x => x.loanShaped = true) h cleared_loanShaped i

theorem loansShaped_setRecord {s : State} (h : s.LoansShaped) {r : Record} (hr : r.loanShaped = true)
    (i : Nat) : (s.setRecord i r).LoansShaped :=
  forall_setRecord (P := fun x => x.loanShaped = true) h hr i

theorem loansShaped_setRecord_same {s : State} (h : s.LoansShaped) {i : Nat} {r : Record}
    (hr : r.loanShaped = (s.recordAt i).loanShaped) : (s.setRecord i r).LoansShaped :=
  loansShaped_setRecord h (by rw [hr]; exact loansShaped_recordAt h i) i

theorem loansShaped_setClass {s : State} (h : s.LoansShaped) (k : Class) (c : ClassLedger) :
    (s.setClass k c).LoansShaped := h

/-- The effective class of a borrower is not below its own class nor above
the higher of its class and its ceiling. -/
theorem borrowedEffective_level (b : Record) (e : Class) :
    b.cls.level ≤ (borrowedEffective b e).level ∧
      (borrowedEffective b e).level ≤ (b.cls.max b.ceiling).level := by
  simp only [borrowedEffective, level_max, level_min]
  omega

/-- A record with a source of the depth `d` and the effective class of a
borrower has the shape of a loan exactly when the depth is from 1 to
`MAX_LOAN_DEPTH`. -/
theorem loanShaped_borrowed (b : Record) (o : Krepi.Spec.Objects.ObjectRef) (d : Nat) (e : Class) :
    ({ b with source := some ⟨o, d⟩, effective := borrowedEffective b e } : Record).loanShaped =
      (1 ≤ d && d ≤ MAX_LOAN_DEPTH) := by
  have := borrowedEffective_level b e
  simp only [Record.loanShaped]
  rw [decide_eq_true this.1, decide_eq_true this.2]
  simp

/-- A record without a source whose effective class is its own class has the
shape of a loan. -/
theorem loanShaped_withdrawn (b : Record) :
    ({ b with source := none, effective := b.cls } : Record).loanShaped = true := by
  simp [Record.loanShaped]

/-! ## The root flag and the unallocated holdings -/

theorem unallocatedShaped_frame {s s' : State} (h : s.UnallocatedShaped)
    (hr : s'.ledger.rootAdmitted = s.ledger.rootAdmitted)
    (hu : s'.ledger.unallocated = s.ledger.unallocated) (hc : s'.ledger.caps = s.ledger.caps) :
    s'.UnallocatedShaped := by
  simp only [State.UnallocatedShaped, hr, hu, hc]
  exact h

theorem unallocatedShaped_setRecord {s : State} (h : s.UnallocatedShaped) (i : Nat) (r : Record) :
    (s.setRecord i r).UnallocatedShaped := h

theorem unallocatedShaped_setClass {s : State} (h : s.UnallocatedShaped) (k : Class)
    (c : ClassLedger) : (s.setClass k c).UnallocatedShaped := h

/-! ## Pending ticks -/

theorem pendingZero_recordAt {s : State} (h : s.PendingZero) (i : Nat) : (s.recordAt i).pending = 0 :=
  forall_recordAt (P := fun x => x.pending = 0) h rfl i

theorem pendingZero_setRecord {s : State} (h : s.PendingZero) {r : Record} (hr : r.pending = 0)
    (i : Nat) : (s.setRecord i r).PendingZero :=
  forall_setRecord (P := fun x => x.pending = 0) h hr i

theorem pendingZero_setClass {s : State} (h : s.PendingZero) (k : Class) (c : ClassLedger) :
    (s.setClass k c).PendingZero := h

/-! ## The invariants together -/

/-- A new record that keeps the holdings and the class of the old one, has
the shape of a loan and no pending ticks keeps every invariant that holds at
every time. -/
theorem holds_setRecord {s : State} (h : s.Holds) {i : Nat} {r : Record}
    (hh : ∀ k, r.holding k = (s.recordAt i).holding k) (hc : r.cls = (s.recordAt i).cls)
    (hl : r.loanShaped = true) (hp : r.pending = 0) : (s.setRecord i r).Holds :=
  ⟨conserved_setRecord_same h.1 hh, holdingsByClass_setRecord_same h.2.1 hc hh,
    loansShaped_setRecord h.2.2.1 hl i, unallocatedShaped_setRecord h.2.2.2.1 i r,
    pendingZero_setRecord h.2.2.2.2 hp i⟩

theorem holds_setClass {s : State} {k : Class} {c : ClassLedger} : (s.setClass k c).Holds ↔ s.Holds :=
  Iff.rfl

theorem holds_withTable {s : State} {t : ObjectTable} : ({ s with table := t } : State).Holds ↔ s.Holds :=
  Iff.rfl

/-! ## Bounds -/

theorem bounded_recordAt {s : State} {t : Nat} (h : s.Bounded t) (i : Nat) :
    (s.recordAt i).spent.toNat ≤ t - s.ledger.E ∧ (s.recordAt i).cpu.toNat ≤ t - s.ledger.E ∧
      (s.recordAt i).stamp.toNat ≤ s.ledger.index t :=
  forall_recordAt (P := fun x => x.spent.toNat ≤ t - s.ledger.E ∧ x.cpu.toNat ≤ t - s.ledger.E ∧
      x.stamp.toNat ≤ s.ledger.index t) h.1 (by simp) i

theorem bounded_classes {s : State} {t : Nat} (h : s.Bounded t) (k : Class) :
    (s.ledger.classes.get k).spent.toNat ≤ t - s.ledger.E ∧
      (s.ledger.classes.get k).stamp.toNat ≤ s.ledger.index t :=
  h.2 k (mem_class_all k)

/-- The bounds at a time hold at every later time. -/
theorem bounded_mono {s : State} {t t' : Nat} (h : s.Bounded t) (ht : t ≤ t') : s.Bounded t' := by
  have hi := index_mono s.ledger ht
  refine ⟨fun r hr => ?_, fun k hk => ?_⟩
  · have := h.1 r hr
    omega
  · have := h.2 k hk
    omega

theorem bounded_frame {s s' : State} {t : Nat} (h : s.Bounded t) (hr : s'.records = s.records)
    (he : s'.ledger.epoch = s.ledger.epoch) (hp : s'.ledger.period = s.ledger.period)
    (hc : s'.ledger.classes = s.ledger.classes) : s'.Bounded t := by
  simp only [State.Bounded, Ledger.index, Ledger.E, Ledger.P, hr, he, hp, hc]
  exact h

theorem bounded_setRecord {s : State} {t : Nat} (h : s.Bounded t) {r : Record}
    (hr : r.spent.toNat ≤ t - s.ledger.E ∧ r.cpu.toNat ≤ t - s.ledger.E ∧
      r.stamp.toNat ≤ s.ledger.index t) (i : Nat) : (s.setRecord i r).Bounded t :=
  ⟨forall_setRecord (P := fun x => x.spent.toNat ≤ t - s.ledger.E ∧ x.cpu.toNat ≤ t - s.ledger.E ∧
      x.stamp.toNat ≤ s.ledger.index t) h.1 hr i, h.2⟩

theorem bounded_setClass {s : State} {t : Nat} (h : s.Bounded t) {k : Class} {c : ClassLedger}
    (hc : c.spent.toNat ≤ t - s.ledger.E ∧ c.stamp.toNat ≤ s.ledger.index t) :
    (s.setClass k c).Bounded t := by
  refine ⟨h.1, fun j _ => ?_⟩
  simp only [setClass_ledger, ledger_setClass_E, ledger_setClass_index, ledger_setClass_classes]
  split
  · exact hc
  · exact bounded_classes h j

theorem bounded_withTable {s : State} {t : Nat} (h : s.Bounded t) (x : ObjectTable) :
    ({ s with table := x } : State).Bounded t := h

end Krepi.Proofs.BudgetLedger
