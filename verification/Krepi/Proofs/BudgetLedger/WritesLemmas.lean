module

public import Krepi.SpecProperties.BudgetLedger.Properties
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.BudgetLedger.AdmissionLemmas

/-!
# Budget ledger: what each write entry changes

Lemmas about the writes of the entries of the specification of the
`budget-ledger` component, for general states and inputs:

- the final state of `charge`, `replenish`, `lend`, `withdraw` and of the
  result of `available`, each taken apart (`props_charge_ok`,
  `props_replenish_thread_ok`, `props_replenish_cls_ok`, `props_lend_ok`,
  `props_withdraw_ok`, `props_available_ok`); those of `admitRoot`, `admit`
  and `release` are `admitRoot_ok`, `admit_ok` and `release_ok`;
- `State.SameOutside` is reflexive and transitive, and holds for a write of
  the record of a slot, of the class ledger of a class or of the unallocated
  holdings whose key is among the keys (`writes_refl`, `writes_trans`,
  `writes_setRecord`, `writes_setClass`, `writes_unallocated`), so each
  write entry changes only the items of its keys (`writes_admitRoot`,
  `writes_admit`, `writes_release`, `writes_charge`, `writes_replenish`,
  `writes_lend`, `writes_withdraw`);
- a loan and a withdrawal write only the source and the effective class of
  one record (`loanMoves_lend`, `loanMoves_withdraw`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.BudgetLedger

open Krepi.Spec.BudgetLedger
open Krepi.Spec.Objects (ObjectRef)

/-! ## The entries taken apart -/

theorem props_charge_ok {s s' : State} {t o : ObjectRef} {a b : UInt64}
    (h : s.charge t o a b = .ok s') :
    ∃ ti oi, s.resolve t = .ok ti ∧ s.resolve o = .ok oi ∧
      s' = let s1 := (s.setRecord oi (s.ledger.chargeRecord (s.recordAt oi) a.toNat b.toNat))
              |>.setClass (s.recordAt oi).cls
                (s.ledger.chargeClass (s.recordAt oi).cls (s.ledger.classes.get (s.recordAt oi).cls)
                  a.toNat b.toNat)
           s1.setRecord ti { s1.recordAt ti with
             cpu := UInt64.ofNat ((s1.recordAt ti).cpu.toNat + (b.toNat - a.toNat)) } := by
  unfold State.charge at h
  rw [exc_bind_ok] at h
  obtain ⟨ti, hti, h⟩ := h
  rw [exc_bind_ok] at h
  obtain ⟨oi, hoi, h⟩ := h
  rw [exc_pure_ok] at h
  exact ⟨ti, oi, hti, hoi, h.symm⟩

theorem props_replenish_thread_ok {s s' : State} {r : ObjectRef} {now : UInt64}
    (h : s.replenish (.thread r) now = .ok s') :
    ∃ i, s.resolve r = .ok i ∧
      s' = (s.setRecord i (s.ledger.upToDate (s.recordAt i) now.toNat)).setClass (s.recordAt i).cls
        (s.ledger.classUpToDate (s.recordAt i).cls (s.ledger.classes.get (s.recordAt i).cls)
          now.toNat) := by
  unfold State.replenish at h
  simp only at h
  rw [exc_bind_ok] at h
  obtain ⟨i, hi, h⟩ := h
  rw [exc_pure_ok] at h
  exact ⟨i, hi, h.symm⟩

theorem props_replenish_cls_ok {s s' : State} {k : Class} {now : UInt64}
    (h : s.replenish (.cls k) now = .ok s') :
    s' = s.setClass k (s.ledger.classUpToDate k (s.ledger.classes.get k) now.toNat) := by
  unfold State.replenish at h
  simp only at h
  rw [exc_pure_ok] at h
  exact h.symm

/-- A loan writes the record of the borrower alone, and only its source and
its effective class. -/
theorem props_lend_ok {s s' : State} {a b : ObjectRef} (h : s.lend a b = .ok s') :
    ∃ bi src eff, s.resolve b = .ok bi ∧
      s' = s.setRecord bi { s.recordAt bi with source := src, effective := eff } := by
  unfold State.lend at h
  rw [exc_bind_ok] at h
  obtain ⟨li, -, h⟩ := h
  rw [exc_bind_ok] at h
  obtain ⟨bi, hbi, h⟩ := h
  simp only at h
  generalize lentContext a (s.recordAt li) = p at h
  obtain ⟨o, d⟩ := p
  simp only at h
  split at h <;>
  · rw [exc_bind_ok] at h
    obtain ⟨oi, -, h⟩ := h
    split at h
    · exact absurd h (exc_throw_bind_ne _ _ _)
    split at h
    · exact absurd h (exc_throw_bind_ne _ _ _)
    rw [exc_pure_ok] at h
    exact ⟨bi, _, _, hbi, h.symm⟩

/-- A withdrawal writes nothing, or the source and the effective class of
the record of the borrower alone. -/
theorem props_withdraw_ok {s s' : State} {b : ObjectRef} {w : Withdrawal}
    (h : s.withdraw b = .ok (w, s')) :
    ∃ bi, s.resolve b = .ok bi ∧
      (s' = s ∨
        ∃ src eff, s' = s.setRecord bi { s.recordAt bi with source := src, effective := eff }) := by
  unfold State.withdraw at h
  rw [exc_bind_ok] at h
  obtain ⟨bi, hbi, h⟩ := h
  simp only at h
  split at h
  · rw [exc_pure_ok, Prod.mk.injEq] at h
    exact ⟨bi, hbi, Or.inl h.2.symm⟩
  · rw [exc_pure_ok, Prod.mk.injEq] at h
    exact ⟨bi, hbi, Or.inr ⟨_, _, h.2.symm⟩⟩

theorem props_available_ok {s : State} {t : ObjectRef} {now : UInt64} {av : Available}
    (h : s.available t now = .ok av) :
    ∃ i, s.resolve t = .ok i ∧
      av = let o := contextOwner t (s.recordAt i)
           let orec := s.ledger.upToDate (s.recordAt o.slot.toNat) now.toNat
           let cl := s.ledger.classUpToDate orec.cls (s.ledger.classes.get orec.cls) now.toNat
           ⟨o, UInt64.ofNat (min orec.remaining (s.ledger.classRemaining orec.cls cl)),
             UInt64.ofNat (s.ledger.periodEnd now.toNat), (s.recordAt i).effective⟩ := by
  unfold State.available at h
  rw [exc_bind_ok] at h
  obtain ⟨i, hi, h⟩ := h
  rw [exc_pure_ok] at h
  exact ⟨i, hi, h.symm⟩

/-! ## Equal outside the keys -/

theorem writes_refl (keys : List Key) (s : State) : State.SameOutside keys s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩⟩

theorem writes_trans {keys : List Key} {s s1 s2 : State} (h1 : State.SameOutside keys s s1)
    (h2 : State.SameOutside keys s1 s2) : State.SameOutside keys s s2 := by
  obtain ⟨a1, b1, c1, d1, e1, f1, g1, k1, u1⟩ := h1
  obtain ⟨a2, b2, c2, d2, e2, f2, g2, k2, u2⟩ := h2
  exact ⟨a2.trans a1, b2.trans b1, c2.trans c1, d2.trans d1, e2.trans e1, f2.trans f1,
    fun i hi => (g2 i hi).trans (g1 i hi), fun k hk => (k2 k hk).trans (k1 k hk),
    fun hu => ⟨(u2 hu).1.trans (u1 hu).1, (u2 hu).2.trans (u1 hu).2⟩⟩

theorem writes_setRecord {keys : List Key} (s : State) {i : Nat} (r : Record)
    (h : Key.slot i ∈ keys) : State.SameOutside keys s (s.setRecord i r) :=
  ⟨rfl, length_setRecord _ _ _, rfl, rfl, rfl, rfl,
    fun j hj => recordAt_setRecord_ne s r (by rintro rfl; exact hj h), fun _ _ => rfl,
    fun _ => ⟨rfl, rfl⟩⟩

theorem writes_setClass {keys : List Key} (s : State) {k : Class} (c : ClassLedger)
    (h : Key.classLedger k ∈ keys) : State.SameOutside keys s (s.setClass k c) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl,
    fun j hj => by
      rw [setClass_ledger, ledger_setClass_classes]
      have : j ≠ k := by rintro rfl; exact hj h
      simp [this],
    fun _ => ⟨rfl, rfl⟩⟩

theorem writes_unallocated {keys : List Key} (s : State) (u : PerClass UInt64) (b : Bool)
    (h : Key.unallocated ∈ keys) :
    State.SameOutside keys s
      { s with ledger := { s.ledger with unallocated := u, rootAdmitted := b } } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun hu => absurd h hu⟩

/-! ## The write set of each entry -/

theorem writes_admitRoot {s s' : State} {r : ObjectRef} {n : UInt64}
    (h : s.admitRoot r n = .ok s') : State.SameOutside (admitRootKeys r) s s' := by
  obtain ⟨i, hi, -, rfl⟩ := admitRoot_ok h
  obtain ⟨rfl, -⟩ := resolve_ok hi
  exact writes_trans (writes_setRecord s _ (by simp [admitRootKeys]))
    (writes_unallocated _ _ _ (by simp [admitRootKeys]))

theorem writes_admit {s s' : State} {c d : ObjectRef} {k : Class} {a : PerClass UInt64}
    {x : Class} {n : UInt64} (h : s.admit c d k a x n = .ok s') :
    State.SameOutside (admitKeys c d) s s' := by
  obtain ⟨-, ci, di, hci, hdi, -, rfl⟩ := admit_ok h
  obtain ⟨rfl, -⟩ := resolve_ok hci
  obtain ⟨rfl, -⟩ := resolve_ok hdi
  exact writes_trans (writes_setRecord s _ (by simp [admitKeys]))
    (writes_setRecord _ _ (by simp [admitKeys]))

theorem writes_release {s s' : State} {o d : ObjectRef} {n : UInt64}
    (h : s.release o d n = .ok s') : State.SameOutside (releaseKeys o d) s s' := by
  obtain ⟨oi, di, hoi, hdi, -, rfl⟩ := release_ok h
  obtain ⟨rfl, -⟩ := resolve_ok hoi
  obtain ⟨rfl, -⟩ := resolve_ok hdi
  exact writes_trans (writes_setRecord s _ (by simp [releaseKeys]))
    (writes_setRecord _ _ (by simp [releaseKeys]))

theorem writes_charge {s s' : State} {t o : ObjectRef} {a b : UInt64}
    (h : s.charge t o a b = .ok s') : State.SameOutside (s.chargeKeys t o) s s' := by
  obtain ⟨ti, oi, hti, hoi, rfl⟩ := props_charge_ok h
  obtain ⟨rfl, -⟩ := resolve_ok hti
  obtain ⟨rfl, -⟩ := resolve_ok hoi
  exact writes_trans (writes_trans (writes_setRecord s _ (by simp [State.chargeKeys]))
    (writes_setClass _ _ (by simp [State.chargeKeys])))
    (writes_setRecord _ _ (by simp [State.chargeKeys]))

theorem writes_replenish {s s' : State} {t : Target} {n : UInt64}
    (h : s.replenish t n = .ok s') : State.SameOutside (s.replenishKeys t) s s' := by
  cases t with
  | thread r =>
    obtain ⟨i, hi, rfl⟩ := props_replenish_thread_ok h
    obtain ⟨rfl, -⟩ := resolve_ok hi
    exact writes_trans (writes_setRecord s _ (by simp [State.replenishKeys]))
      (writes_setClass _ _ (by simp [State.replenishKeys]))
  | cls k =>
    rw [props_replenish_cls_ok h]
    exact writes_setClass s _ (by simp [State.replenishKeys])

theorem writes_lend {s s' : State} {a b : ObjectRef} (h : s.lend a b = .ok s') :
    State.SameOutside (lendKeys b) s s' := by
  obtain ⟨bi, src, eff, hbi, rfl⟩ := props_lend_ok h
  obtain ⟨rfl, -⟩ := resolve_ok hbi
  exact writes_setRecord s _ (by simp [lendKeys])

theorem writes_withdraw {s s' : State} {b : ObjectRef} {w : Withdrawal}
    (h : s.withdraw b = .ok (w, s')) : State.SameOutside (withdrawKeys b) s s' := by
  obtain ⟨bi, hbi, rfl | ⟨src, eff, rfl⟩⟩ := props_withdraw_ok h
  · exact writes_refl _ _
  · obtain ⟨rfl, -⟩ := resolve_ok hbi
    exact writes_setRecord s _ (by simp [withdrawKeys])

/-! ## A loan moves no credit -/

theorem loanMoves_sameBudget_self (r : Record) : r.sameBudget r = true := by
  simp [Record.sameBudget]

theorem loanMoves_sameBudget (r : Record) (src : Option Source) (eff : Class) :
    ({ r with source := src, effective := eff } : Record).sameBudget r = true := by
  simp [Record.sameBudget]

/-- After a write of the source and the effective class of one record, every
record agrees with the old one in every other field. -/
theorem loanMoves_setRecord (s : State) (bi : Nat) (src : Option Source) (eff : Class) (i : Nat) :
    ((s.setRecord bi { s.recordAt bi with source := src, effective := eff }).recordAt i).sameBudget
      (s.recordAt i) = true := by
  rw [recordAt_setRecord]
  split
  · rename_i hi; rw [hi.1]; exact loanMoves_sameBudget _ _ _
  · exact loanMoves_sameBudget_self _

theorem loanMoves_lend {s s' : State} {a b : ObjectRef} (h : s.lend a b = .ok s') :
    s'.ledger = s.ledger ∧ s'.table = s.table ∧ ∀ i, (s'.recordAt i).sameBudget (s.recordAt i) := by
  obtain ⟨bi, src, eff, -, rfl⟩ := props_lend_ok h
  exact ⟨rfl, rfl, loanMoves_setRecord s bi src eff⟩

theorem loanMoves_withdraw {s s' : State} {b : ObjectRef} {w : Withdrawal}
    (h : s.withdraw b = .ok (w, s')) :
    s'.ledger = s.ledger ∧ s'.table = s.table ∧ ∀ i, (s'.recordAt i).sameBudget (s.recordAt i) := by
  obtain ⟨bi, -, rfl | ⟨src, eff, rfl⟩⟩ := props_withdraw_ok h
  · exact ⟨rfl, rfl, fun _ => loanMoves_sameBudget_self _⟩
  · exact ⟨rfl, rfl, loanMoves_setRecord s bi src eff⟩

end Krepi.Proofs.BudgetLedger
