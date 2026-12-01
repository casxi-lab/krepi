module

public import Krepi.SpecProperties.BudgetLedger.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.BudgetLedger.FrameLemmas
import Krepi.Proofs.BudgetLedger.AdmissionLemmas

/-!
# Budget ledger: admission and release under the premises of the composition

The invariants that the admission of a thread and `release` of the
specification of the `budget-ledger` component keep only under premises
that the entries do not check, for general states:

- `admit_conserved_if`: the admission keeps Conservation when the child is
  not the creator and holds nothing;
- `release_conserved_if`: `release` keeps Conservation when the owner is not
  the child;
- `release_holdingsByClass_if`: `release` keeps the holdings by class when
  the class of the owner is not below the child's;
- `admit_keeps_if` and `release_keeps_if` export, for each entry, its
  well-formedness together with every invariant that holds at every time
  under these premises, for the transitions of the composed layer.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.BudgetLedger

open Krepi.Spec.BudgetLedger
open Krepi.Spec.Objects (ObjectRef)

/-- The admission of a thread keeps Conservation when the child is not the
creator and holds nothing: each amount moves from the creator to the
child. -/
theorem admit_conserved_if {s s' : State} {c d : ObjectRef} {k : Class} {a : PerClass UInt64}
    {e : Class} {now : UInt64} (hw : s.WellFormed) (hh : s.Holds) (hcd : c.slot ≠ d.slot)
    (hz : ∀ j ∈ Class.all, (s.recordAt d.slot.toNat).holding j = 0)
    (h : s.admit c d k a e now = .ok s') : s'.Conserved := by
  obtain ⟨-, ci, di, hci, hdi, hheld, rfl⟩ := admit_ok h
  have hci' := resolve_ok hci
  have hdi' := resolve_ok hdi
  have hne : di ≠ ci := by rw [hci'.1, hdi'.1]; exact Ne.symm (slot_toNat_ne hcd)
  have hcl := resolve_lt hw hci
  have hdl := resolve_lt hw hdi
  refine conserved_frame hh.1 (fun j => ?_) rfl rfl
  have e1 := holdingsOf_setRecord hcl (admitCreator s.ledger (s.recordAt ci) a now.toNat) j
  have e2 := holdingsOf_setRecord
    (s := s.setRecord ci (admitCreator s.ledger (s.recordAt ci) a now.toNat))
    (by rw [length_setRecord]; exact hdl) (s.ledger.admitted k e a now.toNat) j
  rw [recordAt_setRecord_ne _ _ hne] at e2
  rw [admitCreator_holding] at e1
  have hd0 : (s.recordAt di).holding j = 0 := by rw [hdi'.1]; exact hz j (mem_class_all j)
  have hle := amountsHeld_le hheld j
  simp only [Record.holding, admitted_holdings] at e2 hd0 hle
  simp only [Record.holding] at e1
  omega

/-- `release` keeps Conservation when the owner is not the child: each
holding of the child moves back to the owner, and the sum fits 64 bits
since it is at most the cap. -/
theorem release_conserved_if {s s' : State} {o d : ObjectRef} {now : UInt64} (hw : s.WellFormed)
    (hh : s.Holds) (hod : o.slot ≠ d.slot) (h : s.release o d now = .ok s') : s'.Conserved := by
  obtain ⟨oi, di, hoi, hdi, -, rfl⟩ := release_ok h
  have hne : di ≠ oi := by
    rw [(resolve_ok hoi).1, (resolve_ok hdi).1]; exact Ne.symm (slot_toNat_ne hod)
  have hol := resolve_lt hw hoi
  have hdl := resolve_lt hw hdi
  refine conserved_frame hh.1 (fun j => ?_) rfl rfl
  have hsum := holding_add_le_holdingsOf s (Ne.symm hne) j
  have hcap := hh.1 j (mem_class_all j)
  have hlt : (s.ledger.caps.get j).toNat < 2 ^ 64 := UInt64.toNat_lt _
  have e1 := holdingsOf_setRecord hol
    (releaseOwner s.ledger (s.recordAt oi) (s.recordAt di) now.toNat) j
  have e2 := holdingsOf_setRecord
    (s := s.setRecord oi (releaseOwner s.ledger (s.recordAt oi) (s.recordAt di) now.toNat))
    (by rw [length_setRecord]; exact hdl) Record.cleared j
  rw [recordAt_setRecord_ne _ _ hne, cleared_holding] at e2
  rw [releaseOwner_holding _ _ _ _ (by simp only [Ledger.cap] at hcap; omega)] at e1
  omega

/-- `release` keeps the holdings by class when the class of the owner is not
below the child's: the owner then holds nothing above its class, and the
child nothing above its own. -/
theorem release_holdingsByClass_if {s s' : State} {o d : ObjectRef} {now : UInt64}
    (hh : s.Holds)
    (hcls : (s.recordAt d.slot.toNat).cls.level ≤ (s.recordAt o.slot.toNat).cls.level)
    (h : s.release o d now = .ok s') : s'.HoldingsByClass := by
  obtain ⟨oi, di, hoi, hdi, -, rfl⟩ := release_ok h
  rw [← (resolve_ok hoi).1, ← (resolve_ok hdi).1] at hcls
  refine holdingsByClass_setRecord (holdingsByClass_setRecord hh.2.1 ?_ oi)
    (fun k _ _ => cleared_holding k) di
  intro j hj ha
  have ha' : j.above (s.recordAt oi).cls = true := ha
  have hd : j.above (s.recordAt di).cls = true := by
    rw [above_iff] at ha' ⊢
    omega
  have h1 := holdingsByClass_recordAt hh.2.1 oi j hj ha'
  have h2 := holdingsByClass_recordAt hh.2.1 di j hj hd
  simp only [Record.holding, perClass_get_ofFn] at h1 h2 ⊢
  rw [h1, h2]
  rfl

/-- The admission of a thread keeps the state well-formed and every
invariant that holds at every time when the child is not the creator and
holds nothing. -/
theorem admit_keeps_if {s s' : State} {c d : ObjectRef} {k : Class} {a : PerClass UInt64}
    {e : Class} {now : UInt64} (hw : s.WellFormed) (hh : s.Holds) (hcd : c.slot ≠ d.slot)
    (hz : ∀ j ∈ Class.all, (s.recordAt d.slot.toNat).holding j = 0)
    (h : s.admit c d k a e now = .ok s') : s'.WellFormed ∧ s'.Holds :=
  have hk := admit_keeps hw hh h
  ⟨hk.1, admit_conserved_if hw hh hcd hz h, hk.2⟩

/-- `release` keeps the state well-formed and every invariant that holds at
every time when the owner is not the child and its class is not below the
child's. -/
theorem release_keeps_if {s s' : State} {o d : ObjectRef} {now : UInt64} (hw : s.WellFormed)
    (hh : s.Holds) (hod : o.slot ≠ d.slot)
    (hcls : (s.recordAt d.slot.toNat).cls.level ≤ (s.recordAt o.slot.toNat).cls.level)
    (h : s.release o d now = .ok s') : s'.WellFormed ∧ s'.Holds :=
  have hk := release_keeps hw hh h
  ⟨hk.1, release_conserved_if hw hh hod h, release_holdingsByClass_if hh hcls h, hk.2⟩

end Krepi.Proofs.BudgetLedger
