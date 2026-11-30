module

public import Krepi.SpecProperties.BudgetLedger.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.BudgetLedger.ArithLemmas
import Krepi.Proofs.BudgetLedger.FrameLemmas

/-!
# Budget ledger: the charge

`charge` of the specification of the `budget-ledger` component, for general
states:

- `charge_ok` takes a charge that succeeds apart: the thread resolves to
  `ti` and the owner to `oi`, and the state is the one with the charged
  record of the owner in `oi`, the charged class ledger of its class, and
  then the `cpu` of the record in `ti` raised by the interval;
- `charge_recordAt_ne`, `charge_recordAt_fields` and `charge_frame` say what
  a charge leaves as it was: every record but those of the slots of the
  thread and the owner, every field of a record but `spent`, `stamp` and
  `cpu`, the object table, the number of records and every field of the
  ledger but the class ledgers;
- `charge_wellFormed` and `charge_keeps` export that a charge keeps the state
  well-formed, and every invariant that holds at every time on a
  well-formed state where all of them hold;
- `charge_bounded` keeps the bounds from a time `t` to the end of the
  interval, under the premises of the charge at its start.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.BudgetLedger

open Krepi.Spec.BudgetLedger
open Krepi.Spec.Objects (ObjectRef)

/-- The state after the first two writes of a charge: the charged record of
the owner in `oi` and the charged class ledger of its class. -/
abbrev chargeOwner (s : State) (oi : Nat) (since now : Nat) : State :=
  (s.setRecord oi (s.ledger.chargeRecord (s.recordAt oi) since now)).setClass (s.recordAt oi).cls
    (s.ledger.chargeClass (s.recordAt oi).cls (s.ledger.classes.get (s.recordAt oi).cls) since now)

/-- The record of the thread after a charge: its `cpu` raised by the
interval. -/
abbrev chargeThread (r : Record) (since now : Nat) : Record :=
  { r with cpu := UInt64.ofNat (r.cpu.toNat + (now - since)) }

/-- A charge that succeeds: the thread resolves to `ti`, the owner to `oi`,
and the state is the one with the owner's record and its class ledger
charged, then the `cpu` of the record in `ti` raised. -/
theorem charge_ok {s s' : State} {t o : ObjectRef} {since now : UInt64}
    (h : s.charge t o since now = .ok s') :
    ∃ ti oi, s.resolve t = .ok ti ∧ s.resolve o = .ok oi ∧
      s' = (chargeOwner s oi since.toNat now.toNat).setRecord ti
        (chargeThread ((chargeOwner s oi since.toNat now.toNat).recordAt ti) since.toNat
          now.toNat) := by
  unfold State.charge at h
  rw [exc_bind_ok] at h
  obtain ⟨ti, hti, h⟩ := h
  rw [exc_bind_ok] at h
  obtain ⟨oi, hoi, h⟩ := h
  rw [exc_pure_ok] at h
  exact ⟨ti, oi, hti, hoi, h.symm⟩

/-- A charge leaves the record of every slot but those of the thread and the
owner as it was. -/
theorem charge_recordAt_ne {s s' : State} {t o : ObjectRef} {since now : UInt64}
    (h : s.charge t o since now = .ok s') {i : Nat} (ht : i ≠ t.slot.toNat)
    (ho : i ≠ o.slot.toNat) : s'.recordAt i = s.recordAt i := by
  obtain ⟨ti, oi, hti, hoi, rfl⟩ := charge_ok h
  rw [← (resolve_ok hti).1] at ht
  rw [← (resolve_ok hoi).1] at ho
  rw [recordAt_setRecord_ne _ _ ht, setClass_recordAt, recordAt_setRecord_ne _ _ ho]

/-- The record of a slot after the first two writes of a charge: the old one
or the old one charged. -/
theorem chargeOwner_recordAt (s : State) (oi since now i : Nat) :
    (chargeOwner s oi since now).recordAt i = s.recordAt i ∨
      (chargeOwner s oi since now).recordAt i =
        s.ledger.chargeRecord (s.recordAt i) since now := by
  rw [setClass_recordAt, recordAt_setRecord]
  split
  · rename_i hj
    obtain ⟨rfl, -⟩ := hj
    exact Or.inr rfl
  · exact Or.inl rfl

/-- A charge keeps every field of every record but `spent`, `stamp` and
`cpu`. -/
theorem charge_recordAt_fields {s s' : State} {t o : ObjectRef} {since now : UInt64}
    (h : s.charge t o since now = .ok s') (i : Nat) :
    (s'.recordAt i).cls = (s.recordAt i).cls ∧ (s'.recordAt i).ceiling = (s.recordAt i).ceiling ∧
      (s'.recordAt i).holdings = (s.recordAt i).holdings ∧
      (s'.recordAt i).source = (s.recordAt i).source ∧
      (s'.recordAt i).effective = (s.recordAt i).effective ∧
      (s'.recordAt i).pending = (s.recordAt i).pending := by
  obtain ⟨ti, oi, -, -, rfl⟩ := charge_ok h
  rw [recordAt_setRecord]
  split
  · rename_i hj
    obtain ⟨rfl, -⟩ := hj
    rcases chargeOwner_recordAt s oi since.toNat now.toNat i with e | e <;> simp [e]
  · rcases chargeOwner_recordAt s oi since.toNat now.toNat i with e | e <;> simp [e]

/-- A charge keeps the object table, the number of records and every field
of the ledger but the class ledgers. -/
theorem charge_frame {s s' : State} {t o : ObjectRef} {since now : UInt64}
    (h : s.charge t o since now = .ok s') :
    s'.table = s.table ∧ s'.records.length = s.records.length ∧
      s'.ledger = { s.ledger with classes := s'.ledger.classes } := by
  obtain ⟨ti, oi, -, -, rfl⟩ := charge_ok h
  refine ⟨rfl, by simp, rfl⟩

theorem charge_wellFormed {s s' : State} {t o : ObjectRef} {since now : UInt64} (hw : s.WellFormed)
    (h : s.charge t o since now = .ok s') : s'.WellFormed := by
  obtain ⟨ti, oi, -, -, rfl⟩ := charge_ok h
  exact wellFormed_setRecord (wellFormed_setClass (wellFormed_setRecord hw _ _) _ _) _ _

/-- A charge keeps the state well-formed and every invariant that holds at
every time: it moves no holding and writes no class, source, effective
class or pending tick. -/
theorem charge_keeps {s s' : State} {t o : ObjectRef} {since now : UInt64} (hw : s.WellFormed)
    (hh : s.Holds) (h : s.charge t o since now = .ok s') : s'.WellFormed ∧ s'.Holds := by
  refine ⟨charge_wellFormed hw h, ?_⟩
  obtain ⟨ti, oi, -, -, rfl⟩ := charge_ok h
  have h1 := holds_setRecord hh (i := oi)
    (r := s.ledger.chargeRecord (s.recordAt oi) since.toNat now.toNat)
    (fun _ => rfl) rfl (loansShaped_recordAt hh.2.2.1 oi) (pendingZero_recordAt hh.2.2.2.2 oi)
  have h2 := (holds_setClass (k := (s.recordAt oi).cls)
    (c := s.ledger.chargeClass (s.recordAt oi).cls (s.ledger.classes.get (s.recordAt oi).cls)
      since.toNat now.toNat)).2 h1
  exact holds_setRecord h2 (fun _ => rfl) rfl (loansShaped_recordAt h2.2.2.1 ti)
    (pendingZero_recordAt h2.2.2.2.2 ti)

/-- The first two writes of a charge keep the `cpu` of every record. -/
theorem chargeOwner_cpu (s : State) (oi : Nat) (since now : Nat) (i : Nat) :
    ((chargeOwner s oi since now).recordAt i).cpu = (s.recordAt i).cpu := by
  rw [setClass_recordAt, recordAt_setRecord]
  split
  · rename_i hj
    obtain ⟨rfl, -⟩ := hj
    rfl
  · rfl

/-- A charge keeps the bounds from `t` to the end `now` of its interval, when
at its start `since` the record of the owner and the class ledger of its
class are within the bounds and the `cpu` of the thread is at most
`since - E`. -/
theorem charge_bounded {s s' : State} {thread owner : ObjectRef} {since now : UInt64} {t : Nat}
    (hb : s.Bounded t) (ht : t ≤ now.toNat) (hE : s.ledger.E ≤ since.toNat)
    (hs : since.toNat ≤ now.toNat)
    (hos : (s.recordAt owner.slot.toNat).spent.toNat ≤ since.toNat - s.ledger.E)
    (hcs : (s.ledger.classes.get (s.recordAt owner.slot.toNat).cls).spent.toNat ≤
      since.toNat - s.ledger.E)
    (htc : (s.recordAt thread.slot.toNat).cpu.toNat ≤ since.toNat - s.ledger.E)
    (h : s.charge thread owner since now = .ok s') : s'.Bounded now.toNat := by
  obtain ⟨ti, oi, hti, hoi, rfl⟩ := charge_ok h
  obtain ⟨rfl, -⟩ := resolve_ok hti
  obtain ⟨rfl, -⟩ := resolve_ok hoi
  have hb' := bounded_mono hb ht
  have hr := bounded_recordAt hb' owner.slot.toNat
  have h1 := bounded_setRecord hb'
    (r := s.ledger.chargeRecord (s.recordAt owner.slot.toNat) since.toNat now.toNat)
    ⟨by have := chargeRecord_spent_le s.ledger (s.recordAt owner.slot.toNat) hE hs; omega,
      by rw [chargeRecord_cpu]; exact hr.2.1,
      chargeRecord_stamp_le _ _ _ _⟩ owner.slot.toNat
  have h2 := bounded_setClass h1 (k := (s.recordAt owner.slot.toNat).cls)
    (c := s.ledger.chargeClass (s.recordAt owner.slot.toNat).cls
      (s.ledger.classes.get (s.recordAt owner.slot.toNat).cls) since.toNat now.toNat)
    ⟨by
      have := chargeClass_spent_le s.ledger (s.recordAt owner.slot.toNat).cls
        (s.ledger.classes.get (s.recordAt owner.slot.toNat).cls) hE hs
      simp only [setRecord_ledger]
      omega,
      chargeClass_stamp_le _ _ _ _ _⟩
  have hr2 := bounded_recordAt h2 thread.slot.toNat
  refine bounded_setRecord h2
    (r := chargeThread ((chargeOwner s owner.slot.toNat since.toNat now.toNat).recordAt
      thread.slot.toNat) since.toNat now.toNat) ⟨hr2.1, ?_, hr2.2.2⟩ thread.slot.toNat
  have hc := chargeOwner_cpu s owner.slot.toNat since.toNat now.toNat thread.slot.toNat
  refine Nat.le_trans (toNat_ofNat_le _) ?_
  simp only [setClass_ledger, setRecord_ledger, ledger_setClass_E]
  rw [hc]
  omega

end Krepi.Proofs.BudgetLedger
