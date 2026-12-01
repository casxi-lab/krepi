module

public import Krepi.SpecProperties.BudgetLedger.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.BudgetLedger.FrameLemmas
import Krepi.Proofs.BudgetLedger.AdmissionLemmas
import Krepi.Proofs.BudgetLedger.ThreadSlotLemmas

/-!
# Budget ledger: the boot of the root in the composed layer

The boot of the root of the composed layer of the specification of the
`budget-ledger` component, for general states: the transition taken apart
(`bootRoot_apply_ok`), and the per-step conjunctions that the statements on
the transition and on the reachable states restate:
`bootRoot_step_wellFormed` (well-formedness alone) and `bootRoot_step_keeps`
(well-formedness and every invariant of the composed layer), with their
forms for `Composed.StepBy`. The root's thread slot was free, so it held the
cleared record and had no creator and no loan; the occupation keeps the
generation of the slot, so every reference of a thread slot stays, and only
adds a live reference.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.BudgetLedger

open Krepi.Spec.BudgetLedger
open Krepi.Spec.Objects (ObjectRef ObjectTable)

/-- The boot of the root that succeeds: the occupation of the slot for the
kernel domain and the admission of the root on the new table. -/
theorem bootRoot_apply_ok {c c' : Composed} {slot : UInt32} {now : UInt64}
    (h : c.apply (.bootRoot slot now) = some (.ok c')) :
    ∃ t root s, occupyThread c.state.table slot .kernel = .ok (t, root) ∧
      ({ c.state with table := t } : State).admitRoot root now = .ok s ∧
      c' = { c with state := s } := by
  simp only [Composed.apply] at h
  split at h
  · exact absurd h (by simp)
  simp only [Option.some.injEq] at h
  unfold Composed.bootRoot at h
  obtain ⟨⟨t, root⟩, h1, h⟩ := exc_bind_ok.1 h
  rw [exc_mapError_ok] at h1
  simp only at h
  obtain ⟨s, h2, h⟩ := exc_bind_ok.1 h
  rw [exc_mapError_ok] at h2
  exact ⟨t, root, s, h1, h2, (exc_pure_ok.1 h).symm⟩

/-- The admission of the root writes the root's slot alone, without a source,
and keeps the table. -/
theorem bootRoot_admitRoot_records {s s' : State} {root : ObjectRef} {now : UInt64}
    (h : s.admitRoot root now = .ok s') :
    s'.table = s.table ∧ (s'.recordAt root.slot.toNat).source = none ∧
      ∀ j, j ≠ root.slot.toNat → s'.recordAt j = s.recordAt j := by
  obtain ⟨i, hi, -, rfl⟩ := admitRoot_ok h
  obtain ⟨rfl, -⟩ := resolve_ok hi
  refine ⟨rfl, ?_, fun j hj => recordAt_setRecord_ne s _ hj⟩
  change ((s.setRecord _ _).recordAt _).source = none
  rw [recordAt_setRecord]
  split
  · rfl
  · rename_i hn
    rw [recordAt_of_le (Nat.le_of_not_lt fun hl => hn ⟨rfl, hl⟩)]
    rfl

/-- The boot of the root keeps the composed layer well-formed. -/
theorem bootRoot_step_wellFormed {c c' : Composed} {slot : UInt32} {now : UInt64}
    (hw : c.WellFormed) (h : c.apply (.bootRoot slot now) = some (.ok c')) : c'.WellFormed := by
  obtain ⟨t, root, s, ho, ha, rfl⟩ := bootRoot_apply_ok h
  obtain ⟨sl, -, -, hcap, -, -, -, -⟩ := occupyThread_ok ho
  have hsw := admitRoot_wellFormed (wellFormed_withTable hw.1 (hcap .thread)) ha
  have hn : s.table.capacity .thread = c.state.table.capacity .thread := by
    rw [(bootRoot_admitRoot_records ha).1]
    exact hcap .thread
  exact threadSlot_wellFormed hw hsw hn rfl rfl

/-- The boot of the root keeps the composed layer well-formed and every
invariant of the composed layer: those of its state, free slots holding
nothing, creators live and loans matching the sources. -/
theorem bootRoot_step_keeps {c c' : Composed} {slot : UInt32} {now : UInt64}
    (hw : c.WellFormed) (hh : c.Holds) (h : c.apply (.bootRoot slot now) = some (.ok c')) :
    c'.WellFormed ∧ c'.Holds := by
  have hw' := bootRoot_step_wellFormed hw h
  obtain ⟨t, root, s, ho, ha, rfl⟩ := bootRoot_apply_ok h
  obtain ⟨sl, hsl, hfree, hcap, hnum, hne, hself, rfl⟩ := occupyThread_ok ho
  have hsh := (admitRoot_keeps (wellFormed_withTable hw.1 (hcap .thread))
    (holds_withTable.2 hh.1) ha).2
  obtain ⟨htab, hsrc, hrec⟩ := bootRoot_admitRoot_records ha
  simp only at htab hsrc hrec
  have hilt : slot.toNat < c.slots := threadSlot_lt_of_slot? hsl
  have hfa : c.allocatedAt slot.toNat = false := threadSlot_allocatedAt_of_free hsl hfree
  obtain ⟨hfc, hlm, hcl⟩ := occupy_frame (c' := { c with state := s }) hh hsl hfree
    (by simp only [htab]; exact hnum .thread) (by simp only [Composed.slots, htab]; exact hcap .thread)
    (fun j hj => by simp only [htab]; exact hne j hj) (by simp only [htab]; exact hself)
    rfl (fun _ _ => rfl) hsrc
    (fun j hj => ⟨congrArg _ (hrec j hj), congrArg _ (hrec j hj), fun _ => hrec j hj⟩)
  refine ⟨hw', hsh, hfc, fun j hj => ?_, hlm⟩
  by_cases hji : j = slot.toNat
  · subst hji
    have hcr := (hh.2.1 _ hilt hfa).2.1
    simp only [Composed.creatorOk]
    change (match c.creatorAt slot.toNat with
      | none => true
      | some j => _) = true
    rw [hcr]
  · exact hcl j hj hji

/-- A boot of the root is the transition of an action `bootRoot`. -/
theorem bootRoot_stepBy {c c' : Composed} (h : c.StepBy .bootRoot c') :
    ∃ slot now, c.apply (.bootRoot slot now) = some (.ok c') := by
  obtain ⟨a, ha, h⟩ := h
  cases a with
  | bootRoot slot now => exact ⟨slot, now, h⟩
  | _ => cases ha

/-- `bootRoot_step_wellFormed` for `Composed.StepBy`. -/
theorem bootRoot_stepBy_wellFormed {c c' : Composed} (hw : c.WellFormed)
    (h : c.StepBy .bootRoot c') : c'.WellFormed := by
  obtain ⟨_, _, h⟩ := bootRoot_stepBy h
  exact bootRoot_step_wellFormed hw h

/-- `bootRoot_step_keeps` for `Composed.StepBy`. -/
theorem bootRoot_stepBy_keeps {c c' : Composed} (hw : c.WellFormed) (hh : c.Holds)
    (h : c.StepBy .bootRoot c') : c'.WellFormed ∧ c'.Holds := by
  obtain ⟨_, _, h⟩ := bootRoot_stepBy h
  exact bootRoot_step_keeps hw hh h

end Krepi.Proofs.BudgetLedger
