module

public import Krepi.SpecProperties.BudgetLedger.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.BudgetLedger.FrameLemmas
import Krepi.Proofs.BudgetLedger.AdmissionLemmas
import Krepi.Proofs.BudgetLedger.ConditionalLemmas
import Krepi.Proofs.BudgetLedger.ThreadSlotLemmas
import Krepi.Proofs.BudgetLedger.SameTableLemmas

/-!
# Budget ledger: the creation of a thread in the composed layer

The creation of the thread of a process in the composed layer of the
specification of the `budget-ledger` component, for general states: the
transition taken apart (`spawn_apply_ok`), and the per-step conjunctions
that the statements on the transition and on the reachable states restate:
`spawn_step_wellFormed` (well-formedness alone) and `spawn_step_keeps`
(well-formedness and every invariant of the composed layer), with their
forms for `Composed.StepBy`.

The new thread's slot was free, so it held the cleared record; a creator
that resolved to it would hold nothing, which check 3 of the admission
refuses, so the creator is another thread, and the premises of
`admit_keeps_if` hold. The scheduler's check gives the order of the classes
of the creator and of the new thread.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.BudgetLedger

open Krepi.Spec.BudgetLedger
open Krepi.Spec.Objects (ObjectRef ObjectTable Owner)

/-- A creation that succeeds: the occupation of the slot, the admission of
the new thread on the new table, the scheduler's check, and the creator
recorded. -/
theorem spawn_apply_ok {c c' : Composed} {creator : ObjectRef} {slot : UInt32} {owner : Owner}
    {k : Class} {amounts : PerClass UInt64} {ceiling : Class} {now : UInt64}
    (h : c.apply (.spawn creator slot owner k amounts ceiling now) = some (.ok c')) :
    ∃ t child s, occupyThread c.state.table slot owner = .ok (t, child) ∧
      ({ c.state with table := t } : State).admit creator child k amounts ceiling now = .ok s ∧
      k.above (c.state.recordAt creator.slot.toNat).cls = false ∧
      c' = { c with state := s, creator := c.creator.set slot.toNat (some creator.slot.toNat) } := by
  simp only [Composed.apply] at h
  split at h
  · simp only [Option.some.injEq] at h
    unfold Composed.spawn at h
    obtain ⟨⟨t, child⟩, h1, h⟩ := exc_bind_ok.1 h
    rw [exc_mapError_ok] at h1
    simp only at h
    obtain ⟨s, h2, h⟩ := exc_bind_ok.1 h
    rw [exc_mapError_ok] at h2
    split at h
    · exact absurd h (exc_throw_bind_ne _ _ _)
    rename_i hc
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
    exact ⟨t, child, s, h1, h2, hc.1, (exc_pure_ok.1 h).symm⟩
  · exact absurd h (by simp)

/-- The admission of a creation that succeeds: the creator resolves to a slot
other than the new thread's, which held the cleared record; the new
thread's record has no source and the class `k`; the creator's record keeps
its source and its class; the other records stay; and the table stays. -/
theorem spawn_admit_records {s s' : State} {c d : ObjectRef} {k : Class} {a : PerClass UInt64}
    {e : Class} {now : UInt64} (hw : s.WellFormed) (hd : s.recordAt d.slot.toNat = Record.cleared)
    (h : s.admit c d k a e now = .ok s') :
    s.resolve c = .ok c.slot.toNat ∧ c.slot ≠ d.slot ∧ s'.table = s.table ∧
      (s'.recordAt d.slot.toNat).source = none ∧ (s'.recordAt d.slot.toNat).cls = k ∧
      ∀ j, j ≠ d.slot.toNat → (s'.recordAt j).source = (s.recordAt j).source ∧
        (s'.recordAt j).cls = (s.recordAt j).cls ∧
        (j ≠ c.slot.toNat → s'.recordAt j = s.recordAt j) := by
  obtain ⟨hv, ci, di, hci, hdi, hheld, rfl⟩ := admit_ok h
  obtain ⟨rfl, -⟩ := resolve_ok hci
  obtain ⟨rfl, -⟩ := resolve_ok hdi
  have hcd : c.slot.toNat ≠ d.slot.toNat := by
    intro hcd
    rw [hcd, hd] at hheld
    have h1 := amountsHeld_le hheld k
    have h2 := amountsValid_self hv
    simp only [cleared_holding] at h1
    omega
  have hdl : d.slot.toNat < s.records.length := resolve_lt hw hdi
  have hcl : c.slot.toNat < s.records.length := resolve_lt hw hci
  refine ⟨hci, fun e => hcd (congrArg UInt32.toNat e), rfl, ?_, ?_, fun j hj => ?_⟩
  · rw [recordAt_setRecord_self (by rw [length_setRecord]; exact hdl)]
    rfl
  · rw [recordAt_setRecord_self (by rw [length_setRecord]; exact hdl)]
    rfl
  · rw [recordAt_setRecord_ne _ _ hj]
    by_cases hjc : j = c.slot.toNat
    · subst hjc
      rw [recordAt_setRecord_self hcl]
      exact ⟨rfl, rfl, fun e => absurd rfl e⟩
    · rw [recordAt_setRecord_ne _ _ hjc]
      exact ⟨rfl, rfl, fun _ => rfl⟩

/-- A creation keeps the composed layer well-formed. -/
theorem spawn_step_wellFormed {c c' : Composed} {creator : ObjectRef} {slot : UInt32}
    {owner : Owner} {k : Class} {amounts : PerClass UInt64} {ceiling : Class} {now : UInt64}
    (hw : c.WellFormed) (h : c.apply (.spawn creator slot owner k amounts ceiling now) = some (.ok c')) :
    c'.WellFormed := by
  obtain ⟨t, child, s, ho, ha, -, rfl⟩ := spawn_apply_ok h
  obtain ⟨sl, -, -, hcap, -, -, -, -⟩ := occupyThread_ok ho
  have hsw := admit_wellFormed (wellFormed_withTable hw.1 (hcap .thread)) ha
  have hn : s.table.capacity .thread = c.state.table.capacity .thread := by
    obtain ⟨-, -, -, -, -, -, rfl⟩ := admit_ok ha
    exact hcap .thread
  exact threadSlot_wellFormed hw hsw hn List.length_set rfl

/-- A creation keeps the composed layer well-formed and every invariant of the
composed layer: those of its state, free slots holding nothing, creators
live and loans matching the sources. -/
theorem spawn_step_keeps {c c' : Composed} {creator : ObjectRef} {slot : UInt32}
    {owner : Owner} {k : Class} {amounts : PerClass UInt64} {ceiling : Class} {now : UInt64}
    (hw : c.WellFormed) (hh : c.Holds)
    (h : c.apply (.spawn creator slot owner k amounts ceiling now) = some (.ok c')) :
    c'.WellFormed ∧ c'.Holds := by
  have hw' := spawn_step_wellFormed hw h
  obtain ⟨t, child, s, ho, ha, hk, hc'⟩ := spawn_apply_ok h
  have hst : c'.state = s := by rw [hc']
  have hcr' : c'.creator = c.creator.set slot.toNat (some creator.slot.toNat) := by rw [hc']
  have hl' : c'.lentTo = c.lentTo := by rw [hc']
  obtain ⟨sl, hsl, hfree, hcap, hnum, hne, hself, rfl⟩ := occupyThread_ok ho
  have hilt : slot.toNat < c.slots := threadSlot_lt_of_slot? hsl
  have hfa : c.allocatedAt slot.toNat = false := threadSlot_allocatedAt_of_free hsl hfree
  obtain ⟨hcleared, -, -⟩ := hh.2.1 _ hilt hfa
  have hs0w : ({ c.state with table := t } : State).WellFormed :=
    wellFormed_withTable hw.1 (hcap .thread)
  obtain ⟨hres, hcd, htab, hsrc, hcls, hrec⟩ := spawn_admit_records
    (d := ⟨c.state.table.number .thread, slot, sl.generation⟩) hs0w hcleared ha
  simp only at hres hcd htab hsrc hcls hrec
  have hsh := (admit_keeps_if hs0w (holds_withTable.2 hh.1) hcd
    (fun j _ => (congrArg (fun r => r.holding j) hcleared).trans (cleared_holding j)) ha).2
  have hci : creator.slot.toNat ≠ slot.toNat := fun e => hcd (UInt32.toNat_inj.1 e)
  have htab' : c'.state.table = t := by rw [hst, htab]
  have hca' : c'.allocatedAt creator.slot.toNat = true := by
    refine sameTable_resolve_allocated (r := creator) ?_
    rw [threadSlot_resolve_congr (s := ({ c.state with table := t } : State)) (by rw [htab'])
      (by rw [htab'])]
    exact hres
  have hca : c.allocatedAt creator.slot.toNat = true := by
    rw [← hca']
    exact (threadSlot_allocatedAt_congr (by rw [htab']; exact hne _ hci)).symm
  have hcl : c.creator.length = c.slots := hw.2.1
  have hcrj : ∀ j, j ≠ slot.toNat → c'.creatorAt j = c.creatorAt j := fun j hj => by
    simp only [Composed.creatorAt, hcr', sameTable_getD_set, hj, false_and, ↓reduceIte]
  obtain ⟨hfc, hlm, hcrl⟩ := occupy_frame (c' := c') hh hsl hfree
    (by rw [htab']; exact hnum .thread) (by simp only [Composed.slots, htab']; exact hcap .thread)
    (fun j hj => by rw [htab']; exact hne j hj) (by rw [htab']; exact hself)
    hl' hcrj (by rw [hst]; exact hsrc)
    (fun j hj => by
      rw [hst]
      exact ⟨(hrec j hj).1, (hrec j hj).2.1, fun ha => (hrec j hj).2.2 (fun e => by
        rw [e, hca] at ha; exact absurd ha (by simp))⟩)
  refine ⟨hw', by rw [hst]; exact hsh, hfc, fun j hj => ?_, hlm⟩
  by_cases hji : j = slot.toNat
  · subst hji
    have hcr : c'.creatorAt slot.toNat = some creator.slot.toNat := by
      simp only [Composed.creatorAt, hcr', sameTable_getD_set, hcl, hilt, and_self, ↓reduceIte]
    simp only [Composed.creatorOk, hcr, hca', Bool.and_true, Bool.and_eq_true, bne_iff_ne, ne_eq,
      hci, not_false_eq_true, decide_eq_true_eq, true_and]
    rw [hst, hcls, (hrec _ hci).2.1]
    have : ¬ (c.state.recordAt creator.slot.toNat).cls.level < k.level := fun hlt => by
      rw [(above_iff _ _).2 hlt] at hk
      exact absurd hk (by simp)
    exact Nat.le_of_not_lt this
  · exact hcrl j hj hji

/-- A creation is the transition of an action `spawn`. -/
theorem spawn_stepBy {c c' : Composed} (h : c.StepBy .spawn c') :
    ∃ creator slot owner k amounts ceiling now,
      c.apply (.spawn creator slot owner k amounts ceiling now) = some (.ok c') := by
  obtain ⟨a, ha, h⟩ := h
  cases a with
  | spawn creator slot owner k amounts ceiling now =>
    exact ⟨creator, slot, owner, k, amounts, ceiling, now, h⟩
  | _ => cases ha

/-- `spawn_step_wellFormed` for `Composed.StepBy`. -/
theorem spawn_stepBy_wellFormed {c c' : Composed} (hw : c.WellFormed) (h : c.StepBy .spawn c') :
    c'.WellFormed := by
  obtain ⟨_, _, _, _, _, _, _, h⟩ := spawn_stepBy h
  exact spawn_step_wellFormed hw h

/-- `spawn_step_keeps` for `Composed.StepBy`. -/
theorem spawn_stepBy_keeps {c c' : Composed} (hw : c.WellFormed) (hh : c.Holds)
    (h : c.StepBy .spawn c') : c'.WellFormed ∧ c'.Holds := by
  obtain ⟨_, _, _, _, _, _, _, h⟩ := spawn_stepBy h
  exact spawn_step_keeps hw hh h

end Krepi.Proofs.BudgetLedger
