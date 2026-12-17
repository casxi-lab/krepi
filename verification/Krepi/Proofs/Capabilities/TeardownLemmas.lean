module

public import Krepi.SpecProperties.Capabilities.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.PlaceLemmas
import Krepi.Proofs.Capabilities.RemoveHoldsLemmas
import Krepi.Proofs.Capabilities.CloseLemmas
import Krepi.Proofs.Capabilities.DeriveLemmas
import Krepi.Proofs.Capabilities.RevokeStepLemmas

/-!
# Capabilities: a step of the teardown of a table

A step makes one step of the revocation of the lowest pending target among
its slots or deletes their filled entries (`teardownStep_ok`); either is
a finite sequence of deletions and clearings of marks (`Removes`), which keeps
the state well-formed, every functional invariant, and fills no entry
(`removes_keeps`, `removes_holds`). A step either advances its progress within
the table or keeps it and lowers `revocationMeasure`
(`teardownStep_terminates`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Capabilities.TeardownLemmas

open Krepi.Spec.Capabilities
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Proofs.Capabilities.CapTableLemmas Krepi.Proofs.Capabilities.RemoveHoldsLemmas
open Krepi.Proofs.Capabilities.RevokeStepLemmas

/-- A finite sequence of deletions by `remove` and clearings of a mark. -/
inductive Removes : State → State → Prop
  | refl (s : State) : Removes s s
  | remove {s t u : State} (p i : Nat) : s.remove p i = .ok t → Removes t u → Removes s u
  | clear {s u : State} (r : EntryRef) :
      Removes (s.update r ({ · with revocation := .clear })) u → Removes s u

theorem Removes.trans {s t u : State} (h1 : Removes s t) (h2 : Removes t u) : Removes s u := by
  induction h1 with
  | refl => exact h2
  | remove p i h _ ih => exact .remove p i h (ih h2)
  | clear r _ ih => exact .clear r (ih h2)

/-- The clearing of a mark keeps the state well-formed and the filled entries. -/
theorem clear_facts {t : State} (r : EntryRef) (hw : t.WellFormed) :
    (t.update r ({ · with revocation := .clear })).WellFormed ∧
      (t.update r ({ · with revocation := .clear })).filledCount = t.filledCount ∧
      ∀ q, (t.update r ({ · with revocation := .clear })).filledIn q = t.filledIn q := by
  cases hr : t.live r
  · rw [update_of_not_live _ hr]; exact ⟨hw, rfl, fun _ => rfl⟩
  · obtain ⟨e, hd, -, hu⟩ := mark_set hr
    refine ⟨mark_wellFormed hw hr, mark_filledCount hr, fun q => ?_⟩
    have := filledIn_setEntry t (by rw [← deref?_eq]; exact hd) { e with revocation := .clear } q
    rw [hu]; exact Nat.add_right_cancel this

/-- Deletions keep the state well-formed and fill no entry. -/
theorem removes_keeps {s s' : State} (h : Removes s s') : s.WellFormed →
    s'.WellFormed ∧ s'.filledCount ≤ s.filledCount ∧ ∀ q, s'.filledIn q ≤ s.filledIn q := by
  induction h with
  | refl => exact fun hw => ⟨hw, Nat.le_refl _, fun _ => Nat.le_refl _⟩
  | remove p i h1 _ ih =>
    intro hw
    obtain ⟨w, f, g⟩ := ih (remove_wellFormed hw h1)
    have := remove_filledCount hw h1
    exact ⟨w, by omega, fun q => by have := remove_filledIn hw h1 q; have := g q; omega⟩
  | clear r _ ih =>
    intro hw
    obtain ⟨w, f, g⟩ := ih (clear_facts r hw).1
    rw [(clear_facts r hw).2.1] at f
    exact ⟨w, f, fun q => by rw [← (clear_facts r hw).2.2 q]; exact g q⟩

/-- Deletions keep every functional invariant. -/
theorem removes_holds {s s' : State} (h : Removes s s') : s.WellFormed → s.Holds → s'.Holds := by
  induction h with
  | refl => exact fun _ hh => hh
  | remove p i h1 _ ih => exact fun hw hh => ih (remove_wellFormed hw h1) (remove_holds hw hh h1)
  | clear r _ ih => exact fun hw hh => ih (clear_keeps hw hh).1 (clear_keeps hw hh).2.1

theorem removeLeaves_removes {r : EntryRef} : ∀ (n : Nat) {s s' : State} {ks : List Key},
    s.removeLeaves r n = .ok (s', ks) → Removes s s'
  | 0, _, _, _, h => by
    simp only [State.removeLeaves, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h; exact .refl _
  | n + 1, _, _, _, h => by
    rcases removeLeaves_ok h with ⟨-, rfl⟩ | ⟨-, t, ks', h1, h2⟩
    · exact .refl _
    · exact .remove _ _ h1 (removeLeaves_removes n h2)

theorem revokeStep_removes {s s' : State} {r : EntryRef} {v : RevokeResult}
    (h : s.revokeStep r = .ok (s', v)) : Removes s s' := by
  obtain ⟨n, t, ks, -, h1, h2⟩ := revokeStep_ok h
  rcases h2 with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact removeLeaves_removes n h1
  · exact (removeLeaves_removes n h1).trans (.clear r (.refl _))

/-- The deletions of the filled entries of a list of slots of `p`, one after
the other, by a function `f` with the recursion of a step of a teardown. -/
theorem slots_removes {p : ObjectRef}
    {f : State → ObjectRef → List Nat → Except CapabilityError (State × List Key)}
    (h0 : ∀ s, f s p [] = .ok (s, []))
    (h1 : ∀ s i is, f s p (i :: is) = if (s.view p i).filled then do
      let s' ← s.remove p.slot.toNat i
      let (s'', ks) ← f s' p is
      pure (s'', s.removeKeys p.slot.toNat i ++ ks) else f s p is) :
    ∀ (l : List Nat) {s s' : State} {ks : List Key}, f s p l = .ok (s', ks) → Removes s s'
  | [], _, _, _, h => by
    rw [h0, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h; exact .refl _
  | i :: is, s, _, _, h => by
    rw [h1] at h
    split at h
    · rw [cap_bind_ok] at h
      obtain ⟨t, h2, h3⟩ := h
      rw [cap_bind_ok] at h3
      obtain ⟨⟨u, ks'⟩, h4, h5⟩ := h3
      simp only [cap_pure_ok, Prod.mk.injEq] at h5
      obtain ⟨rfl, -⟩ := h5
      exact .remove _ _ h2 (slots_removes h0 h1 is h4)
    · exact slots_removes h0 h1 is h

/-- A step of a teardown taken apart (its bound is 4 slots): a step of the
revocation of the lowest pending target with the progress kept, or deletions
with the progress advanced or completion. -/
theorem teardownStep_ok {s s' : State} {p : ObjectRef} {next : UInt64} {v : TeardownResult}
    (h : s.teardownStep p next = .ok (s', v)) : ¬s.slots ≤ next.toNat ∧
      ((∃ i w, s.pendingTarget? p next.toNat = some i ∧ v = .next next ∧
        s.revokeStep (refAt p i (s.view p i).generation) = .ok (s', w)) ∨
      (Removes s s' ∧ v = if next.toNat + 4 < s.slots then
        .next (UInt64.ofNat (next.toNat + 4)) else .complete)) := by
  unfold State.teardownStep at h
  cases hk : s.teardownStepKeyed p next with
  | error e => rw [hk] at h; cases h
  | ok x =>
    obtain ⟨s'', v', ks⟩ := x
    rw [hk] at h
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    unfold State.teardownStepKeyed at hk
    simp only at hk
    obtain ⟨h1, hk⟩ := DeriveLemmas.ite_throw_ok hk
    refine ⟨h1, ?_⟩
    split at hk
    · rename_i i hi
      rw [cap_bind_ok] at hk
      obtain ⟨⟨t, w, ks'⟩, h2, h3⟩ := hk
      simp only [cap_pure_ok, Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl, -⟩ := h3
      exact Or.inl ⟨i, w, hi, rfl, by unfold State.revokeStep; rw [h2]; rfl⟩
    · rw [cap_bind_ok] at hk
      obtain ⟨⟨t, ks'⟩, h2, h3⟩ := hk
      simp only [cap_pure_ok, Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl, -⟩ := h3
      refine Or.inr ⟨?_, rfl⟩
      refine slots_removes ?_ ?_ _ h2 <;> intros <;> rfl

/-- A step of a teardown is a sequence of deletions and clearings of marks. -/
theorem teardownStepCall_objects {s s' : State} {p : ObjectRef} {next : UInt64}
    {v : TeardownResult} (h : s.teardownStep p next = .ok (s', v)) : Removes s s' := by
  rcases (teardownStep_ok h).2 with ⟨_, _, -, -, h2⟩ | ⟨h2, -⟩
  · exact revokeStep_removes h2
  · exact h2

theorem teardownStepCall_wellFormed {s s' : State} {p : ObjectRef} {next : UInt64}
    {v : TeardownResult} (hw : s.WellFormed) (h : s.teardownStep p next = .ok (s', v)) :
    s'.WellFormed := (removes_keeps (teardownStepCall_objects h) hw).1

theorem teardownStepCall_holds {s s' : State} {p : ObjectRef} {next : UInt64}
    {v : TeardownResult} (hw : s.WellFormed) (hh : s.Holds)
    (h : s.teardownStep p next = .ok (s', v)) : s'.Holds :=
  removes_holds (teardownStepCall_objects h) hw hh

theorem teardownStepCall_filledIn {s s' : State} {p : ObjectRef} {next : UInt64}
    {v : TeardownResult} (hw : s.WellFormed) (h : s.teardownStep p next = .ok (s', v)) (q : Nat) :
    s'.filledIn q ≤ s.filledIn q := (removes_keeps (teardownStepCall_objects h) hw).2.2 q

theorem teardownStep_wellFormed {s s' : State} (hw : s.WellFormed)
    (h : State.Step .teardownStep s s') : s'.WellFormed := by
  obtain ⟨_, _, _, -, h⟩ := h
  exact teardownStepCall_wellFormed hw h

theorem teardownStep_holds {s s' : State} (hw : s.WellFormed) (hh : s.Holds)
    (h : State.Step .teardownStep s s') : s'.Holds := by
  obtain ⟨_, _, _, -, h⟩ := h
  exact teardownStepCall_holds hw hh h

/-- A usable view of a slot within the table is the entry of a live reference. -/
theorem view_live {s : State} {p : ObjectRef} {i : Nat} (hw : s.WellFormed) (hi : i < s.slots)
    (hu : (s.view p i).state = .usable) :
    s.deref? (refAt p i (s.view p i).generation) = some (s.view p i) ∧
      s.live (refAt p i (s.view p i).generation) = true := by
  obtain ⟨h0, hep⟩ := CloseLemmas.view_usable hu
  have hd : s.deref? (refAt p i (s.view p i).generation) = some (s.view p i) := by
    rw [deref?_eq]; simp only [refAt, toNat_ofNat16 (Nat.lt_of_lt_of_le hi (slots_le hw))]
    exact h0
  have hg := (PlaceLemmas.shaped_generation (hw.2.2.2.2 _ (mk_mem_cells.2 h0))).1
  refine ⟨hd, live_iff.2 ⟨?_, _, hd, by unfold Entry.filled; rw [hu], hep, rfl⟩⟩
  simp only [refAt, EntryRef.isNone, beq_eq_false_iff_ne, ne_eq]
  intro h0'; rw [h0'] at hg; simp at hg

/-- Clearing the mark of a marked live entry lowers the measure. -/
theorem mark_lt {s : State} {r : EntryRef} (hr : s.live r = true)
    (hm : (s.entryOf r).revocation = .removing) :
    (s.update r ({ · with revocation := .clear })).revocationMeasure < s.revocationMeasure := by
  obtain ⟨e, hd, -, hu⟩ := mark_set hr
  have := sum_countP_setEntry s (·.revocation == .removing) (by rw [← deref?_eq]; exact hd)
    { e with revocation := .clear }
  rw [entryOf_eq, hd] at hm
  simp only [Option.getD_some] at hm
  unfold State.revocationMeasure
  rw [mark_filledCount hr, hu, markedCount_eq, markedCount_eq]
  simp only [hm] at this
  simp at this
  omega

/-- A step of a teardown completes only from its last slots, and otherwise
advances its progress within the table or keeps it and lowers the measure. -/
theorem teardownStep_terminates {s s' : State} {p : ObjectRef} {next : UInt64} {v : TeardownResult}
    (hw : s.WellFormed) (hh : s.Holds) : s.teardownStep p next = .ok (s', v) →
    match v with
    | .complete => s.slots ≤ next.toNat + 4
    | .next n =>
      n.toNat < s.slots ∧
        (next.toNat < n.toNat ∨ n = next ∧ s'.revocationMeasure < s.revocationMeasure) := by
  intro h
  have hs := slots_le hw
  obtain ⟨h1, ⟨i, w, hi, rfl, h2⟩ | ⟨-, rfl⟩⟩ := teardownStep_ok h
  · refine ⟨Nat.lt_of_not_le h1, Or.inr ⟨rfl, ?_⟩⟩
    have hm : i ∈ List.range' next.toNat (min 4 (s.slots - next.toNat)) :=
      List.mem_of_find?_eq_some hi
    have hp := List.find?_some hi
    simp only [List.mem_range'_1] at hm
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨hd, hl⟩ := view_live hw (by omega) hp.1
    cases hc : s.hasChild (refAt p i (s.view p i).generation)
    · obtain ⟨n, t, ks, hn, h3, h5⟩ := revokeStep_ok h2
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rcases removeLeaves_ok h3 with ⟨-, rfl⟩ | ⟨hc', -⟩
      · rcases h5 with ⟨hc', -⟩ | ⟨-, rfl⟩
        · rw [hc] at hc'; cases hc'
        · exact mark_lt hl (by rw [entryOf_eq, hd]; exact hp.2)
      · rw [hc] at hc'; cases hc'
    · have := revokeStep_filledCount hw hh h2
      have := revokeStep_markedCount hw hh h2
      simp only [hc, ite_true] at *
      unfold State.revocationMeasure; omega
  · by_cases hc : next.toNat + 4 < s.slots
    · simp only [hc, ite_true]
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      exact ⟨hc, Or.inl (by omega)⟩
    · simp only [hc, ite_false]
      omega

end Krepi.Proofs.Capabilities.TeardownLemmas
