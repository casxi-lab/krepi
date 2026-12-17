module

public import Krepi.SpecProperties.Capabilities.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.CapUpdateLemmas
import Krepi.Proofs.Capabilities.PlaceLemmas
import Krepi.Proofs.Capabilities.RemoveHoldsLemmas
import Krepi.Proofs.Capabilities.CloseLemmas
import Krepi.Proofs.Capabilities.RevokeStepLemmas

/-!
# Capabilities: `Tables::revoke`

A call resolves its handle to a live usable target (`CloseLemmas.target_ok`), then completes
at once, sets the mark of the target (`RevokeStepLemmas.mark_*`) or runs one step
(`revoke_ok`). It keeps the invariants (`revoke_wellFormed`, `revoke_holds`), changes
objects, counts and filled entries as a removal of leaves (`revokeCall_objects`), and
an `Again` lowers `revokeMeasure` (`revoke_terminates`). Mathlib is imported so that
the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Capabilities.RevokeLemmas

open Krepi.Spec.Capabilities
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Proofs.Capabilities.CapTableLemmas Krepi.Proofs.Capabilities.CapUpdateLemmas
open Krepi.Proofs.Capabilities.RemoveHoldsLemmas Krepi.Proofs.Capabilities.RevokeStepLemmas

/-! ## Updates that keep the filled entries -/

theorem upd_filledIn {t : State} {q : EntryRef} {f : Entry → Entry}
    (hf : ∀ x, (f x).filled = x.filled) : (t.update q f).filledIn = t.filledIn := by
  funext p
  cases hq : t.live q
  · rw [update_of_not_live f hq]
  · obtain ⟨e, hd, hu⟩ := update_of_live f hq
    have := filledIn_setEntry t (by rw [← deref?_eq]; exact hd) (f e) p
    rw [hf] at this; rw [hu]; omega

/-! ## The removal of leaves and one step, with their results -/

/-- The removal of leaves keeps the state well-formed and fills no entry of any table. -/
theorem removeLeaves_wf {r : EntryRef} : ∀ (n : Nat) {s s' : State} {ks : List Key},
    s.WellFormed → s.removeLeaves r n = .ok (s', ks) → s'.WellFormed ∧ ∀ q, s'.filledIn q ≤ s.filledIn q
  | 0, _, _, _, hw, h => by
    simp only [State.removeLeaves, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact ⟨hw, fun _ => Nat.le_refl _⟩
  | n + 1, _, _, _, hw, h => by
    rcases removeLeaves_ok h with ⟨-, rfl⟩ | ⟨-, t, ks', h1, h2⟩
    · exact ⟨hw, fun _ => Nat.le_refl _⟩
    · obtain ⟨w, hq⟩ := removeLeaves_wf n (remove_wellFormed hw h1) h2
      exact ⟨w, fun q => Nat.le_trans (hq q) (by have := remove_filledIn hw h1 q; omega)⟩

/-- One step of the revocation, with its result: `Again` while the target has a child. -/
theorem revokeStep_res {s s' : State} {r : EntryRef} {v : RevokeResult}
    (h : s.revokeStep r = .ok (s', v)) : ∃ n t ks, 0 < n ∧ s.removeLeaves r n = .ok (t, ks) ∧
      ((t.hasChild r = true ∧ s' = t ∧ v = .again) ∨
        (t.hasChild r = false ∧ s' = t.update r ({ · with revocation := .clear }) ∧ v = .complete)) := by
  unfold State.revokeStep at h
  cases hk : s.revokeStepKeyed r with
  | error e => rw [hk] at h; cases h
  | ok p =>
    obtain ⟨s'', v', ks'⟩ := p
    rw [hk] at h
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    unfold State.revokeStepKeyed at hk
    rw [cap_bind_ok] at hk
    obtain ⟨⟨t, ks⟩, h1, h2⟩ := hk
    refine ⟨_, t, ks, by decide, h1, ?_⟩
    simp only at h2
    split at h2 <;> rename_i hc <;> simp only [cap_pure_ok, Prod.mk.injEq] at h2
    · exact Or.inl ⟨hc, h2.1.symm, h2.2.1.symm⟩
    · exact Or.inr ⟨by simpa using hc, h2.1.symm, h2.2.1.symm⟩

/-! ## `Tables::revoke` -/

section Revoke

variable {s s' : State} {caller : ObjectRef} {hd : UInt64} {v : RevokeResult}

/-- A call: a step of a marked target, the pending transition, or completion at once. -/
theorem revoke_ok (h : s.revoke caller hd = .ok (s', v)) : ∃ i e,
    s.resolveHandle caller hd .revoke = .ok (i, e) ∧
      ((e.revocation = .removing ∧ s.revokeStep (refAt caller i e.generation) = .ok (s', v)) ∨
        (e.revocation = .clear ∧ s.hasChild (refAt caller i e.generation) = true ∧
          s' = s.update (refAt caller i e.generation) ({ · with revocation := .removing }) ∧
          v = .again) ∨
        (s.hasChild (refAt caller i e.generation) = false ∧ s' = s ∧ v = .complete)) := by
  unfold State.revoke at h
  rw [cap_bind_ok] at h
  obtain ⟨⟨i, e⟩, h1, h2⟩ := h
  refine ⟨i, e, h1, ?_⟩
  simp only at h2
  split at h2
  · rename_i hr; exact Or.inl ⟨by simpa using hr, h2⟩
  · rename_i hr
    split at h2 <;> rename_i hc <;> simp only [cap_pure_ok, Prod.mk.injEq] at h2
    · exact Or.inr (Or.inl ⟨by cases hx : e.revocation <;> simp_all, hc, h2.1.symm, h2.2.symm⟩)
    · exact Or.inr (Or.inr ⟨by simpa using hc, h2.1.symm, h2.2.symm⟩)

/-- A call of `revoke` keeps the state well-formed. -/
theorem revokeCall_wellFormed (hw : s.WellFormed) (h : s.revoke caller hd = .ok (s', v)) :
    s'.WellFormed := by
  obtain ⟨i, e, h1, h2⟩ := revoke_ok h
  rcases h2 with ⟨-, h2⟩ | ⟨-, -, rfl, -⟩ | ⟨-, rfl, -⟩
  · obtain ⟨n, t, ks, -, h3, h4⟩ := revokeStep_ok h2
    have ht := (removeLeaves_wf n hw h3).1
    rcases h4 with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ht
    · cases hr : t.live (refAt caller i e.generation)
      · rw [update_of_not_live _ hr]; exact ht
      · exact mark_wellFormed ht hr
  · exact mark_wellFormed hw (CloseLemmas.target_ok hw h1).2.1
  · exact hw

/-- A call of `revoke` keeps every functional invariant. -/
theorem revokeCall_holds (hw : s.WellFormed) (hh : s.Holds) (h : s.revoke caller hd = .ok (s', v)) :
    s'.Holds := by
  obtain ⟨i, e, h1, h2⟩ := revoke_ok h
  obtain ⟨-, hl, he, -, hu, hm, -⟩ := CloseLemmas.target_ok hw h1
  rcases h2 with ⟨-, h2⟩ | ⟨-, -, rfl, -⟩ | ⟨-, rfl, -⟩
  · exact revokeStep_holds hw hh h2
  · exact mark_holds hw hh hl (.inr ⟨by rw [he]; exact hu, by rw [he]; exact hm⟩)
  · exact hh

/-- A call of `revoke` changes the objects, the counts and the filled entries of each table
as a removal of leaves below a target does. -/
theorem revokeCall_objects (h : s.revoke caller hd = .ok (s', v)) : ∃ r n t ks,
    s.removeLeaves r n = .ok (t, ks) ∧ s'.objects = t.objects ∧ s'.counts = t.counts ∧
      s'.filledIn = t.filledIn := by
  obtain ⟨i, e, -, h2⟩ := revoke_ok h
  rcases h2 with ⟨-, h2⟩ | ⟨-, -, rfl, -⟩ | ⟨-, rfl, -⟩
  · obtain ⟨n, t, ks, -, h3, h4⟩ := revokeStep_ok h2
    refine ⟨_, n, t, ks, h3, ?_⟩
    rcases h4 with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨update_objects _ _ _, update_counts _ _ _, upd_filledIn fun _ => rfl⟩
  · exact ⟨.none, 0, s, [], rfl, update_objects _ _ _, update_counts _ _ _, upd_filledIn fun _ => rfl⟩
  · exact ⟨.none, 0, _, [], rfl, rfl, rfl, rfl⟩

/-- `revoke` keeps the state well-formed (the shape of `RevokeWellFormed`). -/
theorem revoke_wellFormed (hw : s.WellFormed) (h : State.Step .revoke s s') : s'.WellFormed := by
  obtain ⟨_, _, _, -, hc⟩ := h
  exact revokeCall_wellFormed hw hc

/-- `revoke` keeps every functional invariant (the shape of the eleven `Revoke…` statements). -/
theorem revoke_holds (hw : s.WellFormed) (hh : s.Holds) (h : State.Step .revoke s s') : s'.Holds := by
  obtain ⟨_, _, _, -, hc⟩ := h
  exact revokeCall_holds hw hh hc

/-- A call of `revoke` that ends with `Again` lowers `revokeMeasure`, whether the process is live or not. -/
theorem revoke_terminates (hw : s.WellFormed) (hh : s.Holds) (h : s.revoke caller hd = .ok (s', .again)) :
    s'.revokeMeasure caller hd < s.revokeMeasure caller hd := by
  obtain ⟨i, e, h1, h2⟩ := revoke_ok h
  obtain ⟨rfl, hl, he, hv, -, -, hs⟩ := CloseLemmas.target_ok hw h1
  unfold State.revokeMeasure
  rw [hv]
  rcases h2 with ⟨hr, h2⟩ | ⟨hr, -, rfl, -⟩ | ⟨-, -, hc⟩
  · obtain ⟨n, t, ks, hn, h3, h4⟩ := revokeStep_res h2
    rcases h4 with ⟨hc, rfl, -⟩ | ⟨-, -, hc⟩
    · have hf := (removeLeaves_keeps n hw hh h3).2.2.1
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.pos_iff_ne_zero.1 hn)
      have hc' : s.hasChild (refAt caller (Handle.slot hd) e.generation) = true := by
        rcases removeLeaves_ok h3 with ⟨-, rfl⟩ | ⟨hs', -⟩
        · exact hc
        · exact hs'
      simp only [hc', Nat.zero_lt_succ, and_self, ite_true, hr] at hf ⊢
      split <;> omega
    · cases hc
  · have hd2 := update_deref? (f := ({ · with revocation := .removing })) hl
      (refAt caller (Handle.slot hd) e.generation)
    simp only [and_self, ite_true, he, deref?_eq, hs] at hd2
    rw [mark_filledCount hl, PlaceLemmas.view_eq hd2]
    obtain ⟨-, -, -, hep, -⟩ := CloseLemmas.resolveHandle_ok h1
    simp [hep, hr]
  · cases hc

end Revoke

end Krepi.Proofs.Capabilities.RevokeLemmas
