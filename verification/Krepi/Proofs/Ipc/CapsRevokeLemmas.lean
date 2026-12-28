module

public import Krepi.Proofs.Ipc.CapsKeptLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CapPropertiesLemmas
import Krepi.Proofs.Capabilities.RemoveHoldsLemmas
import Krepi.Proofs.Capabilities.RevokeLemmas
import Krepi.Proofs.Capabilities.RevokeStepLemmas
import Krepi.Proofs.Capabilities.Refinement.RemoveSpecLemmas
import Krepi.Proofs.Ipc.Refinement.CapsDeliverySpecLemmas

/-!
# IPC: the capabilities that a step of a revocation keeps

A step of the revocation of a live entry `r` deletes leaves below `r` and no other entry:
each leaf that it finds has `r` in its path and shares its object with `r`, so that its
deletion releases nothing (`leaf_below`). Every entry that does not descend from `r`
stays, and a step that completes the revocation leaves no entry below `r`
(`revokeStep_step`). `revokeStep_entries` reads the tables after a step without any
premise.
-/

@[expose] public section

open Krepi.Spec.Capabilities
open Krepi.Proofs.Capabilities.CapTableLemmas Krepi.Proofs.Capabilities.CapFrameLemmas
open Krepi.Proofs.Capabilities.CapPropertiesLemmas (leaf_ne no_desc)
open Krepi.Proofs.Capabilities.RemoveLemmas Krepi.Proofs.Capabilities.RemoveHoldsLemmas
open Krepi.Proofs.Capabilities.RevokeLemmas (revokeStep_res)
open Krepi.Proofs.Capabilities.RevokeStepLemmas
open Krepi.Proofs.Capabilities.Refinement
open Krepi.Proofs.Ipc.IpcDeliverLemmas (ThreadsKept threadsKept_refl remove_entries)
open Krepi.Proofs.Ipc.Refinement.CapsLemmas (sameSlots_trans)
open Krepi.Proofs.Ipc.CapsKeptLemmas

namespace Krepi.Proofs.Ipc.CapsRevokeLemmas

variable {a b : State} {r : EntryRef}

/-! ## The leaf that a step deletes -/

theorem leafFrom_descends : ∀ (n : Nat) {x : EntryRef}, a.live x = true →
    RevokeDescends a x (a.leafFrom x n)
  | 0, x, _ => .refl x
  | n + 1, x, hx => by
    rw [revoke_leafFrom_succ hx]
    split
    · rename_i hc; exact .step hc (leafFrom_descends n hc)
    · exact .refl x

/-- The leaf below `r` that a step deletes: another entry, with `r` in its path, and not the last
capability of its object, which is that of `r`. -/
theorem leaf_below (hh : a.Holds) (hr : a.live r = true) (hc : a.hasChild r = true) :
    a.leafFrom r MAX_DEPTH ≠ r ∧ r ∈ (a.entryOf (a.leafFrom r MAX_DEPTH)).path ∧
      RevokeShared a (a.entryOf (a.leafFrom r MAX_DEPTH)) := by
  have hd := leafFrom_descends MAX_DEPTH hr
  have hn := leaf_ne hh hr hc
  have hL := hh.2.2.2.1
  have hP := hh.2.2.2.2.2.1
  refine ⟨hn, ?_, ?_⟩
  · rcases List.suffix_cons_iff.1 (hd.suffix hL hP hr) with h | h
    · exact absurd (List.cons.inj h).1.symm hn
    · exact (List.mem_filter.1 (h.subset List.mem_cons_self)).1
  · obtain ⟨h1, h2⟩ := hd.same hL hP hh.2.2.2.2.2.2.1 hr
    exact revoke_shared_of_two hh (leaf_live hc) hr hn h1.symm h2.symm

/-! ## The deletions of a step -/

/-- The deletions of a step keep the invariants, `r` and every entry that does not descend from it,
and make no reference live. -/
theorem removeLeaves_step : ∀ (n : Nat) {a b : State} {ks : List Key}, Good a → a.live r = true →
    a.removeLeaves r n = .ok (b, ks) →
    Good b ∧ b.live r = true ∧ SameSlots a.objects b.objects ∧ ThreadsKept a.objects b.objects ∧
      (∀ y, b.live y = true → a.live y = true) ∧
      ∀ y, a.live y = true → Stays a b y ∨ r ∈ (a.entryOf y).path ∧ b.live y = false
  | 0, a, _, _, hg, hr, h => by
    cases h
    exact ⟨hg, hr, sameSlots_refl _, threadsKept_refl _, fun _ h => h,
      fun y hy => .inl ⟨hy, rfl, rfl, rfl⟩⟩
  | n + 1, a, b, ks, hg, hr, h => by
    rcases removeLeaves_ok h with ⟨-, rfl⟩ | ⟨hc, t, ks', h1, h2⟩
    · exact ⟨hg, hr, sameSlots_refl _, threadsKept_refl _, fun _ h => h,
        fun y hy => .inl ⟨hy, rfl, rfl, rfl⟩⟩
    obtain ⟨hne, hp, hs⟩ := leaf_below hg.2.1 hr hc
    obtain ⟨e, hd, hf, -, href, he⟩ := live_cell (leaf_live hc)
    have hA : At a _ _ e := ⟨hg.1, hd, hf⟩
    rw [he] at hp hs
    obtain ⟨S, W⟩ := remove_shared hA hg.2.1.2.2.2.2.2.2.2.2.1 hg.2.2 hs h1
    have K : ∀ y, a.live y = true → _ := fun y hy => remove_stays hA h1 hy
    have hrt := ((K r hr).resolve_right fun h => hne (h.1.trans href).symm).1
    obtain ⟨g', r', S', T', L', K'⟩ := removeLeaves_step n
      ⟨remove_wellFormed hg.1 h1, remove_holds hg.1 hg.2.1 h1, W⟩ hrt h2
    refine ⟨g', r', sameSlots_trans S S', (remove_entries h1).1.trans T', fun y hy => ?_,
      fun y hy => ?_⟩
    · have h3 := L' y hy
      rw [live_remove hA h1, Bool.and_eq_true] at h3
      exact h3.1
    rcases K y hy with k | ⟨rfl, k⟩
    · exact (K' y k.1).imp k.trans fun h => ⟨k.2.2.2 ▸ h.1, h.2⟩
    · refine .inr ⟨by rw [hA.entryOf]; exact hp, ?_⟩
      exact Bool.eq_false_iff.2 fun h => by rw [L' _ h] at k; cases k

/-- **A step of the revocation** of a live entry `r` keeps the invariants and every entry that does
not descend from `r`; one that completes the revocation leaves no entry below `r`. -/
theorem revokeStep_step {v : RevokeResult} (hg : Good a) (hr : a.live r = true)
    (h : a.revokeStep r = .ok (b, v)) :
    Good b ∧ CapsKept a b (fun y => r ∈ (a.entryOf y).path) ∧
      (v = .complete → ∀ y, b.live y = true → r ∉ (b.entryOf y).path) := by
  obtain ⟨n, t, ks, -, h1, h2⟩ := revokeStep_res h
  obtain ⟨g, hl, S, T, -, K⟩ := removeLeaves_step n hg hr h1
  rcases h2 with ⟨-, rfl, rfl⟩ | ⟨hc, rfl, rfl⟩
  · exact ⟨g, .of S T K, fun h => by cases h⟩
  obtain ⟨w, hh, -, -, ho, -⟩ := clear_keeps (r := r) g.1 g.2.1
  have hM : ∀ y, t.live y = true → Stays t (t.update r ({ · with revocation := .clear })) y :=
    fun y hy => ⟨by rw [mark_live hl]; exact hy, mark_field Entry.kind (fun _ => rfl) hy,
      mark_field Entry.object (fun _ => rfl) hy, mark_field Entry.path (fun _ => rfl) hy⟩
  refine ⟨⟨w, hh, by rw [ho]; exact g.2.2⟩, .of (by rw [ho]; exact S) (by rw [ho]; exact T)
    fun y hy => (K y hy).imp (fun k => k.trans (hM y k.1)) fun k => ⟨k.1, ?_⟩, fun _ y hy => ?_⟩
  · rw [mark_live hl]; exact k.2
  · rw [mark_live hl] at hy
    obtain ⟨x, -, hf, hcx, -, hx⟩ := live_cell hy
    rw [(hM y hy).2.2.2, hx]
    exact no_desc g.2.1 hl hc _ _ hcx hf (Nat.le_refl _)

/-! ## The entries of the tables after a step -/

theorem removeLeaves_entries : ∀ (n : Nat) {a b : State} {ks : List Key},
    a.removeLeaves r n = .ok (b, ks) → ∀ q j y, b.entry? q j = some y →
      (∃ x, a.entry? q j = some x ∧ Keep x y) ∨ (y.kind = .process ∧ y.reserved = false)
  | 0, _, _, _, h, _, _, y, hy => by cases h; exact .inl ⟨y, hy, keep_refl y⟩
  | n + 1, _, _, _, h, q, j, y, hy => by
    rcases removeLeaves_ok h with ⟨-, rfl⟩ | ⟨-, t, ks', h1, h2⟩
    · exact .inl ⟨y, hy, keep_refl y⟩
    rcases removeLeaves_entries n h2 q j y hy with ⟨x, hx, k⟩ | h3
    · rcases (remove_entries h1).2 q j x hx with ⟨z, hz, k'⟩ | ⟨h3, h4⟩
      · exact .inl ⟨z, hz, k'.trans k⟩
      · exact .inr ⟨k.kind.trans h3, k.reserved.trans h4⟩
    · exact .inr h3

/-- After a step of a revocation each entry is the one before it kept but for its mark, or a deleted
one. -/
theorem revokeStep_entries {v : RevokeResult} (h : a.revokeStep r = .ok (b, v)) :
    ∀ q j y, b.entry? q j = some y →
      (∃ x, a.entry? q j = some x ∧ Keep x { y with revocation := x.revocation }) ∨
        (y.kind = .process ∧ y.reserved = false) := by
  obtain ⟨n, t, ks, -, h1, h2⟩ := revokeStep_ok h
  intro q j y hy
  obtain ⟨z, hz, hyz⟩ : ∃ z, t.entry? q j = some z ∧
      (y = z ∨ y = { z with revocation := .clear }) := by
    rcases h2 with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨y, hy, .inl rfl⟩
    cases hl : t.live r
    · rw [update_of_not_live _ hl] at hy; exact ⟨y, hy, .inl rfl⟩
    obtain ⟨e, hd, -, hu⟩ := mark_set (m := .clear) hl
    rw [hu, entry?_setEntry] at hy
    split at hy
    · rename_i hc; cases hy
      exact ⟨e, by rw [hc.1, hc.2.1]; exact hd, .inr rfl⟩
    · exact ⟨y, hy, .inl rfl⟩
  rcases removeLeaves_entries n h1 q j z hz with ⟨x, hx, k⟩ | h3
  · refine .inl ⟨x, hx, ?_⟩
    rcases hyz with rfl | rfl <;>
      exact ⟨k.1, k.2.1, k.2.2.1, k.kind, k.rights, rfl, k.object, k.badge, k.path⟩
  · rcases hyz with rfl | rfl <;> exact .inr h3

end Krepi.Proofs.Ipc.CapsRevokeLemmas
