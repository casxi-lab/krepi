module

public import Krepi.Proofs.Capabilities.Refinement.DeletionSpecLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.CapFrameLemmas
import Krepi.Proofs.Capabilities.CapChainLemmas
import Krepi.Proofs.Capabilities.CapLinkLemmas
import Krepi.Proofs.Capabilities.CapTreeLemmas
import Krepi.Proofs.Capabilities.PlaceChildLemmas
import Krepi.Proofs.Capabilities.RemoveChainLemmas

/-!
# Capabilities: the way down to a leaf

A step of a revocation goes from an entry to its first child until an entry
has none. On a state where the links, the children and the paths match:

- `revoke_above` lists the live ancestors of an entry, nearest first; a
  first child has its parent before those of the parent
  (`revoke_above_firstChild`), so each step of the way (`RevokeDescends`)
  makes the list longer by one, and `leafFrom` finds the leaf of the way
  within the bound of a path (`revoke_leafFrom`);
- an entry without children is an ancestor of no entry
  (`revoke_not_mem_above`), so its deletion, when it has no previous sibling
  either, changes no list of ancestors and no next sibling, and the first
  child of its nearest live ancestor only (`RevokeLeafDeleted`,
  `revoke_leafDeleted`); the way to that ancestor stays
  (`RevokeLeafDeleted.descends`).
-/

@[expose] public section

open Krepi.Spec.Capabilities
open Krepi.Proofs.Capabilities.CapTableLemmas Krepi.Proofs.Capabilities.CapFrameLemmas
open Krepi.Proofs.Capabilities.CapChainLemmas Krepi.Proofs.Capabilities.CapTreeLemmas
open Krepi.Proofs.Capabilities.RemoveLemmas

namespace Krepi.Proofs.Capabilities.Refinement

/-! ## The live ancestors of an entry -/

/-- The live references of the path of the entry that `y` names. -/
abbrev revoke_above (s : State) (y : EntryRef) : List EntryRef := (s.entryOf y).path.filter s.live

theorem revoke_not_live (s : State) {r : EntryRef} (h : r.isNone = true) : s.live r = false := by
  unfold State.live; rw [h]; rfl

theorem revoke_isNone_false {s : State} {r : EntryRef} (h : s.live r = true) : r.isNone = false :=
  (live_iff.1 h).1

theorem revoke_above_cons {s : State} (hp : s.PathsMatch) {y : EntryRef} (hy : s.live y = true)
    (ha : s.nearest (s.entryOf y).path ≠ .none) : revoke_above s y =
      s.nearest (s.entryOf y).path :: revoke_above s (s.nearest (s.entryOf y).path) :=
  path_nearest (PlaceChildLemmas.pathOk_of_live hp hy) ha

/-- A live first child has its parent as its nearest live ancestor, before those of the parent, and
no previous sibling. -/
theorem revoke_above_firstChild {s : State} (hl : s.LinksMatch) (hp : s.PathsMatch) {x : EntryRef}
    (hx : s.live x = true) (hc : s.live (s.entryOf x).firstChild = true) :
    s.nearest (s.entryOf (s.entryOf x).firstChild).path = x ∧
      revoke_above s (s.entryOf x).firstChild = x :: revoke_above s x ∧
      s.live (s.entryOf (s.entryOf x).firstChild).previous = false := by
  rcases (RemoveChainLemmas.lf_of_live hl hx).first with h | ⟨h1, h2⟩
  · rw [hc] at h; cases h
  · refine ⟨h2, ?_, revoke_not_live s h1⟩
    have := revoke_above_cons hp hc (by rw [h2]; exact RemoveLinkLemmas.ne_none_of_live hx)
    rwa [h2] at this

/-- An entry has at most `MAX_DEPTH` live ancestors. -/
theorem revoke_above_length_le {s : State} (hw : s.WellFormed) {y : EntryRef}
    (hy : s.live y = true) : (revoke_above s y).length ≤ MAX_DEPTH := by
  obtain ⟨e, -, hf, hc, -, he⟩ := live_cell hy
  have h := hw.2.2.2.2 _ hc
  unfold Entry.shaped at h
  simp only [hf, ite_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [← he] at h
  exact Nat.le_trans (List.length_filter_le _ _) h.2.1.2

/-- An ancestor of an entry has fewer live ancestors. -/
theorem revoke_above_length_lt {s : State} (hp : s.PathsMatch) {x y : EntryRef}
    (hy : s.live y = true) (hm : x ∈ revoke_above s y) : (revoke_above s x).length < (revoke_above s y).length := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
  have h : (revoke_above s y).length - (k + 1) = (revoke_above s (revoke_above s y)[k]).length := by
    have h' := congrArg List.length (pathOk_filter (PlaceChildLemmas.pathOk_of_live hp hy) k hk)
    rw [List.length_drop] at h'
    exact h'
  omega

/-- An entry without children is an ancestor of no entry. -/
theorem revoke_not_mem_above {s : State} (hl : s.LinksMatch) (hch : s.ChildrenListed)
    (hp : s.PathsMatch) {r y : EntryRef} (hr : s.live r = true)
    (hleaf : s.live (s.entryOf r).firstChild = false) (hy : s.live y = true) :
    r ∉ revoke_above s y := by
  have hn : ∀ z, s.live z = true → s.nearest (s.entryOf z).path ≠ r := by
    intro z hz hzr
    have h := RemoveChainLemmas.mem_children hl hch hr
      (RemoveChainLemmas.mem_childrenOf_of_live hz hzr)
    unfold State.children at h
    rw [chainFrom_of_not_live hleaf] at h
    cases h
  intro hm
  obtain ⟨k, hk, hkr⟩ := List.getElem_of_mem hm
  cases k with
  | zero =>
    apply hn y hy
    rw [nearest_eq_head, List.head?_eq_getElem?, List.getElem?_eq_getElem hk, hkr]
    rfl
  | succ k =>
    have hk' : k < (revoke_above s y).length := Nat.lt_of_succ_lt hk
    apply hn _ (List.mem_filter.1 (List.getElem_mem hk')).2
    rw [nearest_eq_head, ← pathOk_filter (PlaceChildLemmas.pathOk_of_live hp hy) k hk',
      List.head?_drop, List.getElem?_eq_getElem hk, hkr]
    rfl

/-! ## The way down -/

/-- `y` is reached from `x` by following live first children. -/
inductive RevokeDescends (s : State) : EntryRef → EntryRef → Prop
  | refl (x : EntryRef) : RevokeDescends s x x
  | step {x y : EntryRef} : s.live (s.entryOf x).firstChild = true →
      RevokeDescends s (s.entryOf x).firstChild y → RevokeDescends s x y

namespace RevokeDescends

variable {s : State} {x y z : EntryRef}

theorem trans (h : RevokeDescends s x y) (h' : RevokeDescends s y z) : RevokeDescends s x z := by
  induction h with
  | refl => exact h'
  | step hc _ ih => exact .step hc (ih h')

theorem live (h : RevokeDescends s x y) : s.live x = true → s.live y = true := by
  induction h with
  | refl => exact id
  | step hc _ ih => exact fun _ => ih hc

/-- The first step of a way that ends elsewhere. -/
theorem hasChild (h : RevokeDescends s x y) (hne : x ≠ y) :
    s.live (s.entryOf x).firstChild = true := by
  cases h with
  | refl => exact absurd rfl hne
  | step hc _ => exact hc

/-- The last step of a way that starts elsewhere. -/
theorem last (h : RevokeDescends s x y) : x ≠ y → ∃ a, RevokeDescends s x a ∧
    s.live (s.entryOf a).firstChild = true ∧ (s.entryOf a).firstChild = y := by
  induction h with
  | refl => exact fun hne => absurd rfl hne
  | @step x y hc _ ih =>
    intro _
    by_cases hcy : (s.entryOf x).firstChild = y
    · exact ⟨x, .refl x, hc, hcy⟩
    · obtain ⟨a, h1, h2⟩ := ih hcy
      exact ⟨a, .step hc h1, h2⟩

/-- An entry and its live ancestors end the list of those of each entry below it. -/
theorem suffix (hl : s.LinksMatch) (hp : s.PathsMatch) (h : RevokeDescends s x y) :
    s.live x = true → x :: revoke_above s x <:+ y :: revoke_above s y := by
  induction h with
  | refl => exact fun _ => List.suffix_refl _
  | step hc _ ih =>
    intro hx
    have h1 := ih hc
    rw [(revoke_above_firstChild hl hp hx hc).2.1] at h1
    exact (List.suffix_cons _ _).trans h1

theorem length_le (hl : s.LinksMatch) (hp : s.PathsMatch) (h : RevokeDescends s x y)
    (hx : s.live x = true) : (revoke_above s x).length ≤ (revoke_above s y).length :=
  Nat.le_of_succ_le_succ (h.suffix hl hp hx).length_le

theorem length_lt (hl : s.LinksMatch) (hp : s.PathsMatch) (h : RevokeDescends s x y)
    (hx : s.live x = true) (hne : x ≠ y) :
    (revoke_above s x).length < (revoke_above s y).length := by
  rcases List.suffix_cons_iff.1 (h.suffix hl hp hx) with h1 | h1
  · exact absurd (List.cons.inj h1).1 hne
  · exact h1.length_le

/-- Every entry on the way has the kind and the object of its start. -/
theorem same (hl : s.LinksMatch) (hp : s.PathsMatch) (ha : s.Attenuated)
    (h : RevokeDescends s x y) : s.live x = true → (s.entryOf y).kind = (s.entryOf x).kind ∧
      (s.entryOf y).object = (s.entryOf x).object := by
  induction h with
  | refl => exact fun _ => ⟨rfl, rfl⟩
  | step hc _ ih =>
    intro hx
    obtain ⟨h1, h2⟩ := ih hc
    obtain ⟨e, -, hf, hce, -, he⟩ := live_cell hc
    have h := ha _ hce hf
    unfold State.attenuated at h
    simp only [← he, (revoke_above_firstChild hl hp hx hc).1, revoke_isNone_false hx, Bool.false_or,
      Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h1.trans h.1.1.1.symm, h2.trans h.1.1.2.symm⟩

end RevokeDescends

theorem revoke_hasChild_eq {s : State} {x : EntryRef} (hx : s.live x = true) :
    s.hasChild x = s.live (s.entryOf x).firstChild := by
  obtain ⟨e, hd, -, -, -, he⟩ := live_cell hx
  unfold State.hasChild
  rw [hd, he]; rfl

theorem revoke_leafFrom_succ {s : State} {x : EntryRef} (hx : s.live x = true) (n : Nat) :
    s.leafFrom x (n + 1) =
      if s.live (s.entryOf x).firstChild then s.leafFrom (s.entryOf x).firstChild n else x := by
  obtain ⟨e, hd, -, -, -, he⟩ := live_cell hx
  rw [State.leafFrom, hd, he]

/-- `leafFrom` finds the entry without children at the end of a way whose length is in its bound. -/
theorem revoke_leafFrom {s : State} (hl : s.LinksMatch) (hp : s.PathsMatch) {x y : EntryRef}
    (h : RevokeDescends s x y) : ∀ n, s.live x = true → s.live (s.entryOf y).firstChild = false →
      (revoke_above s y).length ≤ (revoke_above s x).length + n → s.leafFrom x n = y := by
  induction h with
  | refl x =>
    intro n hx hy _
    cases n with
    | zero => rfl
    | succ n => rw [revoke_leafFrom_succ hx, hy]; rfl
  | step hc h ih =>
    intro n hx hy hn
    have h1 := congrArg List.length (revoke_above_firstChild hl hp hx hc).2.1
    have h2 := h.length_le hl hp hc
    rw [List.length_cons] at h1
    cases n with
    | zero => omega
    | succ n =>
      rw [revoke_leafFrom_succ hx, hc, ite_eq_left (rfl : true = true)]
      exact ih n hc hy (by omega)

/-! ## The deletion of a leaf -/

/-- What the deletion of the entry of `r` makes of `s` when the entry has no child and no previous
sibling: no other entry changes its next sibling or its live ancestors, and only the nearest live
ancestor of `r` its first child, now the next sibling of `r`. -/
structure RevokeLeafDeleted (s t : State) (r : EntryRef) : Prop where
  live : ∀ y, t.live y = true ↔ s.live y = true ∧ y ≠ r
  next : ∀ y, s.live y = true → y ≠ r → (t.entryOf y).next = (s.entryOf y).next
  above : ∀ y, s.live y = true → y ≠ r → revoke_above t y = revoke_above s y
  first : ∀ y, s.live y = true → y ≠ r → (t.entryOf y).firstChild =
    if y = s.nearest (s.entryOf r).path then s.liveOr (s.entryOf r).next
    else (s.entryOf y).firstChild

theorem revoke_leafDeleted {s t : State} {p i : Nat} {e : Entry} (h : At s p i e)
    (hh : s.Holds) (hleaf : s.live e.firstChild = false) (hprev : s.live e.previous = false)
    (ht : t.tables = (delState s p i e).tables) : RevokeLeafDeleted s t (e.ref p i) := by
  have hL : t.live = (delState s p i e).live := live_of_tables ht
  have hE : t.entryOf = (delState s p i e).entryOf := entryOf_of_tables ht
  refine ⟨fun y => ?_, fun y hy hne => ?_, fun y hy hne => ?_, fun y hy hne => ?_⟩
  · rw [hL, h.live_del, Bool.and_eq_true, bne_iff_ne]
  · rw [hE, h.entryOf_del hy hne, rmEntry_next]
    simp only [hleaf, hprev, Bool.false_eq_true, false_and, ite_false]
  · unfold revoke_above
    rw [hL, hE, h.entryOf_del hy hne, (rmEntry_keep s p i e y _).path,
      RemoveLinkLemmas.filter_del h]
    refine List.filter_eq_self.2 fun z hz => ?_
    rw [bne_iff_ne]
    rintro rfl
    exact revoke_not_mem_above hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.1 h.live
      (by rw [h.entryOf]; exact hleaf) hy hz
  · rw [hE, h.entryOf_del hy hne, rmEntry_firstChild, h.entryOf]
    simp only [hleaf, hprev, true_and, Bool.false_eq_true, ite_false]

namespace RevokeLeafDeleted

variable {s t : State} {r : EntryRef}

theorem near (h : RevokeLeafDeleted s t r) {y : EntryRef} (hy : s.live y = true) (hne : y ≠ r) :
    t.nearest (t.entryOf y).path = s.nearest (s.entryOf y).path := by
  rw [nearest_eq_head, nearest_eq_head]
  exact congrArg (fun l => (List.head? l).getD .none) (h.above y hy hne)

/-- The way to the nearest live ancestor of the leaf stays. -/
theorem descends (h : RevokeLeafDeleted s t r) (hl : s.LinksMatch) (hp : s.PathsMatch)
    {x a : EntryRef} (hd : RevokeDescends s x a) : a = s.nearest (s.entryOf r).path → s.live x = true → x ≠ r →
      RevokeDescends t x a := by
  induction hd with
  | refl => exact fun _ _ _ => .refl _
  | @step x a hc _ ih =>
    intro ha hx hne
    by_cases hxa : x = a
    · rw [hxa]; exact .refl a
    · have hcr : (s.entryOf x).firstChild ≠ r := by
        intro hcr
        have := (revoke_above_firstChild hl hp hx hc).1
        rw [hcr, ← ha] at this
        exact hxa this.symm
      have hf := h.first x hx hne
      rw [ite_eq_right (by rw [← ha]; exact hxa)] at hf
      refine .step (by rw [hf]; exact (h.live _).2 ⟨hc, hcr⟩) ?_
      rw [hf]; exact ih ha hc hcr

end RevokeLeafDeleted

end Krepi.Proofs.Capabilities.Refinement
