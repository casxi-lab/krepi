module

public import Krepi.SpecProperties.Capabilities.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CapTableLemmas

/-!
# Capabilities: congruences of the per-cell checks

The checks of one cell that the invariants quantify over read the liveness
of a few references, the entries that the live ones name, nearest live
ancestors and one chain. When two states agree on what a check of a cell
reads, it gives the same result on both:

- `nearest_cases`: the nearest live ancestor of a path is none or a live
  reference of the path; `nearest_congr` and `filter_live_congr`: two states
  with the same liveness on a path give the same nearest live ancestor and
  the same live references;
- `linkOk_congr`, `pathOk_congr`, `attenuated_congr`, `moveOk_congr`: the
  checks of `State.LinksMatch`, `PathsMatch`, `Attenuated` and `MovesMatch`
  of a cell, from the agreement on the references that the cell holds and
  the entries that the live ones name.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Capabilities.CapLinkLemmas

open Krepi.Spec.Capabilities
open Krepi.Proofs.Capabilities.CapTableLemmas

theorem find?_congr_mem {α : Type} {f g : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.find? f = l.find? g
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.find?_cons, h a List.mem_cons_self]
    rw [find?_congr_mem (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem all_congr_mem {α : Type} {f g : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.all f = l.all g
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.all_cons, h a List.mem_cons_self]
    rw [all_congr_mem (fun x hx => h x (List.mem_cons_of_mem a hx))]

/-- The nearest live ancestor of a path is none, or a live reference of it. -/
theorem nearest_cases (s : State) (p : List EntryRef) :
    s.nearest p = .none ∨ (s.live (s.nearest p) = true ∧ s.nearest p ∈ p) := by
  unfold State.nearest
  cases h : p.find? s.live with
  | none => exact Or.inl rfl
  | some x =>
    right
    exact ⟨List.find?_some h, List.mem_of_find?_eq_some h⟩

theorem nearest_live_of_ne {s : State} {p : List EntryRef} (h : s.nearest p ≠ .none) :
    s.live (s.nearest p) = true := by
  rcases nearest_cases s p with h' | h'
  · exact absurd h' h
  · exact h'.1

theorem nearest_isNone_or_live (s : State) (p : List EntryRef) :
    (s.nearest p).isNone = true ∨ s.live (s.nearest p) = true := by
  rcases nearest_cases s p with h | h
  · left; rw [h]; rfl
  · exact Or.inr h.1

theorem nearest_congr {s s' : State} {p : List EntryRef} (h : ∀ x ∈ p, s'.live x = s.live x) :
    s'.nearest p = s.nearest p := by
  unfold State.nearest
  congr 1
  exact find?_congr_mem (fun x hx => h x hx)

theorem filter_live_congr {s s' : State} {p : List EntryRef} (h : ∀ x ∈ p, s'.live x = s.live x) :
    p.filter s'.live = p.filter s.live :=
  List.filter_congr (fun x hx => h x hx)

/-- The check of the links of a cell, from the agreement on its four links,
its nearest live ancestor, the entries of the live ones, the nearest live
ancestors of its live siblings and children, and the chain after it. -/
theorem linkOk_congr {s s' : State} {c : Cell}
    (hl1 : s'.live c.entry.previous = s.live c.entry.previous)
    (hl2 : s'.live c.entry.next = s.live c.entry.next)
    (hl3 : s'.live c.entry.firstChild = s.live c.entry.firstChild)
    (hl4 : s'.live c.entry.lastChild = s.live c.entry.lastChild)
    (hn : s'.nearest c.entry.path = s.nearest c.entry.path)
    (he1 : s.live c.entry.previous = true →
      (s'.entryOf c.entry.previous).next = (s.entryOf c.entry.previous).next)
    (he2 : s.live c.entry.next = true →
      (s'.entryOf c.entry.next).previous = (s.entryOf c.entry.next).previous ∧
        s'.nearest (s'.entryOf c.entry.next).path = s.nearest (s.entryOf c.entry.next).path)
    (he3 : s.live c.entry.firstChild = true →
      (s'.entryOf c.entry.firstChild).previous = (s.entryOf c.entry.firstChild).previous ∧
        s'.nearest (s'.entryOf c.entry.firstChild).path =
          s.nearest (s.entryOf c.entry.firstChild).path)
    (he4 : s.live c.entry.lastChild = true →
      (s'.entryOf c.entry.lastChild).next = (s.entryOf c.entry.lastChild).next ∧
        s'.nearest (s'.entryOf c.entry.lastChild).path =
          s.nearest (s.entryOf c.entry.lastChild).path)
    (he5 : s.live (s.nearest c.entry.path) = true →
      (s'.entryOf (s.nearest c.entry.path)).firstChild =
          (s.entryOf (s.nearest c.entry.path)).firstChild ∧
        (s'.entryOf (s.nearest c.entry.path)).lastChild =
          (s.entryOf (s.nearest c.entry.path)).lastChild)
    (hc : s'.chainFrom c.entry.next s'.filledCount = s.chainFrom c.entry.next s.filledCount) :
    s'.linkOk c = s.linkOk c := by
  have h1 := or_not_congr (b := (s'.entryOf c.entry.previous).next == c.ref)
    (b' := (s.entryOf c.entry.previous).next == c.ref) (fun h => by rw [he1 h])
  have h2 := or_not_congr (a := s.live c.entry.next)
    (b := (s'.entryOf c.entry.next).previous == c.ref &&
      s'.nearest (s'.entryOf c.entry.next).path == s.nearest c.entry.path)
    (b' := (s.entryOf c.entry.next).previous == c.ref &&
      s.nearest (s.entryOf c.entry.next).path == s.nearest c.entry.path)
    (fun h => by rw [(he2 h).1, (he2 h).2])
  have h3 := or_not_congr (a := s.live c.entry.firstChild)
    (b := (s'.entryOf c.entry.firstChild).previous.isNone &&
      s'.nearest (s'.entryOf c.entry.firstChild).path == c.ref)
    (b' := (s.entryOf c.entry.firstChild).previous.isNone &&
      s.nearest (s.entryOf c.entry.firstChild).path == c.ref)
    (fun h => by rw [(he3 h).1, (he3 h).2])
  have h4 := or_not_congr (a := s.live c.entry.lastChild)
    (b := (s'.entryOf c.entry.lastChild).next.isNone &&
      s'.nearest (s'.entryOf c.entry.lastChild).path == c.ref)
    (b' := (s.entryOf c.entry.lastChild).next.isNone &&
      s.nearest (s.entryOf c.entry.lastChild).path == c.ref)
    (fun h => by rw [(he4 h).1, (he4 h).2])
  have h5 : ((s.nearest c.entry.path).isNone ||
      (s'.entryOf (s.nearest c.entry.path)).firstChild == c.ref) =
      ((s.nearest c.entry.path).isNone ||
        (s.entryOf (s.nearest c.entry.path)).firstChild == c.ref) := by
    rcases nearest_isNone_or_live s c.entry.path with h | h
    · simp [h]
    · rw [(he5 h).1]
  have h6 : ((s.nearest c.entry.path).isNone ||
      (s'.entryOf (s.nearest c.entry.path)).lastChild == c.ref) =
      ((s.nearest c.entry.path).isNone ||
        (s.entryOf (s.nearest c.entry.path)).lastChild == c.ref) := by
    rcases nearest_isNone_or_live s c.entry.path with h | h
    · simp [h]
    · rw [(he5 h).2]
  unfold State.linkOk
  simp only [List.all_cons, List.all_nil, State.liveOrNone, hl1, hl2, hl3, hl4, hn, hc,
    Bool.or_assoc, Bool.and_true]
  simp only [← Bool.or_assoc] at h5 h6 ⊢
  rw [h1, h2, h3, h4]
  simp only [Bool.or_assoc] at h5 h6 ⊢
  rw [h5, h6]

/-- The check of the path of an entry, from the agreement on the liveness of
its references and the live references of the paths of the live ones. -/
theorem pathOk_congr {s s' : State} {e : Entry} (hl : ∀ x ∈ e.path, s'.live x = s.live x)
    (he : ∀ x ∈ e.path, s.live x = true →
      (s'.entryOf x).path.filter s'.live = (s.entryOf x).path.filter s.live) :
    s'.pathOk e = s.pathOk e := by
  unfold State.pathOk
  apply all_congr_mem
  intro ⟨q, k⟩ hqk
  have hq : q ∈ e.path := by
    rw [List.mem_zipIdx_iff_getElem?] at hqk
    exact List.mem_of_getElem? hqk
  simp only
  rw [hl q hq]
  apply or_not_congr
  intro h
  rw [he q hq h, filter_live_congr (fun x hx => hl x (List.mem_of_mem_drop hx))]

/-- The check of attenuation of an entry, from the agreement on its nearest
live ancestor and the entry that it names. -/
theorem attenuated_congr {s s' : State} {e : Entry}
    (hn : s'.nearest e.path = s.nearest e.path)
    (he : s.live (s.nearest e.path) = true →
      s'.entryOf (s.nearest e.path) = s.entryOf (s.nearest e.path)) :
    s'.attenuated e = s.attenuated e := by
  unfold State.attenuated
  simp only [hn]
  rcases nearest_isNone_or_live s e.path with h | h
  · simp [h]
  · rw [he h]

/-- The check of the moves of a cell, from the agreement on its reservation
and the entry that it names, and on the liveness of the first reference of
its path and the `moving` of the entry that it names. -/
theorem moveOk_congr {s s' : State} {c : Cell}
    (hr : s'.reservedAt c.entry.moving = s.reservedAt c.entry.moving)
    (hre : s.reservedAt c.entry.moving = true →
      s'.entryOf c.entry.moving = s.entryOf c.entry.moving)
    (hl : s'.live (c.entry.path.headD .none) = s.live (c.entry.path.headD .none))
    (hle : s.live (c.entry.path.headD .none) = true →
      (s'.entryOf (c.entry.path.headD .none)).moving = (s.entryOf (c.entry.path.headD .none)).moving) :
    s'.moveOk c = s.moveOk c := by
  unfold State.moveOk
  simp only [hr, hl]
  congr 1
  · cases h : s.reservedAt c.entry.moving
    · simp
    · rw [hre h]
  · cases h : s.live (c.entry.path.headD .none)
    · simp
    · rw [hle h]

/-- A reference that names a reservation is live. -/
theorem live_of_reservedAt {s : State} {q : EntryRef} (h : s.reservedAt q = true) :
    s.live q = true := by
  unfold State.reservedAt at h
  unfold State.live
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
  refine ⟨h.1, ?_⟩
  cases hd : s.deref? q with
  | none => rw [hd] at h; simp at h
  | some e =>
    rw [hd] at h
    simp only [Option.any_some, Bool.and_eq_true] at h ⊢
    refine ⟨⟨?_, h.2.1.2⟩, h.2.2⟩
    have := h.2.1.1
    unfold Entry.reserved at this; unfold Entry.filled
    split at this <;> simp_all

end Krepi.Proofs.Capabilities.CapLinkLemmas
