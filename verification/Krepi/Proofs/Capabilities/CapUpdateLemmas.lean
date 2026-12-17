module

public import Krepi.SpecProperties.Capabilities.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.CapFrameLemmas
import Krepi.Proofs.Capabilities.CapLinkLemmas

/-!
# Capabilities: updates of the links of a live entry

`State.update` of a live reference with a function that changes only the
four links of an entry (`SameCore`), as `place` and `unlink` write them,
keeps the liveness of every reference (`update_live`), the freshness and the
reservations (`update_fresh`, `update_reservedAt`), the nearest live
ancestors, the filled entries and the well-formed states; the entry of a live
reference is the updated one at the reference and the old one elsewhere
(`update_entryOf_of_live`), and the cells are the old ones but at the updated
slot (`update_mem_cells`). Every cell after it has the fields of a cell
before it but for the links (`update_cells_core`), so it keeps the five
invariants that read no link: the epochs, the references to objects, the
counts, the usage of capability slots and the marks (`update_epochsMatch`,
`update_objectsFresh`, `update_counted`, `update_usageCovers`,
`update_marksShaped`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Capabilities.CapUpdateLemmas

open Krepi.Spec.Capabilities
open Krepi.Proofs.Capabilities.CapTableLemmas Krepi.Proofs.Capabilities.CapFrameLemmas
open Krepi.Proofs.Capabilities.CapLinkLemmas

/-- Two entries with the same fields but for the four links. -/
def SameCore (x y : Entry) : Prop :=
  y.state = x.state ∧ y.generation = x.generation ∧ y.epoch = x.epoch ∧ y.kind = x.kind ∧
    y.rights = x.rights ∧ y.revocation = x.revocation ∧ y.object = x.object ∧
    y.badge = x.badge ∧ y.moving = x.moving ∧ y.path = x.path

theorem sameCore_next (x : Entry) (r : EntryRef) : SameCore x { x with next := r } := by
  simp [SameCore]

theorem sameCore_children (x : Entry) (l f : EntryRef) :
    SameCore x { x with lastChild := l, firstChild := f } := by
  simp [SameCore]

theorem sameCore_refl (x : Entry) : SameCore x x :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SameCore.filled {x y : Entry} (h : SameCore x y) : y.filled = x.filled := by
  unfold Entry.filled; rw [h.1]

theorem SameCore.shaped {x y : Entry} (h : SameCore x y) (hx : x.filled = true) :
    y.shaped = x.shaped := by
  obtain ⟨h1, h2, -, h4, h5, -, -, h8, -, h10⟩ := h
  unfold Entry.shaped
  have hy : y.filled = true := by unfold Entry.filled at hx ⊢; rw [h1]; exact hx
  rw [hx, hy, h1, h2, h4, h5, h8, h10]
  simp

section Update

variable {s : State} {q : EntryRef} {f : Entry → Entry}

theorem update_deref? (hq : s.live q = true) (y : EntryRef) :
    (s.update q f).deref? y =
      if y.process.toNat = q.process.toNat ∧ y.slot.toNat = q.slot.toNat then
        some (f (s.entryOf q)) else s.deref? y := by
  obtain ⟨e, hd, hu⟩ := update_of_live f hq
  have he : s.entryOf q = e := by rw [entryOf_eq, hd]; rfl
  have hs : (s.entry? q.process.toNat q.slot.toNat).isSome = true := by
    rw [← deref?_eq, hd]; rfl
  rw [hu, he, deref?_eq, entry?_setEntry]
  simp only [hs, and_true]
  rfl

theorem update_live (hf : ∀ x, SameCore x (f x)) (hq : s.live q = true) :
    (s.update q f).live = s.live := by
  funext y
  apply Bool.eq_iff_iff.2
  rw [CapTableLemmas.live_iff, CapTableLemmas.live_iff, update_deref? hq]
  by_cases hn : y.process.toNat = q.process.toNat ∧ y.slot.toNat = q.slot.toNat
  · simp only [hn, and_self, ite_true]
    obtain ⟨e, hd, -, -, -, he⟩ := live_cell hq
    have hd' : s.deref? y = some e := by rw [deref?_eq, hn.1, hn.2, ← deref?_eq, hd]
    rw [hd', he]
    obtain ⟨h1, h2, h3, -⟩ := hf e
    have hfl : (f e).filled = e.filled := (hf e).filled
    simp [hfl, h2, h3]
  · simp [hn]

theorem update_entryOf_of_live (hq : s.live q = true) {y : EntryRef} (hy : s.live y = true) :
    (s.update q f).entryOf y = if y = q then f (s.entryOf q) else s.entryOf y := by
  rw [entryOf_eq, update_deref? hq]
  by_cases hyq : y = q
  · subst hyq; simp
  · have hn : ¬ (y.process.toNat = q.process.toNat ∧ y.slot.toNat = q.slot.toNat) :=
      fun hn => hyq (live_inj hy hq hn.1 hn.2)
    simp [hn, hyq, entryOf_eq]

theorem update_fresh (hf : ∀ x, SameCore x (f x)) (hq : s.live q = true) :
    (s.update q f).fresh = s.fresh := by
  funext y
  unfold State.fresh
  rw [update_deref? hq]
  by_cases hn : y.process.toNat = q.process.toNat ∧ y.slot.toNat = q.slot.toNat
  · obtain ⟨e, hd, -, -, -, he⟩ := live_cell hq
    have hd' : s.deref? y = some e := by rw [deref?_eq, hn.1, hn.2, ← deref?_eq, hd]
    rw [hd', he]
    obtain ⟨h1, h2, h3, -⟩ := hf e
    simp [hn, h1, h2, h3]
  · simp [hn]

theorem update_reservedAt (hf : ∀ x, SameCore x (f x)) (hq : s.live q = true) :
    (s.update q f).reservedAt = s.reservedAt := by
  funext y
  unfold State.reservedAt
  rw [update_deref? hq]
  by_cases hn : y.process.toNat = q.process.toNat ∧ y.slot.toNat = q.slot.toNat
  · obtain ⟨e, hd, -, -, -, he⟩ := live_cell hq
    have hd' : s.deref? y = some e := by rw [deref?_eq, hn.1, hn.2, ← deref?_eq, hd]
    rw [hd', he]
    obtain ⟨h1, h2, h3, -⟩ := hf e
    have hr : (f e).reserved = e.reserved := by unfold Entry.reserved; rw [h1]
    simp [hn, hr, h2, h3]
  · simp [hn]

theorem update_nearest (hf : ∀ x, SameCore x (f x)) (hq : s.live q = true) :
    (s.update q f).nearest = s.nearest := by
  funext l; simp [State.nearest, update_live hf hq]

theorem update_mem_cells (hq : s.live q = true) {c : Cell} :
    c ∈ (s.update q f).cells ↔
      (c.process = q.process.toNat ∧ c.slot = q.slot.toNat ∧ c.entry = f (s.entryOf q)) ∨
        (¬ (c.process = q.process.toNat ∧ c.slot = q.slot.toNat) ∧ c ∈ s.cells) := by
  obtain ⟨e', hd, hu⟩ := update_of_live f hq
  have he : s.entryOf q = e' := by rw [entryOf_eq, hd]; rfl
  have hs : (s.entry? q.process.toNat q.slot.toNat).isSome = true := by
    rw [← deref?_eq, hd]; rfl
  rw [hu, he, CapTableLemmas.mem_cells, CapTableLemmas.mem_cells, entry?_setEntry]
  by_cases hn : c.process = q.process.toNat ∧ c.slot = q.slot.toNat
  · rw [ite_eq_left_iff.2 (fun h' => absurd ⟨hn.1, hn.2, hs⟩ h')]
    constructor
    · intro h; exact Or.inl ⟨hn.1, hn.2, (Option.some.inj h).symm⟩
    · rintro (⟨-, -, h⟩ | ⟨h, -⟩)
      · rw [h]
      · exact absurd hn h
  · rw [ite_eq_right_iff.2 (fun h' => absurd ⟨h'.1, h'.2.1⟩ hn)]
    constructor
    · intro h; exact Or.inr ⟨hn, h⟩
    · rintro (⟨h1, h2, -⟩ | ⟨-, h⟩)
      · exact absurd ⟨h1, h2⟩ hn
      · exact h

theorem update_filledCount (hf : ∀ x, SameCore x (f x)) (hq : s.live q = true) :
    (s.update q f).filledCount = s.filledCount := by
  obtain ⟨e, hd, hu⟩ := update_of_live f hq
  rw [hu, filledCount_eq, filledCount_eq]
  have := sum_countP_setEntry s Entry.filled (by rw [← deref?_eq]; exact hd) (f e)
  rw [(hf e).filled] at this
  omega

theorem update_filledIn (hf : ∀ x, SameCore x (f x)) (hq : s.live q = true) :
    (s.update q f).filledIn = s.filledIn := by
  funext p
  obtain ⟨e, hd, hu⟩ := update_of_live f hq
  rw [hu]
  have := filledIn_setEntry s (by rw [← deref?_eq]; exact hd) (f e) p
  rw [(hf e).filled] at this
  omega

theorem update_wellFormed (hf : ∀ x, SameCore x (f x)) (hq : s.live q = true)
    (hw : s.WellFormed) : (s.update q f).WellFormed := by
  obtain ⟨e, -, hfl, hc, -, he⟩ := live_cell hq
  obtain ⟨e', hd, hu⟩ := update_of_live f hq
  have : e' = e := by
    have h1 := he; rw [entryOf_eq, hd] at h1; simpa using h1
  subst this
  rw [hu]
  refine wellFormed_setEntry hw _ _ ?_
  rw [(hf e').shaped hfl]
  exact hw.2.2.2.2 _ hc

theorem update_wellFormed' (hf : ∀ x, SameCore x (f x)) (hw : s.WellFormed) :
    (s.update q f).WellFormed := by
  cases hq : s.live q
  · rw [update_of_not_live f hq]; exact hw
  · exact update_wellFormed hf hq hw

theorem update_filledIn' (hf : ∀ x, SameCore x (f x)) : (s.update q f).filledIn = s.filledIn := by
  cases hq : s.live q
  · rw [update_of_not_live f hq]
  · exact update_filledIn hf hq

theorem update_live' (hf : ∀ x, SameCore x (f x)) : (s.update q f).live = s.live := by
  cases hq : s.live q
  · rw [update_of_not_live f hq]
  · exact update_live hf hq

theorem update_nearest' (hf : ∀ x, SameCore x (f x)) : (s.update q f).nearest = s.nearest := by
  funext l; simp [State.nearest, update_live' hf]

theorem update_fresh' (hf : ∀ x, SameCore x (f x)) : (s.update q f).fresh = s.fresh := by
  cases hq : s.live q
  · rw [update_of_not_live f hq]
  · exact update_fresh hf hq

theorem update_reservedAt' (hf : ∀ x, SameCore x (f x)) :
    (s.update q f).reservedAt = s.reservedAt := by
  cases hq : s.live q
  · rw [update_of_not_live f hq]
  · exact update_reservedAt hf hq

theorem update_filledCount' (hf : ∀ x, SameCore x (f x)) :
    (s.update q f).filledCount = s.filledCount := by
  cases hq : s.live q
  · rw [update_of_not_live f hq]
  · exact update_filledCount hf hq

theorem update_entryOf' {y : EntryRef} (hy : s.live y = true) :
    (s.update q f).entryOf y = if y = q then f (s.entryOf y) else s.entryOf y := by
  cases hq : s.live q
  · have hne : y ≠ q := by rintro rfl; rw [hq] at hy; cases hy
    rw [update_of_not_live f hq]; simp [hne]
  · rw [update_entryOf_of_live hq hy]
    by_cases h : y = q
    · subst h; simp
    · simp [h]

end Update

/-! ## The invariants that read no link -/

theorem epochOk_core {s : State} {x y : Entry} (h : SameCore x y) (p j : Nat) :
    s.epochOk ⟨p, j, y⟩ = s.epochOk ⟨p, j, x⟩ := by
  unfold State.epochOk; simp only [h.2.2.1, h.filled]

theorem objectFresh_core {s : State} {x y : Entry} (h : SameCore x y) :
    s.objectFresh y = s.objectFresh x := by
  unfold State.objectFresh; simp only [h.2.2.2.1, h.2.2.2.2.2.2.1]

theorem countsFor_core {s : State} {x y : Entry} (h : SameCore x y) (q : Krepi.Spec.Objects.Pool)
    (i : Nat) :
    s.countsFor q i y = s.countsFor q i x := by
  unfold State.countsFor; simp only [h.filled, h.2.2.2.1, h.2.2.2.2.2.2.1]

section Core

variable {s : State} {q : EntryRef} {f : Entry → Entry}

theorem update_cells_core (hf : ∀ x, SameCore x (f x)) {c : Cell} (hc : c ∈ (s.update q f).cells) :
    ∃ x, (⟨c.process, c.slot, x⟩ : Cell) ∈ s.cells ∧ SameCore x c.entry := by
  cases hq : s.live q
  · rw [update_of_not_live f hq] at hc; exact ⟨c.entry, hc, sameCore_refl _⟩
  · rcases (update_mem_cells hq).1 hc with ⟨h1, h2, h3⟩ | ⟨-, h⟩
    · obtain ⟨e, -, -, hce, -, he⟩ := live_cell hq
      refine ⟨e, ?_, ?_⟩
      · rw [h1, h2]; exact hce
      · rw [h3, he]; exact hf e
    · exact ⟨c.entry, h, sameCore_refl _⟩

theorem update_length : (s.update q f).tables.length = s.tables.length := by
  cases hq : s.live q
  · rw [update_of_not_live f hq]
  · obtain ⟨e, -, hu⟩ := update_of_live f hq
    rw [hu, length_setEntry]

theorem update_epochsMatch (hf : ∀ x, SameCore x (f x)) (h : s.EpochsMatch) :
    (s.update q f).EpochsMatch := by
  rintro ⟨p, j, y⟩ hc
  obtain ⟨x, hx, hcx⟩ := update_cells_core hf hc
  rw [epochOk_sameSlots (s := s) (by rw [update_objects]; exact sameSlots_refl _),
    epochOk_core hcx]
  exact h _ hx

theorem update_objectsFresh (hf : ∀ x, SameCore x (f x)) (h : s.ObjectsFresh) :
    (s.update q f).ObjectsFresh := by
  rintro ⟨p, j, y⟩ hc hfl
  obtain ⟨x, hx, hcx⟩ := update_cells_core hf hc
  rw [objectFresh_sameSlots (s := s) (by rw [update_objects]; exact sameSlots_refl _),
    objectFresh_core hcx]
  exact h _ hx (by rw [← hcx.filled]; exact hfl)

theorem update_counted (hf : ∀ x, SameCore x (f x)) (h : s.Counted) : (s.update q f).Counted := by
  cases hq : s.live q
  · rw [update_of_not_live f hq]; exact h
  · obtain ⟨e, hd, hu⟩ := update_of_live f hq
    intro p hp j hj
    rw [hu] at hj ⊢
    have h1 := h p hp j hj
    rw [holders_eq] at h1 ⊢
    have h2 := sum_countP_setEntry s (s.countsFor p j) (by rw [← deref?_eq]; exact hd) (f e)
    rw [countsFor_core (hf e)] at h2
    change s.countAt p j =
      ((s.setEntry q.process.toNat q.slot.toNat (f e)).tables.map (·.countP (s.countsFor p j))).sum
    omega

theorem update_usageCovers (hf : ∀ x, SameCore x (f x)) (h : s.UsageCovers) :
    (s.update q f).UsageCovers := by
  intro p hp
  rw [update_length] at hp
  have := h p hp
  unfold State.usageOk at this ⊢
  rw [update_objects, update_filledIn' hf]
  exact this

theorem update_marksShaped (hf : ∀ x, SameCore x (f x)) (h : s.MarksShaped) :
    (s.update q f).MarksShaped := by
  rintro ⟨p, j, y⟩ hc hr
  obtain ⟨x, hx, hcx⟩ := update_cells_core hf hc
  dsimp only at hr ⊢
  obtain ⟨h1, -, -, -, -, h6, -, -, h9, -⟩ := hcx
  rw [h6] at hr
  rw [h1, h9]
  exact h _ hx hr

end Core

end Krepi.Proofs.Capabilities.CapUpdateLemmas
