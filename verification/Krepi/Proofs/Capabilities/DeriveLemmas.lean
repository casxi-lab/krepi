module

public import Krepi.SpecProperties.Capabilities.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.PlaceLemmas
import Krepi.Proofs.Capabilities.PlaceLinkLemmas
import Krepi.Proofs.Capabilities.PlaceHoldsLemmas

/-!
# Capabilities: `Tables::derive` and `Tables::copy`

The source that `resolveHandle` gives with the checks of `Checks.source` is a
live, shaped, usable entry, unmarked and not the source of a move, whose
object resolves (`source_ok`). `place` of a child of it, with rights within
its own and its badge or, from an endpoint without one, any badge, keeps the
state well-formed (`child_wellFormed`) and, for a usable child or a
reservation for a copy, every functional invariant (`child_holds`); these
serve `derive`, `copy` and `reserve`. On a call, `derive` and `copy` add one
filled entry to the table of the caller (`deriveCall_filledIn`,
`copyCall_filledIn`) and change the object table by one charge
(`deriveCall_objects`, `copyCall_objects`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Capabilities.DeriveLemmas

open Krepi.Spec.Capabilities
open Krepi.Spec.Objects (Kind ObjectRef)
open Krepi.Proofs.Capabilities.CapTableLemmas Krepi.Proofs.Capabilities.PlaceLemmas
open Krepi.Proofs.Capabilities.PlaceLinkLemmas Krepi.Proofs.Capabilities.PlaceHoldsLemmas

/-! ## Rights -/

theorem holds_trans {a b c : Nat} (h1 : Rights.holds a b = true) (h2 : Rights.holds b c = true) :
    Rights.holds a c = true := by
  simp only [Rights.holds, beq_iff_eq] at *
  rw [← h2, Nat.and_assoc, h1]

theorem holds_lor {m g r : Nat} (h : Rights.holds m (g ||| r) = true) : Rights.holds m r = true := by
  simp only [Rights.holds, beq_iff_eq] at *
  apply Nat.eq_of_testBit_eq
  intro k
  have := congrArg (Nat.testBit · k) h
  simp only [Nat.testBit_and, Nat.testBit_or] at this ⊢
  revert this
  cases r.testBit k <;> cases g.testBit k <;> cases m.testBit k <;> simp

/-- A well-formed mask within the rights of the source, as one byte. -/
theorem mask_ok {rights : UInt64} {se : Entry} (hwf : Rights.wellFormed rights.toNat = true)
    (hs : Rights.holds se.rights.toNat (GRANT ||| rights.toNat) = true) :
    (UInt8.ofNat rights.toNat).toNat ≠ 0 ∧
      Rights.holds se.rights.toNat (UInt8.ofNat rights.toNat).toNat = true := by
  simp only [Rights.wellFormed, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hwf
  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  exact ⟨hwf.1, holds_lor hs⟩

/-- The fields of a filled shaped entry. -/
theorem shaped_filled {e : Entry} (h : e.shaped = true) (hf : e.filled = true) :
    e.rights.toNat ≠ 0 ∧ Rights.holds (kindRights e.kind) e.rights.toNat = true ∧
      e.path.length ≤ MAX_DEPTH ∧ (e.badge = 0 ∨ e.kind = .endpoint ∨ e.kind = .reply) := by
  simp only [Entry.shaped, hf, ite_true, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq,
    Bool.or_eq_true, beq_iff_eq, or_assoc] at h
  exact ⟨h.2.1.1.1, h.2.1.1.2, h.2.1.2, h.2.2⟩

/-! ## The source -/

/-- A check that passes. -/
theorem ite_throw_ok {ε α β : Type} {c : Prop} [Decidable c] {e : ε} {f : α → Except ε β}
    {x : Except ε β} {b : β} (h : (if c then (throw e >>= f) else x) = .ok b) : ¬c ∧ x = .ok b := by
  split at h
  · exact absurd h (cap_throw_bind_ne _ _ _)
  · exact ⟨by assumption, h⟩

variable {s s' : State} {caller proc : ObjectRef} {hd : UInt64} {req si i : Nat} {se : Entry}
  {src R : EntryRef} {path : List EntryRef}

/-- A usable view of a slot is its entry, at the generation of the process. -/
theorem view_usable (h : (s.view caller i).state = .usable) :
    s.entry? caller.slot.toNat i = some (s.view caller i) ∧
      (s.view caller i).epoch = caller.generation := by
  cases h0 : s.entry? caller.slot.toNat i with
  | none => simp [State.view, h0, Entry.cleared] at h
  | some e =>
    rw [view_eq h0] at h ⊢
    by_cases he : e.epoch = caller.generation
    · simp [he]
    · simp [he, Entry.cleared] at h

/-- The source of `derive`, `copy` and `reserve`: a live, shaped, usable entry
whose object resolves, with GRANT and the requested rights, unmarked and not
the source of a move. -/
theorem source_ok (hw : s.WellFormed) (h : s.resolveHandle caller hd (.source req) = .ok (si, se)) :
    si < s.slots ∧ s.live (refAt caller si se.generation) = true ∧
      s.entryOf (refAt caller si se.generation) = se ∧ se.state = .usable ∧ se.shaped = true ∧
      (∃ sl, s.objects.resolve se.object (objectKind se.kind) = .ok sl) ∧
      Rights.holds se.rights.toNat (GRANT ||| req) = true ∧ se.revocation = .clear ∧
      se.moving.isNone = true := by
  unfold State.resolveHandle at h
  extract_lets i e k8 k7 k6 k5 k4 k3 k2 k1 at h
  obtain ⟨h1, h⟩ := ite_throw_ok h
  simp only [k1] at h
  obtain ⟨h2, h⟩ := ite_throw_ok h
  simp only [k2] at h
  obtain ⟨-, h⟩ := ite_throw_ok h
  simp only [k3, k4, Checks.source, Option.any_none, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · rename_i sl hsl
    simp only [k5] at h
    obtain ⟨h5, h⟩ := ite_throw_ok h
    simp only [k6] at h
    obtain ⟨h6, h⟩ := ite_throw_ok h
    simp only [k7] at h
    obtain ⟨h7, h⟩ := ite_throw_ok h
    simp only [k8, cap_pure_ok, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hi : i < s.slots := Nat.lt_of_not_le h1
    have hu : e.state = .usable := by simpa using h2
    obtain ⟨h0, hep⟩ := view_usable hu
    have hsh : e.shaped = true := hw.2.2.2.2 _ (mk_mem_cells.2 h0)
    have hd : s.deref? (refAt caller i e.generation) = some e := by
      rw [deref?_eq]; simp only [refAt, toNat_ofNat16 (Nat.lt_of_lt_of_le hi (slots_le hw))]
      exact h0
    have hg := (shaped_generation hsh).1
    refine ⟨hi, live_iff.2 ⟨?_, e, hd, by unfold Entry.filled; rw [hu], hep, rfl⟩,
      by rw [entryOf_eq, hd]; rfl, hu, hsh, ⟨sl, hsl⟩, by simpa [Checks.source] using h5, ?_,
      by simpa using h7⟩
    · simp only [refAt, EntryRef.isNone, beq_eq_false_iff_ne, ne_eq]
      intro h0'; rw [h0'] at hg; simp at hg
    · cases hr : e.revocation
      · rfl
      · simp [hr, Checks.source] at h6
  · exact absurd h (cap_throw_bind_ne _ _ _)

theorem newPath_ok (h : s.newPath caller si se = .ok (src, path)) :
    src = refAt caller si se.generation ∧ path = s.childPath src se ∧ path.length ≤ MAX_DEPTH := by
  unfold State.newPath at h
  simp only at h
  split at h
  · cases h
  · rename_i hl
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, Nat.le_of_not_lt hl⟩

/-! ## A child of the source -/

variable {st : EntryState} {rb : UInt8} {b : UInt64}

/-- The premises of `place` of a child of the source, with rights within
those of the source and the badge of the source or, from an endpoint without
a badge, any badge. -/
theorem child_facts (hw : s.WellFormed)
    (hs : s.resolveHandle caller hd (.source req) = .ok (si, se))
    (hn : s.newPath caller si se = .ok (src, path))
    (hrb : rb.toNat ≠ 0 ∧ Rights.holds se.rights.toNat rb.toNat = true)
    (hb : b = se.badge ∨ se.kind = .endpoint ∧ se.badge = 0) :
    (∃ sl, s.objects.resolve se.object (objectKind se.kind) = .ok sl) ∧
      (rb.toNat ≠ 0 ∧ Rights.holds (kindRights se.kind) rb.toNat = true) ∧
      path.length ≤ MAX_DEPTH ∧ (b = 0 ∨ se.kind = .endpoint ∨ se.kind = .reply) ∧
      s.live src = true ∧ path = src :: (s.entryOf src).path.filter s.live ∧
      (s.entryOf src).kind = se.kind ∧ (s.entryOf src).object = se.object ∧
      Rights.holds (s.entryOf src).rights.toNat rb.toNat = true ∧
      ((s.entryOf src).badge = 0 ∨ (s.entryOf src).badge = b) := by
  obtain ⟨-, hl, he, hu, hsh, hres, -, -, -⟩ := source_ok hw hs
  obtain ⟨rfl, rfl, hlen⟩ := newPath_ok hn
  obtain ⟨-, hk, -, hbd⟩ := shaped_filled hsh (by unfold Entry.filled; rw [hu])
  rw [he]
  refine ⟨hres, ⟨hrb.1, holds_trans hk hrb.2⟩, hlen, ?_, hl, rfl, rfl, rfl, hrb.2, ?_⟩
  · rcases hb with rfl | hb
    · exact hbd
    · exact Or.inr (Or.inl hb.1)
  · rcases hb with rfl | hb
    · exact Or.inr rfl
    · exact Or.inl hb.2

/-- `place` of a child of the source keeps the state well-formed. -/
theorem child_wellFormed (hw : s.WellFormed) (ha : s.alive proc) (hi : i < s.slots)
    (hs : s.resolveHandle caller hd (.source req) = .ok (si, se))
    (hn : s.newPath caller si se = .ok (src, path))
    (hcs : st = .usable ∨ st = .reservedCopy ∨ st = .reservedMove)
    (hrb : rb.toNat ≠ 0 ∧ Rights.holds se.rights.toNat rb.toNat = true)
    (hb : b = se.badge ∨ se.kind = .endpoint ∧ se.badge = 0)
    (hp : s.place proc i ⟨st, se.kind, rb, se.object, b, path⟩ src = .ok (s', R)) :
    s'.WellFormed := by
  obtain ⟨-, hr, hlen, hbd, -⟩ := child_facts hw hs hn hrb hb
  exact place_wellFormed hw ha hi hcs hr hlen hbd hp

/-- `place` of a usable child of the source, or of a reservation for a copy,
keeps every functional invariant. -/
theorem child_holds (hw : s.WellFormed) (hh : s.Holds) (ha : s.alive proc) (hi : i < s.slots)
    (hs : s.resolveHandle caller hd (.source req) = .ok (si, se))
    (ht : s.checkTarget proc i = .ok ()) (hn : s.newPath caller si se = .ok (src, path))
    (hcs : st = .usable ∨ st = .reservedCopy)
    (hrb : rb.toNat ≠ 0 ∧ Rights.holds se.rights.toNat rb.toNat = true)
    (hb : b = se.badge ∨ se.kind = .endpoint ∧ se.badge = 0)
    (hp : s.place proc i ⟨st, se.kind, rb, se.object, b, path⟩ src = .ok (s', R)) : s'.Holds := by
  obtain ⟨hres, hr, hlen, hbd, hP, hpath, hk, ho, hrt, hbg⟩ := child_facts hw hs hn hrb hb
  exact placeChild_holds hw hh ha hi ht hcs hres hr hlen hbd hP hpath hk ho hrt hbg hp

/-! ## `Tables::derive` -/

section Derive

variable {source rights slot badge h : UInt64}

theorem derive_ok (hi : s.derive caller source rights slot badge = .ok (s', h)) :
    Rights.wellFormed rights.toNat = true ∧ slot.toNat < s.slots ∧ ∃ si se src path R,
      s.resolveHandle caller source (.source rights.toNat) = .ok (si, se) ∧
      (badge = 0 ∨ se.kind = .endpoint ∧ se.badge = 0) ∧
      s.checkTarget caller slot.toNat = .ok () ∧ s.newPath caller si se = .ok (src, path) ∧
      s.place caller slot.toNat ⟨.usable, se.kind, UInt8.ofNat rights.toNat, se.object,
        if badge == 0 then se.badge else badge, path⟩ src = .ok (s', R) := by
  unfold State.derive at hi
  extract_lets k2 k1 at hi
  obtain ⟨h1, hi⟩ := ite_throw_ok hi
  simp only [k1] at hi
  obtain ⟨h2, hi⟩ := ite_throw_ok hi
  simp only [k2] at hi
  obtain ⟨⟨si, se⟩, hs, hi⟩ := cap_bind_ok.1 hi
  obtain ⟨h3, hi⟩ := ite_throw_ok hi
  obtain ⟨_, ht, hi⟩ := cap_bind_ok.1 hi
  obtain ⟨⟨src, path⟩, hn, hi⟩ := cap_bind_ok.1 hi
  obtain ⟨⟨s1, R⟩, hp, hi⟩ := cap_bind_ok.1 hi
  simp only [cap_pure_ok, Prod.mk.injEq] at hi
  obtain ⟨rfl, -⟩ := hi
  refine ⟨by simpa using h1, Nat.lt_of_not_le h2, si, se, src, path, R, hs, ?_, ht, hn, hp⟩
  by_cases hb0 : badge = 0
  · exact Or.inl hb0
  · right; simp [hb0] at h3; simp [h3]

theorem derive_badge (hb : badge = 0 ∨ se.kind = .endpoint ∧ se.badge = 0) :
    (if badge == 0 then se.badge else badge) = se.badge ∨ se.kind = .endpoint ∧ se.badge = 0 := by
  by_cases h0 : badge = 0
  · simp [h0]
  · exact Or.inr (hb.resolve_left h0)

/-- A call of `derive` keeps the state well-formed. -/
theorem deriveCall_wellFormed (hw : s.WellFormed) (ha : s.alive caller)
    (hi : s.derive caller source rights slot badge = .ok (s', h)) : s'.WellFormed := by
  obtain ⟨hwf, hsl, si, se, src, path, R, hs, hb, -, hn, hp⟩ := derive_ok hi
  exact child_wellFormed hw ha hsl hs hn (Or.inl rfl)
    (mask_ok hwf (source_ok hw hs).2.2.2.2.2.2.1) (derive_badge hb) hp

/-- A call of `derive` keeps every functional invariant. -/
theorem deriveCall_holds (hw : s.WellFormed) (hh : s.Holds) (ha : s.alive caller)
    (hi : s.derive caller source rights slot badge = .ok (s', h)) : s'.Holds := by
  obtain ⟨hwf, hsl, si, se, src, path, R, hs, hb, ht, hn, hp⟩ := derive_ok hi
  exact child_holds hw hh ha hsl hs ht hn (Or.inl rfl)
    (mask_ok hwf (source_ok hw hs).2.2.2.2.2.2.1) (derive_badge hb) hp

/-- A call of `derive` adds one filled entry to the table of the caller. -/
theorem deriveCall_filledIn (hw : s.WellFormed) (hh : s.Holds) (ha : s.alive caller)
    (hi : s.derive caller source rights slot badge = .ok (s', h)) (q : Nat) :
    s'.filledIn q = s.filledIn q + if q = caller.slot.toNat then 1 else 0 := by
  obtain ⟨-, hsl, _, _, _, _, _, -, -, ht, -, hp⟩ := derive_ok hi
  exact place_filledIn hw hh.1 ha hsl ht (Or.inl rfl) hp q

/-- A call of `derive` changes the object table by one charge of one
capability slot on the record of the process slot of the caller, and adds
the count of an object. -/
theorem deriveCall_objects (hi : s.derive caller source rights slot badge = .ok (s', h)) :
    (∃ sl r', s.objects.slot? .process caller.slot.toNat = some sl ∧
      sl.record.charge .capabilitySlots 1 .ordinary = .ok r' ∧
      s'.objects = s.objects.setSlot .process caller.slot.toNat { sl with record := r' }) ∧
      ∃ o k, s'.counts = (s.addCount o k).counts := by
  obtain ⟨-, -, _, _, _, _, _, -, -, -, -, hp⟩ := derive_ok hi
  exact ⟨place_objects hp, _, _, place_counts hp⟩

/-- `derive` keeps the state well-formed (the shape of `DeriveWellFormed`). -/
theorem derive_wellFormed (hw : s.WellFormed) (h : State.Step .derive s s') : s'.WellFormed := by
  obtain ⟨_, _, _, _, _, _, ha, hi⟩ := h
  exact deriveCall_wellFormed hw ha hi

/-- `derive` keeps every functional invariant (the shape of the eleven
`Derive…` statements). -/
theorem derive_holds (hw : s.WellFormed) (hh : s.Holds) (h : State.Step .derive s s') : s'.Holds := by
  obtain ⟨_, _, _, _, _, _, ha, hi⟩ := h
  exact deriveCall_holds hw hh ha hi

end Derive

/-! ## `Tables::copy` -/

section Copy

variable {source slot h : UInt64}

theorem copy_ok (hi : s.copy caller source slot = .ok (s', h)) :
    slot.toNat < s.slots ∧ ∃ si se src path R,
      s.resolveHandle caller source (.source 0) = .ok (si, se) ∧
      s.checkTarget caller slot.toNat = .ok () ∧ s.newPath caller si se = .ok (src, path) ∧
      s.place caller slot.toNat ⟨.usable, se.kind, se.rights, se.object, se.badge, path⟩ src =
        .ok (s', R) := by
  unfold State.copy at hi
  extract_lets k1 at hi
  obtain ⟨h1, hi⟩ := ite_throw_ok hi
  simp only [k1] at hi
  obtain ⟨⟨si, se⟩, hs, hi⟩ := cap_bind_ok.1 hi
  obtain ⟨_, ht, hi⟩ := cap_bind_ok.1 hi
  obtain ⟨⟨src, path⟩, hn, hi⟩ := cap_bind_ok.1 hi
  obtain ⟨⟨s1, R⟩, hp, hi⟩ := cap_bind_ok.1 hi
  simp only [cap_pure_ok, Prod.mk.injEq] at hi
  obtain ⟨rfl, -⟩ := hi
  exact ⟨Nat.lt_of_not_le h1, si, se, src, path, R, hs, ht, hn, hp⟩

/-- The rights of the source are within its own. -/
theorem copy_rights (hw : s.WellFormed) (hs : s.resolveHandle caller hd (.source req) = .ok (si, se)) :
    se.rights.toNat ≠ 0 ∧ Rights.holds se.rights.toNat se.rights.toNat = true := by
  obtain ⟨-, -, -, hu, hsh, -⟩ := source_ok hw hs
  exact ⟨(shaped_filled hsh (by unfold Entry.filled; rw [hu])).1, by simp [Rights.holds]⟩

/-- A call of `copy` keeps the state well-formed. -/
theorem copyCall_wellFormed (hw : s.WellFormed) (ha : s.alive caller)
    (hi : s.copy caller source slot = .ok (s', h)) : s'.WellFormed := by
  obtain ⟨hsl, si, se, src, path, R, hs, -, hn, hp⟩ := copy_ok hi
  exact child_wellFormed hw ha hsl hs hn (Or.inl rfl) (copy_rights hw hs) (Or.inl rfl) hp

/-- A call of `copy` keeps every functional invariant. -/
theorem copyCall_holds (hw : s.WellFormed) (hh : s.Holds) (ha : s.alive caller)
    (hi : s.copy caller source slot = .ok (s', h)) : s'.Holds := by
  obtain ⟨hsl, si, se, src, path, R, hs, ht, hn, hp⟩ := copy_ok hi
  exact child_holds hw hh ha hsl hs ht hn (Or.inl rfl) (copy_rights hw hs) (Or.inl rfl) hp

/-- A call of `copy` adds one filled entry to the table of the caller. -/
theorem copyCall_filledIn (hw : s.WellFormed) (hh : s.Holds) (ha : s.alive caller)
    (hi : s.copy caller source slot = .ok (s', h)) (q : Nat) :
    s'.filledIn q = s.filledIn q + if q = caller.slot.toNat then 1 else 0 := by
  obtain ⟨hsl, _, _, _, _, _, -, ht, -, hp⟩ := copy_ok hi
  exact place_filledIn hw hh.1 ha hsl ht (Or.inl rfl) hp q

/-- A call of `copy` changes the object table by one charge of one capability
slot on the record of the process slot of the caller, and adds the count of
an object. -/
theorem copyCall_objects (hi : s.copy caller source slot = .ok (s', h)) :
    (∃ sl r', s.objects.slot? .process caller.slot.toNat = some sl ∧
      sl.record.charge .capabilitySlots 1 .ordinary = .ok r' ∧
      s'.objects = s.objects.setSlot .process caller.slot.toNat { sl with record := r' }) ∧
      ∃ o k, s'.counts = (s.addCount o k).counts := by
  obtain ⟨-, _, _, _, _, _, -, -, -, hp⟩ := copy_ok hi
  exact ⟨place_objects hp, _, _, place_counts hp⟩

/-- `copy` keeps the state well-formed (the shape of `CopyWellFormed`). -/
theorem copy_wellFormed (hw : s.WellFormed) (h : State.Step .copy s s') : s'.WellFormed := by
  obtain ⟨_, _, _, _, ha, hi⟩ := h
  exact copyCall_wellFormed hw ha hi

/-- `copy` keeps every functional invariant (the shape of the eleven `Copy…`
statements). -/
theorem copy_holds (hw : s.WellFormed) (hh : s.Holds) (h : State.Step .copy s s') : s'.Holds := by
  obtain ⟨_, _, _, _, ha, hi⟩ := h
  exact copyCall_holds hw hh ha hi

end Copy

end Krepi.Proofs.Capabilities.DeriveLemmas
