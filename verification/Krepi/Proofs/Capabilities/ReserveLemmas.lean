module

public import Krepi.SpecProperties.Capabilities.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.CapFrameLemmas
import Krepi.Proofs.Capabilities.CapLinkLemmas
import Krepi.Proofs.Capabilities.CapFillLemmas
import Krepi.Proofs.Capabilities.CapUpdateLemmas
import Krepi.Proofs.Capabilities.PlaceLemmas
import Krepi.Proofs.Capabilities.PlaceLinkLemmas
public import Krepi.Proofs.Capabilities.PlaceChildLemmas
import Krepi.Proofs.Capabilities.PlaceHoldsLemmas
public import Krepi.Proofs.Capabilities.PlaceMovingLemmas
import Krepi.Proofs.Capabilities.DeriveLemmas

/-!
# Capabilities: `Tables::reserve`

`reserve` checks its rights mask and its slot, resolves its source as
`derive` does, checks the receive slot and places a child of the source in
the state of the mode (`reserve_ok`); for a move it then names the
reservation in the `moving` of the source (`setMoving`). That update changes
no field that the eight invariants which read no `moving` read
(`PlaceMovingLemmas.moving_keeps`); the source was unmarked and not the source
of a move, so the references, the marks and the moves still hold
(`setMoving_refsFresh`, `setMoving_marksShaped`, `child_movesMatch`). So
`reserve` keeps the state well-formed (`reserve_wellFormed`) and every
functional invariant (`reserve_holds`); on a call, it adds one filled entry to
the table of the receiver (`reserveCall_filledIn`), changes the object table
by one charge (`reserveCall_objects`), and leaves a reservation whose path
starts with its live source, named by the `moving` of the source for a move
(`reserveCall_reservation`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Capabilities.ReserveLemmas

open Krepi.Spec.Capabilities
open Krepi.Spec.Objects (Kind ObjectRef)
open Krepi.Proofs.Capabilities.CapTableLemmas Krepi.Proofs.Capabilities.CapFrameLemmas
open Krepi.Proofs.Capabilities.CapLinkLemmas Krepi.Proofs.Capabilities.CapFillLemmas
open Krepi.Proofs.Capabilities.CapUpdateLemmas Krepi.Proofs.Capabilities.PlaceLemmas
open Krepi.Proofs.Capabilities.PlaceLinkLemmas Krepi.Proofs.Capabilities.PlaceChildLemmas
open Krepi.Proofs.Capabilities.PlaceHoldsLemmas Krepi.Proofs.Capabilities.PlaceMovingLemmas
open Krepi.Proofs.Capabilities.DeriveLemmas

/-- The state of a reservation of the mode. -/
def reservedState : TransferMode → EntryState
  | .copy => .reservedCopy
  | .move => .reservedMove

theorem reservedState_filled (m : TransferMode) :
    reservedState m = .usable ∨ reservedState m = .reservedCopy ∨ reservedState m = .reservedMove := by
  cases m <;> simp [reservedState]

/-- An entry with `r` as its `moving`. -/
def setMoving (r : EntryRef) (x : Entry) : Entry := { x with moving := r }

theorem setMoving_erase (r : EntryRef) (x : Entry) : eraseE (setMoving r x) = eraseE x := rfl

/-! ## The update of the `moving` of the source -/

section Moving

variable {t s : State} {q R : EntryRef}

theorem setMoving_refsFresh (hr : t.RefsFresh) (hq : t.live q = true) (hR : t.fresh R = true) :
    (t.update q (setMoving R)).RefsFresh := by
  intro c hc hfl x hx
  rw [moving_fresh (setMoving_erase R)]
  rcases (update_mem_cells hq).1 hc with ⟨-, -, h3⟩ | ⟨-, h⟩
  · obtain ⟨e, -, hf, hce, -, he⟩ := live_cell hq
    rw [h3, he] at hx
    rcases List.mem_cons.1 hx with h | h
    · rw [h]; exact hR
    · exact hr _ hce hf x (List.mem_cons_of_mem _ h)
  · exact hr c h hfl x hx

theorem setMoving_marksShaped (hm : t.MarksShaped) (hq : t.live q = true)
    (hrev : (t.entryOf q).revocation = .clear) : (t.update q (setMoving R)).MarksShaped := by
  intro c hc hrv
  rcases (update_mem_cells hq).1 hc with ⟨-, -, h3⟩ | ⟨-, h⟩
  · rw [h3] at hrv
    change (t.entryOf q).revocation = _ at hrv
    rw [hrev] at hrv; cases hrv
  · exact hm c h hrv

theorem reservedAt_of_live (hl : t.live q = true) (hr : (t.entryOf q).reserved = true) :
    t.reservedAt q = true := by
  obtain ⟨hn, e, hd, -, he, hg⟩ := live_iff.1 hl
  rw [entryOf_eq, hd] at hr
  simp only [State.reservedAt, hn, hd, Option.getD_some] at hr ⊢
  simp [hr, he, hg]

/-- The moves of a cell, from those before and the agreement on its
reservation, the state and path of the entry that it names, the liveness of
the first reference of its path, and the `moving` of that entry when it names
the cell. -/
theorem moveOk_of_old {c : Cell} (h : s.moveOk c = true)
    (hr : t.reservedAt c.entry.moving = s.reservedAt c.entry.moving)
    (hre : s.reservedAt c.entry.moving = true →
      (t.entryOf c.entry.moving).state = (s.entryOf c.entry.moving).state ∧
        (t.entryOf c.entry.moving).path = (s.entryOf c.entry.moving).path)
    (hl : t.live (c.entry.path.headD .none) = s.live (c.entry.path.headD .none))
    (hle : s.live (c.entry.path.headD .none) = true →
      (s.entryOf (c.entry.path.headD .none)).moving = c.ref →
      (t.entryOf (c.entry.path.headD .none)).moving = c.ref) :
    t.moveOk c = true := by
  unfold State.moveOk at h ⊢
  simp only [hr, hl, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
    Bool.not_eq_true'] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · rcases h1 with h1 | ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩
    · exact Or.inl h1
    · obtain ⟨e1, e2⟩ := hre h4
      exact Or.inr ⟨⟨⟨h3, h4⟩, by rw [e1]; exact h5⟩, by rw [e2]; exact h6⟩
  · rcases h2 with h2 | h2
    · exact Or.inl h2
    · cases hlv : s.live (c.entry.path.headD .none)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (hle hlv h2)

end Moving

section Child

variable {s : State} {p i : Nat} {e : Entry} {R P : EntryRef}

/-- After a reservation for a move as the new last child of the usable source
`P`, not the source of a move, and the reservation in the `moving` of `P`,
the moves match. -/
theorem child_movesMatch (hc : Child s p i e R P) (hst : e.state = .reservedMove)
    (hPu : (s.entryOf P).state = .usable) (hPm : (s.entryOf P).moving.isNone = true) :
    ((childState s p i e R P).update P (setMoving R)).MovesMatch := by
  have hf := setMoving_erase R
  have hTP : (childState s p i e R P).live P = true := (hc.live_iff P).2 (Or.inl hc.parent)
  have hU := fun y (hy : (childState s p i e R P).live y = true) =>
    update_entryOf_of_live (f := setMoving R) hTP hy
  have hUP : ((childState s p i e R P).update P (setMoving R)).entryOf P =
      setMoving R ((childState s p i e R P).entryOf P) := by rw [hU P hTP]; simp
  have hUR : ((childState s p i e R P).update P (setMoving R)).entryOf R = e := by
    rw [hU R hc.live_R]; simp [Ne.symm hc.parent_ne_R, hc.entryOf_R]
  intro c hc' hfl
  rcases (update_mem_cells hTP).1 hc' with ⟨h1, h2, h3⟩ | ⟨-, hcT⟩
  · have hcr : c.ref = P := by
      obtain ⟨x, -, -, -, hxr, hxe⟩ := live_cell hTP
      rw [← hxr]; obtain ⟨cp, cs, ce⟩ := c; simp only at h1 h2 h3; subst h1 h2 h3; rw [hxe]; rfl
    have hu : ((childState s p i e R P).entryOf P).state = .usable := (hc.core hc.parent).1.trans hPu
    have hres : ((childState s p i e R P).update P (setMoving R)).reservedAt R = true := by
      rw [moving_reservedAt hf]
      exact reservedAt_of_live hc.live_R (by rw [hc.entryOf_R]; unfold Entry.reserved; rw [hst])
    unfold State.moveOk
    rw [h3, hcr]
    simp [setMoving, hu, hres, hUR, hst, hc.path, hc.fill.notNone]
  · obtain ⟨hl, he⟩ := hc.cell hcT hfl
    rcases hl with hl | hl
    · obtain ⟨x, -, hxf, hxc, hxr, hxe⟩ := live_cell hl
      have hne := hc.fill.refs_ne hc.refs hxc hxf
      have hsc : SameCore x c.entry := by rw [← he, ← hxe]; exact hc.core hl
      rw [moveOk_of hxr.symm hsc]
      refine moveOk_of_old (hc.moves _ hxc hxf) ?_ ?_ ?_ ?_
      · rw [moving_reservedAt hf, hc.reservedAt_eq (hne _ (by simp [Entry.refs]))]
      · intro hm
        have e1 := eraseE_eq (moving_entryOf (q := P) hf x.moving (s := childState s p i e R P))
        have e2 := hc.core (live_of_reservedAt hm)
        exact ⟨e1.1.trans e2.1, e1.2.trans e2.2.2.2.2.2.2.2.2.2⟩
      · rw [moving_live hf]
        exact hc.live_ne (hc.fill.headD_ne (fun z hz => hne z (by simp [Entry.refs, hz])))
      · intro hlv hmv
        have hne' : x.path.headD .none ≠ P := by
          rintro h0
          rw [h0] at hmv
          rw [hmv] at hPm
          rw [cell_ref_isNone hc.fill.wf hxc] at hPm
          cases hPm
        rw [hU _ ((hc.live_iff _).2 (Or.inl hlv))]
        simp only [hne', ite_false]
        rw [hc.moving_eq hlv, hmv]
    · have hce : c.entry = e := by rw [← he, hl, hc.entryOf_R]
      unfold State.moveOk
      rw [hce, hl]
      have hh' : e.path.head? = some P := by rw [hc.path]; rfl
      simp [hh', hst, hc.moving, moving_live hf, hTP, hUP, setMoving]

end Child

/-! ## `Tables::reserve` -/

section Reserve

variable {s s' : State} {sender receiver : ObjectRef} {source rights slot : UInt64}
  {mode : TransferMode} {r : EntryRef}

theorem reserve_ok (hi : s.reserve sender source rights mode receiver slot = .ok (s', r)) :
    Rights.wellFormed rights.toNat = true ∧ slot.toNat < s.slots ∧ ∃ si se src path s1,
      s.resolveHandle sender source (.source rights.toNat) = .ok (si, se) ∧
      s.checkTarget receiver slot.toNat = .ok () ∧ s.newPath sender si se = .ok (src, path) ∧
      s.place receiver slot.toNat ⟨reservedState mode, se.kind, UInt8.ofNat rights.toNat,
        se.object, se.badge, path⟩ src = .ok (s1, r) ∧
      (mode = .copy ∧ s' = s1 ∨ mode = .move ∧ s' = s1.update src (setMoving r)) := by
  unfold State.reserve at hi
  extract_lets st k2 k1 at hi
  obtain ⟨h1, hi⟩ := ite_throw_ok hi
  simp only [k1] at hi
  obtain ⟨h2, hi⟩ := ite_throw_ok hi
  simp only [k2] at hi
  obtain ⟨⟨si, se⟩, hs, hi⟩ := cap_bind_ok.1 hi
  obtain ⟨_, ht, hi⟩ := cap_bind_ok.1 hi
  obtain ⟨⟨src, path⟩, hn, hi⟩ := cap_bind_ok.1 hi
  obtain ⟨⟨s1, R⟩, hp, hi⟩ := cap_bind_ok.1 hi
  have hR : R = r ∧ (mode = .copy ∧ s' = s1 ∨ mode = .move ∧ s' = s1.update src (setMoving r)) := by
    cases mode <;> simp only [cap_pure_ok, Prod.mk.injEq] at hi <;> obtain ⟨rfl, rfl⟩ := hi
    · exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
  obtain ⟨rfl, hm⟩ := hR
  exact ⟨by simpa using h1, Nat.lt_of_not_le h2, si, se, src, path, s1, hs, ht, hn, hp, hm⟩

/-- A call of `reserve` keeps the state well-formed. -/
theorem reserveCall_wellFormed (hw : s.WellFormed) (hb : s.alive receiver)
    (hi : s.reserve sender source rights mode receiver slot = .ok (s', r)) : s'.WellFormed := by
  obtain ⟨hwf, hsl, si, se, src, path, s1, hs, -, hn, hp, hm⟩ := reserve_ok hi
  have h1 := child_wellFormed hw hb hsl hs hn (reservedState_filled mode)
    (mask_ok hwf (source_ok hw hs).2.2.2.2.2.2.1) (Or.inl rfl) hp
  rcases hm with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact h1
  · exact moving_wellFormed (setMoving_erase r) h1

/-- A call of `reserve` keeps every functional invariant. -/
theorem reserveCall_holds (hw : s.WellFormed) (hh : s.Holds) (hb : s.alive receiver)
    (hi : s.reserve sender source rights mode receiver slot = .ok (s', r)) : s'.Holds := by
  obtain ⟨hwf, hsl, si, se, src, path, s1, hs, ht, hn, hp, hm⟩ := reserve_ok hi
  obtain ⟨-, -, he, hu, -, -, hg, hrev, hmv⟩ := source_ok hw hs
  have hrb := mask_ok hwf hg
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact child_holds hw hh hb hsl hs ht hn (Or.inr rfl) hrb (Or.inl rfl) hp
  obtain ⟨hres, hr, hlen, hbd, hP, hpath, hk, ho, hrt, hbg⟩ := child_facts hw hs hn hrb (Or.inl rfl)
  have hc := placeChild_child (c := ⟨reservedState .move, se.kind, UInt8.ofNat rights.toNat, se.object,
    se.badge, path⟩) hw hh hb hsl ht (Or.inr (Or.inr rfl)) hr hlen hbd hP hpath hk ho hrt hbg
  obtain ⟨hE, hO, hCt, hU, hM⟩ := place_core hw hh hb hsl ht (Or.inr (Or.inr rfl)) hres hp
  obtain ⟨hR, hT, -⟩ := place_after hp
  rw [linked_eq hP] at hT
  subst hR
  have hT' := update_tables_congr hT src (setMoving (refAt receiver slot.toNat
    (s.view receiver slot.toNat).generation))
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := moving_keeps (s := s1) (q := src) (setMoving_erase _)
  have hes : s.entryOf src = se := by rw [(newPath_ok hn).1]; exact he
  have hTP := (hc.live_iff src).2 (Or.inl hP)
  refine ⟨k1 hE, k2 hO, (refsFresh_of_tables hT').2 ?_, k3 ((linksMatch_of_tables hT).2 hc.linksMatch),
    k4 ((childrenListed_of_tables hT).2 hc.childrenListed),
    k5 ((pathsMatch_of_tables hT).2 hc.pathsMatch), k6 ((attenuated_of_tables hT).2 hc.attenuated),
    k7 hCt, k8 hU, (marksShaped_of_tables hT').2 ?_, (movesMatch_of_tables hT').2
      (child_movesMatch hc rfl (by rw [hes]; exact hu) (by rw [hes]; exact hmv))⟩
  · exact setMoving_refsFresh hc.refsFresh hTP (fresh_of_live hc.live_R)
  · refine setMoving_marksShaped ((marksShaped_of_tables hT).1 hM) hTP ?_
    rw [(hc.core hP).2.2.2.2.2.1, hes, hrev]

/-- A call of `reserve` adds one filled entry to the table of the receiver. -/
theorem reserveCall_filledIn (hw : s.WellFormed) (hh : s.Holds) (hb : s.alive receiver)
    (hi : s.reserve sender source rights mode receiver slot = .ok (s', r)) (q : Nat) :
    s'.filledIn q = s.filledIn q + if q = receiver.slot.toNat then 1 else 0 := by
  obtain ⟨-, hsl, _, _, _, _, s1, -, ht, -, hp, hm⟩ := reserve_ok hi
  have h1 := place_filledIn hw hh.1 hb hsl ht (reservedState_filled mode) hp q
  rcases hm with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact h1
  · rw [moving_filledIn (setMoving_erase r)]; exact h1

/-- A call of `reserve` changes the object table by one charge of one
capability slot on the record of the process slot of the receiver, and adds
the count of an object. -/
theorem reserveCall_objects (hi : s.reserve sender source rights mode receiver slot = .ok (s', r)) :
    (∃ sl r', s.objects.slot? .process receiver.slot.toNat = some sl ∧
      sl.record.charge .capabilitySlots 1 .ordinary = .ok r' ∧
      s'.objects = s.objects.setSlot .process receiver.slot.toNat { sl with record := r' }) ∧
      ∃ o k, s'.counts = (s.addCount o k).counts := by
  obtain ⟨-, -, _, _, _, _, s1, -, -, -, hp, hm⟩ := reserve_ok hi
  rcases hm with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact ⟨place_objects hp, _, _, place_counts hp⟩
  · simp only [update_objects, update_counts]
    exact ⟨place_objects hp, _, _, place_counts hp⟩

/-- The reservation after a call of `reserve`: reserved at both generations
in the state of the mode, with a path that starts with a live source, whose
`moving` names it for a move. -/
theorem reserveCall_reservation (hw : s.WellFormed) (hh : s.Holds) (hb : s.alive receiver)
    (hi : s.reserve sender source rights mode receiver slot = .ok (s', r)) :
    s'.reservedAt r = true ∧ (s'.entryOf r).state = reservedState mode ∧ ∃ src,
      (s'.entryOf r).path.head? = some src ∧ s'.live src = true ∧
      (mode = .move → (s'.entryOf src).moving = r) := by
  obtain ⟨hwf, hsl, si, se, src, path, s1, hs, ht, hn, hp, hm⟩ := reserve_ok hi
  obtain ⟨-, hr, hlen, hbd, hP, hpath, hk, ho, hrt, hbg⟩ :=
    child_facts hw hs hn (mask_ok hwf (source_ok hw hs).2.2.2.2.2.2.1) (Or.inl rfl)
  have hc := placeChild_child (c := ⟨reservedState mode, se.kind, UInt8.ofNat rights.toNat,
    se.object, se.badge, path⟩) hw hh hb hsl ht (reservedState_filled mode) hr hlen hbd hP hpath
    hk ho hrt hbg
  obtain ⟨hR, hT, -⟩ := place_after hp
  rw [linked_eq hP] at hT
  subst hR
  have hRe := (entryOf_of_tables hT ▸ hc.entryOf_R :)
  have hRl : s1.live _ = true := (live_of_tables hT ▸ hc.live_R :)
  have hPl : s1.live src = true := by rw [live_of_tables hT]; exact (hc.live_iff src).2 (Or.inl hP)
  have hres : s1.reservedAt _ = true :=
    reservedAt_of_live hRl (by rw [hRe]; unfold Entry.reserved; cases mode <;> rfl)
  have hhd : (placed s receiver slot.toNat ⟨reservedState mode, se.kind, UInt8.ofNat rights.toNat,
      se.object, se.badge, path⟩ (lastOf s src)).path.head? = some src := by
    simp only [placed]; rw [hpath]; rfl
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hres, by rw [hRe]; rfl, src, by rw [hRe]; exact hhd, hPl, fun h => by cases h⟩
  · have hf := setMoving_erase (refAt receiver slot.toNat (s.view receiver slot.toNat).generation)
    have es := moving_entryOf (s := s1) (q := src) hf
      (refAt receiver slot.toNat (s.view receiver slot.toNat).generation)
    rw [hRe] at es
    refine ⟨by rw [moving_reservedAt hf]; exact hres, (eraseE_eq es).1, src,
      by rw [(eraseE_eq es).2]; exact hhd, by rw [moving_live hf]; exact hPl, fun _ => ?_⟩
    rw [update_entryOf_of_live hPl hPl]
    simp [setMoving]

/-- `reserve` keeps the state well-formed (the shape of `ReserveWellFormed`). -/
theorem reserve_wellFormed (hw : s.WellFormed) (h : State.Step .reserve s s') : s'.WellFormed := by
  obtain ⟨_, _, _, _, _, _, _, -, hb, hi⟩ := h
  exact reserveCall_wellFormed hw hb hi

/-- `reserve` keeps every functional invariant (the shape of the eleven
`Reserve…` statements). -/
theorem reserve_holds (hw : s.WellFormed) (hh : s.Holds) (h : State.Step .reserve s s') :
    s'.Holds := by
  obtain ⟨_, _, _, _, _, _, _, -, hb, hi⟩ := h
  exact reserveCall_holds hw hh hb hi

end Reserve

end Krepi.Proofs.Capabilities.ReserveLemmas
