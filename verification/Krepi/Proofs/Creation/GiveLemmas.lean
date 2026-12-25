module

public import Krepi.Spec.Creation.FirstCaps
public import Krepi.SpecProperties.Capabilities.Invariants
public import Krepi.SpecProperties.Creation.Errors
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.CapFrameLemmas
import Krepi.Proofs.Capabilities.CapChainLemmas
import Krepi.Proofs.Capabilities.CapLinkLemmas
import Krepi.Proofs.Capabilities.CapFillLemmas
import Krepi.Proofs.Capabilities.CapUpdateLemmas
public import Krepi.Proofs.Capabilities.PlaceLemmas
public import Krepi.Proofs.Capabilities.PlaceLinkLemmas
public import Krepi.Proofs.Capabilities.PlaceChildLemmas
import Krepi.Proofs.Capabilities.PlaceHoldsLemmas
import Krepi.Proofs.Capabilities.CloseLemmas
import Krepi.Proofs.Capabilities.DeriveLemmas
import Krepi.Proofs.Capabilities.InstallLemmas
import Krepi.Proofs.Capabilities.ReserveLemmas
public import Krepi.Proofs.Creation.InstallEffectLemmas

/-!
# Creation: the initial capabilities of a child

`give`, the reservation of a copy of a capability of the creator in the table
of the child and its commit, and a list of them.

- `Ready`: what the checks of a creation give for a grant: rights that are not
  0, a source that resolves with GRANT and these rights, a path of the copy
  within `MAX_DEPTH`, and a vacant target slot.
- `Ready.after` and `ready_installed`: a grant stays ready when other entries
  are filled, and a new capability is ready as a source.
- `give_eq`: a grant that is ready and whose charge fits succeeds, and its
  state is that of the placement of a usable child of the source: the
  reservation and its commit are one step.
- `Given`: what a list of grants changes, and that it changes nothing else.
- `gives_run`: a list of grants that are all ready in the first state, with
  different slots and a charge that fits, succeeds with that effect; the same
  source may be granted twice, and one source may descend from another.
- `give_ok` and `gives_keeps`: what a success gives without these premises.
- `Given.copied`: the entry in the slot of each grant after the list, a usable copy
  of its source.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Creation.GiveLemmas

open Krepi.Spec.Capabilities
open Krepi.Spec.Creation (Grant)
open Krepi.Spec.Creation.FirstCaps (give)
open Krepi.Spec.Objects (Kind ObjectRef Pool Slot QuotaRecord)
open Krepi.SpecProperties.Creation (unlinked)
open Krepi.Proofs.Capabilities.CapTableLemmas Krepi.Proofs.Capabilities.CapFrameLemmas
open Krepi.Proofs.Capabilities.CapChainLemmas Krepi.Proofs.Capabilities.CapLinkLemmas
open Krepi.Proofs.Capabilities.CapFillLemmas Krepi.Proofs.Capabilities.CapUpdateLemmas
open Krepi.Proofs.Capabilities.PlaceLemmas Krepi.Proofs.Capabilities.PlaceLinkLemmas
open Krepi.Proofs.Capabilities.PlaceChildLemmas Krepi.Proofs.Capabilities.PlaceHoldsLemmas
open Krepi.Proofs.Capabilities.CloseLemmas Krepi.Proofs.Capabilities.DeriveLemmas
open Krepi.Proofs.Capabilities.InstallLemmas Krepi.Proofs.Capabilities.ReserveLemmas
open Krepi.Proofs.Creation.InstallEffectLemmas

/-! ## The state after a new last child, slot by slot -/

section Child

variable {s s' : State} {p i : Nat} {e : Entry} {R P : EntryRef}

/-- Two states with as many tables and the same entries have the same tables. -/
private theorem tables_ext {u v : State} (hl : u.tables.length = v.tables.length)
    (h : ∀ q j, u.entry? q j = v.entry? q j) : u.tables = v.tables := by
  refine List.ext_getElem hl fun p h1 h2 => List.ext_getElem? fun i => ?_
  have := h p i
  simpa [entry?_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2] using this

private theorem entry?_update (t : State) (r : EntryRef) (f : Entry → Entry) (q j : Nat) :
    (t.update r f).entry? q j =
      if t.live r = true ∧ q = r.process.toNat ∧ j = r.slot.toNat then (t.entry? q j).map f
      else t.entry? q j := by
  cases hl : t.live r
  · rw [update_of_not_live f hl]; simp
  · obtain ⟨e, hd, hu⟩ := update_of_live f hl
    rw [hu, entry?_setEntry]
    rw [deref?_eq] at hd
    by_cases h : q = r.process.toNat ∧ j = r.slot.toNat
    · obtain ⟨rfl, rfl⟩ := h; simp [hd]
    · rw [ite_eq_right fun h' => h ⟨h'.1, h'.2.1⟩, ite_eq_right fun h' => h h'.2]

private theorem child_entry (hc : Child s p i e R P) :
    (childState s p i e R P).entry? p i = some e := by
  obtain ⟨e', hd, -, -, -, he⟩ := live_cell hc.live_R
  rw [hc.entryOf_R] at he
  rw [deref?_eq, hc.fill.process, hc.fill.slot] at hd
  rw [hd, he]

/-- The entry of every other slot after a new last child, which reads nothing
of the new entry: the parent and its live last child with their new links, and
each other one as before. -/
private theorem child_at (hc : Child s p i e R P) {q j : Nat} (hn : ¬ (q = p ∧ j = i)) :
    (childState s p i e R P).entry? q j =
      if q = P.process.toNat ∧ j = P.slot.toNat then
        (s.entry? q j).map (linkParent R (s.live (s.entryOf P).firstChild))
      else if s.live (lastOf s P) = true ∧ q = (lastOf s P).process.toNat ∧
        j = (lastOf s P).slot.toNat then (s.entry? q j).map (linkPrev R) else s.entry? q j := by
  have h1 : ((s.setEntry p i e).update (lastOf s P) (linkPrev R)).live P = true := by
    rw [update_live' (linkPrev_core _), hc.fill.live_ne hc.parent_ne_R]; exact hc.parent
  unfold childState
  rw [entry?_update, entry?_update, h1, hc.fill.live_ne hc.lastOf_ne_R, hc.fill.entry?,
    ite_eq_right hn]
  by_cases hP : q = P.process.toNat ∧ j = P.slot.toNat
  · rw [ite_eq_left ⟨rfl, hP⟩, ite_eq_left hP, ite_eq_right fun h => hc.parent_ne_lastOf
      (live_inj hc.parent h.1 (hP.1.symm.trans h.2.1) (hP.2.symm.trans h.2.2))]
  · rw [ite_eq_right fun h => hP h.2, ite_eq_right hP]

/-- A new last child changes no other entry but its links. -/
private theorem child_other (hc : Child s p i e R P) {q j : Nat} (hn : ¬ (q = p ∧ j = i)) :
    ((childState s p i e R P).entry? q j).map unlinked = (s.entry? q j).map unlinked := by
  rw [child_at hc hn]
  split
  · cases s.entry? q j <;> rfl
  · split
    · cases s.entry? q j <;> rfl
    · rfl

/-- A state with the tables after a new last child is grown. -/
private theorem child_grown (hc : Child s p i e R P) (hS : SameSlots s.objects s'.objects)
    (hT : s'.tables = (childState s p i e R P).tables) : Grown s s' := by
  refine ⟨hS, fun y hy => ?_, fun q j x hx hf => ?_⟩
  · rw [fresh_of_tables hT, live_of_tables hT]
    exact ⟨hc.fresh_of (Or.inl hy), hc.live_ne (hc.fill.fresh_ne hy)⟩
  · have hn : ¬ (q = p ∧ j = i) := by
      rintro ⟨rfl, rfl⟩
      obtain ⟨e₀, h0, h1, -⟩ := hc.fill.old
      rw [hx] at h0; cases h0; rw [hf] at h1; cases h1
    have h := child_other hc hn
    rw [hx, ← entry?_of_tables hT] at h
    simpa using h

end Child

/-! ## A grant -/

/-- The entry of the source of a grant, as the creator sees it. -/
def sourceOf (s : State) (creator : ObjectRef) (g : Grant) : Entry :=
  s.view creator (Handle.slot g.source)

/-- The reference of the source of a grant. -/
def sourceRef (s : State) (creator : ObjectRef) (g : Grant) : EntryRef :=
  refAt creator (Handle.slot g.source) (sourceOf s creator g).generation

/-- The reference of the copy that a grant makes. -/
def copyRef (s : State) (child : ObjectRef) (g : Grant) : EntryRef :=
  refAt child g.slot.toNat (s.view child g.slot.toNat).generation

/-- The capability of the copy of a grant, in the state `st`: the kind, the
object and the badge of the source, the rights of the grant, and the source
and its live ancestors as its path. -/
def copyCap (s : State) (creator : ObjectRef) (g : Grant) (st : EntryState) : Capability :=
  ⟨st, (sourceOf s creator g).kind, UInt8.ofNat g.rights.toNat, (sourceOf s creator g).object,
    (sourceOf s creator g).badge, s.childPath (sourceRef s creator g) (sourceOf s creator g)⟩

/-- The entry that a grant writes, reserved or usable. -/
def copyEntry (s : State) (creator child : ObjectRef) (g : Grant) (st : EntryState) : Entry :=
  placed s child g.slot.toNat (copyCap s creator g st) (lastOf s (sourceRef s creator g))

/-- What the checks give for a grant: rights that are not 0, a source that
resolves with GRANT and these rights, a path within `MAX_DEPTH` and a vacant
slot of the child. -/
structure Ready (s : State) (creator child : ObjectRef) (g : Grant) : Prop where
  rights : g.rights ≠ 0
  source : s.resolveHandle creator g.source (.source g.rights.toNat) =
    .ok (Handle.slot g.source, sourceOf s creator g)
  depth : (s.childPath (sourceRef s creator g) (sourceOf s creator g)).length ≤ MAX_DEPTH
  target : s.checkTarget child g.slot.toNat = .ok ()

/-- A grant is ready when its checks succeed, whatever they give. -/
theorem ready_of {s : State} {creator child : ObjectRef} {g : Grant} {i : Nat} {e : Entry}
    {q : EntryRef × List EntryRef} (h0 : g.rights ≠ 0)
    (hs : s.resolveHandle creator g.source (.source g.rights.toNat) = .ok (i, e))
    (hn : s.newPath creator i e = .ok q) (ht : s.checkTarget child g.slot.toNat = .ok ()) :
    Ready s creator child g := by
  obtain ⟨rfl, rfl, -⟩ := resolve_iff.1 hs
  obtain ⟨src, path⟩ := q
  obtain ⟨rfl, rfl, hl⟩ := newPath_ok hn
  exact ⟨h0, hs, hl, ht⟩

namespace Ready

variable {s t : State} {creator child : ObjectRef} {g : Grant}

/-- The path of the copy, as the check of the depth gives it. -/
theorem newPath (h : Ready s creator child g) :
    s.newPath creator (Handle.slot g.source) (sourceOf s creator g) =
      .ok (sourceRef s creator g, s.childPath (sourceRef s creator g) (sourceOf s creator g)) := by
  unfold State.newPath
  exact ite_eq_right (Nat.not_lt.2 h.depth)

/-- The references of the path of the source are fresh. -/
theorem path_fresh (h : Ready s creator child g) (hr : s.RefsFresh) :
    ∀ x ∈ (sourceOf s creator g).path, s.fresh x = true := by
  obtain ⟨-, -, hent, -, hu, -⟩ := resolveHandle_ok h.source
  exact fun x hx => hr _ (mk_mem_cells.2 hent) (by unfold Entry.filled; rw [hu]) x
    (by simp [Entry.refs, hx])

/-- The source is live. -/
theorem source_live (h : Ready s creator child g) (hw : s.WellFormed) :
    s.live (sourceRef s creator g) = true :=
  (source_ok hw h.source).2.1

/-- The entry of the source is what the creator sees in its slot. -/
theorem source_entry (h : Ready s creator child g) (hw : s.WellFormed) :
    s.entryOf (sourceRef s creator g) = sourceOf s creator g :=
  (source_ok hw h.source).2.2.1

/-- The rights of the grant are within those of the kind of the source. -/
theorem rights_kind (h : Ready s creator child g) (hw : s.WellFormed) :
    Rights.holds (kindRights (sourceOf s creator g).kind) g.rights.toNat = true := by
  obtain ⟨-, -, -, hu, hsh, -, hg, -⟩ := source_ok hw h.source
  exact holds_trans (shaped_filled hsh (by unfold Entry.filled; rw [hu])).2.1 (holds_lor hg)

/-- The rights of the grant are a well-formed mask. -/
theorem rights_wellFormed (h : Ready s creator child g) (hw : s.WellFormed) :
    Rights.wellFormed g.rights.toNat = true := by
  have h1 := h.rights_kind hw
  simp only [Rights.holds, beq_iff_eq] at h1
  have h2 : g.rights.toNat ≤ 31 := by
    rw [← h1]; exact Nat.le_trans Nat.and_le_right (kindRights_le _)
  have h3 : g.rights.toNat ≠ 0 := fun h0 => h.rights (UInt64.toNat_inj.1 (by simpa using h0))
  simp only [Rights.wellFormed, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
  exact ⟨h3, by omega⟩

/-- The premises of the copy as a new last child of the source. -/
theorem isChild (h : Ready s creator child g) (hw : s.WellFormed) (hh : s.Holds)
    (ha : s.alive child) {st : EntryState} (hst : st = .usable ∨ st = .reservedCopy) :
    Child s child.slot.toNat g.slot.toNat (copyEntry s creator child g st) (copyRef s child g)
      (sourceRef s creator g) := by
  obtain ⟨-, hr, hlen, hbd, hP, hpath, hk, ho, hrt, hbg⟩ := child_facts hw h.source h.newPath
    (mask_ok (h.rights_wellFormed hw) (source_ok hw h.source).2.2.2.2.2.2.1) (Or.inl rfl)
  exact placeChild_child (c := copyCap s creator g st) hw hh ha (target_lt hw h.target) h.target
    (hst.imp_right Or.inl) hr hlen hbd hP hpath hk ho hrt hbg

/-- A grant that is ready stays so in a grown state in which its slot is as it
was, with the same references and the same copy. -/
theorem after (h : Ready s creator child g) (hr : s.RefsFresh) (hG : Grown s t)
    (hs : (t.entry? child.slot.toNat g.slot.toNat).map unlinked =
      (s.entry? child.slot.toNat g.slot.toNat).map unlinked) :
    Ready t creator child g ∧ sourceRef t creator g = sourceRef s creator g ∧
      copyRef t child g = copyRef s child g ∧
      unlinked (sourceOf t creator g) = unlinked (sourceOf s creator g) ∧
      ∀ prev, placed t child g.slot.toNat (copyCap t creator g .usable) prev =
        placed s child g.slot.toNat (copyCap s creator g .usable) prev := by
  obtain ⟨e', h1, h2⟩ := hG.resolve hr h.source
  obtain rfl : sourceOf t creator g = e' := (resolve_iff.1 h1).2.1
  obtain ⟨-, g2, -, g4, -, -, g7, g8, -, g10, -⟩ := unlinked_eq h2
  have hv := (unlinked_eq (view_unlinked hs)).2.1
  have hR : sourceRef t creator g = sourceRef s creator g := by unfold sourceRef; rw [g2]
  have hP : t.childPath (sourceRef t creator g) (sourceOf t creator g) =
      s.childPath (sourceRef s creator g) (sourceOf s creator g) := by
    unfold State.childPath; rw [hR, g10, hG.filter (h.path_fresh hr)]
  refine ⟨⟨h.rights, h1, by rw [hP]; exact h.depth,
    by rw [checkTarget_unlinked hs]; exact h.target⟩, hR,
    by unfold copyRef; rw [hv], h2, fun prev => ?_⟩
  unfold placed copyCap
  simp only [hv, g4, g7, g8, hP]

end Ready

/-- A new capability with GRANT is ready as the source of a grant of its rights
into a vacant slot, by the handle that its installation gives. -/
theorem ready_installed {s s' : State} {creator child : ObjectRef} {i : Nat} {c : Capability}
    {g : Grant} (h : Installed s s' creator i c) (hw : s.WellFormed) (hc : c.state = .usable)
    (hp : c.path = []) (hr : ∃ x, s.objects.resolve c.object (objectKind c.kind) = .ok x)
    (hs : g.source = Handle.make i (s.view creator i).generation.toNat) (h0 : g.rights ≠ 0)
    (hg : Rights.holds c.rights.toNat (GRANT ||| g.rights.toNat) = true)
    (ht : s'.checkTarget child g.slot.toNat = .ok ()) :
    Ready s' creator child g ∧
      sourceRef s' creator g = refAt creator i (s.view creator i).generation := by
  obtain ⟨h1, h2⟩ := h.source hw hc hp hr hg
  rw [← hs] at h1
  refine ⟨ready_of h0 h1 h2 ht, ?_⟩
  obtain ⟨h3, h4, -⟩ := resolve_iff.1 h1
  unfold sourceRef sourceOf
  rw [h4, ← h3]; rfl

/-! ## `give` in closed form -/

section Give

variable {s s' : State} {creator child : ObjectRef} {g : Grant}

/-- The tables after the placement of the copy of a grant. -/
private theorem copy_tables {st : EntryState} {sl : Slot} {q : QuotaRecord} {u : State}
    (hu : placedState s child g.slot.toNat (copyCap s creator g st) (sourceRef s creator g) sl q =
      u)
    (hP : s.live (sourceRef s creator g) = true) :
    u.tables = (childState s child.slot.toNat g.slot.toNat (copyEntry s creator child g st)
      (copyRef s child g) (sourceRef s creator g)).tables := by
  rw [← hu]
  simp only [placedState, addCount_tables, linked_eq hP]
  rfl

/-- No live ancestor of the copy of a grant is marked. -/
private theorem copy_unmarked (hw : s.WellFormed) (hr : s.RefsFresh) (hg : Ready s creator child g)
    (hG : Grown s s') {st : EntryState} :
    s'.markedAncestor (copyCap s creator g st).path = false := by
  have hP := hg.source_live hw
  obtain ⟨-, -, -, -, -, -, -, h8, -, -, h11⟩ := resolve_iff.1 hg.source
  obtain ⟨x, h1, -, -, -, h2⟩ := live_cell hP
  rw [hg.source_entry hw] at h2
  rw [hG.marked]
  · unfold State.markedAncestor at h11 ⊢
    rw [List.any_eq_false] at h11 ⊢
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · rw [h1, ← h2]; simp [h8 rfl]
    · exact h11 y (List.mem_filter.1 hy).1
  · intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact fresh_of_live hP
    · exact hg.path_fresh hr y (List.mem_filter.1 hy).1

/-- A grant that is ready succeeds when its charge does: the state is that of
the placement of a usable copy as the last child of the source. -/
theorem give_eq {sl : Slot} {q : QuotaRecord} (hw : s.WellFormed) (hh : s.Holds)
    (ha : s.alive child) (hg : Ready s creator child g)
    (hsl : s.objects.slot? .process child.slot.toNat = some sl)
    (hq : sl.record.charge .capabilitySlots 1 .ordinary = .ok q) :
    give s creator child g = .ok (placedState s child g.slot.toNat
      (copyCap s creator g .usable) (sourceRef s creator g) sl q) := by
  have hc := hg.isChild hw hh ha (st := .reservedCopy) (Or.inr rfl)
  have hc' := hg.isChild hw hh ha (st := .usable) (Or.inl rfl)
  obtain ⟨u, hu⟩ : ∃ u, placedState s child g.slot.toNat (copyCap s creator g .reservedCopy)
    (sourceRef s creator g) sl q = u := ⟨_, rfl⟩
  -- the reservation
  have hres : s.reserve creator g.source g.rights .copy child g.slot =
      .ok (u, copyRef s child g) := by
    have hp := place_run (i := g.slot.toNat) (c := copyCap s creator g .reservedCopy)
      (parent := sourceRef s creator g) hsl hq
    rw [hu] at hp
    unfold copyCap at hp
    unfold State.reserve
    simp only [hg.rights_wellFormed hw, Nat.not_le.2 (target_lt hw hg.target), hg.source,
      hg.target, Bool.not_true, Bool.false_eq_true, ite_false]
    change (s.newPath creator (Handle.slot g.source) (sourceOf s creator g) >>= fun x =>
      s.place child g.slot.toNat ⟨.reservedCopy, _, _, _, _, x.2⟩ x.1 >>= fun y =>
        pure (y.1, y.2)) = _
    rw [hg.newPath]
    change (s.place child g.slot.toNat _ _ >>= fun y => pure (y.1, y.2)) = _
    rw [hp]; rfl
  have hT := copy_tables hu hc.parent
  have hG : Grown s u := child_grown hc (by rw [← hu]; exact sameSlots_setRecord hsl q) hT
  have hent := (congrFun (congrFun (entry?_of_tables hT) _) _).trans (child_entry hc)
  -- its commit
  have hck : u.checkCommit (copyRef s child g) =
      .ok (copyEntry s creator child g .reservedCopy) := by
    have hd : u.deref? (copyRef s child g) = some (copyEntry s creator child g .reservedCopy) := by
      rw [deref?_eq, hc.fill.process, hc.fill.slot]; exact hent
    have hra : u.reservedAt (copyRef s child g) = true := by
      unfold State.reservedAt
      rw [hc.fill.notNone, hd]
      simp [copyEntry, placed, copyCap, Entry.reserved, copyRef, refAt]
    unfold State.checkCommit
    rw [hd]
    simp only [hra, copyEntry, placed, copy_unmarked hw hh.2.2.1 hg hG, Bool.not_true,
      Bool.false_eq_true, ite_false]
    rfl
  have hfin : u.setEntry child.slot.toNat g.slot.toNat (copyEntry s creator child g .usable) =
      placedState s child g.slot.toNat (copyCap s creator g .usable) (sourceRef s creator g)
        sl q := by
    refine state_ext (by rw [← hu]; rfl) (tables_ext ?_ fun a b => ?_) ?_
    · rw [← hu]; simp [placedState, linked, update_length]
    · rw [entry?_setEntry, hent, entry?_of_tables hT, entry?_of_tables (copy_tables rfl hc.parent)]
      by_cases hn : a = child.slot.toNat ∧ b = g.slot.toNat
      · rw [hn.1, hn.2, child_entry hc']; simp
      · rw [ite_eq_right fun h => hn ⟨h.1, h.2.1⟩, child_at hc hn, child_at hc' hn]
    · rw [← hu]
      exact (addCount_counts_congr linked_counts _ _).trans
        (addCount_counts_congr linked_counts _ _).symm
  obtain ⟨h', hcm⟩ : ∃ h', u.commit (copyRef s child g) = .ok (u.setEntry child.slot.toNat
      g.slot.toNat (copyEntry s creator child g .usable), h') := by
    unfold State.commit
    rw [hck, hc.fill.process, hc.fill.slot]
    exact ⟨_, rfl⟩
  rw [hfin] at hcm
  unfold Krepi.Spec.Creation.FirstCaps.give
  rw [hres]
  exact congrArg (fun y => y >>= fun x => (pure x.1 : Except CapabilityError State)) hcm

end Give

/-! ## The effect of a list of grants -/

/-- The state `s'` after the grants `gs` of `creator` to `child` from the state
`s`: one capability slot charged for each; in the slot of each grant its copy,
usable; every other entry as it was but for the three links that a new child
changes, and unchanged when it is neither a source nor the live last child of
one; and the copies of each entry after its children, in the order of the
list. -/
structure Given (s s' : State) (creator child : ObjectRef) (gs : List Grant) : Prop where
  wellFormed : s'.WellFormed
  holds : s'.Holds
  charged : Charged s s' child.slot.toNat gs.length
  counts : ∀ q j, (∀ g ∈ gs, ¬ ((sourceOf s creator g).kind.pool? = some q ∧
    j = (sourceOf s creator g).object.slot.toNat)) → s'.countAt q j = s.countAt q j
  filledIn : ∀ q, s'.filledIn q = s.filledIn q + if q = child.slot.toNat then gs.length else 0
  live : ∀ y, s'.live y = true ↔ s.live y = true ∨ y ∈ gs.map (copyRef s child)
  grown : Grown s s'
  copy : ∀ g ∈ gs, ∃ prev, (s'.entry? child.slot.toNat g.slot.toNat).map unlinked =
    some (placed s child g.slot.toNat (copyCap s creator g .usable) prev)
  other : ∀ q j, (∀ g ∈ gs, ¬ (q = child.slot.toNat ∧ j = g.slot.toNat)) →
    (s'.entry? q j).map unlinked = (s.entry? q j).map unlinked
  same : ∀ q j, (∀ g ∈ gs, ¬ (q = child.slot.toNat ∧ j = g.slot.toNat) ∧
      ¬ (q = (sourceRef s creator g).process.toNat ∧ j = (sourceRef s creator g).slot.toNat) ∧
      (s.live (sourceOf s creator g).lastChild = true →
        ¬ (q = (sourceOf s creator g).lastChild.process.toNat ∧
          j = (sourceOf s creator g).lastChild.slot.toNat))) → s'.entry? q j = s.entry? q j
  children : ∀ y, s.live y = true → s'.children y =
    s.children y ++ (gs.filter fun g => sourceRef s creator g == y).map (copyRef s child)
  last : ∀ y, s.live y = true → (s'.entryOf y).lastChild = (s.entryOf y).lastChild ∨
    ∃ g ∈ gs, (s'.entryOf y).lastChild = copyRef s child g

section Gives

variable {s s' t : State} {creator child : ObjectRef} {g : Grant} {gs : List Grant}

/-- The empty list of grants changes nothing, when the usage of the child is within
its limit. -/
private theorem given_nil (hw : s.WellFormed) (hh : s.Holds) (hf : Fits s child.slot.toNat 0) :
    Given s s creator child [] :=
  ⟨hw, hh, .refl hf, fun _ _ _ => rfl, fun _ => by simp, fun _ => by simp, .refl s, nofun,
    fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => by simp, fun _ _ => Or.inl rfl⟩

/-- A grant that is ready in the first state succeeds after others into other
slots, when its capability slot still fits. -/
private theorem given_step (hw : s.WellFormed) (hr : s.RefsFresh) (ha : s.alive child)
    (h : Given s t creator child gs) (hg : Ready s creator child g)
    (hne : ∀ x ∈ gs, x.slot ≠ g.slot) (hf : Fits t child.slot.toNat 1) :
    ∃ u, give t creator child g = .ok u ∧ Given s u creator child (gs ++ [g]) := by
  have hpos : ∀ x ∈ gs, ¬ (child.slot.toNat = child.slot.toNat ∧ g.slot.toNat = x.slot.toNat) :=
    fun x hx h' => hne x hx (UInt64.toNat_inj.1 h'.2.symm)
  obtain ⟨hgt, k1, k2, k3, k4⟩ := hg.after hr h.grown (h.other _ _ hpos)
  obtain ⟨sl, q, hsl, hq⟩ := hf.charge
  have hw1 := h.wellFormed
  have ha1 := h.grown.alive ha
  have hc := hgt.isChild hw1 h.holds ha1 (st := .usable) (Or.inl rfl)
  have hlt := target_lt hw1 hgt.target
  have hrb := mask_ok (hgt.rights_wellFormed hw1) (source_ok hw1 hgt.source).2.2.2.2.2.2.1
  obtain ⟨u, hu⟩ : ∃ u, placedState t child g.slot.toNat (copyCap t creator g .usable)
    (sourceRef t creator g) sl q = u := ⟨_, rfl⟩
  have hp := place_run (i := g.slot.toNat) (c := copyCap t creator g .usable)
    (parent := sourceRef t creator g) hsl hq
  rw [hu] at hp
  have hw2 := child_wellFormed hw1 ha1 hlt hgt.source hgt.newPath (Or.inl rfl) hrb (Or.inl rfl) hp
  have hh2 := child_holds hw1 h.holds ha1 hlt hgt.source hgt.target hgt.newPath (Or.inl rfl) hrb
    (Or.inl rfl) hp
  have hfi := place_filledIn hw1 h.holds.1 ha1 hlt hgt.target (Or.inl rfl) hp
  have hcn := place_counts hp
  have hT := copy_tables hu hc.parent
  have hch : Charged t u child.slot.toNat 1 := ⟨sl, q, hsl, hq, by rw [← hu]; rfl⟩
  refine ⟨u, (give_eq hw1 h.holds ha1 hgt hsl hq).trans (congrArg _ hu), ?_⟩
  rw [k1, k2] at hc hT
  have hG := child_grown hc hch.sameSlots hT
  have hent := (congrFun (congrFun (entry?_of_tables hT) _) _).trans (child_entry hc)
  obtain ⟨-, -, -, g4, -, -, g7, -⟩ := unlinked_eq k3
  have hmem : ∀ {C : Grant → Prop}, (∀ x ∈ gs ++ [g], C x) → (∀ x ∈ gs, C x) ∧ C g :=
    fun hC => ⟨fun x hx => hC x (by simp [hx]), hC g (by simp)⟩
  refine ⟨hw2, hh2, ?_, ?_, ?_, ?_, h.grown.trans hG, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.length_append]; exact h.charged.trans hch
  · intro q' j hn
    obtain ⟨n1, n2⟩ := hmem hn
    rw [← h.counts q' j n1]
    have h1 : u.countAt q' j = (t.addCount (copyCap t creator g .usable).object
        (copyCap t creator g .usable).kind).countAt q' j := by simp [State.countAt, hcn]
    rw [h1, countAt_addCount, ite_eq_right, Nat.add_zero]
    rintro ⟨-, h2, h3, -⟩
    exact n2 ⟨g4 ▸ h2, g7 ▸ h3⟩
  · intro q'
    rw [hfi, h.filledIn, List.length_append]
    split <;> simp
    omega
  · intro y; rw [live_of_tables hT, hc.live_iff y, h.live]; simp [or_assoc]
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨prev, h1⟩ := h.copy x hx
      refine ⟨prev, ?_⟩
      rw [entry?_of_tables hT, child_other hc fun h' => hpos x hx ⟨rfl, h'.2.symm⟩, h1]
    · rw [List.mem_singleton.1 hx, hent]
      exact ⟨_, congrArg some (k4 _)⟩
  · intro q' j hn
    obtain ⟨n1, n2⟩ := hmem hn
    rw [entry?_of_tables hT, child_other hc n2, h.other q' j n1]
  · intro q' j hn
    obtain ⟨n1, n2, n3, n4⟩ := hmem hn
    rw [entry?_of_tables hT, child_at hc n2, ite_eq_right n3, ite_eq_right, h.same q' j n1]
    rintro ⟨h1, h2⟩
    -- the last child of the source is that of before or an earlier copy
    have hlv := hg.source_live hw
    rcases hc.lastOf_cases with h3 | ⟨-, h3⟩
    · rw [h3, not_live_none] at h1; cases h1
    rw [h3] at h1 h2
    rcases h.last _ hlv with h4 | ⟨x, hx, h4⟩
    · rw [h4, hg.source_entry hw] at h1 h2
      rw [(h.grown.fresh _ (refsFresh_of_live hr hlv _
        (by rw [hg.source_entry hw]; simp [Entry.refs]))).2] at h1
      exact n4 h1 h2
    · obtain ⟨prev, h5⟩ := h.copy x hx
      obtain ⟨e, h6, -⟩ := Option.map_eq_some_iff.1 h5
      rw [h4] at h2
      exact (n1 x hx).1 ⟨h2.1, h2.2.trans
        (toNat_ofNat16 (Nat.lt_of_lt_of_le (entry?_lt hw1 h6).2 (slots_le hw1)))⟩
  · intro y hy
    rw [children_of_tables hT, hc.children_eq (h.grown.live hy), h.children y hy,
      List.filter_append, List.map_append, List.append_assoc]
    by_cases hy' : y = sourceRef s creator g
    · subst hy'; simp
    · simp [hy', Ne.symm hy']
  · intro y hy
    rw [entryOf_of_tables hT]
    by_cases hy' : y = sourceRef s creator g
    · rw [hy']; exact Or.inr ⟨g, by simp, hc.lastChild_P⟩
    · rw [hc.lastChild_eq (h.grown.live hy) hy']
      exact (h.last y hy).imp_right fun ⟨x, hx, h1⟩ => ⟨x, by simp [hx], h1⟩

/-- A grant that is ready and whose capability slot fits succeeds. -/
theorem give_run (hw : s.WellFormed) (hh : s.Holds) (ha : s.alive child)
    (hg : Ready s creator child g) (hf : Fits s child.slot.toNat 1) :
    ∃ s', give s creator child g = .ok s' ∧ Given s s' creator child [g] :=
  given_step hw hh.2.2.1 ha (given_nil hw hh (hf.mono (Nat.zero_le 1))) hg nofun hf

/-- A list of grants that are all ready in the first state succeeds after
others, when every slot is another one and the capability slots fit. -/
private theorem gives_from {hs : List Grant} (hw : s.WellFormed) (hr : s.RefsFresh)
    (ha : s.alive child) (h : Given s t creator child gs)
    (hg : ∀ g ∈ hs, Ready s creator child g)
    (hd : ((gs ++ hs).map (·.slot)).Nodup) (hf : Fits s child.slot.toNat (gs ++ hs).length) :
    ∃ u, hs.foldlM (fun s g => give s creator child g) t = .ok u ∧
      Given s u creator child (gs ++ hs) := by
  induction hs generalizing t gs with
  | nil => exact ⟨t, rfl, by simpa using h⟩
  | cons g hs ih =>
    have hne : ∀ x ∈ gs, x.slot ≠ g.slot := by
      rw [List.map_append, List.nodup_append] at hd
      exact fun x hx => hd.2.2 _ (List.mem_map_of_mem hx) _ (by simp)
    have hf1 := h.charged.fits (by rw [← List.length_append]; exact hf)
    obtain ⟨u, h1, h2⟩ := given_step hw hr ha h (hg g List.mem_cons_self) hne
      (hf1.mono (by simp))
    rw [List.append_cons] at hd hf ⊢
    obtain ⟨u', h3, h4⟩ := ih h2 (fun x hx => hg x (List.mem_cons_of_mem _ hx)) hd hf
    exact ⟨u', by rw [List.foldlM_cons, h1]; exact h3, h4⟩

/-- A list of grants that are all ready in the first state, with different
slots, whose capability slots fit the limit of the child, succeeds. -/
theorem gives_run (hw : s.WellFormed) (hh : s.Holds) (ha : s.alive child)
    (hg : ∀ g ∈ gs, Ready s creator child g) (hd : (gs.map (·.slot)).Nodup)
    (hf : Fits s child.slot.toNat gs.length) :
    ∃ s', gs.foldlM (fun s g => give s creator child g) s = .ok s' ∧
      Given s s' creator child gs :=
  gives_from hw hh.2.2.1 ha (given_nil hw hh (hf.mono (Nat.zero_le _))) hg hd hf

/-! ## What a success gives -/

/-- A grant that succeeds was ready, its capability slot fitted the limit of
the child, and it has the effect of a grant. -/
theorem give_ok (hw : s.WellFormed) (hh : s.Holds) (ha : s.alive child)
    (h : give s creator child g = .ok s') :
    Ready s creator child g ∧ Fits s child.slot.toNat 1 ∧ Given s s' creator child [g] := by
  have h0 := h
  unfold Krepi.Spec.Creation.FirstCaps.give at h
  obtain ⟨⟨s1, r⟩, h1, -⟩ := cap_bind_ok.1 h
  obtain ⟨hwf, -, si, se, src, path, s2, hs, ht, hn, hp, -⟩ := reserve_ok h1
  have hr0 : g.rights ≠ 0 := by
    intro h'; rw [h'] at hwf; cases hwf
  have hg := ready_of hr0 hs hn ht
  have hf : Fits s child.slot.toNat 1 := Charged.toFits (n := 1) (place_objects hp) (by omega)
  obtain ⟨s'', h2, h3⟩ := give_run hw hh ha hg hf
  rw [h0] at h2; cases h2
  exact ⟨hg, hf, h3⟩

/-- A list of grants that succeeds, for a child whose usage is within its limit,
keeps the invariants, fills as many entries of the table of the child and charges
as many capability slots, and the state after it is grown (`Grown`). -/
theorem gives_keeps (hw : s.WellFormed) (hh : s.Holds) (ha : s.alive child)
    (hf : Fits s child.slot.toNat 0)
    (h : gs.foldlM (fun s g => give s creator child g) s = .ok s') :
    s'.WellFormed ∧ s'.Holds ∧ Charged s s' child.slot.toNat gs.length ∧ Grown s s' ∧
      ∀ q, s'.filledIn q = s.filledIn q + if q = child.slot.toNat then gs.length else 0 := by
  induction gs generalizing s with
  | nil =>
    rw [List.foldlM_nil, cap_pure_ok] at h
    subst h
    exact ⟨hw, hh, .refl hf, .refl s, by simp⟩
  | cons g gs ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨t, h1, h2⟩ := cap_bind_ok.1 h
    obtain ⟨-, hf1, hG⟩ := give_ok hw hh ha h1
    obtain ⟨k1, k2, k3, k4, k5⟩ := ih hG.wellFormed hG.holds (hG.grown.alive ha)
      (hG.charged.fits hf1) h2
    refine ⟨k1, k2, ?_, hG.grown.trans k4, fun q => ?_⟩
    · rw [List.length_cons, Nat.add_comm]; exact hG.charged.trans k3
    · rw [k5, hG.filledIn]
      split <;> simp
      omega

/-! ## The copies in the state after -/

/-- After the grants, the slot of each holds a usable copy of the entry of its
source, with the rights of the grant and, as its path, the source and the live
references of the path of the source. -/
theorem Given.copied (h : Given s s' creator child gs) (hw : s.WellFormed) (hr : s.RefsFresh)
    (hg : ∀ g ∈ gs, Ready s creator child g) (hgs : g ∈ gs) :
    ∃ e e₀, s'.entry? child.slot.toNat g.slot.toNat = some e ∧
      s'.entry? creator.slot.toNat (Handle.slot g.source) = some e₀ ∧
      e₀.epoch = creator.generation ∧ e₀.state = .usable ∧ e.state = .usable ∧
      e.generation = (s.view child g.slot.toNat).generation ∧ e.epoch = child.generation ∧
      e.rights.toNat = g.rights.toNat ∧ e.revocation = .clear ∧ e.moving = .none ∧
      e.kind = e₀.kind ∧ e.object = e₀.object ∧ e.badge = e₀.badge ∧
      e.path = refAt creator (Handle.slot g.source) e₀.generation ::
        e₀.path.filter s'.live := by
  obtain ⟨prev, h0⟩ := h.copy g hgs
  obtain ⟨e, he, hu⟩ := Option.map_eq_some_iff.1 h0
  have hR := hg g hgs
  obtain ⟨-, -, h0, hep, hus, -⟩ := resolveHandle_ok hR.source
  obtain ⟨e₀, h1, h2⟩ := h.grown.entry _ _ _ h0 (by unfold Entry.filled; rw [hus])
  obtain ⟨g1, g2, g3, g4, -, -, g7, g8, -, g10, -⟩ := unlinked_eq h2
  have hu' : unlinked e = unlinked (placed s child g.slot.toNat (copyCap s creator g .usable)
      prev) := hu
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, -⟩ := unlinked_eq hu'
  refine ⟨e, e₀, he, h1, g3.trans hep, g1.trans hus, k1, k2, k3, ?_, k6, k9, k4.trans g4.symm,
    k7.trans g7.symm, k8.trans g8.symm, ?_⟩
  · rw [k5]; exact rights_toNat (hR.rights_kind hw)
  · rw [k10, g2, g10, h.grown.filter (hR.path_fresh hr)]; rfl

end Gives

end Krepi.Proofs.Creation.GiveLemmas
