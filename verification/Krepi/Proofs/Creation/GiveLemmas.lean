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

/-! ## Entries by their slots -/

/-- The entries after the update of the entry of a reference. -/
theorem entry?_update (t : State) (r : EntryRef) (f : Entry → Entry) (q j : Nat) :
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
    · rw [ite_eq_right_iff.2 fun h' => absurd ⟨h'.1, h'.2.1⟩ h,
        ite_eq_right_iff.2 fun h' => absurd h'.2 h]

/-- Two states with as many tables and the same entries have the same tables. -/
theorem tables_ext {u v : State} (hl : u.tables.length = v.tables.length)
    (h : ∀ q j, u.entry? q j = v.entry? q j) : u.tables = v.tables := by
  refine List.ext_getElem hl fun p h1 h2 => List.ext_getElem? fun i => ?_
  have := h p i
  simpa [entry?_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2] using this

private theorem ite_off {α : Type} {A B C : Prop} [Decidable (A ∧ B ∧ C)] {x y : α}
    (h : ¬ (A ∧ B)) : (if A ∧ B ∧ C then x else y) = y :=
  ite_eq_right_iff.2 fun h' => absurd ⟨h'.1, h'.2.1⟩ h

private theorem setEntry_congr {u v : State} (h : u.tables = v.tables) (p i : Nat) (e : Entry) :
    (u.setEntry p i e).tables = (v.setEntry p i e).tables := by
  simp [State.setEntry, h]

private theorem setEntry_twice (t : State) (p i : Nat) (x y : Entry) :
    ((t.setEntry p i x).setEntry p i y).tables = (t.setEntry p i y).tables := by
  refine tables_ext (by simp) fun q j => ?_
  simp only [entry?_setEntry]
  by_cases h : q = p ∧ j = i
  · obtain ⟨rfl, rfl⟩ := h
    cases t.entry? q j <;> simp
  · rw [ite_off h, ite_off h, ite_off h]

private theorem setEntry_comm (t : State) {a b p i : Nat} (x y : Entry) (hn : ¬ (a = p ∧ b = i)) :
    ((t.setEntry a b x).setEntry p i y).tables = ((t.setEntry p i y).setEntry a b x).tables := by
  refine tables_ext (by simp) fun q j => ?_
  have h1 : (t.setEntry a b x).entry? p i = t.entry? p i :=
    entry?_setEntry_ne t x (by omega)
  have h2 : (t.setEntry p i y).entry? a b = t.entry? a b :=
    entry?_setEntry_ne t y (by omega)
  rw [entry?_setEntry (t.setEntry a b x), entry?_setEntry (t.setEntry p i y), h1, h2,
    entry?_setEntry, entry?_setEntry]
  by_cases h3 : q = p ∧ j = i
  · obtain ⟨rfl, rfl⟩ := h3
    have h4 : ¬ (q = a ∧ j = b) := fun h => hn ⟨h.1.symm, h.2.symm⟩
    rw [ite_off h4, ite_off h4]
  · rw [ite_off h3, ite_off h3]

/-- The write of a slot and the update of an entry of another one commute. -/
private theorem setEntry_update (t : State) {r : EntryRef} (f : Entry → Entry) {p i : Nat}
    (e : Entry) (h : r = .none ∨ ¬ (r.process.toNat = p ∧ r.slot.toNat = i)) :
    ((t.update r f).setEntry p i e).tables = ((t.setEntry p i e).update r f).tables := by
  rcases h with rfl | h
  · rw [update_of_not_live _ (not_live_none _), update_of_not_live _ (not_live_none _)]
  · have hd : (t.setEntry p i e).deref? r = t.deref? r :=
      entry?_setEntry_ne t e (by omega)
    have hl : (t.setEntry p i e).live r = t.live r := by unfold State.live; rw [hd]
    cases hv : t.live r
    · rw [update_of_not_live f hv, update_of_not_live f (hl.trans hv)]
    · obtain ⟨x, h1, h2⟩ := update_of_live f hv
      obtain ⟨x', h3, h4⟩ := update_of_live f (hl.trans hv)
      rw [hd, h1] at h3; cases h3
      rw [h2, h4]
      exact setEntry_comm t _ _ h

/-! ## The state after a new last child -/

section Child

variable {s s' : State} {p i : Nat} {e : Entry} {R P : EntryRef}

/-- The new entry of a new last child. -/
theorem child_entry (hc : Child s p i e R P) : (childState s p i e R P).entry? p i = some e := by
  obtain ⟨e', hd, -, -, -, he⟩ := live_cell hc.live_R
  rw [hc.entryOf_R] at he
  rw [deref?_eq, hc.fill.process, hc.fill.slot] at hd
  rw [hd, he]

/-- A new last child changes no other entry but its links. -/
theorem child_other (hc : Child s p i e R P) {q j : Nat} (hn : ¬ (q = p ∧ j = i)) :
    ((childState s p i e R P).entry? q j).map unlinked = (s.entry? q j).map unlinked := by
  have h : ∀ (t : State) (r : EntryRef) (f : Entry → Entry), (∀ x, unlinked (f x) = unlinked x) →
      ((t.update r f).entry? q j).map unlinked = (t.entry? q j).map unlinked := by
    intro t r f hf
    rw [entry?_update]
    split
    · cases t.entry? q j <;> simp [hf]
    · rfl
  unfold childState
  rw [h _ _ (linkParent R _) fun _ => rfl, h _ _ (linkPrev R) fun _ => rfl, hc.fill.entry?,
    ite_eq_right_iff.2 fun h' => absurd h' hn]

/-- A new last child changes only the parent and its live last child. -/
theorem child_same (hc : Child s p i e R P) {q j : Nat} (hn : ¬ (q = p ∧ j = i))
    (hP : ¬ (q = P.process.toNat ∧ j = P.slot.toNat))
    (hL : s.live (s.entryOf P).lastChild = true → ¬ (q = (s.entryOf P).lastChild.process.toNat ∧
      j = (s.entryOf P).lastChild.slot.toNat)) :
    (childState s p i e R P).entry? q j = s.entry? q j := by
  unfold childState
  rw [entry?_update, ite_eq_right_iff.2 fun h' => absurd h'.2 hP, entry?_update,
    ite_eq_right_iff.2, hc.fill.entry?, ite_eq_right_iff.2 fun h' => absurd h' hn]
  rintro ⟨h1, h2⟩
  rcases hc.lastOf_cases with h | ⟨h, h'⟩
  · rw [h, not_live_none] at h1; cases h1
  · rw [h'] at h h2; exact absurd h2 (hL h)

/-- A state with the tables after a new last child is grown. -/
theorem child_grown (hc : Child s p i e R P) (hS : SameSlots s.objects s'.objects)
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
    cases h1 : s'.entry? q j with
    | none => rw [h1] at h; cases h
    | some x' =>
      rw [h1] at h
      simp only [Option.map_some, Option.some.injEq] at h
      exact ⟨x', rfl, h⟩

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

theorem newPath (h : Ready s creator child g) :
    s.newPath creator (Handle.slot g.source) (sourceOf s creator g) =
      .ok (sourceRef s creator g, s.childPath (sourceRef s creator g) (sourceOf s creator g)) := by
  unfold State.newPath
  exact ite_eq_right_iff.2 fun h' => absurd h.depth (Nat.not_le.2 h')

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

theorem source_entry (h : Ready s creator child g) (hw : s.WellFormed) :
    s.entryOf (sourceRef s creator g) = sourceOf s creator g :=
  (source_ok hw h.source).2.2.1

/-- The rights of the grant are within those of the kind of the source. -/
theorem rights_kind (h : Ready s creator child g) (hw : s.WellFormed) :
    Rights.holds (kindRights (sourceOf s creator g).kind) g.rights.toNat = true := by
  obtain ⟨-, -, -, hu, hsh, -, hg, -⟩ := source_ok hw h.source
  exact holds_trans (shaped_filled hsh (by unfold Entry.filled; rw [hu])).2.1 (holds_lor hg)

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
    Child s child.slot.toNat g.slot.toNat
      (placed s child g.slot.toNat (copyCap s creator g st) (lastOf s (sourceRef s creator g)))
      (copyRef s child g) (sourceRef s creator g) := by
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
      ∀ st prev, placed t child g.slot.toNat (copyCap t creator g st) prev =
        placed s child g.slot.toNat (copyCap s creator g st) prev := by
  obtain ⟨e', h1, h2⟩ := hG.resolve hr h.source
  obtain rfl : e' = sourceOf t creator g := (resolve_iff.1 h1).2.1
  obtain ⟨-, g2, -, g4, -, -, g7, g8, -, g10, -⟩ := unlinked_eq h2
  have hv := (unlinked_eq (view_unlinked hs)).2.1
  have hR : sourceRef t creator g = sourceRef s creator g := by unfold sourceRef; rw [g2]
  have hP : t.childPath (sourceRef t creator g) (sourceOf t creator g) =
      s.childPath (sourceRef s creator g) (sourceOf s creator g) := by
    unfold State.childPath; rw [hR, g10, hG.filter (h.path_fresh hr)]
  refine ⟨⟨h.rights, h1, by rw [hP]; exact h.depth,
    by rw [checkTarget_unlinked hs]; exact h.target⟩, hR,
    by unfold copyRef; rw [hv], h2, fun st prev => ?_⟩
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
  rw [← h3, ← h4]; rfl

/-! ## `give` in closed form -/

section Give

variable {s s' : State} {creator child : ObjectRef} {g : Grant}

private theorem placedState_tables {proc : ObjectRef} {i : Nat} {c : Capability} {P : EntryRef}
    {sl : Slot} {q : QuotaRecord} :
    (placedState s proc i c P sl q).tables = (linked s proc i c P).tables := by
  simp [placedState]

/-- The placement of a reservation and its change to usable are the placement
of the usable entry. -/
private theorem placedState_usable {proc : ObjectRef} {i : Nat} {c : Capability} {P : EntryRef}
    {sl : Slot} {q : QuotaRecord} (hP : ¬ (P.process.toNat = proc.slot.toNat ∧ P.slot.toNat = i))
    (hL : prevOf s P = .none ∨
      ¬ ((prevOf s P).process.toNat = proc.slot.toNat ∧ (prevOf s P).slot.toNat = i)) :
    (placedState s proc i c P sl q).setEntry proc.slot.toNat i
        (placed s proc i { c with state := .usable } (prevOf s P)) =
      placedState s proc i { c with state := .usable } P sl q := by
  refine state_ext rfl ?_ ?_
  · rw [setEntry_congr placedState_tables, placedState_tables]
    unfold linked
    rw [setEntry_update _ _ _ (Or.inr hP)]
    refine update_tables_congr ?_ _ _
    rw [setEntry_update _ _ _ hL]
    exact update_tables_congr (setEntry_twice _ _ _ _ _) _ _
  · rw [setEntry_counts]
    exact (addCount_counts_congr linked_counts _ _).trans
      (addCount_counts_congr linked_counts _ _).symm

/-- A grant that is ready succeeds when its charge does: the state is that of
the placement of a usable copy as the last child of the source. -/
theorem give_eq {sl : Slot} {q : QuotaRecord} (hw : s.WellFormed) (hh : s.Holds)
    (ha : s.alive child) (hg : Ready s creator child g)
    (hsl : s.objects.slot? .process child.slot.toNat = some sl)
    (hq : sl.record.charge .capabilitySlots 1 .ordinary = .ok q) :
    give s creator child g = .ok (placedState s child g.slot.toNat
      (copyCap s creator g .usable) (sourceRef s creator g) sl q) := by
  have hc := hg.isChild hw hh ha (st := .reservedCopy) (Or.inr rfl)
  have hP := hc.parent
  have hloc : ∀ y : EntryRef, s.live y = true →
      ¬ (y.process.toNat = child.slot.toNat ∧ y.slot.toNat = g.slot.toNat) := fun y hy hn => by
    rw [hc.fill.not_live_X hn] at hy; cases hy
  -- the reservation
  have hres : s.reserve creator g.source g.rights .copy child g.slot =
      .ok (placedState s child g.slot.toNat (copyCap s creator g .reservedCopy)
        (sourceRef s creator g) sl q, copyRef s child g) := by
    have hp := place_run (i := g.slot.toNat) (c := copyCap s creator g .reservedCopy)
      (parent := sourceRef s creator g) hsl hq
    unfold copyCap at hp ⊢
    unfold State.reserve
    simp only [hg.rights_wellFormed hw, Nat.not_le.2 (target_lt hw hg.target), hg.source,
      hg.target, Bool.not_true, Bool.false_eq_true, ite_false]
    change (s.newPath creator (Handle.slot g.source) (sourceOf s creator g) >>= fun x =>
      s.place child g.slot.toNat ⟨.reservedCopy, _, _, _, _, x.2⟩ x.1 >>= fun y =>
        pure (y.1, y.2)) = _
    rw [hg.newPath]
    change (s.place child g.slot.toNat _ _ >>= fun y => pure (y.1, y.2)) = _
    rw [hp]; rfl
  generalize hu : placedState s child g.slot.toNat (copyCap s creator g .reservedCopy)
    (sourceRef s creator g) sl q = u at hres
  have hT : u.tables = (childState s child.slot.toNat g.slot.toNat (placed s child g.slot.toNat
      (copyCap s creator g .reservedCopy) (lastOf s (sourceRef s creator g))) (copyRef s child g)
      (sourceRef s creator g)).tables := by
    rw [← hu, placedState_tables, linked_eq hP]; rfl
  have hG : Grown s u := child_grown hc (by rw [← hu]; exact sameSlots_setRecord hsl q) hT
  -- its commit
  have hd : u.deref? (copyRef s child g) = some (placed s child g.slot.toNat
      (copyCap s creator g .reservedCopy) (lastOf s (sourceRef s creator g))) := by
    rw [deref?_of_tables hT, deref?_eq, hc.fill.process, hc.fill.slot]; exact child_entry hc
  have hck : u.checkCommit (copyRef s child g) = .ok (placed s child g.slot.toNat
      (copyCap s creator g .reservedCopy) (lastOf s (sourceRef s creator g))) := by
    have hra : u.reservedAt (copyRef s child g) = true := by
      unfold State.reservedAt
      rw [hc.fill.notNone, hd]
      simp [placed, copyCap, Entry.reserved, copyRef, refAt]
    have hma : u.markedAncestor (copyCap s creator g .reservedCopy).path = false := by
      have hfr := hg.path_fresh hh.2.2.1
      obtain ⟨-, -, -, -, -, -, -, -, h9, h10, -⟩ := resolve_iff.1 hg.source
      have hcl : (sourceOf s creator g).revocation = .clear := by
        cases hv : (sourceOf s creator g).revocation
        · rfl
        · cases h9 hv
      rw [hG.marked]
      · unfold State.markedAncestor at h10 ⊢
        rw [List.any_eq_false] at h10 ⊢
        intro x hx
        simp only [copyCap, State.childPath, List.mem_cons, List.mem_filter] at hx
        rcases hx with rfl | hx
        · obtain ⟨x, h1, -, -, -, h2⟩ := live_cell hP
          rw [hg.source_entry hw] at h2
          rw [h1, ← h2]; simp [hcl]
        · exact h10 x hx.1
      · intro x hx
        simp only [copyCap, State.childPath, List.mem_cons, List.mem_filter] at hx
        rcases hx with rfl | hx
        · exact fresh_of_live hP
        · exact hfr x hx.1
    unfold State.checkCommit
    rw [hd]
    have hst : ((copyCap s creator g .reservedCopy).state == EntryState.reservedMove) = false := rfl
    simp only [placed, hra, hma, hst, Bool.false_and, Bool.not_true, Bool.false_eq_true, ite_false]
  have hcm : u.commit (copyRef s child g) = .ok (u.setEntry child.slot.toNat g.slot.toNat
      (placed s child g.slot.toNat (copyCap s creator g .usable)
        (lastOf s (sourceRef s creator g))),
      Handle.make (copyRef s child g).slot.toNat (copyRef s child g).generation.toNat) := by
    unfold State.commit
    rw [hck, hc.fill.process, hc.fill.slot]
    rfl
  have hfin : u.setEntry child.slot.toNat g.slot.toNat (placed s child g.slot.toNat
      (copyCap s creator g .usable) (lastOf s (sourceRef s creator g))) =
      placedState s child g.slot.toNat (copyCap s creator g .usable)
        (sourceRef s creator g) sl q := by
    rw [← hu, ← prevOf_live hP]
    refine placedState_usable (c := copyCap s creator g .reservedCopy) (hloc _ hP) ?_
    rw [prevOf_live hP]
    exact hc.lastOf_cases.imp_right fun h => hloc _ h.1
  unfold Krepi.Spec.Creation.FirstCaps.give
  rw [hres]
  change (u.commit (copyRef s child g) >>= fun x => pure x.1) = _
  rw [hcm, hfin]; rfl

end Give

/-! ## The effect of a list of grants -/

/-- The state `s'` after the grants `gs` of `creator` to `child` from the state
`s`: one capability slot charged for each; in the slot of each grant its copy,
usable and without children; every other entry as it was but for the three
links that a new child changes, and unchanged when it is neither a source nor
the live last child of one; and the copies of each entry after its children,
in the order of the list. -/
structure Given (s s' : State) (creator child : ObjectRef) (gs : List Grant) : Prop where
  wellFormed : s'.WellFormed
  holds : s'.Holds
  charged : Charged s s' child.slot.toNat gs.length
  counts : ∀ q j, (∀ g ∈ gs, ¬ ((sourceOf s creator g).kind.pool? = some q ∧
    j = (sourceOf s creator g).object.slot.toNat)) → s'.countAt q j = s.countAt q j
  filledIn : ∀ q, s'.filledIn q = s.filledIn q + if q = child.slot.toNat then gs.length else 0
  live : ∀ y, s'.live y = true ↔ s.live y = true ∨ y ∈ gs.map (copyRef s child)
  new : ∀ g ∈ gs, s.live (copyRef s child g) = false
  grown : Grown s s'
  copy : ∀ g ∈ gs, ∃ e, s'.entry? child.slot.toNat g.slot.toNat = some e ∧
    unlinked e = placed s child g.slot.toNat (copyCap s creator g .usable) e.previous
  other : ∀ q j, (∀ g ∈ gs, ¬ (q = child.slot.toNat ∧ j = g.slot.toNat)) →
    (s'.entry? q j).map unlinked = (s.entry? q j).map unlinked
  same : ∀ q j, (∀ g ∈ gs, ¬ (q = child.slot.toNat ∧ j = g.slot.toNat) ∧
      ¬ (q = (sourceRef s creator g).process.toNat ∧ j = (sourceRef s creator g).slot.toNat) ∧
      (s.live (sourceOf s creator g).lastChild = true →
        ¬ (q = (sourceOf s creator g).lastChild.process.toNat ∧
          j = (sourceOf s creator g).lastChild.slot.toNat))) → s'.entry? q j = s.entry? q j
  children : ∀ y, s.live y = true → s'.children y =
    s.children y ++ (gs.filter fun g => sourceRef s creator g == y).map (copyRef s child)
  leaves : ∀ g ∈ gs, s'.children (copyRef s child g) = []
  last : ∀ y, s.live y = true → (s'.entryOf y).lastChild = (s.entryOf y).lastChild ∨
    ∃ g ∈ gs, (s'.entryOf y).lastChild = copyRef s child g

section Gives

variable {s s' t u : State} {creator child : ObjectRef} {g : Grant} {gs : List Grant}

/-- No grant changes nothing. -/
theorem given_nil (hw : s.WellFormed) (hh : s.Holds) (hf : Fits s child.slot.toNat 0) :
    Given s s creator child [] :=
  ⟨hw, hh, .refl hf, fun _ _ _ => rfl, fun _ => by simp, fun _ => by simp, nofun, .refl s, nofun,
    fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => by simp, nofun,
    fun _ _ => Or.inl rfl⟩

/-- A grant that is ready and whose capability slot fits succeeds; the previous
sibling of its copy is the live last child that the source had. -/
theorem give_run (hw : s.WellFormed) (hh : s.Holds) (ha : s.alive child)
    (hg : Ready s creator child g) (hf : Fits s child.slot.toNat 1) :
    ∃ s', give s creator child g = .ok s' ∧ Given s s' creator child [g] ∧
      s'.entry? child.slot.toNat g.slot.toNat = some (placed s child g.slot.toNat
        (copyCap s creator g .usable) (lastOf s (sourceRef s creator g))) := by
  obtain ⟨sl, q, hsl, hq⟩ := hf.charge
  refine ⟨_, give_eq hw hh ha hg hsl hq, ?_⟩
  have hc := hg.isChild hw hh ha (st := .usable) (Or.inl rfl)
  have hi := target_lt hw hg.target
  have hp := place_run (i := g.slot.toNat) (c := copyCap s creator g .usable)
    (parent := sourceRef s creator g) hsl hq
  have hrb := mask_ok (hg.rights_wellFormed hw) (source_ok hw hg.source).2.2.2.2.2.2.1
  have hw' := child_wellFormed hw ha hi hg.source hg.newPath (Or.inl rfl) hrb (Or.inl rfl) hp
  have hh' := child_holds hw hh ha hi hg.source hg.target hg.newPath (Or.inl rfl) hrb
    (Or.inl rfl) hp
  have hfi := place_filledIn hw hh.1 ha hi hg.target (Or.inl rfl) hp
  have hcn := place_counts hp
  have hT := (place_after hp).2.1
  rw [linked_eq hc.parent] at hT
  change _ = (childState s _ _ _ (copyRef s child g) _).tables at hT
  have hch : Charged s (placedState s child g.slot.toNat (copyCap s creator g .usable)
      (sourceRef s creator g) sl q) child.slot.toNat 1 := ⟨sl, q, hsl, hq, rfl⟩
  generalize placedState s child g.slot.toNat (copyCap s creator g .usable)
    (sourceRef s creator g) sl q = u at hw' hh' hfi hcn hT hch ⊢
  have hG := child_grown hc hch.sameSlots hT
  have hent := (congrFun (congrFun (entry?_of_tables hT) _) _).trans (child_entry hc)
  refine ⟨⟨hw', hh', hch, ?_, hfi, ?_, ?_, hG, ?_, ?_, ?_, ?_, ?_, ?_⟩, hent⟩
  · intro q' j hn
    have hn := hn g List.mem_cons_self
    have h1 : u.countAt q' j = (s.addCount (copyCap s creator g .usable).object
        (copyCap s creator g .usable).kind).countAt q' j := by simp [State.countAt, hcn]
    rw [h1, countAt_addCount, ite_eq_right_iff.2 fun h' => absurd ⟨h'.2.1, h'.2.2.1⟩ hn,
      Nat.add_zero]
  · intro y; rw [live_of_tables hT, hc.live_iff y]; simp
  · intro g' hg'; rw [List.mem_singleton.1 hg']; exact hc.fill.not_live_R
  · intro g' hg'; rw [List.mem_singleton.1 hg']
    exact ⟨_, hent, rfl⟩
  · intro q' j hn
    rw [entry?_of_tables hT]; exact child_other hc (hn g List.mem_cons_self)
  · intro q' j hn
    obtain ⟨h1, h2, h3⟩ := hn g List.mem_cons_self
    rw [entry?_of_tables hT]
    exact child_same hc h1 h2 (by rw [hg.source_entry hw]; exact h3)
  · intro y hy
    rw [children_of_tables hT, hc.children_eq hy]
    by_cases h : y = sourceRef s creator g
    · subst h; simp
    · have h' : ¬ sourceRef s creator g = y := fun h' => h h'.symm
      simp [h, h']
  · intro g' hg'; rw [List.mem_singleton.1 hg', children_of_tables hT]
    unfold State.children
    rw [hc.entryOf_R]
    exact chainFrom_of_not_live (not_live_none _) _
  · intro y hy
    rw [entryOf_of_tables hT]
    by_cases h : y = sourceRef s creator g
    · rw [h]; exact Or.inr ⟨g, List.mem_cons_self, hc.lastChild_P⟩
    · exact Or.inl (hc.lastChild_eq hy h)

/-- A grant and then a list of grants, all ready in the first state with
different slots, are the list with the grant first. -/
theorem given_cons (hw : s.WellFormed) (hr : s.RefsFresh)
    (hg : ∀ g' ∈ g :: gs, Ready s creator child g') (hd : ∀ g' ∈ gs, g'.slot ≠ g.slot)
    (h1 : Given s t creator child [g]) (h2 : Given t u creator child gs) :
    Given s u creator child (g :: gs) := by
  have hs : ∀ g' ∈ gs, _ := fun g' hg' =>
    (hg g' (List.mem_cons_of_mem _ hg')).after hr h1.grown (h1.other _ _ fun x hx h' =>
      hd g' hg' (by rw [List.mem_singleton.1 hx] at h'; exact UInt64.toNat_inj.1 h'.2))
  have hmap : gs.map (copyRef t child) = gs.map (copyRef s child) :=
    List.map_congr_left fun g' hg' => (hs g' hg').2.2.1
  have hrdy := hg g List.mem_cons_self
  have hcs : t.live (copyRef s child g) = true := (h1.live _).2 (Or.inr (by simp))
  refine ⟨h2.wellFormed, h2.holds, ?_, ?_, ?_, ?_, ?_, h1.grown.trans h2.grown, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · have := h1.charged.trans h2.charged
    rw [List.length_cons, Nat.add_comm]; exact this
  · intro q j hn
    rw [h2.counts q j ?_, h1.counts q j ?_]
    · intro x hx; rw [List.mem_singleton.1 hx]; exact hn g List.mem_cons_self
    · intro x hx
      obtain ⟨-, -, -, g4, -, -, g7, -⟩ := unlinked_eq (hs x hx).2.2.2.1
      rw [g4, g7]; exact hn x (List.mem_cons_of_mem _ hx)
  · intro q
    rw [h2.filledIn, h1.filledIn]
    split <;> simp
    omega
  · intro y
    rw [h2.live, h1.live, hmap]; simp [or_assoc]
  · intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h1.new _ List.mem_cons_self
    · have h3 := h2.new x hx
      rw [(hs x hx).2.2.1] at h3
      cases h4 : s.live (copyRef s child x)
      · rfl
      · rw [h1.grown.live h4] at h3; cases h3
  · intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · obtain ⟨e, he, hu⟩ := h1.copy _ List.mem_cons_self
      have hst : e.filled = true := by
        have : unlinked (placed s child x.slot.toNat (copyCap s creator x .usable) e.previous) =
          unlinked e := by rw [← hu]; rfl
        rw [← unlinked_filled this]; rfl
      obtain ⟨e', he', hu'⟩ := h2.grown.entry _ _ e he hst
      exact ⟨e', he', by rw [hu', hu, (unlinked_eq hu').2.2.2.2.2.2.2.2.2.2]⟩
    · obtain ⟨e, he, hu⟩ := h2.copy x hx
      exact ⟨e, he, by rw [hu]; exact (hs x hx).2.2.2.2 _ _⟩
  · intro q j hn
    rw [h2.other q j fun x hx => hn x (List.mem_cons_of_mem _ hx),
      h1.other q j fun x hx => by rw [List.mem_singleton.1 hx]; exact hn g List.mem_cons_self]
  · intro q j hn
    obtain ⟨n1, n2, n3⟩ := hn g List.mem_cons_self
    rw [h2.same q j ?_, h1.same q j fun x hx => by
      rw [List.mem_singleton.1 hx]; exact ⟨n1, n2, n3⟩]
    intro x hx
    obtain ⟨m1, m2, m3⟩ := hn x (List.mem_cons_of_mem _ hx)
    obtain ⟨-, k1, -, -, -⟩ := hs x hx
    refine ⟨m1, by rw [k1]; exact m2, fun hl => ?_⟩
    -- the last child of the source is that of before or the first copy
    have hx' := hg x (List.mem_cons_of_mem _ hx)
    have hlv := hx'.source_live hw
    rw [← (hs x hx).1.source_entry h1.wellFormed, k1] at hl ⊢
    rcases h1.last _ hlv with h3 | ⟨x', h3, h4⟩
    · rw [h3, hx'.source_entry hw] at hl ⊢
      rw [(h1.grown.fresh _ (refsFresh_of_live hr hlv _
        (by rw [hx'.source_entry hw]; simp [Entry.refs]))).2] at hl
      exact m3 hl
    · rw [h4, List.mem_singleton.1 h3]
      have hsl : (copyRef s child g).slot.toNat = g.slot.toNat :=
        toNat_ofNat16 (Nat.lt_of_lt_of_le (target_lt hw hrdy.target) (slots_le hw))
      rw [hsl]; exact n1
  · intro y hy
    rw [h2.children y (h1.grown.live hy), h1.children y hy, List.append_assoc]
    congr 1
    have hf : gs.filter (fun g => sourceRef t creator g == y) =
        gs.filter (fun g => sourceRef s creator g == y) :=
      List.filter_congr fun x hx => by rw [(hs x hx).2.1]
    rw [hf, List.map_congr_left fun x hx => (hs x (List.mem_filter.1 hx).1).2.2.1]
    simp only [List.filter_cons, List.filter_nil]
    split <;> simp
  · intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [h2.children _ hcs, h1.leaves _ List.mem_cons_self, List.nil_append]
      have : gs.filter (fun g => sourceRef t creator g == copyRef s child x) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy h3
        have h4 := (hg y (List.mem_cons_of_mem _ hy)).source_live hw
        rw [← (hs y hy).2.1, eq_of_beq h3, h1.new _ List.mem_cons_self] at h4
        cases h4
      rw [this]; rfl
    · rw [← (hs x hx).2.2.1]; exact h2.leaves x hx
  · intro y hy
    rcases h2.last y (h1.grown.live hy) with h3 | ⟨x, hx, h3⟩
    · rw [h3]
      rcases h1.last y hy with h4 | ⟨x, hx, h4⟩
      · exact Or.inl h4
      · exact Or.inr ⟨g, List.mem_cons_self, by rw [h4, List.mem_singleton.1 hx]⟩
    · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, by rw [h3, (hs x hx).2.2.1]⟩

/-- A list of grants that are all ready in the first state, with different
slots, whose capability slots fit the limit of the child, succeeds. -/
theorem gives_run (hw : s.WellFormed) (hh : s.Holds) (ha : s.alive child)
    (hg : ∀ g ∈ gs, Ready s creator child g) (hd : (gs.map (·.slot)).Nodup)
    (hf : Fits s child.slot.toNat gs.length) :
    ∃ s', gs.foldlM (fun s g => give s creator child g) s = .ok s' ∧
      Given s s' creator child gs := by
  induction gs generalizing s with
  | nil => exact ⟨s, rfl, given_nil hw hh hf⟩
  | cons g gs ih =>
    rw [List.map_cons, List.nodup_cons] at hd
    have hne : ∀ g' ∈ gs, g'.slot ≠ g.slot := fun g' hg' h =>
      hd.1 (h ▸ List.mem_map_of_mem hg')
    rw [List.length_cons, Nat.add_comm] at hf
    have hf1 : Fits s child.slot.toNat 1 := by
      obtain ⟨sl, h1, h2⟩ := hf; exact ⟨sl, h1, by omega⟩
    obtain ⟨t, h1, h2, -⟩ := give_run hw hh ha (hg g List.mem_cons_self) hf1
    obtain ⟨u, h3, h4⟩ := ih h2.wellFormed h2.holds (h2.grown.alive ha) (fun g' hg' =>
      ((hg g' (List.mem_cons_of_mem _ hg')).after hh.2.2.1 h2.grown (h2.other _ _ fun x hx h' =>
        hne g' hg' (by rw [List.mem_singleton.1 hx] at h'; exact UInt64.toNat_inj.1 h'.2))).1)
      hd.2 (h2.charged.fits hf)
    refine ⟨u, ?_, given_cons hw hh.2.2.1 hg hne h2 h4⟩
    rw [List.foldlM_cons, h1]; exact h3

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
  obtain ⟨s'', h2, h3, -⟩ := give_run hw hh ha hg hf
  rw [h0] at h2; cases h2
  exact ⟨hg, hf, h3⟩

/-- A list of grants that succeeds keeps the invariants, fills as many entries
of the table of the child and charges as many capability slots. The usage of
the child was within its limit. -/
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
  obtain ⟨e, he, hu⟩ := h.copy g hgs
  have hR := hg g hgs
  obtain ⟨-, -, h0, hep, hus, -⟩ := resolveHandle_ok hR.source
  obtain ⟨e₀, h1, h2⟩ := h.grown.entry _ _ _ h0 (by unfold Entry.filled; rw [hus])
  obtain ⟨g1, g2, g3, g4, -, -, g7, g8, -, g10, -⟩ := unlinked_eq h2
  have hu' : unlinked e = unlinked (placed s child g.slot.toNat (copyCap s creator g .usable)
      e.previous) := hu
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, -⟩ := unlinked_eq hu'
  refine ⟨e, e₀, he, h1, g3.trans hep, g1.trans hus, k1, k2, k3, ?_, k6, k9, k4.trans g4.symm,
    k7.trans g7.symm, k8.trans g8.symm, ?_⟩
  · rw [k5]; exact rights_toNat (hR.rights_kind hw)
  · rw [k10, g2, g10, h.grown.filter (hR.path_fresh hr)]; rfl

end Gives

end Krepi.Proofs.Creation.GiveLemmas
