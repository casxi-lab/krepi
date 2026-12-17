module

public import Krepi.SpecProperties.Capabilities.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.CapFrameLemmas
import Krepi.Proofs.Capabilities.CapChainLemmas
import Krepi.Proofs.Capabilities.CapLinkLemmas
public import Krepi.Proofs.Capabilities.CapTreeLemmas
public import Krepi.Proofs.Capabilities.CapFillLemmas
public import Krepi.Proofs.Capabilities.CapUpdateLemmas
public import Krepi.Proofs.Capabilities.PlaceLinkLemmas

/-!
# Capabilities: `State.place` of a child

The tables after `place` with a live parent `P` (`childState`): the new
entry `e` with reference `R`, the former last child of the parent, when it
is live (`lastOf`), with `R` as its next sibling, and the parent with `R` as
its last child and, when it had no live first child, as its first child.
On the premises of a child (`Child`), a reference is live after it when it
was live before or is `R` (`live_iff`); the entries of the live references
of before change only in their links (`entryOf_eq`, `core`); and the
references, the paths, the attenuation and the moves of the filled entries
match (`refsFresh`, `pathsMatch`, `attenuated`, `movesMatch`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Capabilities.PlaceChildLemmas

open Krepi.Spec.Capabilities
open Krepi.Proofs.Capabilities.CapTableLemmas Krepi.Proofs.Capabilities.CapFrameLemmas
open Krepi.Proofs.Capabilities.CapChainLemmas Krepi.Proofs.Capabilities.CapLinkLemmas
open Krepi.Proofs.Capabilities.CapTreeLemmas Krepi.Proofs.Capabilities.CapFillLemmas
open Krepi.Proofs.Capabilities.CapUpdateLemmas Krepi.Proofs.Capabilities.PlaceLinkLemmas

/-- The last child of `P` when it is live, else none. -/
def lastOf (s : State) (P : EntryRef) : EntryRef :=
  if s.live (s.entryOf P).lastChild then (s.entryOf P).lastChild else .none

/-- The tables after the new entry `e` with reference `R` in slot `i` of table
`p` and its links as the last child of `P`. -/
def childState (s : State) (p i : Nat) (e : Entry) (R P : EntryRef) : State :=
  ((s.setEntry p i e).update (lastOf s P) (linkPrev R)).update P
    (linkParent R (s.live (s.entryOf P).firstChild))

/-- The premises of the new entry `e` with reference `R` as the last child of
the live entry `P`: a fill of a slot with a shaped entry, the invariants of
the links, the children, the paths, the attenuation and the moves before
it, the links
of a new last child, no moving, a state that
reserves no move, the path of a child and the attenuation by the parent. -/
structure Child (s : State) (p i : Nat) (e : Entry) (R P : EntryRef) : Prop where
  fill : Fill s p i e R
  shaped : e.shaped = true
  refs : s.RefsFresh
  links : s.LinksMatch
  children : s.ChildrenListed
  paths : s.PathsMatch
  att : s.Attenuated
  moves : s.MovesMatch
  parent : s.live P = true
  previous : e.previous = lastOf s P
  next : e.next = .none
  firstChild : e.firstChild = .none
  lastChild : e.lastChild = .none
  moving : e.moving = .none
  state : e.state ≠ .reservedMove
  path : e.path = P :: (s.entryOf P).path.filter s.live
  kind : (s.entryOf P).kind = e.kind
  object : (s.entryOf P).object = e.object
  rights : Rights.holds (s.entryOf P).rights.toNat e.rights.toNat = true
  badge : (s.entryOf P).badge = 0 ∨ (s.entryOf P).badge = e.badge

/-! ## Facts of the state before -/

theorem fresh_of_live {s : State} {q : EntryRef} (h : s.live q = true) : s.fresh q = true := by
  obtain ⟨-, x, hd, hf, he, hg⟩ := CapTableLemmas.live_iff.1 h
  rw [fresh_iff]
  right
  refine ⟨x, hd, ?_⟩
  unfold FreshAt
  right
  refine ⟨congrArg _ he.symm, Or.inr ⟨congrArg _ hg.symm, ?_⟩⟩
  intro h0; unfold Entry.filled at hf; rw [h0] at hf; cases hf

theorem not_live_of_isNone {s : State} {q : EntryRef} (h : q.isNone = true) : s.live q = false := by
  cases hl : s.live q
  · rfl
  · rw [(CapTableLemmas.live_iff.1 hl).1] at h; cases h

theorem pathOk_of_live {s : State} (hp : s.PathsMatch) {x : EntryRef} (hx : s.live x = true) :
    s.pathOk (s.entryOf x) = true := by
  obtain ⟨e', -, hfl, hc, -, he⟩ := live_cell hx
  rw [he]; exact hp _ hc hfl

theorem refsFresh_of_live {s : State} (hr : s.RefsFresh) {x : EntryRef} (hx : s.live x = true) :
    ∀ q ∈ (s.entryOf x).refs, s.fresh q = true := by
  obtain ⟨e', -, hfl, hc, -, he⟩ := live_cell hx
  rw [he]; exact hr _ hc hfl

theorem mem_refs_linkParent {R q : EntryRef} {b : Bool} {x : Entry}
    (h : q ∈ (linkParent R b x).refs) : q ∈ x.refs ∨ q = R := by
  simp only [Entry.refs, linkParent, List.mem_cons] at h ⊢
  rcases h with h | h | h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
  · split at h
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr h
  · exact Or.inr h
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))

theorem mem_refs_linkPrev {R q : EntryRef} {x : Entry}
    (h : q ∈ (linkPrev R x).refs) : q ∈ x.refs ∨ q = R := by
  simp only [Entry.refs, linkPrev, List.mem_cons] at h ⊢
  rcases h with h | h | h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inr h
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))

theorem attenuated_core {s : State} {x y : Entry} (h : SameCore x y) :
    s.attenuated y = s.attenuated x := by
  obtain ⟨-, -, -, h4, h5, -, h7, h8, -, h10⟩ := h
  unfold State.attenuated
  simp only [h4, h5, h7, h8, h10]

/-- The attenuation of an entry, from the agreement on its nearest live
ancestor and the fields of its entry but the links. -/
theorem attenuated_congr' {s s' : State} {e : Entry}
    (hn : s'.nearest e.path = s.nearest e.path)
    (he : s.live (s.nearest e.path) = true →
      SameCore (s.entryOf (s.nearest e.path)) (s'.entryOf (s.nearest e.path))) :
    s'.attenuated e = s.attenuated e := by
  unfold State.attenuated
  simp only [hn]
  rcases nearest_isNone_or_live s e.path with h | h
  · simp [h]
  · obtain ⟨-, -, -, h4, h5, -, h7, h8, -, -⟩ := he h
    simp only [h4, h5, h7, h8]

theorem moveOk_of {s : State} {c c' : Cell} (h1 : c.ref = c'.ref) (h2 : SameCore c'.entry c.entry) :
    s.moveOk c = s.moveOk c' := by
  obtain ⟨g1, -, -, -, -, -, -, -, g9, g10⟩ := h2
  unfold State.moveOk
  simp only [h1, g1, g9, g10]

/-- The moves of a cell, from the agreement on its reservation, the fields but
the links of the entry that it names, and the liveness and the `moving` of
the first reference of its path. -/
theorem moveOk_congr' {s s' : State} {c : Cell}
    (hr : s'.reservedAt c.entry.moving = s.reservedAt c.entry.moving)
    (hre : s.reservedAt c.entry.moving = true →
      SameCore (s.entryOf c.entry.moving) (s'.entryOf c.entry.moving))
    (hl : s'.live (c.entry.path.headD .none) = s.live (c.entry.path.headD .none))
    (hle : s.live (c.entry.path.headD .none) = true →
      (s'.entryOf (c.entry.path.headD .none)).moving = (s.entryOf (c.entry.path.headD .none)).moving) :
    s'.moveOk c = s.moveOk c := by
  unfold State.moveOk
  simp only [hr, hl]
  congr 1
  · cases h : s.reservedAt c.entry.moving
    · simp
    · obtain ⟨g1, -, -, -, -, -, -, -, -, g10⟩ := hre h
      simp only [g1, g10]
  · cases h : s.live (c.entry.path.headD .none)
    · simp
    · rw [hle h]

namespace Child

variable {s : State} {p i : Nat} {e : Entry} {R P : EntryRef}

/-! ## The parent and its last child -/

theorem parent_ne_R (hc : Child s p i e R P) : P ≠ R := hc.fill.ne_R_of_live hc.parent

theorem lastOf_cases (_hc : Child s p i e R P) :
    lastOf s P = .none ∨ (s.live (lastOf s P) = true ∧ lastOf s P = (s.entryOf P).lastChild) := by
  unfold lastOf
  split
  · exact Or.inr ⟨by assumption, rfl⟩
  · exact Or.inl rfl

/-- The live last child of the parent ends its chain and has the parent as
its nearest live ancestor. -/
theorem last_live (hc : Child s p i e R P) (h : s.live (s.entryOf P).lastChild = true) :
    (s.entryOf (s.entryOf P).lastChild).next.isNone = true ∧
      s.nearest (s.entryOf (s.entryOf P).lastChild).path = P := by
  obtain ⟨c, -, -, href, hce, hlf⟩ := linkFacts_of_live hc.links hc.parent
  have h1 := hlf.last
  rw [hce, href] at h1
  rcases h1 with h1 | h1
  · rw [h] at h1; cases h1
  · exact h1

/-- The parent without a live first child has no live last child. -/
theorem lastOf_of_first (hc : Child s p i e R P) (h : s.live (s.entryOf P).firstChild = false) :
    lastOf s P = .none := by
  obtain ⟨c, -, -, -, hce, hlf⟩ := linkFacts_of_live hc.links hc.parent
  have h1 := hlf.firstLive
  have h2 := hlf.lastLive
  have h3 := hlf.ends
  rw [hce] at h1 h2 h3
  have hf : (s.entryOf P).firstChild.isNone = true := by
    rcases h1 with h1 | h1
    · exact h1
    · rw [h] at h1; cases h1
  rw [hf] at h3
  unfold lastOf
  rw [not_live_of_isNone h3.symm]
  rfl

theorem lastOf_ne_R (hc : Child s p i e R P) : lastOf s P ≠ R := by
  rcases hc.lastOf_cases with h | ⟨h, -⟩
  · rw [h]; intro h'; have := hc.fill.notNone; rw [← h'] at this; cases this
  · exact hc.fill.ne_R_of_live h

theorem parent_ne_lastOf (hc : Child s p i e R P) : P ≠ lastOf s P := by
  rcases hc.lastOf_cases with h | ⟨h, h'⟩
  · rw [h]; intro h0; have := (CapTableLemmas.live_iff.1 hc.parent).1; rw [h0] at this; cases this
  · intro h0
    have hl : s.live (s.entryOf P).lastChild = true := h' ▸ h
    have hn := (hc.last_live hl).2
    rw [← h', ← h0] at hn
    have hne : s.nearest (s.entryOf P).path ≠ .none := by
      rw [hn]; intro h1; have := (CapTableLemmas.live_iff.1 hc.parent).1; rw [h1] at this; cases this
    have := depth_nearest (pathOk_of_live hc.paths hc.parent) hne
    rw [hn] at this
    omega

/-! ## The state after -/

theorem wellFormed (hc : Child s p i e R P) : (childState s p i e R P).WellFormed :=
  update_wellFormed' (linkParent_core _ _)
    (update_wellFormed' (linkPrev_core _) (wellFormed_setEntry hc.fill.wf p i hc.shaped))

theorem live_eq (_hc : Child s p i e R P) :
    (childState s p i e R P).live = (s.setEntry p i e).live := by
  unfold childState
  rw [update_live' (linkParent_core _ _), update_live' (linkPrev_core _)]

theorem live_iff (hc : Child s p i e R P) (y : EntryRef) :
    (childState s p i e R P).live y = true ↔ s.live y = true ∨ y = R := by
  rw [hc.live_eq]; exact hc.fill.live_iff y

theorem live_ne (hc : Child s p i e R P) {y : EntryRef} (hy : y ≠ R) :
    (childState s p i e R P).live y = s.live y := by
  rw [hc.live_eq, hc.fill.live_ne hy]

theorem live_R (hc : Child s p i e R P) : (childState s p i e R P).live R = true := by
  rw [hc.live_eq]; exact hc.fill.live_R

theorem nearest_eq (hc : Child s p i e R P) {l : List EntryRef} (h : ∀ x ∈ l, x ≠ R) :
    (childState s p i e R P).nearest l = s.nearest l := by
  unfold childState
  rw [update_nearest' (linkParent_core _ _), update_nearest' (linkPrev_core _), hc.fill.nearest h]

theorem fresh_eq (_hc : Child s p i e R P) :
    (childState s p i e R P).fresh = (s.setEntry p i e).fresh := by
  unfold childState
  rw [update_fresh' (linkParent_core _ _), update_fresh' (linkPrev_core _)]

theorem fresh_of (hc : Child s p i e R P) {q : EntryRef} (h : s.fresh q = true ∨ q = R) :
    (childState s p i e R P).fresh q = true := by
  rw [hc.fresh_eq]
  rcases h with h | rfl
  · exact hc.fill.fresh h
  · exact fresh_of_live hc.fill.live_R

theorem reservedAt_eq (hc : Child s p i e R P) {q : EntryRef} (hq : q ≠ R) :
    (childState s p i e R P).reservedAt q = s.reservedAt q := by
  unfold childState
  rw [update_reservedAt' (linkParent_core _ _), update_reservedAt' (linkPrev_core _),
    hc.fill.reservedAt_ne hq]

theorem filledCount_eq (hc : Child s p i e R P) :
    (childState s p i e R P).filledCount = s.filledCount + 1 := by
  unfold childState
  rw [update_filledCount' (linkParent_core _ _), update_filledCount' (linkPrev_core _),
    hc.fill.filledCount]

/-- The entries of the live references of before: the parent and its former
last child with their new links, the others as before. -/
theorem entryOf_eq (hc : Child s p i e R P) {y : EntryRef} (hy : s.live y = true) :
    (childState s p i e R P).entryOf y =
      if y = P then linkParent R (s.live (s.entryOf P).firstChild) (s.entryOf y)
      else if y = lastOf s P then linkPrev R (s.entryOf y) else s.entryOf y := by
  have hy1 : (s.setEntry p i e).live y = true := by
    rw [hc.fill.live_ne (hc.fill.ne_R_of_live hy)]; exact hy
  have hy2 : ((s.setEntry p i e).update (lastOf s P) (linkPrev R)).live y = true := by
    rw [update_live' (linkPrev_core _)]; exact hy1
  unfold childState
  rw [update_entryOf' hy2, update_entryOf' hy1, hc.fill.entryOf_of_live hy]
  by_cases h1 : y = P
  · rw [h1]; simp [hc.parent_ne_lastOf]
  · simp [h1]

theorem entryOf_R (hc : Child s p i e R P) : (childState s p i e R P).entryOf R = e := by
  have h1 : (s.setEntry p i e).live R = true := hc.fill.live_R
  have h2 : ((s.setEntry p i e).update (lastOf s P) (linkPrev R)).live R = true := by
    rw [update_live' (linkPrev_core _)]; exact h1
  unfold childState
  rw [update_entryOf' h2, update_entryOf' h1, hc.fill.entryOf_R]
  simp [Ne.symm hc.parent_ne_R, Ne.symm hc.lastOf_ne_R]

theorem core (hc : Child s p i e R P) {y : EntryRef} (hy : s.live y = true) :
    SameCore (s.entryOf y) ((childState s p i e R P).entryOf y) := by
  rw [hc.entryOf_eq hy]
  split
  · exact linkParent_core _ _ _
  · split
    · exact linkPrev_core _ _
    · exact sameCore_refl _

theorem path_eq (hc : Child s p i e R P) {y : EntryRef} (hy : s.live y = true) :
    ((childState s p i e R P).entryOf y).path = (s.entryOf y).path :=
  (hc.core hy).2.2.2.2.2.2.2.2.2

theorem moving_eq (hc : Child s p i e R P) {y : EntryRef} (hy : s.live y = true) :
    ((childState s p i e R P).entryOf y).moving = (s.entryOf y).moving :=
  (hc.core hy).2.2.2.2.2.2.2.2.1

theorem refs_sub (hc : Child s p i e R P) {y q : EntryRef} (hy : s.live y = true)
    (hq : q ∈ ((childState s p i e R P).entryOf y).refs) : q ∈ (s.entryOf y).refs ∨ q = R := by
  rw [hc.entryOf_eq hy] at hq
  split at hq
  · exact mem_refs_linkParent hq
  · split at hq
    · exact mem_refs_linkPrev hq
    · exact Or.inl hq

/-- A filled cell after the new entry: its reference is live, and names its
entry. -/
theorem cell (hc : Child s p i e R P) {c : Cell} (hc' : c ∈ (childState s p i e R P).cells)
    (hfl : c.entry.filled = true) :
    (s.live c.ref = true ∨ c.ref = R) ∧ (childState s p i e R P).entryOf c.ref = c.entry :=
  ⟨(hc.live_iff c.ref).1 (live_cell_ref hc.wellFormed hc' hfl), entryOf_cell_ref hc.wellFormed hc'⟩

theorem path_ne_R (hc : Child s p i e R P) {y : EntryRef} (hy : s.live y = true) :
    ∀ x ∈ (s.entryOf y).path, x ≠ R := fun x hx =>
  hc.fill.refs_ne_live hc.refs hy x (by simp [Entry.refs, hx])

/-! ## The invariants of the links that read no sibling chain -/

theorem refsFresh (hc : Child s p i e R P) : (childState s p i e R P).RefsFresh := by
  intro c hc' hfl q hq
  obtain ⟨hl, he⟩ := hc.cell hc' hfl
  rw [← he] at hq
  rcases hl with hl | hl
  · rcases hc.refs_sub hl hq with h | h
    · exact hc.fresh_of (Or.inl (refsFresh_of_live hc.refs hl q h))
    · exact hc.fresh_of (Or.inr h)
  · rw [hl, hc.entryOf_R] at hq
    apply hc.fresh_of
    left
    simp only [Entry.refs, hc.moving, hc.previous, hc.next, hc.firstChild, hc.lastChild, hc.path,
      List.mem_cons] at hq
    rcases hq with h | h | h | h | h | h | h
    · rw [h]; exact fresh_none s
    · rw [h]
      rcases hc.lastOf_cases with h' | ⟨h', -⟩
      · rw [h']; exact fresh_none s
      · exact fresh_of_live h'
    · rw [h]; exact fresh_none s
    · rw [h]; exact fresh_none s
    · rw [h]; exact fresh_none s
    · rw [h]; exact fresh_of_live hc.parent
    · exact refsFresh_of_live hc.refs hc.parent q
        (by simp [Entry.refs, (List.mem_filter.1 h).1])

theorem pathOk_live (hc : Child s p i e R P) {y : EntryRef} (hy : s.live y = true) :
    (childState s p i e R P).pathOk ((childState s p i e R P).entryOf y) = true := by
  have h1 : (childState s p i e R P).pathOk ((childState s p i e R P).entryOf y) =
      (childState s p i e R P).pathOk (s.entryOf y) := by
    unfold State.pathOk; rw [hc.path_eq hy]
  rw [h1, pathOk_congr (s := s)]
  · exact pathOk_of_live hc.paths hy
  · intro x hx; exact hc.live_ne (hc.path_ne_R hy x hx)
  · intro x _ hxl
    rw [hc.path_eq hxl]
    exact filter_live_congr (fun z hz => hc.live_ne (hc.path_ne_R hxl z hz))

theorem pathsMatch (hc : Child s p i e R P) : (childState s p i e R P).PathsMatch := by
  intro c hc' hfl
  obtain ⟨hl, he⟩ := hc.cell hc' hfl
  rw [← he]
  rcases hl with hl | hl
  · exact hc.pathOk_live hl
  · rw [hl, hc.entryOf_R]
    refine pathOk_cons (hc.pathOk_live hc.parent) ?_
    rw [hc.path, hc.path_eq hc.parent,
      filter_live_congr (fun z hz => hc.live_ne (hc.path_ne_R hc.parent z hz))]

theorem nearest_new (hc : Child s p i e R P) : (childState s p i e R P).nearest e.path = P := by
  rw [hc.path]
  simp [State.nearest, hc.live_ne hc.parent_ne_R, hc.parent]

theorem attenuated (hc : Child s p i e R P) : (childState s p i e R P).Attenuated := by
  intro c hc' hfl
  obtain ⟨hl, he⟩ := hc.cell hc' hfl
  rw [← he]
  rcases hl with hl | hl
  · have h1 := attenuated_core (s := childState s p i e R P) (hc.core hl)
    have h2 : (childState s p i e R P).attenuated (s.entryOf c.ref) =
        s.attenuated (s.entryOf c.ref) :=
      attenuated_congr' (hc.nearest_eq (hc.path_ne_R hl)) (fun ha => hc.core ha)
    obtain ⟨x, -, hxf, hxc, -, hxe⟩ := live_cell hl
    have h3 : s.attenuated x = true := hc.att ⟨c.ref.process.toNat, c.ref.slot.toNat, x⟩ hxc hxf
    rw [h1, h2, hxe]; exact h3
  · rw [hl, hc.entryOf_R]
    obtain ⟨-, -, -, h4, h5, -, h7, h8, -, -⟩ := hc.core hc.parent
    have hn : P.isNone = false := (CapTableLemmas.live_iff.1 hc.parent).1
    have k1 : ((childState s p i e R P).entryOf P).kind = e.kind := h4.trans hc.kind
    have k2 : ((childState s p i e R P).entryOf P).object = e.object := h7.trans hc.object
    have k3 : ((childState s p i e R P).entryOf P).rights = (s.entryOf P).rights := h5
    have k4 : ((childState s p i e R P).entryOf P).badge = (s.entryOf P).badge := h8
    unfold State.attenuated
    simp only [hc.nearest_new, hn, Bool.false_or, k1, k2, k3, k4, hc.rights, beq_self_eq_true,
      Bool.true_and, Bool.or_eq_true, beq_iff_eq]
    exact hc.badge

theorem movesMatch (hc : Child s p i e R P) : (childState s p i e R P).MovesMatch := by
  intro c hc' hfl
  obtain ⟨hl, he⟩ := hc.cell hc' hfl
  rcases hl with hl | hl
  · obtain ⟨x, -, hxf, hxc, hxr, hxe⟩ := live_cell hl
    have hne := hc.fill.refs_ne hc.refs hxc hxf
    have hsc : SameCore x c.entry := by rw [← he, ← hxe]; exact hc.core hl
    rw [moveOk_of hxr.symm hsc, moveOk_congr' (s := s)]
    · exact hc.moves _ hxc hxf
    · exact hc.reservedAt_eq (hne _ (by simp [Entry.refs]))
    · intro hr; exact hc.core (live_of_reservedAt hr)
    · exact hc.live_ne (hc.fill.headD_ne (fun z hz => hne z (by simp [Entry.refs, hz])))
    · intro hsrc; exact hc.moving_eq hsrc
  · have hce : c.entry = e := by rw [← he, hl, hc.entryOf_R]
    unfold State.moveOk
    simp [hce, hc.moving, hc.state]

/-! ## The links -/

theorem previous_eq (hc : Child s p i e R P) {y : EntryRef} (hy : s.live y = true) :
    ((childState s p i e R P).entryOf y).previous = (s.entryOf y).previous := by
  rw [hc.entryOf_eq hy]
  split
  · rfl
  · split <;> rfl

theorem next_eq (hc : Child s p i e R P) {y : EntryRef} (hy : s.live y = true) (hL : y ≠ lastOf s P) :
    ((childState s p i e R P).entryOf y).next = (s.entryOf y).next := by
  rw [hc.entryOf_eq hy]
  split <;> rfl

theorem next_L (hc : Child s p i e R P) (h : s.live (lastOf s P) = true) :
    ((childState s p i e R P).entryOf (lastOf s P)).next = R := by
  rw [hc.entryOf_eq h]
  simp [Ne.symm hc.parent_ne_lastOf, linkPrev]

theorem firstChild_eq (hc : Child s p i e R P) {y : EntryRef} (hy : s.live y = true) (hP : y ≠ P) :
    ((childState s p i e R P).entryOf y).firstChild = (s.entryOf y).firstChild := by
  rw [hc.entryOf_eq hy]
  simp only [hP, ite_false]
  split <;> rfl

theorem lastChild_eq (hc : Child s p i e R P) {y : EntryRef} (hy : s.live y = true) (hP : y ≠ P) :
    ((childState s p i e R P).entryOf y).lastChild = (s.entryOf y).lastChild := by
  rw [hc.entryOf_eq hy]
  simp only [hP, ite_false]
  split <;> rfl

theorem firstChild_P (hc : Child s p i e R P) :
    ((childState s p i e R P).entryOf P).firstChild =
      if s.live (s.entryOf P).firstChild then (s.entryOf P).firstChild else R := by
  rw [hc.entryOf_eq hc.parent]; simp [linkParent]

theorem lastChild_P (hc : Child s p i e R P) :
    ((childState s p i e R P).entryOf P).lastChild = R := by
  rw [hc.entryOf_eq hc.parent]; simp [linkParent]

theorem nearest_path (hc : Child s p i e R P) {y : EntryRef} (hy : s.live y = true) :
    (childState s p i e R P).nearest ((childState s p i e R P).entryOf y).path =
      s.nearest (s.entryOf y).path := by
  rw [hc.path_eq hy, hc.nearest_eq (hc.path_ne_R hy)]

/-- A live first child of the parent gives it a live last child. -/
theorem lastOf_live (hc : Child s p i e R P) (h : s.live (s.entryOf P).firstChild = true) :
    s.live (lastOf s P) = true := by
  obtain ⟨c, -, -, -, hce, hlf⟩ := linkFacts_of_live hc.links hc.parent
  have h2 := hlf.lastLive
  have h3 := hlf.ends
  rw [hce] at h2 h3
  rw [(CapTableLemmas.live_iff.1 h).1] at h3
  rcases h2 with h2 | h2
  · rw [h2] at h3; cases h3
  · unfold lastOf; rw [h2]; exact h2

/-- The chains after the new entry: those of before, and the new entry after
the former last child of the parent. -/
theorem chain_eq (hc : Child s p i e R P) {x : EntryRef} (hx : x ≠ R) :
    (childState s p i e R P).chainFrom x (childState s p i e R P).filledCount =
      s.chainFrom x s.filledCount ++
        if lastOf s P ∈ s.chainFrom x s.filledCount then [R] else [] := by
  rw [hc.filledCount_eq]
  refine chainFrom_extend (fun y hy => hc.live_ne hy) hc.live_R ?_ ?_ ?_ ?_ ?_ _ x hx
    (CapChainLemmas.chainFrom_stable hc.links x (Nat.le_succ _))
  · rw [hc.entryOf_R, hc.next]; rfl
  · intro y hy hyL
    rw [hc.entryOf_eq hy]
    split <;> rfl
  · intro y hy; exact hc.fill.refs_ne_live hc.refs hy _ (by simp [Entry.refs])
  · intro h
    rcases hc.lastOf_cases with h0 | ⟨_, h0⟩
    · rw [h0] at h; cases h
    · rw [h0] at h ⊢
      exact not_live_of_isNone (hc.last_live h).1
  · exact hc.next_L

theorem chain_contains (hc : Child s p i e R P) {x y : EntryRef} (hx : x ≠ R) (hy : y ≠ R) :
    ((childState s p i e R P).chainFrom x (childState s p i e R P).filledCount).contains y =
      (s.chainFrom x s.filledCount).contains y := by
  rw [hc.chain_eq hx]
  split <;> simp [hy]

theorem linkFacts_old (hc : Child s p i e R P) {c : Cell} (hy : s.live c.ref = true)
    (he : c.entry = (childState s p i e R P).entryOf c.ref) :
    LinkFacts (childState s p i e R P) c := by
  obtain ⟨c0, -, -, href, hce, hs⟩ := linkFacts_of_live hc.links hy
  have hrne := hc.fill.refs_ne_live hc.refs hy
  have hlv : ∀ q ∈ (s.entryOf c.ref).refs, (childState s p i e R P).live q = s.live q :=
    fun q hq => hc.live_ne (hrne q hq)
  have hyn : c.ref.isNone = false := (CapTableLemmas.live_iff.1 hy).1
  have sPL := hs.prevLive
  have sNL := hs.nextLive
  have sFL := hs.firstLive
  have sLL := hs.lastLive
  have sP := hs.prev
  have sN := hs.next
  have sE := hs.ends
  have sF := hs.first
  have sLa := hs.last
  have sH := hs.head
  have sT := hs.tail
  have sA := hs.acyclic
  rw [hce] at sPL sNL sFL sLL sP sN sE sF sLa sH sT sA
  rw [href] at sP sN sF sLa sH sT sA
  have hpath : (childState s p i e R P).nearest c.entry.path = s.nearest (s.entryOf c.ref).path := by
    rw [he]; exact hc.nearest_path hy
  constructor
  · -- prevLive
    rw [he, hc.previous_eq hy, hlv _ (by simp [Entry.refs])]; exact sPL
  · -- nextLive
    rw [he]
    by_cases hL : c.ref = lastOf s P
    · right; rw [hL, hc.next_L (hL ▸ hy)]; exact hc.live_R
    · rw [hc.next_eq hy hL, hlv _ (by simp [Entry.refs])]; exact sNL
  · -- firstLive
    rw [he]
    by_cases hP : c.ref = P
    · right; rw [hP, hc.firstChild_P]
      split
      · rename_i hf
        rw [hc.live_ne (hc.fill.ne_R_of_live hf)]; exact hf
      · exact hc.live_R
    · rw [hc.firstChild_eq hy hP, hlv _ (by simp [Entry.refs])]; exact sFL
  · -- lastLive
    rw [he]
    by_cases hP : c.ref = P
    · right; rw [hP, hc.lastChild_P]; exact hc.live_R
    · rw [hc.lastChild_eq hy hP, hlv _ (by simp [Entry.refs])]; exact sLL
  · -- prev
    rw [he, hc.previous_eq hy, hlv _ (by simp [Entry.refs])]
    cases hv : s.live (s.entryOf c.ref).previous
    · left; rfl
    · right
      have h : (s.entryOf (s.entryOf c.ref).previous).next = c.ref := by
        rcases sP with h | h
        · rw [hv] at h; cases h
        · exact h
      have hvL : (s.entryOf c.ref).previous ≠ lastOf s P := by
        intro hv'
        rcases hc.lastOf_cases with h0 | ⟨_, h0⟩
        · rw [hv', h0] at hv; cases hv
        · rw [hv', h0] at hv h
          have := (hc.last_live hv).1
          rw [h, hyn] at this; cases this
      rw [hc.next_eq hv hvL]; exact h
  · -- next
    rw [hpath, he]
    by_cases hL : c.ref = lastOf s P
    · right
      have hLl : s.live (lastOf s P) = true := hL ▸ hy
      rw [hL, hc.next_L hLl, hc.entryOf_R, hc.previous, hc.nearest_new]
      refine ⟨rfl, ?_⟩
      rcases hc.lastOf_cases with h0 | ⟨_, h0⟩
      · rw [h0] at hLl; cases hLl
      · rw [h0] at hLl ⊢; exact (hc.last_live hLl).2.symm
    · rw [hc.next_eq hy hL, hlv _ (by simp [Entry.refs])]
      cases hw : s.live (s.entryOf c.ref).next
      · left; rfl
      · right
        rcases sN with h | h
        · rw [hw] at h; cases h
        · rw [hc.previous_eq hw, hc.nearest_path hw]; exact h
  · -- ends
    rw [he]
    by_cases hP : c.ref = P
    · rw [hP, hc.firstChild_P, hc.lastChild_P, hc.fill.notNone]
      split
      · rename_i hf; exact (CapTableLemmas.live_iff.1 hf).1
      · exact hc.fill.notNone
    · rw [hc.firstChild_eq hy hP, hc.lastChild_eq hy hP]; exact sE
  · -- first
    rw [he]
    by_cases hP : c.ref = P
    · rw [hP, hc.firstChild_P]
      rw [hP] at sF
      split
      · rename_i hf
        right
        rw [hc.previous_eq hf, hc.nearest_path hf]
        rcases sF with h | h
        · rw [hf] at h; cases h
        · exact h
      · rename_i hf
        right
        rw [hc.entryOf_R, hc.previous, hc.lastOf_of_first (Bool.eq_false_iff.2 hf), hc.nearest_new]
        exact ⟨rfl, rfl⟩
    · rw [hc.firstChild_eq hy hP, hlv _ (by simp [Entry.refs])]
      cases hf : s.live (s.entryOf c.ref).firstChild
      · left; rfl
      · right
        rcases sF with h | h
        · rw [hf] at h; cases h
        · rw [hc.previous_eq hf, hc.nearest_path hf]; exact h
  · -- last
    rw [he]
    by_cases hP : c.ref = P
    · right
      rw [hP, hc.lastChild_P, hc.entryOf_R, hc.next, hc.nearest_new]
      exact ⟨rfl, rfl⟩
    · rw [hc.lastChild_eq hy hP, hlv _ (by simp [Entry.refs])]
      cases hl : s.live (s.entryOf c.ref).lastChild
      · left; rfl
      · right
        have h : (s.entryOf (s.entryOf c.ref).lastChild).next.isNone = true ∧
            s.nearest (s.entryOf (s.entryOf c.ref).lastChild).path = c.ref := by
          rcases sLa with h | h
          · rw [hl] at h; cases h
          · exact h
        have hlL : (s.entryOf c.ref).lastChild ≠ lastOf s P := by
          intro h0
          rcases hc.lastOf_cases with h1 | ⟨_, h1⟩
          · rw [h0, h1] at hl; cases hl
          · rw [h0, h1] at h hl
            exact hP (h.2.symm.trans (hc.last_live hl).2)
        rw [hc.next_eq hl hlL, hc.nearest_path hl]; exact h
  · -- head
    rw [hpath, he, hc.previous_eq hy]
    rcases sH with h | h
    · left; exact h
    · rcases nearest_isNone_or_live s (s.entryOf c.ref).path with hA | hA
      · left; right; exact hA
      · right
        by_cases hAP : s.nearest (s.entryOf c.ref).path = P
        · rw [hAP] at h ⊢
          rw [hc.firstChild_P]
          simp [h, hy]
        · rw [hc.firstChild_eq hA hAP]; exact h
  · -- tail
    rw [hpath, he]
    by_cases hL : c.ref = lastOf s P
    · left; left
      rw [hL, hc.next_L (hL ▸ hy)]; exact hc.fill.notNone
    · rw [hc.next_eq hy hL]
      rcases sT with h | h
      · left; exact h
      · rcases nearest_isNone_or_live s (s.entryOf c.ref).path with hA | hA
        · left; right; exact hA
        · right
          by_cases hAP : s.nearest (s.entryOf c.ref).path = P
          · exfalso
            rw [hAP] at h
            have hl : s.live (s.entryOf P).lastChild = true := by rw [h]; exact hy
            apply hL
            unfold lastOf; rw [hl]; exact h.symm
          · rw [hc.lastChild_eq hA hAP]; exact h
  · -- acyclic
    rw [he]
    by_cases hL : c.ref = lastOf s P
    · rw [hL, hc.next_L (hL ▸ hy), hc.filledCount_eq, chainFrom_of_live hc.live_R, hc.entryOf_R,
        hc.next, chainFrom_of_not_live (not_live_none _)]
      simp [hc.lastOf_ne_R]
    · rw [hc.next_eq hy hL,
        hc.chain_contains (hrne _ (by simp [Entry.refs])) (hc.fill.ne_R_of_live hy)]
      exact sA

theorem linkFacts_new (hc : Child s p i e R P) {c : Cell} (hr : c.ref = R) (he : c.entry = e) :
    LinkFacts (childState s p i e R P) c := by
  have hnn : (childState s p i e R P).nearest c.entry.path = P := by rw [he]; exact hc.nearest_new
  constructor
  · rw [he, hc.previous]
    rcases hc.lastOf_cases with h | ⟨h, -⟩
    · left; rw [h]; rfl
    · right; rw [hc.live_ne hc.lastOf_ne_R]; exact h
  · left; rw [he, hc.next]; rfl
  · left; rw [he, hc.firstChild]; rfl
  · left; rw [he, hc.lastChild]; rfl
  · rw [he, hc.previous]
    rcases hc.lastOf_cases with h | ⟨h, -⟩
    · left; rw [h]; rfl
    · right; rw [hc.next_L h, hr]
  · left; rw [he, hc.next]; rfl
  · rw [he, hc.firstChild, hc.lastChild]
  · left; rw [he, hc.firstChild]; rfl
  · left; rw [he, hc.lastChild]; rfl
  · rw [hnn, he, hc.previous, hr]
    rcases hc.lastOf_cases with h | ⟨h, -⟩
    · right
      rw [hc.firstChild_P]
      cases hf : s.live (s.entryOf P).firstChild
      · rfl
      · have := hc.lastOf_live hf; rw [h] at this; cases this
    · left; left; exact (CapTableLemmas.live_iff.1 h).1
  · right; rw [hnn, hc.lastChild_P, hr]
  · rw [he, hc.next, chainFrom_of_not_live (not_live_none _)]; rfl

theorem linksMatch (hc : Child s p i e R P) : (childState s p i e R P).LinksMatch := by
  intro c hc' hfl
  obtain ⟨hl, he⟩ := hc.cell hc' hfl
  rw [linkOk_iff]
  rcases hl with hl | hl
  · exact hc.linkFacts_old hl he.symm
  · exact hc.linkFacts_new hl (by rw [← he, hl, hc.entryOf_R])

/-! ## The children -/

/-- A sum of counts over the tables is kept by an update of the links when the
counted property reads no link. -/
theorem update_sum {s : State} {q : EntryRef} {f : Entry → Entry} (hf : ∀ x, SameCore x (f x))
    (Q : Entry → Bool) (hQ : ∀ x y, SameCore x y → Q y = Q x) :
    ((s.update q f).tables.map (·.countP Q)).sum = (s.tables.map (·.countP Q)).sum := by
  cases hq : s.live q
  · rw [update_of_not_live f hq]
  · obtain ⟨x, hd, hu⟩ := update_of_live f hq
    rw [hu]
    have := sum_countP_setEntry s Q (by rw [← deref?_eq]; exact hd) (f x)
    rw [hQ x (f x) (hf x)] at this
    omega

theorem not_mem_childrenOf_R (hc : Child s p i e R P) {x : EntryRef} : x ∉ s.childrenOf R := by
  intro hx
  obtain ⟨d, -, -, hdn, -⟩ := CapTableLemmas.mem_childrenOf.1 hx
  rcases nearest_cases s d.entry.path with h | ⟨h, -⟩
  · rw [hdn] at h; have := hc.fill.notNone; rw [h] at this; cases this
  · rw [hdn, hc.fill.not_live_R] at h; cases h

theorem length_childrenOf_eq (hc : Child s p i e R P) (y : EntryRef) :
    ((childState s p i e R P).childrenOf y).length =
      (s.childrenOf y).length + if P = y then 1 else 0 := by
  obtain ⟨e₀, h0, hf0, -⟩ := hc.fill.old
  have hQ : ∀ (n : List EntryRef → EntryRef) (x z : Entry), SameCore x z →
      (z.filled && n z.path == y) = (x.filled && n x.path == y) := by
    intro n x z h; rw [h.filled, h.2.2.2.2.2.2.2.2.2]
  have hn : (childState s p i e R P).nearest = (s.setEntry p i e).nearest := by
    unfold childState
    rw [update_nearest' (linkParent_core _ _), update_nearest' (linkPrev_core _)]
  rw [length_childrenOf, length_childrenOf, hn]
  unfold childState
  rw [update_sum (linkParent_core _ _) _ (hQ _), update_sum (linkPrev_core _) _ (hQ _)]
  have h1 := sum_countP_setEntry s (fun x => x.filled && (s.setEntry p i e).nearest x.path == y) h0 e
  have h2 : (s.setEntry p i e).nearest e.path = P := by
    rw [hc.path]; simp [State.nearest, hc.fill.live_ne hc.parent_ne_R, hc.parent]
  simp only [hf0, Bool.false_and, Bool.false_eq_true, ite_false, Nat.add_zero, hc.fill.filled,
    Bool.true_and, h2, beq_iff_eq] at h1
  rw [h1]
  congr 1
  congr 1
  apply List.map_congr_left
  intro t ht
  apply List.countP_congr
  intro x hx
  obtain ⟨q, j, hqj⟩ := Fill.mem_tables_entry ht hx
  cases hxf : x.filled
  · simp
  · have hcx : (⟨q, j, x⟩ : Cell) ∈ s.cells := mk_mem_cells.2 hqj
    have := hc.fill.refs_ne hc.refs hcx hxf
    simp only [Bool.true_and]
    rw [hc.fill.nearest (fun z hz => this z (by simp [Entry.refs, hz]))]

theorem mem_childrenOf_eq (hc : Child s p i e R P) {x y : EntryRef} :
    x ∈ (childState s p i e R P).childrenOf y ↔ x ∈ s.childrenOf y ∨ (x = R ∧ P = y) := by
  rw [CapTableLemmas.mem_childrenOf, CapTableLemmas.mem_childrenOf]
  constructor
  · rintro ⟨d, hd, hdf, hdn, rfl⟩
    obtain ⟨hl, he⟩ := hc.cell hd hdf
    rcases hl with hl | hl
    · left
      obtain ⟨z, -, hzf, hzc, hzr, hze⟩ := live_cell hl
      refine ⟨_, hzc, hzf, ?_, hzr⟩
      rw [← he, hc.nearest_path hl, hze] at hdn
      exact hdn
    · right
      rw [← he, hl, hc.entryOf_R, hc.nearest_new] at hdn
      exact ⟨hl, hdn⟩
  · rintro (⟨d, hd, hdf, hdn, rfl⟩ | ⟨rfl, rfl⟩)
    · have hl := live_cell_ref hc.fill.wf hd hdf
      have hlt : (childState s p i e R P).live d.ref = true := by
        rw [hc.live_ne (hc.fill.ne_R_of_live hl)]; exact hl
      obtain ⟨z, -, hzf, hzc, hzr, hze⟩ := live_cell hlt
      refine ⟨_, hzc, hzf, ?_, hzr⟩
      rw [← hze, hc.nearest_path hl, entryOf_cell_ref hc.fill.wf hd]
      exact hdn
    · obtain ⟨z, -, hzf, hzc, hzr, hze⟩ := live_cell hc.live_R
      refine ⟨_, hzc, hzf, ?_, hzr⟩
      rw [← hze, hc.entryOf_R, hc.nearest_new]

/-- The children after the new entry: those of before, and the new entry
last among those of the parent. -/
theorem children_eq (hc : Child s p i e R P) {y : EntryRef} (hy : s.live y = true) :
    (childState s p i e R P).children y = s.children y ++ if y = P then [R] else [] := by
  unfold State.children
  by_cases hP : y = P
  · rw [hP, hc.firstChild_P]
    simp only [ite_true]
    split
    · rename_i hf
      have hfR := hc.fill.ne_R_of_live hf
      rw [hc.chain_eq hfR]
      have hL : lastOf s P ∈ s.chainFrom (s.entryOf P).firstChild s.filledCount := by
        obtain ⟨x, -, hfl0, hc0, href, -⟩ := live_cell hc.parent
        have h := (childrenOk_iff.1 (hc.children ⟨P.process.toNat, P.slot.toNat, x⟩ hc0 hfl0)).2.2
        unfold State.children at h
        rw [href] at h
        have hLl := hc.lastOf_live hf
        have hLe : lastOf s P = (s.entryOf P).lastChild := by
          rcases hc.lastOf_cases with h0 | ⟨_, h0⟩
          · rw [h0] at hLl; cases hLl
          · exact h0
        rw [← hLe] at h
        cases hg : (s.chainFrom (s.entryOf P).firstChild s.filledCount).getLast? with
        | none =>
          rw [hg] at h
          have := (CapTableLemmas.live_iff.1 hLl).1; rw [← h] at this; cases this
        | some z =>
          rw [hg] at h
          simp only [Option.getD_some] at h
          rw [← h]; exact List.mem_of_getLast? hg
      simp [hL]
    · rename_i hf
      rw [hc.filledCount_eq, chainFrom_of_live hc.live_R, hc.entryOf_R, hc.next,
        chainFrom_of_not_live (not_live_none _), chainFrom_of_not_live (Bool.eq_false_iff.2 hf)]
      rfl
  · simp only [hP, ite_false, List.append_nil]
    rw [hc.firstChild_eq hy hP, hc.chain_eq (hc.fill.refs_ne_live hc.refs hy _ (by simp [Entry.refs]))]
    have hL : lastOf s P ∉ s.chainFrom (s.entryOf y).firstChild s.filledCount := by
      intro hm
      have hn := nearest_of_mem_children hc.links hy hm
      have hLl := live_of_mem_chainFrom hm
      rcases hc.lastOf_cases with h0 | ⟨_, h0⟩
      · rw [h0] at hLl; cases hLl
      · rw [h0] at hn hLl
        exact hP (hn.symm.trans (hc.last_live hLl).2)
    simp [hL]

theorem childrenListed (hc : Child s p i e R P) : (childState s p i e R P).ChildrenListed := by
  intro c hc' hfl
  obtain ⟨hl, he⟩ := hc.cell hc' hfl
  rw [childrenOk_iff]
  rcases hl with hl | hl
  · obtain ⟨x, -, hxf, hxc, hxr, -⟩ := live_cell hl
    have h := childrenOk_iff.1 (hc.children _ hxc hxf)
    rw [hxr] at h
    obtain ⟨sl, sm, sg⟩ := h
    rw [hc.children_eq hl, hc.length_childrenOf_eq]
    by_cases hP : c.ref = P
    · simp only [hP, ite_true, List.length_append, List.length_singleton]
      rw [hP] at sl sm
      refine ⟨by rw [sl], ?_, ?_⟩
      · intro x hx
        rw [hc.mem_childrenOf_eq]
        rcases List.mem_append.1 hx with hx | hx
        · exact Or.inl (sm x hx)
        · exact Or.inr ⟨List.mem_singleton.1 hx, rfl⟩
      · rw [hc.lastChild_P]; simp
    · have hP' : P ≠ c.ref := Ne.symm hP
      simp only [hP, hP', ite_false, List.append_nil, Nat.add_zero]
      refine ⟨sl, ?_, ?_⟩
      · intro x hx; rw [hc.mem_childrenOf_eq]; exact Or.inl (sm x hx)
      · rw [hc.lastChild_eq hl hP]; exact sg
  · have hn : s.childrenOf R = [] := List.eq_nil_iff_forall_not_mem.2 (fun x => hc.not_mem_childrenOf_R)
    have hcR : (childState s p i e R P).children R = [] := by
      unfold State.children
      rw [hc.entryOf_R, hc.firstChild, chainFrom_of_not_live (not_live_none _)]
    rw [hl, hcR, hc.length_childrenOf_eq, hn, hc.entryOf_R, hc.lastChild]
    simp [hc.parent_ne_R]

end Child

end Krepi.Proofs.Capabilities.PlaceChildLemmas
