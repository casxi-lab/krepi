module

public import Krepi.SpecProperties.Capabilities.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CapTableLemmas

/-!
# Capabilities: changes of the `moving` of an entry

`erase` clears the `moving` of every entry. The liveness, the freshness, the
reservations, the nearest live ancestors, the chains, the children and the
counts of filled entries read no `moving`, so they are those of the state
after `erase`; so are the eight invariants that read no `moving` (all but the
fresh references, the marks and the moves: `erase_iff`). An update that
changes only the `moving` of an entry leaves `erase` unchanged
(`erase_update`), so it keeps those eight (`moving_keeps`) and a well-formed
state (`moving_wellFormed`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Capabilities.PlaceMovingLemmas

open Krepi.Spec.Capabilities
open Krepi.Proofs.Capabilities.CapTableLemmas

/-- An entry with no `moving`. -/
def eraseE (e : Entry) : Entry := { e with moving := .none }

/-- A cell with no `moving`. -/
def eraseC (c : Cell) : Cell := ⟨c.process, c.slot, eraseE c.entry⟩

/-- The state with no `moving` in any entry. -/
def erase (s : State) : State := { s with tables := s.tables.map (·.map eraseE) }

section Erase

variable {s : State}

@[simp] theorem eraseE_fields (e : Entry) :
    (eraseE e).state = e.state ∧ (eraseE e).generation = e.generation ∧
      (eraseE e).epoch = e.epoch ∧ (eraseE e).kind = e.kind ∧ (eraseE e).rights = e.rights ∧
      (eraseE e).revocation = e.revocation ∧ (eraseE e).object = e.object ∧
      (eraseE e).badge = e.badge ∧ (eraseE e).path = e.path ∧ (eraseE e).previous = e.previous ∧
      (eraseE e).next = e.next ∧ (eraseE e).firstChild = e.firstChild ∧
      (eraseE e).lastChild = e.lastChild ∧ (eraseE e).filled = e.filled := by
  simp [eraseE, Entry.filled]

@[simp] theorem eraseC_fields (c : Cell) : (eraseC c).process = c.process ∧
    (eraseC c).slot = c.slot ∧ (eraseC c).entry = eraseE c.entry ∧ (eraseC c).ref = c.ref :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Two entries equal but for `moving` have the same state and path. -/
theorem eraseE_eq {x y : Entry} (h : eraseE x = eraseE y) : x.state = y.state ∧ x.path = y.path := by
  have h1 := congrArg Entry.state h
  have h2 := congrArg Entry.path h
  simp only [eraseE_fields] at h1 h2
  exact ⟨h1, h2⟩

@[simp] theorem erase_objects : (erase s).objects = s.objects := rfl
@[simp] theorem erase_counts : (erase s).counts = s.counts := rfl

theorem erase_getD (p : Nat) : (erase s).tables.getD p [] = (s.tables.getD p []).map eraseE := by
  simp only [erase, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases s.tables[p]? <;> rfl

theorem erase_entry? (p i : Nat) : (erase s).entry? p i = (s.entry? p i).map eraseE := by
  simp only [State.entry?, erase_getD, List.getElem?_map]

theorem erase_deref? (r : EntryRef) : (erase s).deref? r = (s.deref? r).map eraseE :=
  erase_entry? _ _

theorem erase_live : (erase s).live = s.live := by
  funext r; unfold State.live; rw [erase_deref?]; cases s.deref? r <;> rfl

theorem erase_fresh : (erase s).fresh = s.fresh := by
  funext r; unfold State.fresh; rw [erase_deref?]; cases s.deref? r <;> rfl

theorem erase_reservedAt : (erase s).reservedAt = s.reservedAt := by
  funext r; unfold State.reservedAt; rw [erase_deref?]; cases s.deref? r <;> rfl

theorem erase_entryOf (r : EntryRef) : (erase s).entryOf r = eraseE (s.entryOf r) := by
  unfold State.entryOf; rw [erase_deref?]; cases s.deref? r <;> rfl

theorem erase_liveOrNone : (erase s).liveOrNone = s.liveOrNone := by
  funext r; simp only [State.liveOrNone, erase_live]

theorem erase_nearest : (erase s).nearest = s.nearest := by
  funext l; simp only [State.nearest, erase_live]

theorem erase_filledCount : (erase s).filledCount = s.filledCount := by
  simp only [filledCount_eq, erase, List.map_map, Function.comp_def, List.countP_map]; rfl

theorem erase_filledIn (p : Nat) : (erase s).filledIn p = s.filledIn p := by
  simp only [filledIn_eq, erase_getD, List.countP_map, Function.comp_def]; rfl

theorem erase_chainFrom (n : Nat) (q : EntryRef) : (erase s).chainFrom q n = s.chainFrom q n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih => simp only [State.chainFrom, erase_live, erase_entryOf, ih]; rfl

theorem erase_cells : (erase s).cells = s.cells.map eraseC := by
  simp only [State.cells, erase, List.zipIdx_map, List.flatMap_map, List.map_flatMap, List.map_map,
    Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq]
  rfl

theorem erase_childrenOf (r : EntryRef) : (erase s).childrenOf r = s.childrenOf r := by
  simp only [State.childrenOf, State.filledCells, erase_cells, erase_nearest, List.filter_map,
    List.map_map, Function.comp_def]
  rfl

theorem erase_holders (q : Krepi.Spec.Objects.Pool) (i : Nat) :
    (erase s).holders q i = s.holders q i := by
  simp only [holders_eq, erase, List.map_map, Function.comp_def, List.countP_map]; rfl

/-- The eight invariants that read no `moving` hold of a state exactly when
they hold after `erase`. -/
theorem erase_iff :
    ((erase s).EpochsMatch ↔ s.EpochsMatch) ∧ ((erase s).ObjectsFresh ↔ s.ObjectsFresh) ∧
      ((erase s).LinksMatch ↔ s.LinksMatch) ∧ ((erase s).ChildrenListed ↔ s.ChildrenListed) ∧
      ((erase s).PathsMatch ↔ s.PathsMatch) ∧ ((erase s).Attenuated ↔ s.Attenuated) ∧
      ((erase s).Counted ↔ s.Counted) ∧ ((erase s).UsageCovers ↔ s.UsageCovers) := by
  have hl : (erase s).tables.length = s.tables.length := List.length_map _
  simp only [State.EpochsMatch, State.ObjectsFresh, State.LinksMatch, State.ChildrenListed,
    State.PathsMatch, State.Attenuated, State.Counted, State.UsageCovers, erase_cells,
    List.forall_mem_map, State.epochOk, State.objectFresh, State.linkOk, State.childrenOk,
    State.children, State.pathOk, State.attenuated, State.usageOk, State.countAt, erase_live,
    erase_entryOf, erase_nearest, erase_chainFrom, erase_filledCount, erase_childrenOf,
    erase_holders, erase_filledIn, erase_objects, erase_counts, eraseE_fields, eraseC_fields, hl,
    erase_liveOrNone, iff_self, and_self]

theorem erase_setEntry (p i : Nat) (e : Entry) :
    erase (s.setEntry p i e) = (erase s).setEntry p i (eraseE e) := by
  simp only [erase, State.setEntry, List.map_set, State.mk.injEq, true_and, and_true]
  congr 1
  rw [← erase_getD (s := s)]; rfl

theorem setEntry_self {p i : Nat} {e : Entry} (h : s.entry? p i = some e) : s.setEntry p i e = s := by
  obtain ⟨o, t, c⟩ := s
  simp only [State.setEntry, State.entry?, List.getD_eq_getElem?_getD] at h ⊢
  cases hp : t[p]? with
  | none => simp [hp] at h
  | some row =>
    simp only [hp, Option.getD_some] at h ⊢
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
    obtain ⟨hp', rfl⟩ := List.getElem?_eq_some_iff.1 hp
    simp

/-- An update that changes only the `moving` of an entry leaves `erase`
unchanged. -/
theorem erase_update {q : EntryRef} {f : Entry → Entry} (hf : ∀ x, eraseE (f x) = eraseE x) :
    erase (s.update q f) = erase s := by
  unfold State.update
  split
  · rename_i e hd
    split
    · rw [erase_setEntry, hf, setEntry_self]
      rw [erase_entry?, ← deref?_eq, hd]; rfl
    · rfl
  · rfl

end Erase

section Moving

variable {s : State} {q : EntryRef} {f : Entry → Entry}

/-- An update that changes only the `moving` of an entry keeps the eight
invariants that read no `moving`, and the liveness, the freshness, the
reservations and the filled entries of each table. -/
theorem moving_keeps (hf : ∀ x, eraseE (f x) = eraseE x) :
    (s.EpochsMatch → (s.update q f).EpochsMatch) ∧ (s.ObjectsFresh → (s.update q f).ObjectsFresh) ∧
      (s.LinksMatch → (s.update q f).LinksMatch) ∧
      (s.ChildrenListed → (s.update q f).ChildrenListed) ∧
      (s.PathsMatch → (s.update q f).PathsMatch) ∧ (s.Attenuated → (s.update q f).Attenuated) ∧
      (s.Counted → (s.update q f).Counted) ∧ (s.UsageCovers → (s.update q f).UsageCovers) := by
  have a := erase_iff (s := s)
  have b := erase_iff (s := s.update q f)
  rw [erase_update hf] at b
  exact ⟨fun h => b.1.1 (a.1.2 h), fun h => b.2.1.1 (a.2.1.2 h), fun h => b.2.2.1.1 (a.2.2.1.2 h),
    fun h => b.2.2.2.1.1 (a.2.2.2.1.2 h), fun h => b.2.2.2.2.1.1 (a.2.2.2.2.1.2 h),
    fun h => b.2.2.2.2.2.1.1 (a.2.2.2.2.2.1.2 h), fun h => b.2.2.2.2.2.2.1.1 (a.2.2.2.2.2.2.1.2 h),
    fun h => b.2.2.2.2.2.2.2.1 (a.2.2.2.2.2.2.2.2 h)⟩

theorem moving_live (hf : ∀ x, eraseE (f x) = eraseE x) : (s.update q f).live = s.live := by
  rw [← erase_live, erase_update hf, erase_live]

theorem moving_fresh (hf : ∀ x, eraseE (f x) = eraseE x) : (s.update q f).fresh = s.fresh := by
  rw [← erase_fresh, erase_update hf, erase_fresh]

theorem moving_reservedAt (hf : ∀ x, eraseE (f x) = eraseE x) :
    (s.update q f).reservedAt = s.reservedAt := by
  rw [← erase_reservedAt, erase_update hf, erase_reservedAt]

theorem moving_filledIn (hf : ∀ x, eraseE (f x) = eraseE x) (p : Nat) :
    (s.update q f).filledIn p = s.filledIn p := by
  rw [← erase_filledIn, erase_update hf, erase_filledIn]

/-- The entry of every reference after an update of `moving` alone: the same
but for its `moving`. -/
theorem moving_entryOf (hf : ∀ x, eraseE (f x) = eraseE x) (r : EntryRef) :
    eraseE ((s.update q f).entryOf r) = eraseE (s.entryOf r) := by
  rw [← erase_entryOf, erase_update hf, erase_entryOf]

theorem eraseE_shaped {e : Entry} (h : e.filled = true) : (eraseE e).shaped = e.shaped := by
  have h' : (eraseE e).filled = true := h
  unfold Entry.shaped; rw [h, h']; rfl

/-- An update of `moving` alone keeps the state well-formed. -/
theorem moving_wellFormed (hf : ∀ x, eraseE (f x) = eraseE x) (hw : s.WellFormed) :
    (s.update q f).WellFormed := by
  cases hq : s.live q
  · rw [update_of_not_live f hq]; exact hw
  obtain ⟨e, hd, hfl, hc, -, -⟩ := live_cell hq
  obtain ⟨e', hd', hu⟩ := update_of_live f hq
  rw [hd] at hd'; cases hd'
  rw [hu]
  have hst : (f e).state = e.state := by have := congrArg Entry.state (hf e); exact this
  have hfe : (f e).filled = true := by unfold Entry.filled at hfl ⊢; rw [hst]; exact hfl
  refine wellFormed_setEntry hw _ _ ?_
  rw [← eraseE_shaped hfe, hf, eraseE_shaped hfl]
  exact hw.2.2.2.2 _ hc

end Moving

end Krepi.Proofs.Capabilities.PlaceMovingLemmas
