module

public import Krepi.Proofs.Creation.SpawnLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.CapFrameLemmas
import Krepi.Proofs.Capabilities.CapFillLemmas
import Krepi.Proofs.Capabilities.PlaceLemmas
import Krepi.Proofs.Capabilities.PlaceChildLemmas
import Krepi.Proofs.Capabilities.PlaceHoldsLemmas
import Krepi.Proofs.Capabilities.CloseLemmas
import Krepi.Proofs.Capabilities.InstallLemmas
import Krepi.Proofs.Capabilities.ComposedKernelLemmas

/-!
# Creation: the tables after a commit

What the steps of a commit (`SpawnLemmas.Steps`), with every initial capability ready before the
grants (`Ready`) and given by them (`Given`), make of the capability tables, read from the state
before the commit:

- the two first capabilities in the table of the creator, without a sibling (`Steps.new_entries`);
- every entry of another slot, but for the links that a copy changes (`Steps.other`), and the
  other slots of the child, which hold no capability (`Steps.child_unfilled`);
- the live references (`Steps.live`);
- the children of each entry of the creator, those of before and then its copies in the order of
  the grants (`Steps.children_at`), and of each live entry (`Steps.children`), which are those of
  before in every other table (`Steps.children_elsewhere`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Creation.SpawnTableLemmas

open Krepi.Spec.Capabilities
open Krepi.Spec.Creation (Grant)
open Krepi.Spec.Creation.FirstCaps (Spawn Spawned give)
open Krepi.Spec.Objects (Kernel Kind ObjectRef)
open Krepi.SpecProperties.Creation (unlinked)
open Krepi.Proofs.Objects
open Krepi.Proofs.Capabilities.CapTableLemmas Krepi.Proofs.Capabilities.CapFrameLemmas
open Krepi.Proofs.Capabilities.PlaceLemmas Krepi.Proofs.Capabilities.PlaceChildLemmas
open Krepi.Proofs.Capabilities.PlaceHoldsLemmas (linked_eq)
open Krepi.Proofs.Capabilities.CloseLemmas (resolveHandle_ok)
open Krepi.Proofs.Capabilities.ComposedKernelLemmas (epochOk_iff filledIn_pos)
open Krepi.Proofs.Creation.InstallEffectLemmas Krepi.Proofs.Creation.GiveLemmas
open Krepi.Proofs.Creation.SpawnLemmas

variable {c c' : Composed} {creator child : ObjectRef} {a : Spawn} {r : Spawned} {k : Kernel}
  {s s' s1 s2 s3 : State} {g : Grant} {i : Nat} {e : Entry}

/-! ## Entries and references of a process -/

/-- A live process sees each filled entry of its table. -/
private theorem view_filled (hh : s.EpochsMatch) (ha : s.alive child)
    (he : s.entry? child.slot.toNat i = some e) (hf : e.filled = true) : s.view child i = e := by
  obtain ⟨x, hx, -, hl⟩ := epochOk_iff.1 (hh _ (mk_mem_cells.2 he))
  obtain ⟨y, hy, hl'⟩ := alive_slot ha
  cases hx.symm.trans hy
  rw [view_eq he, ite_eq_left]
  exact ((liveAt_iff _ _).1 (hl hf)).2.symm.trans ((liveAt_iff _ _).1 hl').2

/-- The entry that a reference of a process names. -/
private theorem deref_refAt (hw : s.WellFormed) (hi : i < s.slots) (gen : UInt64) :
    s.deref? (refAt child i gen) = s.entry? child.slot.toNat i := by
  rw [deref?_eq]
  exact congrArg _ (toNat_ofNat16 (Nat.lt_of_lt_of_le hi (slots_le hw)))

/-- An entry that is not filled has no children, whatever the generation of the reference. -/
private theorem children_unfilled (hw : s.WellFormed)
    (he : s.entry? child.slot.toNat i = some e) (hf : e.filled = false) (gen : UInt64) :
    s.children (refAt child i gen) = [] :=
  children_of_empty hw ((deref_refAt hw (entry?_lt hw he).2 gen).trans he) hf

/-- The object table plays no part in the children. -/
private theorem children_kernel (c : Composed) (k : Kernel) (y : EntryRef) :
    ({ c with kernel := k } : Composed).state.children y = c.state.children y :=
  congrFun (children_of_tables (s := c.state)
    (s' := ({ c with kernel := k } : Composed).state) rfl) y

/-- A filled entry of the table of a live process is live at its generation. -/
private theorem live_filled (hw : s.WellFormed) (hh : s.EpochsMatch) (ha : s.alive child)
    (he : s.entry? child.slot.toNat i = some e) (hf : e.filled = true) :
    s.live (refAt child i e.generation) = true := by
  refine live_iff.2 ⟨cell_ref_isNone hw (mk_mem_cells.2 he), e,
    (deref_refAt hw (entry?_lt hw he).2 _).trans he, hf, ?_, rfl⟩
  have hv := view_filled hh ha he hf
  rw [view_eq he] at hv
  split at hv
  · assumption
  · rw [← hv] at hf; cases hf

/-- Grants keep the next sibling of a live entry without an ancestor. -/
private theorem gives_next {y : EntryRef} : ∀ (gs : List Grant) {s : State}, s.WellFormed →
    s.Holds → s.alive child → s.live y = true → (s.entryOf y).path = [] →
      gs.foldlM (fun s g => give s creator child g) s = .ok s' →
        (s'.entryOf y).next = (s.entryOf y).next
  | [], s, _, _, _, _, _, h => by rw [List.foldlM_nil, cap_pure_ok] at h; rw [h]
  | g :: gs, s, hw, hh, ha, hy, hp, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨t, h1, h2⟩ := cap_bind_ok.1 h
    obtain ⟨hg, hf, hG⟩ := give_ok hw hh ha h1
    obtain ⟨sl, q, hsl, hq⟩ := hf.charge
    rw [give_eq hw hh ha hg hsl hq] at h1
    have hc := hg.isChild hw hh ha (st := .usable) (.inl rfl)
    have hT : t.tables = (childState s child.slot.toNat g.slot.toNat
        (copyEntry s creator child g .usable) (copyRef s child g)
        (sourceRef s creator g)).tables := by
      cases h1
      simp only [placedState, addCount_tables, linked_eq hc.parent]
      rfl
    have hL : y ≠ lastOf s (sourceRef s creator g) := by
      intro e
      rcases hc.lastOf_cases with h3 | ⟨h3, h4⟩
      · rw [e, h3, not_live_none] at hy; cases hy
      · rw [h4] at h3
        have h5 := (hc.last_live h3).2
        rw [← h4, ← e, hp] at h5
        have h6 := hc.parent
        rw [← h5] at h6
        exact absurd h6 (by rw [show s.nearest [] = .none from rfl, not_live_none]; nofun)
    have e := entryOf_of_tables hT
    rw [gives_next gs hG.wellFormed hG.holds (hG.grown.alive ha) (hG.grown.live hy)
      (by rw [e, hc.path_eq hy, hp]) h2, e, hc.next_eq hy hL]

/-! ## The entries -/

/-- Slot `slot` of the table of `creator` holds in `c'` the first capability of the object `o` of
the kind `kd`, at the generation that the slot had in `c`, with no sibling. -/
def NewEntry (c c' : Composed) (creator : ObjectRef) (slot : UInt64) (kd : Kind)
    (o : ObjectRef) : Prop :=
  ∃ e, c'.state.entry? creator.slot.toNat slot.toNat = some e ∧
    unlinked e = placed c.state creator slot.toNat (firstCap kd o) .none ∧ e.next = .none

/-- The reference of slot `slot` of the table of `p` at the generation that `p` sees in `c`. -/
abbrev slotRef (c : Composed) (p : ObjectRef) (slot : UInt64) : EntryRef :=
  refAt p slot.toNat (c.state.view p slot.toNat).generation

namespace Steps

section One

variable (h : Steps c c' creator a r k s1 s2 s3)
include h

/-- The tables after a commit are those after the grants. -/
theorem final : c'.state = s3 := by
  rw [h.state]; rfl

/-- No step changes the number of slots of a table. -/
theorem slots_eq : s2.slots = c.state.slots ∧ c'.state.slots = c.state.slots := by
  have h1 : s2.slots = c.state.slots :=
    h.two.2.2.slots.trans (congrArg (·.record.capabilitySlots.toNat) h.occupied.caps)
  exact ⟨h1, by rw [final h, h.grown.slots, h1]⟩

/-- The two installations leave every entry but the two of the new capabilities. -/
theorem entry_two {q j : Nat} (hn : ¬ (q = creator.slot.toNat ∧
    (j = a.processSlot.toNat ∨ j = a.threadSlot.toNat))) :
    s2.entry? q j = c.state.entry? q j :=
  (h.second.other q j fun e => hn ⟨e.1, .inr e.2⟩).trans
    (h.first.other q j fun e => hn ⟨e.1, .inl e.2⟩)

/-- After the installations every slot of the table of the child is still vacant at generation
1. -/
theorem vacant_two (hi : i < c.state.slots) :
    s2.checkTarget r.child i = .ok () ∧ (s2.view r.child i).generation = 1 := by
  have e : s2.entry? r.child.slot.toNat i = c.state.entry? r.child.slot.toNat i :=
    entry_two h fun e => h.occupied.other e.1
  obtain ⟨h1, h2⟩ := h.occupied.vacant i hi
  refine ⟨(checkTarget_unlinked (by rw [e])).trans h1, ?_⟩
  rw [(unlinked_eq (view_unlinked (s := c.state) (by rw [e]))).2.1]; exact h2

/-- The slots of the handles of the two new capabilities. -/
theorem handles : Handle.slot r.process = a.processSlot.toNat ∧
    Handle.slot r.threadHandle = a.threadSlot.toNat := by
  have hw := h.occupied.wellFormed.1
  have hs := fun {i : Nat} (ht : c.state.checkTarget creator i = .ok ()) =>
    slot_make (g := (c.state.view creator i).generation.toNat) (Nat.lt_of_lt_of_le
      (target_lt (s := ({ c with kernel := k } : Composed).state) hw ht) (slots_le hw))
  rw [h.process, h.threadHandle]
  exact ⟨hs h.processVacant, hs h.threadVacant⟩

private theorem second_view :
    s1.view creator a.threadSlot.toNat = c.state.view creator a.threadSlot.toNat :=
  h.first.view_other fun e => h.slots (UInt64.toNat_inj.1 e.2.symm)

/-- The entries of a vacant slot of the creator before the commit have no children. -/
private theorem children_vacant (ht : c.state.checkTarget creator i = .ok ()) (gen : UInt64) :
    c.state.children (refAt creator i gen) = [] := by
  have hO := h.occupied
  have hw := hO.wellFormed.1
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (entry?_isSome_of_lt hw (alive_lt hw hO.creatorLive)
    (target_lt (s := ({ c with kernel := k } : Composed).state) hw ht))
  rw [← children_kernel c k]
  refine children_unfilled hw he (Bool.eq_false_iff.2 fun hf => ?_) gen
  have h1 := (checkTarget_ok ht).1
  rw [show c.state.view creator i = e from view_filled (s := ({ c with kernel := k } :
    Composed).state) hO.holds.1.1 hO.creatorLive he hf, hf] at h1
  cases h1

/-- The two installations leave the children of each entry, and the new ones have none. -/
private theorem children_two {y : EntryRef} (hy : s2.live y = true) :
    s2.children y = c.state.children y := by
  rcases (h.second.live y).1 hy with h1 | rfl
  · rw [h.second.children y h1]
    rcases (h.first.live y).1 h1 with h2 | rfl
    · exact (h.first.children y h2).trans (children_kernel c k y)
    · rw [h.first.leaf]; exact (children_vacant h h.processVacant _).symm
  · rw [h.second.leaf]; exact (children_vacant h h.threadVacant _).symm

/-- The live references after the installations: those before the commit and the two new ones. -/
theorem live_two (y : EntryRef) : s2.live y = true ↔ c.state.live y = true ∨
    y = slotRef c creator a.processSlot ∨ y = slotRef c creator a.threadSlot := by
  rw [h.second.live, h.first.live, second_view h, or_assoc]
  exact .rfl

private theorem copyRef_eq (hR : Ready s2 creator r.child g) :
    copyRef s2 r.child g = refAt r.child g.slot.toNat 1 := by
  have := target_lt h.second.wellFormed hR.target
  rw [(slots_eq h).1] at this
  unfold copyRef; rw [(vacant_two h this).2]

end One

variable (h : Steps c c' creator a r k s1 s2 s3)
  (hR : ∀ g ∈ a.initial r.process r.threadHandle, Ready s2 creator r.child g)
  (hG : Given s2 s3 creator r.child (a.initial r.process r.threadHandle))
include h hG

/-- Every entry but the two new ones of the creator and the copies of the child is as before the
commit, but for the links that a copy of it, or of its parent, changes. -/
theorem other {q j : Nat} (hn : ¬ (q = creator.slot.toNat ∧
    (j = a.processSlot.toNat ∨ j = a.threadSlot.toNat)))
    (hc : ∀ g ∈ a.initial r.process r.threadHandle,
      ¬ (q = r.child.slot.toNat ∧ j = g.slot.toNat)) :
    (c'.state.entry? q j).map unlinked = (c.state.entry? q j).map unlinked := by
  rw [final h, hG.other q j hc, entry_two h hn]

/-- A slot of the child that no initial capability takes holds none. -/
theorem child_unfilled (hj : ∀ g ∈ a.initial r.process r.threadHandle, i ≠ g.slot.toNat)
    (he : c'.state.entry? r.child.slot.toNat i = some e) : e.filled = false := by
  have h1 := other h hG (q := r.child.slot.toNat) (j := i) (fun e => h.occupied.other e.1)
    fun g hg e => hj g hg e.2
  rw [he] at h1
  obtain ⟨e₀, h2, h3⟩ := Option.map_eq_some_iff.1 h1.symm
  rw [← unlinked_filled h3]
  refine Bool.eq_false_iff.2 fun hf => ?_
  have := filledIn_pos (mk_mem_cells.2 h2) hf
  rw [h.occupied.empty] at this
  exact Nat.lt_irrefl _ this

/-- The two new capabilities of the creator, to the child and to its thread. -/
theorem new_entries : NewEntry c c' creator a.processSlot .process r.child ∧
    NewEntry c c' creator a.threadSlot .thread r.thread := by
  have hw := h.second.wellFormed
  have key : ∀ (slot : UInt64) kd o, s2.entry? creator.slot.toNat slot.toNat =
      some (placed c.state creator slot.toNat (firstCap kd o) .none) →
        NewEntry c c' creator slot kd o := by
    intro slot kd o h1
    have ho := h.occupied
    have h2 := hG.other creator.slot.toNat slot.toNat fun g _ e => ho.other e.1.symm
    rw [h1] at h2
    obtain ⟨e, h3, h4⟩ := Option.map_eq_some_iff.1 h2
    refine ⟨e, by rw [final h]; exact h3, h4, ?_⟩
    have hy := live_filled hw h.second.holds.1 (h.two.2.2.alive ho.creatorLive) h1 rfl
    have hr : ∀ {t : State} {x : Entry}, t.WellFormed →
        t.entry? creator.slot.toNat slot.toNat = some x →
          ∀ gen, t.entryOf (refAt creator slot.toNat gen) = x := fun ht hx gen => by
      rw [entryOf_eq, deref_refAt ht (entry?_lt ht hx).2, hx]; rfl
    have h5 := gives_next _ hw h.second.holds (h.two.2.2.alive ho.childLive) hy
      (by rw [hr hw h1]; rfl) h.grants
    rwa [hr h.wellFormed h3, hr hw h1] at h5
  refine ⟨key _ _ _ ?_, key _ _ _ ?_⟩
  · rw [h.second.other _ _ fun e => h.slots (UInt64.toNat_inj.1 e.2), h.first.entry]; rfl
  · rw [h.second.entry]; unfold placed; rw [second_view h]

include hR

/-- The live references after a commit: those before it, the two new ones of the creator and those
of the copies of the child, at generation 1. -/
theorem live (y : EntryRef) : c'.state.live y = true ↔ c.state.live y = true ∨
    y = slotRef c creator a.processSlot ∨ y = slotRef c creator a.threadSlot ∨
      ∃ g ∈ a.initial r.process r.threadHandle, y = refAt r.child g.slot.toNat 1 := by
  rw [final h, hG.live, live_two h, List.mem_map, or_assoc, or_assoc]
  refine or_congr_right (or_congr_right (or_congr_right (exists_congr fun g =>
    and_congr_right fun hg => ?_)))
  rw [copyRef_eq h (hR g hg), eq_comm]

/-- The children of an entry that is live after the installations: those before the commit, and
then its copies in the order of the grants. -/
theorem children {y : EntryRef} (hy : s2.live y = true) : c'.state.children y =
    c.state.children y ++ ((a.initial r.process r.threadHandle).filter fun g =>
      sourceRef s2 creator g == y).map fun g => refAt r.child g.slot.toNat 1 := by
  rw [final h, hG.children y hy, children_two h hy]
  exact congrArg _ (List.map_congr_left fun g hg => copyRef_eq h (hR g (List.mem_filter.1 hg).1))

/-- The children of a live entry of another table are those before the commit. -/
theorem children_elsewhere {y : EntryRef} (hy : c.state.live y = true)
    (hp : y.process ≠ creator.slot) : c'.state.children y = c.state.children y := by
  rw [children h hR hG ((live_two h y).2 (.inl hy)), List.filter_eq_nil_iff.2 ?_]
  · exact List.append_nil _
  · exact fun g _ e => hp (congrArg (·.process) (beq_iff_eq.1 e)).symm

/-- The children of the entry of each slot of the creator: those before the commit, and then the
copies of the initial capabilities whose source is that slot, in their order. -/
theorem children_at (he : c'.state.entry? creator.slot.toNat i = some e) :
    c'.state.children (refAt creator i e.generation) =
      c.state.children (refAt creator i e.generation) ++
        ((a.initial r.process r.threadHandle).filter (Handle.slot ·.source == i)).map
          fun g => refAt r.child g.slot.toNat 1 := by
  have hO := h.occupied
  have hw := h.second.wellFormed
  have ha := h.two.2.2.alive hO.creatorLive
  rw [final h] at he
  have h0 := hG.other creator.slot.toNat i fun g _ e => hO.other e.1.symm
  rw [he] at h0
  obtain ⟨e₂, h1, h2⟩ := Option.map_eq_some_iff.1 h0.symm
  have hv : ∀ g ∈ a.initial r.process r.threadHandle, Handle.slot g.source = i →
      sourceOf s2 creator g = e₂ ∧ e₂.filled = true := fun g hg hi => by
    obtain ⟨-, -, h3, -, h4, -⟩ := resolveHandle_ok (hR g hg).source
    rw [hi, h1] at h3
    rw [Option.some.inj h3]
    exact ⟨rfl, by unfold Entry.filled; rw [h4]⟩
  cases hf : e.filled
  · have h3 : c.state.children (refAt creator i e.generation) = [] := by
      have hw0 := hO.wellFormed.1
      have hi := (entry?_lt h.wellFormed he).2
      rw [h.grown.slots, h.two.2.2.slots] at hi
      obtain ⟨e₀, h3⟩ := Option.isSome_iff_exists.1
        (entry?_isSome_of_lt hw0 (alive_lt hw0 hO.creatorLive) hi)
      rw [← children_kernel c k]
      refine children_unfilled hw0 h3 (Bool.eq_false_iff.2 fun hf0 => ?_) _
      obtain ⟨x, h4, h5⟩ := (h.two.2.2.trans h.grown).entry _ _ _ h3 hf0
      rw [he, Option.some.injEq] at h4
      rw [← h4] at h5
      rw [← unlinked_filled h5, hf] at hf0; cases hf0
    rw [h3, final h, children_unfilled h.wellFormed he hf, List.filter_eq_nil_iff.2 ?_]
    · rfl
    · intro g hg hi
      have := (hv g hg (by simpa using hi)).2
      rw [unlinked_filled h2, hf] at this; cases this
  · have hf2 := (unlinked_filled h2).trans hf
    have hgen := (unlinked_eq h2).2.1
    have hy := live_filled hw h.second.holds.1 ha h1 hf2
    rw [hgen] at hy
    rw [children h hR hG hy]
    refine congrArg (fun l => c.state.children _ ++ List.map _ l) (List.filter_congr fun g hg => ?_)
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    refine ⟨fun hs => ?_, fun hi => ?_⟩
    · have h3 := congrArg (·.slot.toNat) hs
      have h4 := Nat.lt_of_lt_of_le (entry?_lt hw h1).2 (slots_le hw)
      have h5 := Nat.lt_of_lt_of_le (resolveHandle_ok (hR g hg).source).2.1 (slots_le hw)
      simpa only [sourceRef, refAt, toNat_ofNat16 h4, toNat_ofNat16 h5] using h3
    · unfold sourceRef; rw [(hv g hg hi).1, hi, hgen]

end Steps

end Krepi.Proofs.Creation.SpawnTableLemmas
