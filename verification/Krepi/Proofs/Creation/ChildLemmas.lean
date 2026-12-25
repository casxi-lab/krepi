module

public import Krepi.Proofs.Creation.CommitStateLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.CloseLemmas
import Krepi.Proofs.Creation.CommitLemmas
import Krepi.Proofs.Creation.SpawnTableLemmas

/-!
# Creation: the initial capabilities of a child

What a commit gives a new child, read from its result (`CommitStateLemmas.Commit`):

- the initial capabilities are those that the staged record lists, in the same order
  (`initial_slots`), each a usable copy of an entry of the creator (`copied`), and no other slot of
  the child holds a capability (`slot_empty`);
- every entry of another table, but the two new ones of the creator, is as before, except the links
  that a copy changes (`entry_other`);
- the children of an entry of the creator are those of before and then its copies
  (`children_copies`);
- no older capability names the child, so that its right to create comes from the mask of its
  process alone (`create_iff`).

`child_starts_with_given` puts them together. Mathlib is imported so that the gate counts the
heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Creation.ChildLemmas

open Krepi.Spec
open Krepi.Spec.Creation
open Krepi.Spec.Capabilities (Composed Entry EntryRef refAt)
open Krepi.Spec.Objects (ObjectRef Slot)
open Krepi.SpecProperties.Creation
open Krepi.Proofs.Capabilities.CapTableLemmas (mk_mem_cells)
open Krepi.Proofs.Capabilities.CloseLemmas (resolveHandle_ok)
open Krepi.Proofs.Creation.CommitStateLemmas
open Krepi.Proofs.Creation.InstallEffectLemmas (target_lt unlinked_eq)
open Krepi.Proofs.Creation.LinkLemmas (slot_of_objectAt)
open Krepi.Proofs.Creation.SpawnLemmas (firstCap mem_initial)
open Krepi.Proofs.Creation.SpawnTableLemmas (NewEntry)

variable {s : State} {decode : ClassDecoding} {creator thread : ObjectRef} {a : CommitArguments}
  {now : UInt64} {k : Checked} {caps : Composed} {new : FirstCaps.Spawned} {y : Slot} {g : Grant}
  {i : Nat}

/-- The initial capabilities that a commit gives, from the handles of the two new capabilities of
the creator. -/
abbrev initialOf (k : Checked) (new : FirstCaps.Spawned) : List Grant :=
  (layerArgs k).initial new.process new.threadHandle

section

variable (h : Commit s decode creator thread a k caps new y)
include h

/-! ## The slots -/

/-- The two new capabilities of the creator are in the slots that were staged, as their handles
name them. -/
theorem handles : Capabilities.Handle.slot new.process = k.staged.request.processSlot.toNat ∧
    Capabilities.Handle.slot new.threadHandle = k.staged.request.threadSlot.toNat := by
  obtain ⟨_, _, _, _, _, _, hS, -⟩ := h.layer
  exact SpawnTableLemmas.Steps.handles hS

/-- The slot of the source and the slot in the child of each initial capability are those that
`initialSlots` lists, in the same order. -/
theorem initial_slots : (initialOf k new).map (fun g =>
    (Capabilities.Handle.slot g.source, g.slot.toNat)) = initialSlots k.staged := by
  obtain ⟨h1, h2⟩ := handles h
  unfold initialSlots initialOf FirstCaps.Spawn.initial layerArgs
  rw [List.map_append]
  refine congrArg (· ++ k.staged.grants.map fun g => (g.source.toNat % 65536, g.slot.toNat)) ?_
  by_cases m1 : k.staged.request.processMask = 0 <;>
    by_cases m2 : k.staged.request.threadMask = 0 <;>
      simp [m1, m2, h1, h2, PROCESS_SLOT, THREAD_SLOT]

/-- The slot of an initial capability is a slot of the tables. -/
theorem slot_lt (hg : g ∈ initialOf k new) : g.slot.toNat < caps.state.slots := by
  obtain ⟨_, _, _, _, _, _, hS, hR, -⟩ := h.layer
  obtain ⟨h1, h2⟩ := SpawnTableLemmas.Steps.slots_eq hS
  rw [h2, ← h1]
  exact target_lt hS.second.wellFormed (hR g hg).target

/-- **Each initial capability is a copy**: its slot of the child holds one of the entry of its
source, with its rights. -/
theorem copied (hg : g ∈ initialOf k new) :
    Copied (after s creator thread a now k caps new y).core creator new.child
      (Capabilities.Handle.slot g.source) g.rights g.slot := by
  have hlt := slot_lt h hg
  obtain ⟨_, _, _, _, _, _, hS, hR, hG, -⟩ := h.layer
  rw [(SpawnTableLemmas.Steps.slots_eq hS).2] at hlt
  obtain ⟨e, e₀, h1, h2, -, -, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ :=
    hG.copied hS.second.wellFormed hS.second.holds.2.2.1 hR hg
  rw [← SpawnTableLemmas.Steps.final hS] at h1 h2 c10
  refine ⟨e, h1, e₀, h2, refAt creator (Capabilities.Handle.slot g.source) e₀.generation, ?_, c1,
    c2.trans (SpawnTableLemmas.Steps.vacant_two hS hlt).2, c3, c4, c5, c6, c7, c8, c9, c10⟩
  exact congrArg (Option.map fun e : Entry =>
    refAt creator (Capabilities.Handle.slot g.source) e.generation) h2

/-- A slot of the child that no initial capability takes holds no capability. -/
theorem slot_empty (hi : ∀ g ∈ initialOf k new, i ≠ g.slot.toNat) :
    (caps.state.entry? new.child.slot.toNat i).all (!·.filled) = true := by
  obtain ⟨_, _, _, _, _, _, hS, -, hG, -⟩ := h.layer
  cases he : caps.state.entry? new.child.slot.toNat i with
  | none => rfl
  | some e => simp [SpawnTableLemmas.Steps.child_unfilled hS hG hi he]

/-- Every entry of another table than that of the child, but the two new ones of the creator, is
as before the commit, except the links that a copy changes. -/
theorem entry_other (p i : Nat) :
    (p = creator.slot.toNat ∧
      (i = k.staged.request.processSlot.toNat ∨ i = k.staged.request.threadSlot.toNat)) ∨
    p = new.child.slot.toNat ∨
      (caps.state.entry? p i).map unlinked = (s.core.caps.state.entry? p i).map unlinked := by
  obtain ⟨_, _, _, _, _, _, hS, -, hG, -⟩ := h.layer
  refine Decidable.or_iff_not_imp_left.2 fun h1 => Decidable.or_iff_not_imp_left.2 fun h2 => ?_
  exact SpawnTableLemmas.Steps.other hS hG h1 fun _ _ e => h2 e.1

/-- **The children of an entry of the creator** after a commit: those of before, and then its
copies in the order in which the commit makes them. -/
theorem children_copies {r : EntryRef}
    (hr : r ∈ entryRef (after s creator thread a now k caps new y).core creator i) :
    caps.state.children r = s.core.caps.state.children r ++
      ((initialSlots k.staged).filter (·.1 = i)).map fun x =>
        ⟨new.child.slot, new.child.generation, UInt16.ofNat x.2, 1⟩ := by
  rw [← initial_slots h, List.filter_map, List.map_map]
  obtain ⟨_, _, _, _, _, _, hS, hR, hG, -⟩ := h.layer
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hr
  exact SpawnTableLemmas.Steps.children_at hS hR hG he

/-! ## The right to create -/

/-- No capability to a process from before a commit names the child: the slot of the child was free,
and a reference to an object of a free slot is older than the generation of the slot. -/
theorem object_ne (hf : FirstCaps.Holds s.core.caps) {q j : Nat} {e : Entry}
    (he : s.core.caps.state.entry? q j = some e) (hfl : e.filled = true) (hk : e.kind = .process) :
    e.object ≠ new.child := by
  intro ho
  obtain ⟨_, _, _, _, _, x, -, -, -, hF, -, hp, -⟩ := h.layer
  have h1 := hf.1.2.1.2.1 _ (mk_mem_cells.2 he) hfl
  have h2 : s.core.caps.state.objects.slot? .process new.child.slot.toNat = some x :=
    hF.processVacant
  have h3 : new.child.generation = x.generation := congrArg ObjectRef.generation hp
  simp only [Capabilities.State.objectFresh, hk, ho, Capabilities.objectKind, Objects.Kind.pool?,
    h2, h3, hF.processFree] at h1
  simp at h1

/-- **The child can create exactly when the mask of its process has CREATE**: the capabilities of
the child to its own process are copies of the new one of the creator. -/
theorem create_iff (hf : FirstCaps.Holds s.core.caps) :
    (∃ i < caps.state.slots, ∃ e ∈ caps.state.entry? new.child.slot.toNat i,
      e.state = .usable ∧ e.kind = .process ∧ e.object = new.child ∧
        16 &&& e.rights.toNat = 16) ↔ 16 ≤ k.staged.request.processMask.toNat := by
  obtain ⟨⟨e₁, a1, a2, -⟩, ⟨e₂, b1, b2, -⟩⟩ : NewEntry s.core.caps caps creator
      k.staged.request.processSlot .process new.child ∧ NewEntry s.core.caps caps creator
      k.staged.request.threadSlot .thread new.thread := by
    obtain ⟨_, _, _, _, _, _, hS, -, hG, -⟩ := h.layer
    exact SpawnTableLemmas.Steps.new_entries hS hG
  obtain ⟨hp, ht⟩ := handles h
  obtain ⟨-, -, -, a3, -, -, a4, -⟩ := unlinked_eq (e := Capabilities.PlaceLemmas.placed
    s.core.caps.state creator _ (firstCap .process new.child) .none) a2
  obtain ⟨-, -, -, b3, -⟩ := unlinked_eq (e := Capabilities.PlaceLemmas.placed
    s.core.caps.state creator _ (firstCap .thread new.thread) .none) b2
  constructor
  · rintro ⟨i, -, e, he, hu, hk, ho, hb⟩
    have hfl : e.filled = true := by unfold Entry.filled; rw [hu]
    by_cases hi : ∀ g ∈ initialOf k new, i ≠ g.slot.toNat
    · have := slot_empty h hi
      rw [Option.mem_def.1 he] at this
      simp [hfl] at this
    simp only [Classical.not_forall, Decidable.not_not] at hi
    obtain ⟨g, hg, rfl⟩ := hi
    obtain ⟨e', c1, e₀, c2, -, -, -, -, -, c3, -, -, c4, c5, -⟩ := copied (now := 0) h hg
    cases he.symm.trans c1
    rcases mem_initial.1 hg with ⟨rfl, -⟩ | ⟨rfl, -⟩ | hg
    · rw [← hb, c3]; exact Nat.and_le_right
    · rw [ht] at c2
      cases b1.symm.trans c2
      exact nomatch b3.symm.trans (c4.symm.trans hk)
    · obtain ⟨⟨j, x⟩, hx, -⟩ := h.checked.sources g hg
      obtain ⟨rfl, -, hx, -, hxu, -⟩ := resolveHandle_ok hx
      have hxf : x.filled = true := by unfold Entry.filled; rw [hxu]
      obtain ⟨x', d1, d2⟩ := CommitLemmas.kept h _ _ x hx hxf
      cases d1.symm.trans c2
      obtain ⟨-, -, -, d3, -, -, d4, -⟩ := unlinked_eq d2
      exact absurd (d4.symm.trans (c5.symm.trans ho))
        (object_ne h hf hx hxf (d3.symm.trans (c4.symm.trans hk)))
  · intro hm
    have hg : (⟨new.process, k.staged.request.processMask, PROCESS_SLOT⟩ : Grant) ∈
        initialOf k new := mem_initial.2 (.inl ⟨rfl, fun e => by
      rw [show k.staged.request.processMask = 0 from e] at hm; exact absurd hm (by decide)⟩)
    obtain ⟨e, c1, e₀, c2, -, -, c0, -, -, c3, -, -, c4, c5, -⟩ := copied (now := 0) h hg
    rw [hp] at c2
    cases a1.symm.trans c2
    have h1 := h.fits.1
    simp only [Staged.shaped, Bool.and_eq_true, decide_eq_true_eq] at h1
    refine ⟨_, slot_lt h hg, e, c1, c0, c4.trans a3, c5.trans a4, ?_⟩
    rw [c3]
    exact (by decide : ∀ m < 32, 16 ≤ m → 16 &&& m = 16) _ h1.1.1.1.1.2 hm

end

/-! ## The property -/

/-- **A child starts with what its creator gives it.** -/
theorem child_starts_with_given : ChildStartsWithGiven := by
  intro s s' decode creator thread a now step hf hs _ e
  obtain ⟨-, k, caps, new, y, h, rfl⟩ := spawnCommit_ok hf hs e
  have hE := h.entered (now := now)
  obtain ⟨hp, ht⟩ := handles h
  refine ⟨_, h.checked.staged, _, h.childOf_after hs, fun hm => ?_, fun hm => ?_, fun g hg => ?_,
    fun i _ => ?_, entry_other h, fun i _ r hr => children_copies h hr, create_iff h hf,
    List.getElem?_set_self ?_, List.getElem?_set_self ?_,
    fun i _ => (CommitLemmas.children h hs).2 i⟩
  · exact hp ▸ copied h (g := ⟨new.process, _, PROCESS_SLOT⟩)
      (mem_initial.2 (.inl ⟨rfl, hm⟩))
  · exact ht ▸ copied h (g := ⟨new.threadHandle, _, THREAD_SLOT⟩)
      (mem_initial.2 (.inr (.inl ⟨rfl, hm⟩)))
  · exact copied h (mem_initial.2 (.inr (.inr hg)))
  · by_cases hi : ∀ g ∈ initialOf k new, i ≠ g.slot.toNat
    · exact .inr (.inr (.inr (slot_empty h hi)))
    simp only [Classical.not_forall, Decidable.not_not] at hi
    obtain ⟨g, hg, rfl⟩ := hi
    rcases mem_initial.1 hg with ⟨rfl, hm⟩ | ⟨rfl, hm⟩ | hg
    · exact .inl ⟨rfl, hm⟩
    · exact .inr (.inl ⟨rfl, hm⟩)
    · exact .inr (.inr (.inl (List.mem_map_of_mem hg)))
  · exact Nat.lt_of_lt_of_eq (hE.capacity _ ▸ (slot_of_objectAt hE.process.new).2)
      (hs.1.2.2.1 _ (by simp)).symm
  · exact Nat.lt_of_lt_of_eq (hE.capacity _ ▸ (slot_of_objectAt hE.thread.new).2)
      (hs.1.2.2.2.1 _ (by simp)).symm

end Krepi.Proofs.Creation.ChildLemmas
