module

public import Krepi.Proofs.Creation.CommitStateLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.PlaceLemmas
import Krepi.Proofs.Creation.PlanLemmas
import Krepi.Proofs.Creation.SpawnTableLemmas
import Krepi.Proofs.Objects.HoldsLemmas
import Krepi.Proofs.Objects.SpawnLemmas

/-!
# Creation: the invariants after `spawn_commit`

A commit that succeeds, whoever makes the call, keeps the eight invariants of the state
(`spawnCommit_holds`) and the four of the layer of the first capabilities (`spawnCommit_caps`).
They are read off the state after it (`CommitStateLemmas.after`): the capabilities that the cursors
name (`names_kept`, `names_new`), the children (`children`), the cursors (`after_cursors`), the
address spaces (`after_spaces`) and the thread pool that the ledger sees (`sameThreads`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Creation.CommitLemmas

open Krepi.Spec
open Krepi.Spec.Creation
open Krepi.Spec.Capabilities (Composed Entry)
open Krepi.Spec.Objects (Kernel Kind ObjectRef ObjectTable Slot)
open Krepi.SpecProperties.Creation
open Krepi.Proofs.Creation.CommitStateLemmas
open Krepi.Proofs.Creation.InstallEffectLemmas (unlinked_eq view_unlinked)
open Krepi.Proofs.Creation.LedgerLemmas (SameThreads sameThreads_setCounts sameThreads_setSlot)
open Krepi.Proofs.Creation.LinkLemmas Krepi.Proofs.Creation.ThreadLemmas
open Krepi.Proofs.Creation.OccupyStepLemmas (fill fill_of_none fill_rest fill_table take taken)

variable {s s' : State} {decode : ClassDecoding} {creator thread : ObjectRef}
  {a : CommitArguments} {now : UInt64} {k : Checked} {caps : Composed} {new : FirstCaps.Spawned}
  {y : Slot}

/-! ## The capabilities that the cursors name -/

/-- A capability that a process has stays in its slot when every filled entry stays, but for the
links that a copy changes. -/
theorem names_kept {c c' : Core} (hk : ∀ q j e, c.caps.state.entry? q j = some e →
    e.filled = true → ∃ e', c'.caps.state.entry? q j = some e' ∧ unlinked e' = unlinked e)
    {p o : ObjectRef} {i : UInt64} {kd : Kind} (h : c.names p i kd o = true) :
    c'.names p i kd o = true := by
  unfold Core.names at h ⊢
  have key : unlinked (c'.caps.state.view p i.toNat) = unlinked (c.caps.state.view p i.toNat) := by
    cases he : c.caps.state.entry? p.slot.toNat i.toNat with
    | none => unfold Capabilities.State.view at h; rw [he] at h; cases h
    | some e =>
      have hf : e.filled = true := by
        rw [Capabilities.PlaceLemmas.view_eq he] at h
        split at h
        · simp only [Bool.and_eq_true, beq_iff_eq] at h
          rw [Entry.filled, h.1.1]
        · cases h
      obtain ⟨e', h1, h2⟩ := hk _ _ _ he hf
      exact view_unlinked (by rw [he, h1]; exact congrArg some h2)
  obtain ⟨h1, -, -, h2, -, -, h3, -⟩ := unlinked_eq key
  simpa only [h1, h2, h3] using h

/-! ## Address spaces and thread pools -/

/-- The ASID of each address space is held, at the generation of its token. -/
private theorem space_held (hs : s.Holds) {j : Nat} {b : Space}
    (hb : s.core.spaces[j]? = some (some b)) :
    s.core.asids[b.asid - 1]? = some ⟨true, b.generation⟩ := by
  have hj := (List.getElem?_eq_some_iff.1 hb).1
  replace hb : s.core.spaces.getD j none = some b := by simp [List.getD_eq_getElem?_getD, hb]
  have hj' : j < s.core.links.length :=
    Nat.lt_of_lt_of_eq hj ((hs.1.2.2.1 _ (by simp)).trans (hs.1.2.2.1 _ (by simp)).symm)
  have h1 := hs.2.2.2.2.2.2.2.2.2.2.2.2.2 j hj
  rcases ho : s.core.objectAt .process j with _ | o
  · rw [((linked_iff_of_free ho).1 (hs.2.2.2.2.2.1 j hj')).2.2] at hb; cases hb
  · unfold Core.spaceHeld at h1
    simp only [ho, hb] at h1
    simp_all

private theorem fill_sameThreads (k : Kernel) (p : Nat) (n : UInt64) :
    SameThreads (fill k p n).table k.table := by
  cases hs : k.table.slot? .process p with
  | none => rw [fill_of_none hs]; exact ⟨rfl, rfl, rfl⟩
  | some sl => rw [fill_table hs]; exact sameThreads_setSlot _ (by decide) _ _

private theorem take_sameThreads {t t' : ObjectTable} (h : SameThreads t' t) (i : Nat) (z : Slot) :
    SameThreads (take t' .thread i z) (take t .thread i z) := by
  unfold take
  rw [h.reads.2.2]
  exact h.write i z _

/-! ## The capabilities, the children and the cursors -/

section After

variable (h : Commit s decode creator thread a k caps new y)
include h

/-- Every filled entry stays filled after a commit, but for the links that a copy changes. -/
theorem kept (q j : Nat) (e : Entry) (he : s.core.caps.state.entry? q j = some e)
    (hf : e.filled = true) :
    ∃ e', caps.state.entry? q j = some e' ∧ unlinked e' = unlinked e := by
  obtain ⟨_, _, _, _, _, _, hS, -⟩ := h.layer
  rw [SpawnTableLemmas.Steps.final hS]
  exact (hS.two.2.2.trans hS.grown).entry q j e he hf

/-- After a commit the two staged slots of the creator hold capabilities to the child and to its
thread. -/
theorem names_new : (after s creator thread a now k caps new y).core.names creator
      k.staged.request.processSlot .process new.child = true ∧
    (after s creator thread a now k caps new y).core.names creator
      k.staged.request.threadSlot .thread new.thread = true := by
  obtain ⟨_, _, _, _, _, _, hS, -, hG, -⟩ := h.layer
  have key : ∀ {slot kd o}, SpawnTableLemmas.NewEntry s.core.caps caps creator slot kd o →
      (after s creator thread a now k caps new y).core.names creator slot kd o = true := by
    rintro slot kd o ⟨e, h1, h2, -⟩
    obtain ⟨h3, -, h4, h5, -, -, h6, -⟩ := unlinked_eq (e := Capabilities.PlaceLemmas.placed
      s.core.caps.state creator slot.toNat (SpawnLemmas.firstCap kd o) .none) h2
    unfold Core.names
    rw [show (after s creator thread a now k caps new y).core.caps.state.view creator slot.toNat =
      e from (Capabilities.PlaceLemmas.view_eq h1).trans (ite_eq_left h4)]
    simp [h3, h5, h6, Capabilities.PlaceLemmas.placed, Capabilities.InstallLemmas.installCap]
  exact (SpawnTableLemmas.Steps.new_entries hS hG).imp key key

/-- **The children after a commit**: the links of every process match, and the children of each are
those of before, with the new one after those of the creator. -/
theorem children (hs : s.Holds) : Linked (after s creator thread a now k caps new y).core ∧ ∀ i,
    (after s creator thread a now k caps new y).core.childrenAt i = s.core.childrenAt i ++
      if i = creator.slot.toNat then [new.child.slot.toNat] else [] :=
  h.entered.linked_child (linked hs) h.creator_live rfl

/-- The cursor that a commit writes is settled. -/
private theorem cursor_new (hs : s.Holds) :
    (after s creator thread a now k caps new y).cursorSettled creator.slot.toNat = true := by
  have hE := h.entered (now := now)
  obtain ⟨hL, hk⟩ := children (now := now) h hs
  obtain ⟨n1, n2⟩ := names_new (now := now) h
  have h1 : (after s creator thread a now k caps new y).records.getD creator.slot.toNat .empty =
      ⟨some k.staged, some ⟨new.child, a.entry, 0, none⟩⟩ := by
    rw [List.getD_eq_getElem?_getD, h.record_after hs]; rfl
  have h2 := (hE.process.live h.creator_live).2.2.1
  have h3 : ((after s creator thread a now k caps new y).core.linksAt creator.slot.toNat).last =
      some new.child.slot.toNat := by
    rw [← hL.getLast?, hk, ite_eq_left rfl, List.getLast?_concat]
  obtain ⟨t, h4, h5, h6, h7⟩ := h.checked.entry
  unfold State.cursorSettled
  simp only [h1, h2, h3, (paired hs).threadOf_new hE, (paired hs).context_new hE, hE.process.new,
    hE.process.owner, hE.thread.new, n1, n2, Option.any_some, Option.isNone_none, beq_self_eq_true,
    Bool.and_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨(PlanLemmas.plans_pos k.staged.plan s.limits ⟨[], 0⟩).1, h.checked.aligned,
    List.any_eq_true.2 ⟨t, h4, ?_⟩⟩
  simp [h5, Loader.Segment.contains, Loader.Segment.memoryEnd, h6, h7]

/-- A cursor of another record stays settled. -/
private theorem cursor_kept (hs : s.Holds) {i : Nat} (hi : i ≠ creator.slot.toNat)
    (old : s.cursorSettled i = true) :
    (after s creator thread a now k caps new y).cursorSettled i = true := by
  have hE := h.entered (now := now)
  have hP := paired hs
  obtain ⟨hL, hk⟩ := children (now := now) h hs
  have e1 : (after s creator thread a now k caps new y).records.getD i .empty =
    s.records.getD i .empty := getD_set_ne hi
  have e2 : (after s creator thread a now k caps new y).limits = s.limits := rfl
  have e3 : ((after s creator thread a now k caps new y).core.linksAt i).last =
      (s.core.linksAt i).last := by
    rw [← hL.getLast?, hk, ite_eq_right hi, List.append_nil, (linked hs).getLast?]
  unfold State.cursorSettled
  simp only [e1]
  rcases hc : (s.records.getD i .empty).cursor with _ | c
  · rfl
  obtain ⟨p, j, hp, hj, -⟩ := StagingLemmas.owner_of_settled old hc
  obtain ⟨⟨u, hu⟩, hq, -⟩ := hP.of_processOf (hP.threadOf_iff.1 hj)
  obtain ⟨-, -, p1, p2⟩ := hE.process.live hp
  obtain ⟨-, q0, q1, q2⟩ := hE.process.live hq
  have u1 := (hE.thread.live hu).2.2.1
  unfold State.cursorSettled at old
  simp only [hc, hp, hj, hq, hu, Option.any_some] at old
  simp only [e2, e3, hE.contexts, p1, p2, q1, q2, (hP.threadOf_ne hE q0).trans hj, u1,
    Option.any_some]
  rcases hr : c.root with _ | root <;> rcases ht : (s.records.getD i .empty).staged with _ | t <;>
    simp only [hr, ht] at old ⊢ <;> try exact old
  simp only [Bool.and_eq_true] at old ⊢
  exact ⟨old.1, ⟨old.2.1.1, names_kept (kept h) old.2.1.2⟩, names_kept (kept h) old.2.2⟩

/-- **The cursors after a commit are settled**, and the new thread is that of the new cursor. -/
theorem after_cursors (hs : s.Holds) :
    (after s creator thread a now k caps new y).CursorSettled := by
  have hE := h.entered (now := now)
  have hP := paired hs
  obtain ⟨hr, hc⟩ := h.record hs
  obtain ⟨old, hj⟩ := hs.2.2.2.2.1
  refine ⟨fun i hi => ?_, fun j hj' => ?_⟩
  · by_cases e : i = creator.slot.toNat
    · exact e ▸ cursor_new h hs
    · exact cursor_kept h hs e (old i (by simpa [after] using hi))
  · by_cases e : j = new.thread.slot.toNat
    · refine .inr (.inr (List.any_eq_true.2 ⟨_, List.mem_of_getElem? (List.getElem?_set_self hr),
        ?_⟩))
      subst e
      simpa using (hP.entered hE).threadOf_iff.1 (hP.threadOf_new hE)
    · rcases hj j hj' with x | x | x
      · exact .inl (by rw [(hE.thread.kept j e).1]; exact x)
      · exact .inr (.inl x)
      · obtain ⟨r, hr', x⟩ := List.any_eq_true.1 x
        obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hr'
        have hne : creator.slot.toNat ≠ n := by
          rintro rfl
          rw [hc] at hn; cases hn; cases x
        refine .inr (.inr (List.any_eq_true.2
          ⟨_, List.mem_of_getElem? ((List.getElem?_set_ne hne).trans hn), ?_⟩))
        rw [show (after s creator thread a now k caps new y).core.processOf.getD j none =
          s.core.processOf.getD j none from getD_set_ne e]
        exact x

/-! ## The pools -/

/-- After a commit every process has an address space with an ASID of its own. -/
theorem after_spaces (hs : s.Holds) (i : Nat) :
    (after s creator thread a now k caps new y).core.spaceHeld i = true := by
  have hE := h.entered (now := now)
  obtain ⟨-, z, hz, hfree⟩ := h.asid
  have hl : ∀ {n}, n < s.core.table.capacity .process → n < s.core.spaces.length := fun hn =>
    Nat.lt_of_lt_of_eq hn (hs.1.2.2.1 _ (by simp)).symm
  have hne : ∀ {j : Nat} {b : Space}, s.core.spaces[j]? = some (some b) → b.asid ≠ k.asid + 1 := by
    intro j b hb e
    have := space_held hs hb
    rw [e, Nat.add_sub_cancel, hz] at this
    cases this; cases hfree
  have hmem : ∀ {n b}, b ∈ s.core.spaces.take n → b.all (·.asid != k.asid + 1) = true := by
    intro n b hb
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 (List.mem_of_mem_take hb)
    cases b with
    | none => rfl
    | some x => simpa using hne hj
  unfold Core.spaceHeld
  rcases ho : (after s creator thread a now k caps new y).core.objectAt .process i with _ | o
  · rfl
  by_cases e : i = new.child.slot.toNat
  · subst e
    have hi := hl (hE.capacity _ ▸ (slot_of_objectAt hE.process.new).2)
    simp only [after, List.getD_eq_getElem?_getD, List.getElem?_set_self hi, Option.getD_some,
      Option.any_some, Nat.add_sub_cancel, List.take_set_of_le (Nat.le_refl _),
      List.getElem?_set_self (List.getElem?_eq_some_iff.1 hz).1, beq_self_eq_true, Bool.and_true,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact .inr ⟨Nat.le_add_left _ _, fun b => hmem⟩
  · rw [(hE.process.kept i e).1] at ho
    have hi := hl (slot_of_objectAt ho).2
    have old := hs.2.2.2.2.2.2.2.2.2.2.2.2.2 i hi
    unfold Core.spaceHeld at old
    simp only [ho, Option.isNone_some, Bool.false_or] at old ⊢
    obtain ⟨b, hb, old⟩ := (Option.any_eq_true _ _).1 old
    have hb' := hne (j := i) (b := b) (by
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hb)
    rw [show (after s creator thread a now k caps new y).core.spaces.getD i none = some b from
      (getD_set_ne e).trans hb]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at old
    obtain ⟨⟨h1, h2⟩, h3⟩ := old
    simp only [after, Option.any_some, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      List.all_eq_true, List.take_set]
    refine ⟨⟨h1, (List.getElem?_set_ne (by omega)).trans h2⟩, fun x hx => ?_⟩
    rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · exact h3 x hx
    · simpa using hb'.symm

/-- After a commit the object table has the thread pool of before with the slot of the new thread
occupied, as the ledger has it. -/
theorem sameThreads : SameThreads caps.kernel.table
    (LedgerLemmas.occupied s.core.table new.thread.slot.toNat (.process creator) y) := by
  obtain ⟨kn, _, _, _, cs, x, hS, -, -, -, rfl, -⟩ := h.layer
  rw [hS.kernel.2.2]
  refine (fill_sameThreads _ _ _).trans ((fill_sameThreads _ _ _).trans ?_)
  have hT : ∀ (cs' x' : Slot), SameThreads (take (s.core.table.setSlot .process creator.slot.toNat
      cs') .process new.child.slot.toNat x') s.core.table := fun _ _ =>
    ((sameThreads_setCounts _ (by decide) _).trans (sameThreads_setSlot _ (by decide) _ _)).trans
      (sameThreads_setSlot _ (by decide) _ _)
  let z := OccupyLemmas.creatorRecord cs.record k.staged.request.shares
  let b := OccupyStepLemmas.startRecord s.core.table k.staged.request.shares (UInt64.ofNat k.pages)
  have h2 := take_sameThreads (hT { cs with record := z } (taken (.process creator) x b))
    new.thread.slot.toNat (taken (.process creator) y y.record)
  exact ⟨h2.caps, h2.first, h2.pool⟩

/-! ## The invariants -/

/-- **The state after a commit keeps the eight invariants.** -/
theorem after_holds (hf : FirstCaps.Holds s.core.caps) (hs : s.Holds) :
    (after s creator thread a now k caps new y).Holds := by
  have hE := h.entered (now := now)
  have hC := after_cursors (now := now) h hs
  have hL := children (now := now) h hs
  have hS := after_spaces (now := now) h hs
  have hO := LedgerLemmas.commit_occupies h.ledger now (.process creator)
  have hT := (hO.sameThreads (LedgerLemmas.sameThreads_of_holds hs.2.2.2.2.2.2.2)).trans
    (sameThreads h).symm
  have hb : caps.kernel.booted = true := by
    obtain ⟨kn, _, _, _, cs, x, hS, -, -, -, rfl, -⟩ := h.layer
    rw [hS.kernel.2.2, (fill_rest _ _ _).2.1, (fill_rest _ _ _).2.1]
    exact h.booted
  have hcaps : caps.state.slots = s.core.caps.state.slots :=
    congrArg (·.record.capabilitySlots.toNat) h.table.1
  have hall : ∀ f : Staged → Bool, f k.staged = true → (∀ r ∈ s.records, r.staged.all f = true) →
      ∀ r ∈ (after s creator thread a now k caps new y).records, r.staged.all f = true := by
    intro f hf ho r hr
    rcases List.mem_or_eq_of_mem_set hr with hr | rfl
    · exact ho r hr
    · exact hf
  obtain ⟨f1, f2, f3⟩ := h.fits
  obtain ⟨⟨w1, w2, w3, w4, w5, w6, w7, w8⟩, hst, hd, hp, -, -, hth, hpo⟩ := hs
  refine ⟨⟨?_, hO.wellFormed, fun n hn => ?_, fun n hn => ?_, w5.trans (hE.capacity _).symm, w6, w7,
    ?_⟩, fun i hi => ?_, hall _ f2 hd, hall _ f3 hp, hC, hL.1.2,
    threadsPaired_of_entered hE (w4 _ (by simp)) (length_linkChild _ _ _)
      (LedgerLemmas.redispatched_threads _ _ _) hth,
    hO.holds, hT.caps, hT.first, hT.pool, hO.root.trans hb.symm,
    Bool.or_eq_true_iff.2 (.inl hb), fun i _ => hS i⟩
  · exact Objects.spawn_wellFormed_step w1
      (Objects.apply_spawn_ok.1 (SpawnLemmas.spawnCommit_projects hf.1 h.booted h.run).1).2
  · rw [hE.capacity]
    exact w3 n (by simpa [after, length_linkChild] using hn)
  · rw [hE.capacity]
    exact w4 n (by simpa [after] using hn)
  · show ∀ r ∈ (after s creator thread a now k caps new y).records,
      r.staged.all (·.shaped caps.state.slots) = true
    rw [hcaps]; exact hall _ f1 w8
  · by_cases e : i = new.child.slot.toNat
    · exact .inl (by rw [e, hE.process.new]; rfl)
    rw [(hE.process.kept i e).1]
    by_cases e' : i = creator.slot.toNat
    · exact .inl (by rw [e', h.creator_live]; rfl)
    · exact (hst i (by simpa [after] using hi)).imp id (List.getElem?_set_ne (Ne.symm e')).trans

end After

/-- **`spawn_commit` keeps the eight invariants**, whoever makes the call. -/
theorem spawnCommit_holds (hf : FirstCaps.Holds s.core.caps) (hs : s.Holds)
    (e : StepBy .spawnCommit s s') : s'.Holds := by
  obtain ⟨_, _, _, _, _, _, _, _, _, h, rfl⟩ := stepBy_ok hf hs e
  exact after_holds h hf hs

/-- `spawn_commit` keeps the four invariants of the layer of the first capabilities. -/
theorem spawnCommit_caps (hf : FirstCaps.Holds s.core.caps) (hs : s.Holds)
    (e : StepBy .spawnCommit s s') : FirstCaps.Holds s'.core.caps := by
  obtain ⟨_, _, _, _, _, _, _, _, _, h, rfl⟩ := stepBy_ok hf hs e
  exact SpawnLemmas.spawnCommit_keeps hf h.run

end Krepi.Proofs.Creation.CommitLemmas
