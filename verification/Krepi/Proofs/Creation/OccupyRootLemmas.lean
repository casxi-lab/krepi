module

public import Krepi.Proofs.Creation.OccupyStepLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.QuotaLemmas
import Krepi.Proofs.Objects.WriteSetLemmas
import Krepi.Proofs.Objects.HoldsLemmas

/-!
# Creation: lemmas about the occupation of the root

The occupation of the process slot and the thread slot of the root (`occupyRoot`), as
equations: from the facts that a kernel in which nothing is allocated gives
(`RootFacts`, `rootFacts_of`) the call gives an explicit state (`occupyRoot_eq`), and
a call that succeeds gives those facts and that state (`occupyRoot_ok`). For this
state: the slots and the other fields of the table (`root_slot?`, `root_occupies`,
`root_frame`), its well-formedness (`root_wellFormed`) and the live references
(`root_live`); the invariants of the composed layer of the capabilities component
(`occupyRoot_keeps`); and the step `bootRoot` of the objects component, which gives
the same state with the capability slots charged (`bootRoot_of_occupy`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Creation.OccupyRootLemmas

open Krepi.Spec.Objects
open Krepi.Spec.Creation.FirstCaps (occupyRoot)
open Krepi.Spec.Capabilities (Composed)
open Krepi.Proofs.Objects
open Krepi.Proofs.Creation.OccupyStepLemmas

attribute [local simp] WriteSet.withRecord WriteSet.record? WriteSet.setRecord WriteSet.find?
  WriteSet.update ObjectTable.item commitWith_eq ObjectTable.writeBack Except.map ok_bind
  counts_setCounts take taken_record taken_setRecord

/-! ## The choice in a pool of free slots -/

private theorem lowestFree_some {t : ObjectTable} {p : Pool} {lo hi : Nat} {s : Slot} (h : lo < hi)
    (hs : t.slot? p lo = some s) (hf : s.isFree = true) : ∃ i, t.lowestFree p lo hi = some i := by
  rw [← Option.isSome_iff_exists, ObjectTable.lowestFree, List.find?_isSome]
  exact ⟨lo, by simp [List.mem_range'_1]; omega, by simp [hs, hf]⟩

/-- A control allocation of a pool whose slots are all free finds a slot. -/
theorem choose_control {t : ObjectTable} (ht : t.WellFormed) {p : Pool} (hc : 0 < t.capacity p)
    (hf : (t.pools.get p).slots.all (·.isFree) = true) :
    ∃ i, t.choose (t.number p) .control = .ok i := by
  have hs : ∀ j < t.capacity p, ∃ s, t.slot? p j = some s ∧ s.isFree = true := fun j hj => by
    rw [← wf_slots_length ht p] at hj
    exact ⟨_, (wf_slot? ht p j).trans (List.getElem?_eq_getElem hj),
      List.all_eq_true.1 hf _ (List.getElem_mem hj)⟩
  simp only [ObjectTable.choose, wf_poolOf?_number ht]
  cases h : t.lowestFree p (t.capacity p - t.reserve p) (t.capacity p) with
  | some i => exact ⟨_, rfl⟩
  | none =>
    have ho : 0 < t.capacity p - t.reserve p := Nat.pos_of_ne_zero fun e => by
      obtain ⟨s, hs, hf⟩ := hs 0 hc
      obtain ⟨i, hi⟩ := lowestFree_some hc hs hf
      rw [e, hi] at h; cases h
    obtain ⟨s, hs, hf⟩ := hs 0 hc
    obtain ⟨i, hi⟩ := lowestFree_some ho hs hf
    rw [hi]; exact ⟨_, rfl⟩

/-! ## The occupation -/

/-- What `occupyRoot` needs: the slot numbers `p` and `q` that the control choices give and their
free slots `x` and `y`, room in the control usage of the kernel domain, and the private pages
within the limit of loaded pages. -/
structure RootFacts (k : Kernel) (loaded pages : UInt64) (x y : Slot) (p q : UInt32) : Prop where
  process : k.table.choose (k.table.number .process) .control = .ok p
  processVacant : k.table.slot? .process p.toNat = some x
  processFree : x.isFree = true
  thread : k.table.choose (k.table.number .thread) .control = .ok q
  threadVacant : k.table.slot? .thread q.toNat = some y
  threadFree : y.isFree = true
  control : (k.table.kernel.get .childProcesses).control.toNat + 1 < 2 ^ 64
  image : pages.toNat ≤ loaded.toNat

/-- A kernel whose process slots and thread slots are all free and which has charged no child
process to the kernel domain gives the facts of `occupyRoot`. -/
theorem rootFacts_of {k : Kernel} (ht : k.table.WellFormed) {loaded pages : UInt64}
    (hp : k.table.pools.process.slots.all (·.isFree) = true)
    (hq : k.table.pools.thread.slots.all (·.isFree) = true)
    (hc : (k.table.kernel.get .childProcesses).control = 0) (hi : pages.toNat ≤ loaded.toNat) :
    ∃ x y p q, RootFacts k loaded pages x y p q := by
  have hv := ht.1
  simp only [Capacities.valid, Record.check2, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨p, hp⟩ := choose_control ht (p := .process) hv.1.1.1.1.1.1.1.1.1.1 hp
  obtain ⟨q, hq⟩ := choose_control ht (p := .thread) hv.1.1.1.1.1.1.1.1.1.2 hq
  obtain ⟨x, hx, hxf⟩ := choose_slot hp
  obtain ⟨y, hy, hyf⟩ := choose_slot hq
  exact ⟨x, y, p, q, hp, hx, hxf, hq, hy, hyf, by rw [hc]; decide, hi⟩

/-- The record of the kernel domain with one child process more in its control usage. -/
def kernelRecord (r : QuotaRecord) : QuotaRecord :=
  r.set .childProcesses
    { r.get .childProcesses with control := (r.get .childProcesses).control + 1 }

/-- The table after the occupation of process slot `p` and thread slot `q` for the kernel domain,
with the record `b` of the root and the record `a` of the kernel domain. -/
def rootTable (t : ObjectTable) (p q : Nat) (x y : Slot) (a b : QuotaRecord) : ObjectTable :=
  { takeTwo t .kernel p q x y b with kernel := a }

/-- The state after `occupyRoot`, with the record `b` of the root. -/
def rootState (k : Kernel) (committed loaded pages : UInt64) (x y : Slot) (p q : Nat)
    (b : QuotaRecord) : Kernel :=
  ({ k with
      table := rootTable k.table p q x y (kernelRecord k.table.kernel) b
      audit := occupied (occupied k.audit .process) .thread
      booted := true
      rootStart := k.table.caps.rootLimits committed loaded } : Kernel).changeHeld p
    (·.add .loadedPages pages.toNat)

/-- The record of the root: its starting limits and its private pages. -/
abbrev rootRecord (t : ObjectTable) (committed loaded pages : UInt64) : QuotaRecord :=
  startRecord t (t.caps.rootLimits committed loaded) pages

section Root

variable {k k' : Kernel} {committed loaded pages caps : UInt64} {x y : Slot} {p q : UInt32}
  {r th : ObjectRef}

private theorem startRoot_eq (t : ObjectTable) (l : Limits) :
    (startOf t).startRoot l = .ok (SplitItem.all.foldl (raiseTo l) (startOf t)) := by
  unfold QuotaRecord.startRoot
  rw [ite_eq_left (by simp [SplitItem.all, startOf, start_get, SplitItem.item])]
  rfl

/-- The keys staged, and the two occupations on their copies. -/
private theorem root_open
    (hp : k.table.poolOf? (k.table.number .process) = some .process)
    (hq : k.table.poolOf? (k.table.number .thread) = some .thread)
    (hx : k.table.slot? .process p.toNat = some x) (hxf : x.isFree = true)
    (hy : k.table.slot? .thread q.toNat = some y) (hyf : y.isFree = true) :
    ∃ ws ws', WriteSet.empty.stageAll k.table [.slot .process p.toNat, .counts .process,
        .slot .thread q.toNat, .counts .thread, .kernel] = .ok ws ∧
      k.table.occupy ws (k.table.number .process) p .kernel =
        .ok (ws', ⟨k.table.number .process, p, x.generation⟩) ∧
      k.table.occupy ws' (k.table.number .thread) q .kernel =
        .ok (⟨[(.slot .process p.toNat, .slot (taken .kernel x (startOf k.table))),
          (.counts .process, .counts (takenCounts (k.table.counts .process))),
          (.slot .thread q.toNat, .slot (taken .kernel y y.record)),
          (.counts .thread, .counts (takenCounts (k.table.counts .thread))),
          (.kernel, .record k.table.kernel)]⟩, ⟨k.table.number .thread, q, y.generation⟩) := by
  refine ⟨_, _, stage_eq k.table (by simp) (by simp [W]),
    occupy_eq hp (n := k.table.counts .process) _ hx hxf (by simp [hx]) (by simp),
    (occupy_eq hq (n := k.table.counts .thread) _ hy hyf (by simp [hy]) (by simp)).trans ?_⟩
  simp

private theorem occupyRoot_run
    (hp : k.table.choose (k.table.number .process) .control = .ok p)
    (hx : k.table.slot? .process p.toNat = some x) (hxf : x.isFree = true)
    (hq : k.table.choose (k.table.number .thread) .control = .ok q)
    (hy : k.table.slot? .thread q.toNat = some y) (hyf : y.isFree = true) :
    occupyRoot k committed loaded pages = (do
      let a ← k.table.kernel.charge .childProcesses 1 .control
      let b ← (SplitItem.all.foldl (raiseTo (k.table.caps.rootLimits committed loaded))
        (startOf k.table)).charge .loadedPages pages .ordinary
      .ok (({ k with
          table := rootTable k.table p.toNat q.toNat x y a b
          audit := occupied (occupied k.audit .process) .thread
          booted := true
          rootStart := k.table.caps.rootLimits committed loaded } : Kernel).changeHeld p.toNat
            (·.add .loadedPages pages.toNat),
        ⟨k.table.number .process, p, x.generation⟩,
        ⟨k.table.number .thread, q, y.generation⟩)) := by
  obtain ⟨ws, ws', e₀, e₁, e₂⟩ :=
    root_open (choose_poolOf? hp) (choose_poolOf? hq) hx hxf hy hyf
  simp only [occupyRoot, hp, hq, ok_bind, e₀, e₁, e₂]
  cases ha : k.table.kernel.charge .childProcesses 1 .control with
  | error e => simp [ha]; rfl
  | ok a =>
    cases hb : (SplitItem.all.foldl (raiseTo (k.table.caps.rootLimits committed loaded))
        (startOf k.table)).charge .loadedPages pages .ordinary with
    | error e => simp [ha, startRoot_eq, hb]; rfl
    | ok b =>
      simp [ha, startRoot_eq, hb, count_taken hx hxf, count_taken hy hyf, rootTable, takeTwo]
      rfl

private theorem kernel_charge
    (h : (k.table.kernel.get .childProcesses).control.toNat + 1 < 2 ^ 64) :
    k.table.kernel.charge .childProcesses 1 .control = .ok (kernelRecord k.table.kernel) :=
  charge_control_ok.2 ⟨h, rfl⟩

private theorem root_charge (h : pages.toNat ≤ loaded.toNat) :
    (SplitItem.all.foldl (raiseTo (k.table.caps.rootLimits committed loaded))
      (startOf k.table)).charge .loadedPages pages .ordinary =
        .ok (rootRecord k.table committed loaded pages) :=
  charge_iff.2 ⟨pages_iff.2 h, (startRecord_eq _ _ _).symm⟩

/-- `occupyRoot` on a kernel with the facts gives `rootState` and the references of the two
slots. -/
theorem occupyRoot_eq (h : RootFacts k loaded pages x y p q) :
    occupyRoot k committed loaded pages =
      .ok (rootState k committed loaded pages x y p.toNat q.toNat
          (rootRecord k.table committed loaded pages),
        ⟨k.table.number .process, p, x.generation⟩, ⟨k.table.number .thread, q, y.generation⟩) := by
  rw [occupyRoot_run h.process h.processVacant h.processFree h.thread h.threadVacant
    h.threadFree, kernel_charge h.control, ok_bind, root_charge h.image]
  rfl

/-- A successful `occupyRoot` had the facts and gives `rootState`. -/
theorem occupyRoot_ok (h : occupyRoot k committed loaded pages = .ok (k', r, th)) :
    ∃ x y p q, RootFacts k loaded pages x y p q ∧
      k' = rootState k committed loaded pages x y p.toNat q.toNat
        (rootRecord k.table committed loaded pages) ∧
      r = ⟨k.table.number .process, p, x.generation⟩ ∧
      th = ⟨k.table.number .thread, q, y.generation⟩ := by
  have h₀ := h
  simp only [occupyRoot] at h₀
  rw [except_bind_ok] at h₀; obtain ⟨p, hp, h₀⟩ := h₀
  rw [except_bind_ok] at h₀; obtain ⟨q, hq, -⟩ := h₀
  obtain ⟨x, hx, hxf⟩ := choose_slot hp
  obtain ⟨y, hy, hyf⟩ := choose_slot hq
  rw [occupyRoot_run hp hx hxf hq hy hyf, except_bind_ok] at h
  obtain ⟨a, ha, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨b, hb, h⟩ := h
  have hc := (charge_control_ok.1 ha).1
  have hi := pages_iff.1 (charge_iff.1 hb).1
  rw [kernel_charge hc] at ha
  rw [root_charge (loaded := loaded) hi] at hb
  cases ha; cases hb; cases h
  exact ⟨x, y, p, q, ⟨hp, hx, hxf, hq, hy, hyf, hc, hi⟩, rfl, rfl, rfl⟩

/-- The slots of the table after `occupyRoot`: those of the root and of its thread, and the others
as they were. -/
theorem root_slot? (h : RootFacts k loaded pages x y p q) (b : QuotaRecord) (u : Pool) (j : Nat) :
    (rootState k committed loaded pages x y p.toNat q.toNat b).table.slot? u j =
      if u = .process ∧ j = p.toNat then some (taken .kernel x b)
      else if u = .thread ∧ j = q.toNat then some (taken .kernel y y.record)
      else k.table.slot? u j :=
  takeTwo_slot? h.processVacant h.threadVacant .kernel b u j

/-- The table after `occupyRoot` is that of an occupation: its capacities and pool numbers are
kept (`Occupies`). -/
theorem root_occupies (h : RootFacts k loaded pages x y p q) (b : QuotaRecord) :
    Occupies k.table (rootState k committed loaded pages x y p.toNat q.toNat b).table := by
  obtain ⟨h₁, h₂, h₃⟩ := occupies_takeTwo h.processVacant h.processFree h.threadVacant h.threadFree
    .kernel b
  exact ⟨h₁, h₂, h₃⟩

/-- The other fields of the state after `occupyRoot`. -/
theorem root_frame (k : Kernel) (committed loaded pages : UInt64) (x y : Slot) (p q : Nat)
    (b : QuotaRecord) :
    (rootState k committed loaded pages x y p q b).table.kernel = kernelRecord k.table.kernel ∧
      (rootState k committed loaded pages x y p q b).booted = true ∧
      (rootState k committed loaded pages x y p q b).rootStart =
        k.table.caps.rootLimits committed loaded ∧
      ∀ u, (rootState k committed loaded pages x y p q b).table.counts u =
        if u = .process ∨ u = .thread then takenCounts (k.table.counts u)
        else k.table.counts u :=
  ⟨rfl, rfl, rfl, (takeTwo_frame k.table .kernel p q x y b).2⟩

/-- The state after `occupyRoot` is well-formed. -/
theorem root_wellFormed (hk : k.WellFormed) (h : RootFacts k loaded pages x y p q)
    (b : QuotaRecord) :
    (rootState k committed loaded pages x y p.toNat q.toNat b).WellFormed := by
  refine ⟨wellFormed_setKernel (takeTwo_wellFormed hk.1 h.processVacant h.processFree h.threadVacant
    h.threadFree _ _) _, ?_, fun e => by cases e⟩
  rw [rootState, changeHeld_held_length]
  exact hk.2.1.trans ((root_occupies h b).capacity .process).symm

/-- After `occupyRoot` the root and its thread are live. -/
theorem root_live (h : RootFacts k loaded pages x y p q) (b : QuotaRecord) :
    (rootState k committed loaded pages x y p.toNat q.toNat b).table.resolve
          ⟨k.table.number .process, p, x.generation⟩ .process = .ok (taken .kernel x b) ∧
      (rootState k committed loaded pages x y p.toNat q.toNat b).table.resolve
          ⟨k.table.number .thread, q, y.generation⟩ .thread = .ok (taken .kernel y y.record) := by
  have hp := (root_occupies (committed := committed) h b).poolOf? (choose_poolOf? h.process)
  have hq := (root_occupies (committed := committed) h b).poolOf? (choose_poolOf? h.thread)
  rw [← (root_occupies (committed := committed) h b).number,
    ← (root_occupies (committed := committed) h b).number]
  exact ⟨resolve_slot (y := taken .kernel x b) hp rfl
      (by rw [root_slot? h, ite_eq_left ⟨rfl, rfl⟩]) rfl,
    resolve_slot (y := taken .kernel y y.record) hq rfl
      (by rw [root_slot? h, ite_eq_right (by simp), ite_eq_left ⟨rfl, rfl⟩]) rfl⟩

/-- The state that `bootRoot` gives, with the record `b` of the root before the charge of its
capability slots. -/
private def bootState (k : Kernel) (committed loaded pages caps : UInt64) (x y : Slot)
    (p q : Nat) (b : QuotaRecord) : Kernel :=
  (({ k with
      table := rootTable k.table p q x y (kernelRecord k.table.kernel)
        (addUse b .capabilitySlots caps)
      audit := occupied (occupied k.audit .process) .thread
      booted := true
      rootStart := k.table.caps.rootLimits committed loaded } : Kernel).changeHeld p
    (·.add .capabilitySlots caps.toNat)).changeHeld p (·.add .loadedPages pages.toNat)

private theorem bootRoot_run (h : RootFacts k loaded pages x y p q)
    (hc : (rootRecord k.table committed loaded pages).check .capabilitySlots caps = .ok ()) :
    k.bootRoot committed loaded pages caps false =
      .ok (bootState k committed loaded pages caps x y p.toNat q.toNat
        (rootRecord k.table committed loaded pages)) := by
  obtain ⟨ws, ws', e₀, e₁, e₂⟩ :=
    root_open (choose_poolOf? h.process) (choose_poolOf? h.thread) h.processVacant h.processFree
      h.threadVacant h.threadFree
  simp only [Kernel.bootRoot, h.process, h.thread, ok_bind, e₀, e₁, e₂]
  simp [kernel_charge h.control, startRoot_eq, root_charge h.image, charge_iff.2 ⟨hc, rfl⟩,
    count_taken h.processVacant h.processFree, count_taken h.threadVacant h.threadFree,
    rootTable, takeTwo, bootState]
  rfl

private theorem boot_table (t : ObjectTable) {p : Nat} (q : Nat) (x y : Slot)
    (a b b' : QuotaRecord) :
    rootTable t p q x y a b' =
      (rootTable t p q x y a b).setSlot .process p (taken .kernel x b') := by
  unfold rootTable takeTwo
  rw [← setSlot_setKernel_comm, take_setSlot_ne _ _ _ (Or.inl (by simp)), take_setSlot_self]

private theorem boot_held (l : List Held) (p m n : Nat) :
    heldSet (heldSet l p (·.add .capabilitySlots m)) p (·.add .loadedPages n) =
      heldSet (heldSet l p (·.add .loadedPages n)) p (·.add .capabilitySlots m) := by
  simp only [heldSet_same]
  rfl

private theorem boot_fill (h : RootFacts k loaded pages x y p q) (b : QuotaRecord) :
    bootState k committed loaded pages caps x y p.toNat q.toNat b =
      fill (rootState k committed loaded pages x y p.toNat q.toNat b) p.toNat caps := by
  have hs := root_slot? (committed := committed) h b .process p.toNat
  rw [ite_eq_left ⟨rfl, rfl⟩] at hs
  refine kernel_ext ?_ ?_ ?_
  · rw [fill_table hs, taken_record, taken_setRecord]
    exact boot_table ..
  · rw [fill_held hs]
    simp only [bootState, rootState, held_changeHeld]
    exact boot_held ..
  · simp only [fill_rest]
    exact ⟨rfl, rfl, rfl⟩

/-- `bootRoot` gives the state of `occupyRoot` with `caps` capability slots of the root charged. -/
theorem bootRoot_of_occupy (h : occupyRoot k committed loaded pages = .ok (k', r, th))
    (hr : HasRoom k' r.slot.toNat caps) :
    k.bootRoot committed loaded pages caps false = .ok (fill k' r.slot.toNat caps) := by
  obtain ⟨x, y, p, q, hF, rfl, rfl, -⟩ := occupyRoot_ok h
  have hs := root_slot? (committed := committed) hF (rootRecord k.table committed loaded pages)
    .process p.toNat
  rw [ite_eq_left ⟨rfl, rfl⟩] at hs
  have hc := hr _ hs
  rw [taken_record] at hc
  rw [bootRoot_run hF hc, boot_fill hF]

end Root

/-- The composed layer of the capabilities component stays well-formed and keeps its invariants
after `occupyRoot`, and the table of the root holds no filled entry. -/
theorem occupyRoot_keeps {c : Composed} {committed loaded pages : UInt64} {k' : Kernel}
    {r th : ObjectRef} (hw : c.WellFormed) (hh : c.Holds)
    (h : occupyRoot c.kernel committed loaded pages = .ok (k', r, th)) :
    ({ c with kernel := k' } : Composed).WellFormed ∧
      ({ c with kernel := k' } : Composed).Holds ∧
      ({ c with kernel := k' } : Composed).state.filledIn r.slot.toNat = 0 := by
  obtain ⟨x, y, p, q, hF, rfl, rfl, -⟩ := occupyRoot_ok h
  have := occupies_keeps hw hh (root_occupies (committed := committed) hF
    (rootRecord c.kernel.table committed loaded pages)) (changeHeld_held_length _ _ _)
    fun j => changeHeld_slots _ _ _ j
  exact ⟨this.1, this.2, filledIn_of_free hh hF.processVacant hF.processFree⟩

end Krepi.Proofs.Creation.OccupyRootLemmas
