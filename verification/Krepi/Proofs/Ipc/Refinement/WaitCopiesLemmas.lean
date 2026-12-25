module

public import Krepi.Statements.Ipc.Assumptions
public import Krepi.Proofs.Ipc.Refinement.PlacesLemmas
import Mathlib.Util.CountHeartbeats

/-!
# IPC: the copies of the waits

The functions of the waits that read and write a wait record through its copy,
each as one equation `f a = ok v` on every path. `rawWait_withWait` is what the
code reads after a write of a record, and `set_queue_staged` the write of the
links as the entries use it, beside a buffer with the key of each copy.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Ipc
open Krepi.Statements.Ipc
open Krepi.Spec.Objects (WriteSet)
open Krepi.Statements.Ipc.Objects (refOf)
open Krepi.Proofs.Objects.Refinement (spec_of_eq)
open Krepi.Proofs.Ipc.Refinement.CapsLemmas (scalarOf eq_scalarOf cast_eq_scalarOf)

namespace Krepi.Proofs.Ipc.Refinement.CopiesLemmas

/-! ## Constants of the code -/

theorem waits_records_eq : waits.RECORDS = 256#usize := by unfold waits.RECORDS; rfl

theorem waits_stage_eq : waits.STAGE = 64#usize := by
  unfold waits.STAGE objects.WRITE_SET_CAPACITY; rfl

theorem waits_unlinked_eq : waits.copies.UNLINKED = UNLINKED := by
  unfold waits.copies.UNLINKED; rfl

theorem waits_new_eq : waits.copies.NEW = NEW := by
  unfold waits.copies.NEW waits.copies.UNLINKED; rfl

/-! ## Reads -/

section Reads

/-- The record that the code reads beyond its tables. -/
abbrev noWait : waits.WaitRecord := ⟨NEW, UNLINKED⟩

variable {w : waits.Waits} {wc : waits.WaitCopies}
  (h : PlacesShaped wc.index wc.slots.val wc.len.val)
include h

theorem wait_at_eq (i : U32) :
    waits.copies.wait_at w wc i = ok (rawWait w wc i.val).wait := by
  unfold waits.copies.wait_at
  rw [waits_records_eq, waits_new_eq]
  exact read_eq h w.records wc.records i noWait (·.wait)

theorem queue_eq (i : U32) :
    waits.copies.Waits.queue w wc i = ok (rawWait w wc i.val).queue := by
  unfold waits.copies.Waits.queue
  rw [waits_records_eq, waits_unlinked_eq]
  exact read_eq h w.records wc.records i noWait (·.queue)

omit h in
theorem waits_same_eq (a b : objects.ObjectRef) :
    waits.copies.same a b = ok (decide (refOf a = refOf b)) := same_refs a b

theorem wait_of_eq (r : objects.ObjectRef) :
    waits.copies.wait_of w wc r = ok (waitFor w wc r) := by
  simp only [waits.copies.wait_of, wait_at_eq h, bind_ok, waits_same_eq, waits_new_eq, waitFor,
    decide_eq_true_eq]
  split <;> rfl

theorem waiting_eq (r : objects.ObjectRef) :
    waits.copies.Waits.waiting w wc r =
      ok ⟨(waitFor w wc r).kind, (waitFor w wc r).source, (waitFor w wc r).generation⟩ := by
  simp only [waits.copies.Waits.waiting, wait_of_eq h, bind_ok]

end Reads

/-! ## Writes -/

section Writes

variable (w : waits.Waits) (wc : waits.WaitCopies)

/-- The copies with the record `x` at the place that slot `i` takes. -/
def withWait (i : U32) (x : waits.WaitRecord) : waits.WaitCopies :=
  { wc with
    index := takeIndex wc.index wc.len i
    slots := takeSlots wc.index wc.slots wc.len i
    records := wc.records.set (scalarOf .Usize (placeTo wc.index wc.len.val i.val)) x
    len := takeLen wc.index wc.len i }

/-- `copy_of`: the place of the copy of the slot, where it has one or takes a
new one, with the record that the code reads there; and nothing changed where
there is no such slot and where the 64 copies are full. -/
theorem copy_of_eq (i : U32) : waits.copies.copy_of w wc i =
    ok (if HasPlace wc.index wc.len.val i.val then
      (some (scalarOf .Usize (placeTo wc.index wc.len.val i.val)),
        withWait wc i (rawWait w wc i.val)) else (none, wc)) := by
  unfold waits.copies.copy_of
  simp only [waits_records_eq, waits_stage_eq, lift, bind_ok]
  by_cases hi : i.val < 256
  · have hg : ¬UScalar.cast .Usize i ≥ 256#usize := Nat.not_le.2 (ix_lt hi)
    simp only [hg, ↓reduceIte, index_place wc.index hi, bind_ok, bne_iff_ne, ne_eq, place_zero,
      hi, true_and, HasPlace]
    by_cases h0 : placeOf wc.index i.val = 0
    · by_cases hl : wc.len ≥ 64#usize
      · have hl' : ¬wc.len.val < 64 := Nat.not_lt.2 hl
        simp only [h0, not_true_eq_false, ↓reduceIte, hl, hl', or_self]
      · have hl' : wc.len < 64#usize := Nat.not_le.1 hl
        have hn : wc.len.val < 64 := hl'
        have hv : UScalar.cast .U8 (scalarOf .Usize (wc.len.val + 1)) =
            scalarOf .U8 (wc.len.val + 1) := by rw [cast_eq_scalarOf, place_val (by omega)]
        have hr : scalarOf .Usize wc.len.val = wc.len := (eq_scalarOf rfl).symm
        simp only [h0, not_true_eq_false, ↓reduceIte, hl, hl', hn, or_true, update_eq _ hl',
          read_getD w.records (ix_lt hi) noWait, index_mut_eq _ hl' noWait,
          bind_ok, uncurry_apply_pair, next_eq hl', hv, update_eq _ (ix_lt hi),
          set_set, set_getD, true_and, withWait, takeIndex, takeSlots, takeLen, placeTo, hr,
          rawWait, rawAt, ix_val]
    · obtain ⟨x, hx, hc⟩ := place_sub h0
      simp only [h0, not_false_eq_true, ↓reduceIte, hx, bind_ok, hc, true_or, withWait,
        takeIndex, takeSlots, takeLen, placeTo, rawWait, rawAt]
      have hp : placeOf wc.index i.val - 1 ≤ 256 :=
        Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_lt (wc.index.val.getD i.val 0#u8).hmax)
      rw [← congrArg (wc.records.val.getD · _) (place_val hp), set_self]
  · have hg : UScalar.cast .Usize i ≥ 256#usize :=
      show 256 ≤ (ix i).val from ix_val i ▸ Nat.not_lt.1 hi
    simp only [hg, ↓reduceIte, hi, HasPlace, false_and]

variable {w wc} (h : PlacesShaped wc.index wc.slots.val wc.len.val)
include h

/-- What the code reads after the write of a record. -/
theorem rawWait_withWait {i : U32} (hp : HasPlace wc.index wc.len.val i.val) (x : waits.WaitRecord)
    (j : Nat) :
    rawWait w (withWait wc i x) j = if j = i.val then x else rawWait w wc j :=
  rawAt_taken h hp (taken h hp) _ _ x j _

/-- `set_queue`: the links of a thread in the queue of its source, the rest of
its record as the code reads it, or nothing where the slot has no place. -/
theorem set_queue_eq (i : U32) (links : waits.Links) :
    waits.copies.WaitCopies.set_queue wc w i links =
      ok (if HasPlace wc.index wc.len.val i.val then
        withWait wc i { rawWait w wc i.val with queue := links } else wc) := by
  unfold waits.copies.WaitCopies.set_queue
  rw [copy_of_eq]
  by_cases hp : HasPlace wc.index wc.len.val i.val
  · have hk := placeTo_lt h hp
    have hk' : scalarOf .Usize (placeTo wc.index wc.len.val i.val) < 64#usize :=
      show (scalarOf .Usize (placeTo wc.index wc.len.val i.val)).val < 64 by
        rw [place_val (by omega)]; exact hk
    simp only [ite_eq_left hp, bind_ok, uncurry_apply_pair, withWait,
      index_mut_eq _ hk' noWait, set_getD, hk', and_self, ↓reduceIte, set_set]
  · simp only [ite_eq_right hp, bind_ok, uncurry_apply_pair]

end Writes

/-- The parts of the copies of the waits beside the wait records are the
same. -/
def SameElse (wc wc' : waits.WaitCopies) : Prop :=
  wc'.sets = wc.sets ∧ wc'.notifications = wc.notifications ∧ wc'.deadlines = wc.deadlines ∧
    wc'.changed = wc.changed ∧ wc'.completion = wc.completion

/-- `set_queue` beside a buffer that holds the key of the slot and of each
copy: the write is never lost. -/
theorem set_queue_staged {w : waits.Waits} {wc : waits.WaitCopies} {B : WriteSet} {i : U32}
    (h : WaitsShaped wc) (hs : WaitsStaged wc B) (hB : B.entries.length ≤ 64)
    (hi : i.val < 256) (hk : .slot .thread i.val ∈ B.keys) (links : waits.Links) :
    waits.copies.WaitCopies.set_queue wc w i links ⦃ wc' =>
      WaitsShaped wc' ∧ WaitsStaged wc' B ∧ SameElse wc wc' ∧
        ∀ j, rawWait w wc' j =
          if j = i.val then { rawWait w wc i.val with queue := links } else rawWait w wc j ⦄ := by
  have hp : HasPlace wc.index wc.len.val i.val :=
    places_room (K := .slot .thread) (fun _ _ he => (Krepi.Spec.Objects.Key.slot.inj he).2) h.1
      (fun j hj => hs.1 j (.inl hj)) hB hi hk
  have ht := taken h.1 hp
  refine spec_of_eq (set_queue_eq h.1 i links) ?_
  rw [ite_eq_left hp]
  refine ⟨⟨ht.shaped, h.2⟩, ⟨fun j hj => ?_, hs.2⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩,
    rawWait_withWait h.1 hp _⟩
  rcases hj with hj | hj
  · rcases (ht.ne_zero j).1 hj with rfl | hj
    · exact hk
    · exact hs.1 j (.inl hj)
  · exact hs.1 j (.inr hj)

end Krepi.Proofs.Ipc.Refinement.CopiesLemmas
