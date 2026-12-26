module

public import Krepi.Statements.Waits.Copies
public import Krepi.Proofs.Waits.Refinement.TryLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: tables of copies

Beside each table of 256 records the code has 64 copies, their number and an index with the place
of the copy of each slot. This module holds what the functions on them share, over
`(index, slots, len)` and not over one structure of the code: the accesses to an array and the place
that a write takes (`HasPlace`, `Taken`, `rawAt_taken`), which there always is beside a buffer with
the key of each copy (`places_room`).
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open KrepiGen.Waits
open Krepi.Statements.Waits (placeOf rawAt PlacesShaped)
open Krepi.Spec.Objects (Key WriteSet)
open Krepi.Statements.Waits.Objects (refOf)
open Krepi.Proofs.Objects.Refinement (spec_iff word32_inj word64_inj)
open Krepi.Proofs.Waits.Refinement.ObjectsLemmas (scalarOf eq_scalarOf scalarOf_val cast_eq_scalarOf
  eq_ok_of_spec index_usize_eq)

namespace Krepi.Proofs.Waits.Refinement.CopiesLemmas

/-! ## Arrays of the code -/

section Arrays

variable {α : Type} {m : Usize}

theorem read_getD (v : Std.Array α m) {i : Usize} (h : i < m) (d : α) :
    Array.index_usize v i = ok (v.val.getD i.val d) := by
  have hl : i.val < v.val.length := by rw [v.property]; exact h
  rw [index_usize_eq v i hl, List.getD_eq_getElem _ _ hl]

theorem update_eq (v : Std.Array α m) {i : Usize} (h : i < m) (x : α) :
    Array.update v i x = ok (v.set i x) :=
  eq_ok_of_spec (Array.update_spec v i x (by rw [Array.length, v.property]; exact h))

theorem index_mut_eq (v : Std.Array α m) {i : Usize} (h : i < m) (d : α) :
    Array.index_mut_usize v i = ok (v.val.getD i.val d, v.set i) := by
  rw [Array.index_mut_usize, read_getD v h d]; exact bind_tc_ok _ _

/-- A write beyond the length changes nothing. -/
theorem set_beyond (v : Std.Array α m) {i : Usize} (h : ¬i < m) (x : α) : v.set i x = v := by
  rw [Array.eq_iff, Array.set_val_eq]
  exact List.set_eq_of_length_le (by rw [v.property]; exact Nat.not_lt.1 h)

theorem set_set (v : Std.Array α m) (i : Usize) (x y : α) : (v.set i x).set i y = v.set i y := by
  simp only [Array.eq_iff, Array.set_val_eq, List.set_set]

theorem set_getD (v : Std.Array α m) (i : Usize) (x : α) (j : Nat) (d : α) :
    (v.set i x).val.getD j d = if j = i.val ∧ i < m then x else v.val.getD j d := by
  have hl : v.val.length = m.val := v.property
  simp only [Array.set_val_eq, List.getD_eq_getElem?_getD, List.getElem?_set, hl, UScalar.lt_equiv]
  by_cases hj : i.val = j
  · subst hj
    by_cases hi : i.val < m.val
    · simp only [hi, ↓reduceIte, and_self, Option.getD_some]
    · simp only [hi, ↓reduceIte, and_false, List.getElem?_eq_none (hl ▸ Nat.not_lt.1 hi)]
  · simp only [hj, Ne.symm hj, ↓reduceIte, false_and]

/-- A value written back over itself. -/
theorem set_self (v : Std.Array α m) (i : Usize) (d : α) : v.set i (v.val.getD i.val d) = v := by
  by_cases h : i < m
  · have hl : i.val < v.val.length := by rw [v.property]; exact h
    rw [Array.eq_iff, Array.set_val_eq, List.getD_eq_getElem _ _ hl, List.set_getElem_self]
  · exact set_beyond v h _

/-- The slot number of the code as an index of its tables. -/
abbrev ix (i : U32) : Usize := UScalar.cast .Usize i

theorem ix_val (i : U32) : (ix i).val = i.val := U32.cast_Usize_val_eq i

theorem ix_lt {i : U32} (h : i.val < 256) : ix i < 256#usize :=
  show (ix i).val < 256 from ix_val i ▸ h

/-- The comparison of two references field by field. -/
theorem same_refs (a b : objects.ObjectRef) :
    (if a.pool = b.pool then
      if a.slot = b.slot then ok (decide (a.generation = b.generation)) else ok false
    else ok false) = ok (decide (refOf a = refOf b)) := by
  simp only [refOf, Krepi.Spec.Objects.ObjectRef.mk.injEq, word32_inj, word64_inj]
  by_cases h : a.pool = b.pool <;> by_cases h' : a.slot = b.slot <;>
    simp only [h, h', ↓reduceIte, true_and, false_and, decide_false]

end Arrays

/-! ## Loops -/

section Loops

/-- A place of the copies is a `usize` on every platform. -/
theorem place_val {k : Nat} (h : k ≤ 256) : (scalarOf .Usize k).val = k :=
  scalarOf_val (Nat.lt_of_le_of_lt h (256#usize : Usize).hmax)

theorem next_eq {i : Usize} (h : i.val < 256) :
    i + 1#usize = ok (scalarOf .Usize (i.val + 1)) := by
  obtain ⟨m, hm, hv⟩ := spec_iff.1 (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  rw [← eq_scalarOf (show m.val = i.val + 1 from hv)]
  exact hm

end Loops

/-! ## Places -/

section Places

variable {a a' : Std.Array U8 256#usize} {s s' : List U32} {n n' : Nat}

theorem index_place (a : Std.Array U8 256#usize) {i : U32} (h : i.val < 256) :
    Array.index_usize a (ix i) = ok (scalarOf .U8 (placeOf a i.val)) := by
  rw [read_getD a (ix_lt h) 0#u8, ix_val]
  exact congrArg ok (eq_scalarOf rfl)

/-- The entry of an index that the code tests. -/
theorem place_zero (a : Std.Array U8 256#usize) (i : Nat) :
    scalarOf .U8 (placeOf a i) = 0#u8 ↔ placeOf a i = 0 := by
  rw [← eq_scalarOf (x := a.val.getD i 0#u8) (n := placeOf a i) rfl]
  exact ⟨fun h => by rw [placeOf, h]; rfl, fun h => UScalar.eq_of_val_eq h⟩

/-- The place of a copy as the code computes it from the index. -/
theorem place_sub {a : Std.Array U8 256#usize} {i : Nat} (h : placeOf a i ≠ 0) :
    ∃ x : U8, scalarOf .U8 (placeOf a i) - 1#u8 = ok x ∧
      UScalar.cast .Usize x = scalarOf .Usize (placeOf a i - 1) := by
  rw [← eq_scalarOf (x := a.val.getD i 0#u8) (n := placeOf a i) rfl]
  obtain ⟨x, hx, hv, -⟩ := spec_iff.1 (U8.sub_spec (x := a.val.getD i 0#u8) (y := 1#u8)
    (Nat.one_le_iff_ne_zero.2 h))
  exact ⟨x, hx, by rw [cast_eq_scalarOf, hv]; rfl⟩

theorem placeOf_lt {i : Nat} (h : placeOf a i ≠ 0) : i < 256 := by
  refine Decidable.byContradiction fun hi => h ?_
  rw [placeOf, List.getD_eq_getElem?_getD,
    List.getElem?_eq_none (by rw [a.property]; exact Nat.not_lt.1 hi)]
  rfl

theorem placeOf_set (i : U32) (x : U8) (h : i.val < 256) (j : Nat) :
    placeOf (a.set (ix i) x) j = if j = i.val then x.val else placeOf a j := by
  rw [placeOf, set_getD, ix_val]
  by_cases hj : j = i.val
  · rw [ite_eq_left ⟨hj, ix_lt h⟩, ite_eq_left hj]
  · rw [ite_eq_right fun h => hj h.1, ite_eq_right hj, placeOf]

theorem place_lt (h : PlacesShaped a s n) {i : Nat} (hi : placeOf a i ≠ 0) :
    placeOf a i - 1 < n ∧ placeOf a i - 1 < 64 := by
  have := h.1; have := (h.2.2 i hi).1; omega

theorem place_inj (h : PlacesShaped a s n) {i j : Nat} (hi : placeOf a i ≠ 0)
    (he : placeOf a i = placeOf a j) : i = j := by
  rw [← (h.2.2 i hi).2, he, (h.2.2 j (he ▸ hi)).2]

/-- A slot beyond the table reads as the default. -/
theorem rawAt_beyond {α : Type} (t : Std.Array α 256#usize) (c : List α) {i : Nat} (h : 256 ≤ i)
    (d : α) : rawAt (placeOf a i) t.val c i d = d := by
  have h0 : placeOf a i = 0 :=
    Decidable.byContradiction fun hn => Nat.not_lt.2 h (placeOf_lt hn)
  rw [rawAt, ite_eq_left h0, List.getD_eq_getElem?_getD,
    List.getElem?_eq_none (by rw [t.property]; exact h)]
  rfl

end Places

/-! ## A write takes a place -/

section Taking

variable {a a' : Std.Array U8 256#usize} {s s' : List U32} {n n' i : Nat}

/-- A write of slot `i` finds a place: that of its copy, or a new one. -/
abbrev HasPlace (a : Std.Array U8 256#usize) (n i : Nat) : Prop :=
  i < 256 ∧ (placeOf a i ≠ 0 ∨ n < 64)

/-- The place that it finds. -/
def placeTo (a : Std.Array U8 256#usize) (n i : Nat) : Nat :=
  if placeOf a i = 0 then n else placeOf a i - 1

/-- The copies `(a', s', n')` hold what `(a, s, n)` do, and slot `i`. -/
structure Taken (a : Std.Array U8 256#usize) (s : List U32) (n : Nat)
    (a' : Std.Array U8 256#usize) (s' : List U32) (n' i : Nat) : Prop where
  shaped : PlacesShaped a' s' n'
  place : ∀ j, placeOf a' j = if j = i then placeTo a n i + 1 else placeOf a j

theorem Taken.ne_zero (h : Taken a s n a' s' n' i) (j : Nat) :
    placeOf a' j ≠ 0 ↔ j = i ∨ placeOf a j ≠ 0 := by
  rw [h.place]; split <;> simp only [*, true_or, false_or, ne_eq, Nat.succ_ne_zero,
    not_false_eq_true]

/-- The index of the code after slot `i` has taken its place. -/
def takeIndex (a : Std.Array U8 256#usize) (n : Usize) (i : U32) : Std.Array U8 256#usize :=
  if placeOf a i.val = 0 then a.set (ix i) (scalarOf .U8 (n.val + 1)) else a

/-- The slot numbers of the copies then. -/
def takeSlots (a : Std.Array U8 256#usize) (s : Std.Array U32 64#usize) (n : Usize) (i : U32) :
    Std.Array U32 64#usize :=
  if placeOf a i.val = 0 then s.set n i else s

/-- The number of the copies then. -/
def takeLen (a : Std.Array U8 256#usize) (n : Usize) (i : U32) : Usize :=
  if placeOf a i.val = 0 then scalarOf .Usize (n.val + 1) else n

theorem placeTo_lt (h : PlacesShaped a s n) (hp : HasPlace a n i) : placeTo a n i < 64 := by
  unfold placeTo; split
  · next h0 => exact hp.2.resolve_left fun hn => hn h0
  · next h0 => exact (place_lt h h0).2

/-- What the code reads when the copy at the place of slot `i` is `x`. -/
theorem rawAt_taken {α : Type} (h : PlacesShaped a s n) (hp : HasPlace a n i)
    (ht : Taken a s n a' s' n' i) (t : List α) (c : Std.Array α 64#usize) (x : α) (j : Nat)
    (d : α) :
    rawAt (placeOf a' j) t (c.set (scalarOf .Usize (placeTo a n i)) x).val j d =
      if j = i then x else rawAt (placeOf a j) t c.val j d := by
  have hk := placeTo_lt h hp
  have hv := place_val (k := placeTo a n i) (by omega)
  have hlt : scalarOf .Usize (placeTo a n i) < 64#usize :=
    show (scalarOf .Usize (placeTo a n i)).val < 64 by rw [hv]; exact hk
  simp only [rawAt, ht.place, set_getD, hv, hlt, and_true]
  by_cases hj : j = i
  · simp only [hj, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel]
  · simp only [hj, ↓reduceIte]
    by_cases hj0 : placeOf a j = 0
    · simp only [hj0, ↓reduceIte]
    · have hne : placeOf a j - 1 ≠ placeTo a n i := by
        unfold placeTo; split
        · have := (place_lt h hj0).1; omega
        · next h0 => exact fun he => hj (place_inj h hj0 (by omega))
      simp only [hj0, hne, ↓reduceIte]

/-- Beside a buffer of at most 64 entries that holds the key `K j` of the slot
`j` of each copy, a write of a slot with a key in the buffer finds a place. -/
theorem places_room {B : WriteSet} {K : Nat → Key} (hK : Function.Injective K)
    (h : PlacesShaped a s n) (hc : ∀ j, placeOf a j ≠ 0 → K j ∈ B.keys)
    (hB : B.entries.length ≤ 64) (hi : i < 256) (hk : K i ∈ B.keys) : HasPlace a n i := by
  refine ⟨hi, Decidable.or_iff_not_imp_left.2 fun h0 => ?_⟩
  have h0 : placeOf a i = 0 := Decidable.not_not.1 h0
  have hd : (K i :: (List.range n).map fun j => K (s.getD j 0#u32).val).Nodup := by
    refine List.nodup_cons.2 ⟨fun hm => ?_, List.Nodup.map_on (fun x hx y hy he => ?_)
      List.nodup_range⟩
    · obtain ⟨j, hj, he⟩ := List.mem_map.1 hm
      have := h.2.1 j (List.mem_range.1 hj)
      rw [hK he, h0] at this
      omega
    · have h1 := h.2.1 x (List.mem_range.1 hx)
      rw [hK he, h.2.1 y (List.mem_range.1 hy)] at h1
      omega
  have hl := hd.length_le_of_subset (l₂ := B.keys) (List.cons_subset.2 ⟨hk, fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    exact hc _ (by rw [h.2.1 j (List.mem_range.1 hj)]; omega)⟩)
  rw [List.length_cons, List.length_map, List.length_range, WriteSet.keys, List.length_map] at hl
  omega

end Taking

end Krepi.Proofs.Waits.Refinement.CopiesLemmas
