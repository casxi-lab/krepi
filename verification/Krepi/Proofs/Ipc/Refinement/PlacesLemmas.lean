module

public import Krepi.Statements.Ipc.Representation
public import Krepi.Proofs.Ipc.Refinement.CapsValuesLemmas
import Mathlib.Util.CountHeartbeats

/-!
# IPC: tables of copies

Every table of records of the code has copies beside it: 64 copies, the slot
number of each, their number, and an index with the place of the copy of each
of the 256 slots. This module holds what the functions on them share, over
`(index, slots, len)` and not over one structure of the code:

- loops: `loop_upto`, a loop by its states; `loop_places`, a loop over the
  places below the number of copies, and `zeroed` and `stored`, what these
  loops make of an index and of a table;
- a read through the copies: `read_eq`, on every path of the code;
- a write: `HasPlace`, `Taken` and `taken`, the place of a slot, and
  `rawAt_taken`, what the code reads after it; `places_room`, beside a buffer
  with the key of each copy there is always one;
- the write-back: `raw_written`, `zeroed_rest` and `rest_shaped`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open KrepiGen.Ipc
open Krepi.Statements.Ipc
open Krepi.Spec.Objects (Key WriteSet)
open Krepi.Statements.Ipc.Objects (refOf)
open Krepi.Proofs.Objects.Refinement (spec_iff word32_inj word64_inj)
open Krepi.Proofs.Ipc.Refinement.CapsLemmas (scalarOf eq_scalarOf scalarOf_val cast_eq_scalarOf
  eq_ok_of_spec index_usize_eq)

namespace Krepi.Proofs.Ipc.Refinement.CopiesLemmas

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

/-- The access of the code to a table of 256 items, behind its test. -/
theorem update_guard (v : Std.Array α 256#usize) (i : Usize) (x : α) :
    (if i < 256#usize then Array.update v i x else ok v) = ok (v.set i x) := by
  by_cases h : i < 256#usize
  · rw [ite_eq_left h, update_eq v h]
  · rw [ite_eq_right h, set_beyond v h]

theorem set_set (v : Std.Array α m) (i : Usize) (x y : α) : (v.set i x).set i y = v.set i y := by
  simp only [Array.eq_iff, Array.set_val_eq, List.set_set]

theorem set_getD (v : Std.Array α m) (i : Usize) (x : α) (j : Nat) (d : α) :
    (v.set i x).val.getD j d = if j = i.val ∧ i < m then x else v.val.getD j d := by
  have hl : v.val.length = m.val := v.property
  rw [Array.set_val_eq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set,
    hl]
  by_cases hj : i.val = j
  · subst hj
    by_cases hi : i < m
    · rw [ite_eq_left rfl, ite_eq_left (show i.val < m.val from hi), ite_eq_left ⟨rfl, hi⟩]; rfl
    · rw [ite_eq_left rfl, ite_eq_right (show ¬i.val < m.val from hi),
        ite_eq_right fun h => hi h.2, List.getElem?_eq_none (hl ▸ Nat.not_lt.1 hi)]
  · rw [ite_eq_right hj, ite_eq_right fun h => hj h.1.symm]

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

/-- A loop that goes through the states `f 0` to `f n` and ends there with
`out`. -/
theorem loop_upto {σ β : Type} {body : σ → Result (ControlFlow σ β)} (f : Nat → σ) {out : β}
    {n : Nat} {x : σ} (h0 : x = f 0) (step : ∀ k < n, body (f k) = ok (.cont (f (k + 1))))
    (stop : body (f n) = ok (.done out)) : loop body x = ok out := by
  have h : ∀ m ≤ n, loop body (f (n - m)) = ok out := by
    intro m
    induction m with
    | zero => intro _; rw [loop, Nat.sub_zero, stop]; exact bind_ok _ _
    | succ m ih =>
      intro hm
      rw [loop, step _ (by omega), show n - (m + 1) + 1 = n - m by omega]
      exact (bind_ok _ _).trans (ih (by omega))
  rw [h0, ← h n (Nat.le_refl n), Nat.sub_self]

theorem bind_of_eq {α β : Type} {m : Result α} {a : α} {f : α → Result β} {r : Result β}
    (h : m = ok a) (hf : f a = r) : Std.bind m f = r := by
  rw [h]; exact (bind_ok a f).trans hf

/-- A place of the copies is a `usize` on every platform. -/
theorem place_val {k : Nat} (h : k ≤ 256) : (scalarOf .Usize k).val = k :=
  scalarOf_val (Nat.lt_of_le_of_lt h (256#usize : Usize).hmax)

theorem next_eq {i : Usize} (h : i < 64#usize) :
    i + 1#usize = ok (scalarOf .Usize (i.val + 1)) := by
  obtain ⟨m, hm, hv⟩ := spec_iff.1 (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  rw [← eq_scalarOf (show m.val = i.val + 1 from hv)]
  exact hm

/-- A loop over the places below `len` and below `S`, a constant of the code:
`g k` is its value after `k` places, `out` what it returns of that, and `next`
its body behind the two tests. -/
theorem loop_places {σ β : Type} {body : σ → Usize → Result (ControlFlow (σ × Usize) β)}
    (g : Nat → σ) (out : σ → β) (len : Usize) {S : Usize} (hS : S = 64#usize)
    {next : Nat → Usize → Result (ControlFlow (σ × Usize) β)}
    (hb : ∀ k i, body (g k) i = if i < len then if i < S then next k i
      else ok (.done (out (g k))) else ok (.done (out (g k))))
    (step : ∀ i, i < 64#usize →
      next i.val i = ok (.cont (g (i.val + 1), scalarOf .Usize (i.val + 1)))) :
    loop (fun x => body x.1 x.2) (g 0, 0#usize) = ok (out (g (min len.val 64))) := by
  subst hS
  refine loop_upto (fun k => (g k, scalarOf .Usize k)) (n := min len.val 64)
    (congrArg (Prod.mk (g 0)) (eq_scalarOf rfl)) (fun k hk => ?_) ?_
  · have hv := place_val (k := k) (by omega)
    have h1 : scalarOf .Usize k < len :=
      show (scalarOf .Usize k).val < len.val by rw [hv]; omega
    have h2 : scalarOf .Usize k < 64#usize :=
      show (scalarOf .Usize k).val < 64 by rw [hv]; omega
    have h := step _ h2
    rw [hv] at h
    rw [hb, ite_eq_left h1, ite_eq_left h2, h]
  · have hv := place_val (k := min len.val 64) (by omega)
    rw [hb]
    split
    · next h1 =>
      refine ite_eq_right fun h2 => ?_
      have h1 : (scalarOf .Usize (min len.val 64)).val < len.val := h1
      have h2 : (scalarOf .Usize (min len.val 64)).val < 64 := h2
      omega
    · rfl

/-- The steps of such a loop, at most 64, take all of a list of 64 that `len`
takes. -/
theorem take_steps {α : Type} {l : List α} (h : l.length = 64) (n : Nat) :
    l.take (min n 64) = l.take n := by
  rw [← h]; exact List.take_eq_take_min.symm

/-- The index with 0 at each slot of the list. -/
def zeroed (a : Std.Array U8 256#usize) (l : List U32) : Std.Array U8 256#usize :=
  l.foldl (fun a i => a.set (ix i) 0#u8) a

/-- The table with the item of each slot of the list. -/
def stored {α : Type} (t : Std.Array α 256#usize) (l : List (U32 × α)) :
    Std.Array α 256#usize :=
  l.foldl (fun t e => t.set (ix e.1) e.2) t

theorem zeroed_succ (a : Std.Array U8 256#usize) {l : List U32} {k : Nat} (h : k < l.length)
    (d : U32) :
    zeroed a (l.take (k + 1)) = (zeroed a (l.take k)).set (ix (l.getD k d)) 0#u8 := by
  rw [zeroed, List.take_succ_eq_append_getElem h, List.foldl_append, List.getD_eq_getElem _ _ h]
  rfl

theorem stored_succ {α : Type} (t : Std.Array α 256#usize) {s : List U32} {c : List α} {k : Nat}
    (hs : k < s.length) (hc : k < c.length) (d : U32) (e : α) :
    stored t ((s.zip c).take (k + 1)) =
      (stored t ((s.zip c).take k)).set (ix (s.getD k d)) (c.getD k e) := by
  have h : k < (s.zip c).length := by rw [List.length_zip]; omega
  rw [stored, List.take_succ_eq_append_getElem h, List.foldl_append, List.getD_eq_getElem _ _ hs,
    List.getD_eq_getElem _ _ hc, List.getElem_zip]
  rfl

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

theorem rawAt_map {α β : Type} (f : α → β) (p : Nat) (t c : List α) (i : Nat) (d : α) :
    rawAt p (t.map f) (c.map f) i (f d) = f (rawAt p t c i d) := by
  rw [rawAt, rawAt, List.getD_map, List.getD_map]; split <;> rfl

/-- The read of slot `i` through the copies, as each of the functions does it:
`f` is the part of the item that it returns. -/
theorem read_eq {α β : Type} (h : PlacesShaped a s n) (t : Std.Array α 256#usize)
    (c : Std.Array α 64#usize) (i : U32) (d : α) (f : α → β) :
    (do
      let index ← lift (UScalar.cast .Usize i)
      if index ≥ 256#usize then ok (f d)
      else
        let place ← Array.index_usize a index
        if place = 0#u8 then
          let x ← Array.index_usize t index
          ok (f x)
        else
          let j ← place - 1#u8
          let k ← lift (UScalar.cast .Usize j)
          let x ← Array.index_usize c k
          ok (f x)) = ok (f (rawAt (placeOf a i.val) t.val c.val i.val d)) := by
  simp only [lift, bind_ok]
  by_cases hi : i.val < 256
  · have hg : ¬UScalar.cast .Usize i ≥ 256#usize := Nat.not_le.2 (ix_lt hi)
    simp only [hg, ↓reduceIte, index_place a hi, bind_ok, place_zero]
    by_cases h0 : placeOf a i.val = 0
    · simp only [h0, ↓reduceIte, read_getD t (ix_lt hi) d, bind_ok, rawAt, ix_val]
    · obtain ⟨x, hx, hc⟩ := place_sub h0
      have hp := (place_lt h h0).2
      have hv := place_val (k := placeOf a i.val - 1) (by omega)
      have hk : scalarOf .Usize (placeOf a i.val - 1) < 64#usize :=
        show (scalarOf .Usize (placeOf a i.val - 1)).val < 64 by rw [hv]; exact hp
      simp only [h0, ↓reduceIte, hx, bind_ok, hc, read_getD c hk d, rawAt, hv]
  · have hg : UScalar.cast .Usize i ≥ 256#usize :=
      show 256 ≤ (ix i).val from ix_val i ▸ Nat.not_lt.1 hi
    rw [ite_eq_left hg, rawAt_beyond t _ (Nat.not_lt.1 hi)]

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

theorem taken {s : Std.Array U32 64#usize} {n : Usize} {i : U32} (h : PlacesShaped a s.val n.val)
    (hp : HasPlace a n.val i.val) :
    Taken a s.val n.val (takeIndex a n i) (takeSlots a s n i).val (takeLen a n i).val i.val := by
  unfold takeIndex takeSlots takeLen
  by_cases h0 : placeOf a i.val = 0
  · have hn : n.val < 64 := hp.2.resolve_left fun hn => hn h0
    simp only [h0, ↓reduceIte]
    have hv : (scalarOf .U8 (n.val + 1)).val = n.val + 1 :=
      scalarOf_val (Nat.lt_of_le_of_lt (show n.val + 1 ≤ 64 by omega) (64#u8 : U8).hmax)
    have hl := place_val (k := n.val + 1) (by omega)
    have ha : ∀ j, placeOf (a.set (ix i) (scalarOf .U8 (n.val + 1))) j =
        if j = i.val then n.val + 1 else placeOf a j := fun j => by rw [placeOf_set i _ hp.1, hv]
    have hs : ∀ j, (s.set n i).val.getD j 0#u32 = if j = n.val then i else s.val.getD j 0#u32 :=
      fun j => by rw [set_getD]; simp only [show n < 64#usize from hn, and_true]
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨⟨by omega, fun j hj => ?_, fun j hj => ?_⟩, fun j => ?_⟩
    · rw [hs, ha]
      by_cases hj' : j = n.val
      · simp only [hj', ↓reduceIte]
      · have h2j := h2 j (by omega)
        have hne : (s.val.getD j 0#u32).val ≠ i.val := fun he => by rw [he, h0] at h2j; omega
        simp only [hj', hne, ↓reduceIte, h2j]
    · rw [ha] at hj ⊢
      by_cases hj' : j = i.val
      · simp only [hj', ↓reduceIte, hl, Nat.add_sub_cancel, hs, Nat.le_refl, and_self]
      · simp only [hj', ↓reduceIte] at hj ⊢
        have h3j := h3 j hj
        refine ⟨by omega, ?_⟩
        rw [hs, ite_eq_right (by omega)]
        exact h3j.2
    · rw [ha, placeTo, ite_eq_left h0]
  · simp only [h0, ↓reduceIte]
    refine ⟨h, fun j => ?_⟩
    rw [placeTo, ite_eq_right h0]
    split
    · next hj => rw [hj]; omega
    · rfl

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

/-! ## After a write-back -/

section WriteBack

variable {a : Std.Array U8 256#usize} {s : List U32} {n : Nat}

theorem placeOf_zeroed (a : Std.Array U8 256#usize) (l : List U32) (i : Nat) :
    placeOf (zeroed a l) i = if ∃ x ∈ l, x.val = i then 0 else placeOf a i := by
  induction l generalizing a with
  | nil => simp only [List.not_mem_nil, false_and, exists_false, ↓reduceIte]; rfl
  | cons y l ih =>
    rw [zeroed, List.foldl_cons, ← zeroed, ih]
    simp only [List.mem_cons, exists_eq_or_imp]
    by_cases hl : ∃ x ∈ l, x.val = i
    · simp only [hl, or_true, ↓reduceIte]
    · simp only [hl, or_false, ↓reduceIte]
      by_cases hy : y.val < 256
      · rw [placeOf_set y _ hy]
        simp only [eq_comm]
        rfl
      · rw [set_beyond a (fun h => hy (ix_val y ▸ h))]
        split
        · next he => exact Decidable.byContradiction fun hn => hy (he ▸ placeOf_lt hn)
        · rfl

/-- No slot has a copy after the index is cleared at the slots of the copies. -/
theorem zeroed_rest (h : PlacesShaped a s n) (hs : s.length = 64) (i : Nat) :
    placeOf (zeroed a (s.take n)) i = 0 := by
  rw [placeOf_zeroed]
  split
  · rfl
  · next hn =>
    refine Decidable.byContradiction fun hi => hn ?_
    obtain ⟨h1, h2⟩ := place_lt h hi
    have hl : placeOf a i - 1 < (s.take n).length := by rw [List.length_take]; omega
    refine ⟨(s.take n)[placeOf a i - 1], List.getElem_mem hl, ?_⟩
    rw [List.getElem_take, ← List.getD_eq_getElem s 0#u32]
    exact (h.2.2 i hi).2

theorem rest_shaped (h : ∀ i, placeOf a i = 0) (s : List U32) : PlacesShaped a s 0 :=
  ⟨Nat.zero_le _, fun _ hj => absurd hj (Nat.not_lt_zero _), fun i hi => absurd (h i) hi⟩

theorem rest_place (h : PlacesShaped a s 0) (i : Nat) : placeOf a i = 0 :=
  Decidable.byContradiction fun hi => Nat.not_lt_zero _ (place_lt h hi).1

/-- The table with the copies written back holds what the code read. -/
theorem stored_raw {α : Type} (h : PlacesShaped a s n) (hs : s.length = 64)
    (t : Std.Array α 256#usize) (c : Std.Array α 64#usize) (i : Nat) (d : α) :
    (stored t ((s.zip c.val).take n)).val.getD i d = rawAt (placeOf a i) t.val c.val i d := by
  have key : ∀ k ≤ n, (stored t ((s.zip c.val).take k)).val.getD i d =
      if placeOf a i ≠ 0 ∧ placeOf a i ≤ k then c.val.getD (placeOf a i - 1) d
      else t.val.getD i d := by
    intro k
    induction k with
    | zero => intro _; rw [ite_eq_right (by omega)]; rfl
    | succ k ih =>
      intro hk
      have hk' : k < 64 := by have := h.1; omega
      have hp := h.2.1 k (by omega)
      have hlt : ix (s.getD k 0#u32) < 256#usize := ix_lt (placeOf_lt (by rw [hp]; omega))
      rw [stored_succ t (hs ▸ hk') (by rw [c.property]; exact hk') 0#u32 d, set_getD, ix_val,
        ih (by omega)]
      simp only [hlt, and_true]
      by_cases hi : i = (s.getD k 0#u32).val
      · rw [ite_eq_left hi, hi, hp, ite_eq_left ⟨by omega, Nat.le_refl _⟩, Nat.add_sub_cancel]
      · have hne : placeOf a i ≠ k + 1 := fun he =>
          hi (place_inj h (by omega) (he.trans hp.symm))
        rw [ite_eq_right hi]
        exact ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl
  rw [key n (Nat.le_refl n), rawAt]
  by_cases hi : placeOf a i = 0
  · rw [ite_eq_left hi, ite_eq_right fun h => h.1 hi]
  · rw [ite_eq_right hi, ite_eq_left ⟨hi, (h.2.2 i hi).1⟩]

/-- The write-back changes no read: the table takes the copies, and the index
forgets them. -/
theorem raw_written {α : Type} (h : PlacesShaped a s n) (hs : s.length = 64)
    (t : Std.Array α 256#usize) (c : Std.Array α 64#usize) (c' : List α) (i : Nat) (d : α) :
    rawAt (placeOf (zeroed a (s.take n)) i) (stored t ((s.zip c.val).take n)).val c' i d =
      rawAt (placeOf a i) t.val c.val i d := by
  rw [zeroed_rest h hs, rawAt, ite_eq_left rfl, stored_raw h hs]

end WriteBack

end Krepi.Proofs.Ipc.Refinement.CopiesLemmas
