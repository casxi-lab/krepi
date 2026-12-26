module

public import Krepi.Statements.Waits.Copies
public import Krepi.Proofs.Waits.Refinement.TryLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: tables of copies

Beside each table of 256 records the code has 64 copies, their number and an index with the place
of the copy of each slot. This module holds what the functions on them share, over
`(index, slots, len)` and not over one structure of the code: a read through the copies
(`read_all`) and the place that a write takes (`HasPlace`, `taken`, `rawAt_taken`), which there
always is beside a buffer with the key of each copy (`places_room`). Before that it has what the
code does with its arrays, an access beyond the length included, and the rules of its loops: a
search (`loop_first`), a state changed at each number (`loop_each`), an array filled from a
position on (`fill`).
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open KrepiGen.Waits
open Krepi.Statements.Waits (placeOf rawAt PlacesShaped)
open Krepi.Spec.Objects (Key WriteSet)
open Krepi.Statements.Waits.Objects (refOf)
open Krepi.Proofs.Objects.Refinement (spec_iff word32_inj word64_inj)
open Krepi.Proofs.Waits.Refinement.ObjectsLemmas
  (scalarOf eq_scalarOf scalarOf_val cast_eq_scalarOf)

namespace Krepi.Proofs.Waits.Refinement.CopiesLemmas

/-! ## Arrays of the code -/

section Arrays

variable {α : Type} {m : Usize}

theorem getElem_total (v : Std.Array α m) (i : Usize) (d : α) :
    v[i]? = if i < m then some (v.val.getD i.val d) else none := by
  have hl : v.val.length = m.val := v.property
  rw [Array.getElem?_Usize_eq, List.getD_eq_getElem?_getD]
  by_cases h : i < m
  · rw [List.getElem?_eq_getElem (hl ▸ h), ite_eq_left h]; rfl
  · rw [List.getElem?_eq_none (hl ▸ Nat.not_lt.1 h), ite_eq_right h]

/-- A read, also beyond the length. -/
theorem index_total (v : Std.Array α m) (i : Usize) (d : α) :
    Array.index_usize v i =
      if i < m then ok (v.val.getD i.val d) else fail .arrayOutOfBounds := by
  rw [Array.index_usize, getElem_total v i d]
  by_cases h : i < m <;> simp only [h, ↓reduceIte]

/-- A write, also beyond the length. -/
theorem update_total (v : Std.Array α m) (i : Usize) (x : α) :
    Array.update v i x = if i < m then ok (v.set i x) else fail .arrayOutOfBounds := by
  rw [Array.update, getElem_total v i x]
  by_cases h : i < m
  · simp only [h, ↓reduceIte]; rfl
  · simp only [h, ↓reduceIte]

/-- A borrow of an item, also beyond the length. -/
theorem index_mut_total (v : Std.Array α m) (i : Usize) (d : α) :
    Array.index_mut_usize v i =
      if i < m then ok (v.val.getD i.val d, v.set i) else fail .arrayOutOfBounds := by
  rw [Array.index_mut_usize, index_total v i d]
  split
  · exact bind_tc_ok _ _
  · exact bind_tc_fail _ _

theorem read_getD (v : Std.Array α m) {i : Usize} (h : i < m) (d : α) :
    Array.index_usize v i = ok (v.val.getD i.val d) :=
  (index_total v i d).trans (ite_eq_left h)

theorem update_eq (v : Std.Array α m) {i : Usize} (h : i < m) (x : α) :
    Array.update v i x = ok (v.set i x) :=
  (update_total v i x).trans (ite_eq_left h)

theorem index_mut_eq (v : Std.Array α m) {i : Usize} (h : i < m) (d : α) :
    Array.index_mut_usize v i = ok (v.val.getD i.val d, v.set i) :=
  (index_mut_total v i d).trans (ite_eq_left h)

theorem set_set (v : Std.Array α m) (i : Usize) (x y : α) : (v.set i x).set i y = v.set i y := by
  simp only [Array.eq_iff, Array.set_val_eq, List.set_set]

theorem list_set_getD (l : List α) (i : Nat) (x : α) (j : Nat) (d : α) :
    (l.set i x).getD j d = if j = i ∧ i < l.length then x else l.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases hj : i = j
  · subst hj
    by_cases hi : i < l.length
    · simp only [hi, ↓reduceIte, and_self, Option.getD_some]
    · simp only [hi, ↓reduceIte, and_false, List.getElem?_eq_none (Nat.not_lt.1 hi)]
  · simp only [hj, Ne.symm hj, ↓reduceIte, false_and]

theorem set_getD (v : Std.Array α m) (i : Usize) (x : α) (j : Nat) (d : α) :
    (v.set i x).val.getD j d = if j = i.val ∧ i < m then x else v.val.getD j d := by
  rw [Array.set_val_eq, list_set_getD, v.property]; rfl

theorem list_set_self (l : List α) (i : Nat) (d : α) : l.set i (l.getD i d) = l := by
  by_cases h : i < l.length
  · rw [List.getD_eq_getElem _ _ h, List.set_getElem_self]
  · exact List.set_eq_of_length_le (Nat.not_lt.1 h)

/-- A value written back over itself. -/
theorem set_self (v : Std.Array α m) (i : Usize) (d : α) : v.set i (v.val.getD i.val d) = v :=
  (Array.eq_iff _ _).2 (by rw [Array.set_val_eq, list_set_self])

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

/-! ## Arrays of a few items

A read of a literal position as a rewriting, without a computation on the width of `usize`. -/

section Few

variable {α : Type} {m : Usize}

theorem read_at (v : Std.Array α m) {i : Usize} {k : Nat} (hi : i.val = k) (h : k < m.val)
    (d : α) : Array.index_usize v i = ok (v.val.getD k d) := by
  subst hi
  exact read_getD v h d

theorem make_read {l : List α} {h : l.length = m.val} {i : Usize} {k : Nat} (hi : i.val = k)
    {x : α} (hx : l[k]? = some x) : Array.index_usize (Std.Array.make m l h) i = ok x := by
  rw [Array.index_usize, Array.getElem?_Usize_eq, Array.make_val, hi, hx]

theorem make_read0 (a : α) (l : List α) (h : (a :: l).length = m.val) :
    Array.index_usize (Std.Array.make m (a :: l) h) 0#usize = ok a := make_read rfl rfl

theorem make_read1 (a b : α) (l : List α) (h : (a :: b :: l).length = m.val) :
    Array.index_usize (Std.Array.make m (a :: b :: l) h) 1#usize = ok b := make_read rfl rfl

theorem make_read2 (a b c : α) (l : List α) (h : (a :: b :: c :: l).length = m.val) :
    Array.index_usize (Std.Array.make m (a :: b :: c :: l) h) 2#usize = ok c := make_read rfl rfl

theorem make_read3 (a b c d : α) (l : List α) (h : (a :: b :: c :: d :: l).length = m.val) :
    Array.index_usize (Std.Array.make m (a :: b :: c :: d :: l) h) 3#usize = ok d :=
  make_read rfl rfl

theorem read4 (a : Std.Array α 4#usize) (d : α) :
    Array.index_usize a 0#usize = ok (a.val.getD 0 d) ∧
      Array.index_usize a 1#usize = ok (a.val.getD 1 d) ∧
      Array.index_usize a 2#usize = ok (a.val.getD 2 d) ∧
      Array.index_usize a 3#usize = ok (a.val.getD 3 d) :=
  ⟨read_at a rfl (by decide) d, read_at a rfl (by decide) d, read_at a rfl (by decide) d,
    read_at a rfl (by decide) d⟩

theorem read11 (a : Std.Array α 11#usize) (d : α) :
    Array.index_usize a 0#usize = ok (a.val.getD 0 d) ∧
      Array.index_usize a 1#usize = ok (a.val.getD 1 d) ∧
      Array.index_usize a 2#usize = ok (a.val.getD 2 d) ∧
      Array.index_usize a 3#usize = ok (a.val.getD 3 d) ∧
      Array.index_usize a 4#usize = ok (a.val.getD 4 d) ∧
      Array.index_usize a 5#usize = ok (a.val.getD 5 d) ∧
      Array.index_usize a 6#usize = ok (a.val.getD 6 d) ∧
      Array.index_usize a 7#usize = ok (a.val.getD 7 d) ∧
      Array.index_usize a 8#usize = ok (a.val.getD 8 d) ∧
      Array.index_usize a 9#usize = ok (a.val.getD 9 d) ∧
      Array.index_usize a 10#usize = ok (a.val.getD 10 d) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact read_at a rfl (by decide) d

/-- The eleven items one by one are the list. -/
theorem list11 {l : List α} (h : l.length = 11) (d : α) :
    [l.getD 0 d, l.getD 1 d, l.getD 2 d, l.getD 3 d, l.getD 4 d, l.getD 5 d, l.getD 6 d,
      l.getD 7 d, l.getD 8 d, l.getD 9 d, l.getD 10 d] = l := by
  match l, h with
  | [_, _, _, _, _, _, _, _, _, _, _], _ => rfl

theorem positions_eq (v : Std.Array α 4#usize) (a b c d : α) :
    (((v.set 0#usize a).set 1#usize b).set 2#usize c).set 3#usize d =
      Std.Array.make 4#usize [a, b, c, d] := by
  have h : v.val.length = 4 := v.property
  rw [Array.eq_iff, Array.make_val]
  simp only [Array.set_val_eq]
  match v.val, h with
  | [_, _, _, _], _ => rfl

end Few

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

/-- A search over the numbers from `i` to `n`: the first answer of `g`, and `d` without one. -/
theorem loop_first {β : Type} {body : Usize → Result (ControlFlow Usize β)} {n : Nat}
    (hn : n ≤ 256) (g : Nat → Option β) (d : β)
    (hb : ∀ i : Usize, body i =
      if i.val < n then
        match g i.val with
        | some b => ok (.done b)
        | none => ok (.cont (scalarOf .Usize (i.val + 1)))
      else ok (.done d)) (i : Usize) :
    loop body i = ok (((List.range' i.val (n - i.val)).findSome? g).getD d) := by
  obtain ⟨m, hm⟩ : ∃ m, m = n - i.val := ⟨_, rfl⟩
  induction m generalizing i with
  | zero => rw [loop, hb, ite_eq_right (by omega), ← hm]; exact bind_ok _ _
  | succ m ih =>
    have hv := place_val (k := i.val + 1) (by omega)
    rw [loop, hb, ite_eq_left (by omega), ← hm, List.range'_succ, List.findSome?_cons]
    cases g i.val with
    | some b => exact bind_ok _ _
    | none =>
      refine (bind_ok _ _).trans ((ih _ (by omega)).trans ?_)
      rw [hv, show n - (i.val + 1) = m by omega]

/-- A loop that changes a state `s` by `f` at each number from `i` to `n` and keeps `I`; `x s i` is
the state of the code. -/
theorem loop_each {σ τ β : Type} {body : τ → Result (ControlFlow τ β)} {n : Nat} (hn : n ≤ 256)
    (x : σ → Usize → τ) (I : σ → Prop) (f : σ → Nat → σ) (out : σ → β)
    (step : ∀ s i, I s → i.val < n →
      body (x s i) = ok (.cont (x (f s i.val) (scalarOf .Usize (i.val + 1)))) ∧ I (f s i.val))
    (stop : ∀ s i, I s → n ≤ i.val → body (x s i) = ok (.done (out s))) {s : σ} (hs : I s)
    (i : Usize) :
    loop body (x s i) = ok (out ((List.range' i.val (n - i.val)).foldl f s)) ∧
      I ((List.range' i.val (n - i.val)).foldl f s) := by
  obtain ⟨m, hm⟩ : ∃ m, m = n - i.val := ⟨_, rfl⟩
  induction m generalizing s i with
  | zero =>
    rw [← hm, loop, stop s i hs (by omega)]
    exact ⟨bind_ok _ _, hs⟩
  | succ m ih =>
    obtain ⟨hb, hs'⟩ := step s i hs (by omega)
    have hv := place_val (k := i.val + 1) (by omega)
    have h := ih hs' (scalarOf .Usize (i.val + 1)) (by omega)
    rw [hv, show n - (i.val + 1) = m by omega] at h
    rw [← hm, loop, hb, List.range'_succ]
    exact ⟨(bind_ok _ _).trans h.1, h.2⟩

section Search

variable {α : Type} (l : List Nat) (t : Nat → Bool)

theorem findSome_bind (s : Nat → Option α) :
    ((l.findSome? fun p => if t p then some (s p) else none).getD none) =
      (l.find? t).bind s := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.findSome?_cons, List.find?_cons]
    cases t p
    · exact ih
    · rfl

theorem findSome_find (s : Nat → α) :
    ((l.findSome? fun p => if t p then some (some (s p)) else none).getD none) =
      (l.find? t).map s :=
  (findSome_bind l t fun p => some (s p)).trans Option.map_eq_bind.symm

theorem findSome_ite (b d : α) :
    ((l.findSome? fun p => if t p then some b else none).getD d) = if l.any t then b else d := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.findSome?_cons, List.any_cons]
    cases t p
    · exact ih
    · rfl

theorem findSome_any :
    ((l.findSome? fun p => if t p then some true else none).getD false) = l.any t := by
  rw [findSome_ite]; cases l.any t <;> rfl

end Search

section Fill

variable {α : Type} {m : Usize}

/-- The array `a` with the items of `f` from the position `p` on. -/
def fill (a : Std.Array α m) (p : Nat) (f : Nat → α) : Std.Array α m :=
  (List.range' p (m.val - p)).foldl (fun a k => a.set (scalarOf .Usize k) (f k)) a

/-- Two states that a loop changes side by side, such as two arrays that it fills. -/
theorem foldl_pair {σ τ : Type} (l : List Nat) (f : σ → Nat → σ) (g : τ → Nat → τ) (a : σ)
    (b : τ) :
    l.foldl (fun s k => (f s.1 k, g s.2 k)) (a, b) = (l.foldl f a, l.foldl g b) := by
  induction l generalizing a b with
  | nil => rfl
  | cons k l ih => exact ih _ _

theorem fill_getD (hm : m.val ≤ 256) (a : Std.Array α m) (p : Nat) (f : Nat → α) (k : Nat)
    (d : α) :
    (fill a p f).val.getD k d = if p ≤ k ∧ k < m.val then f k else a.val.getD k d := by
  unfold fill
  obtain ⟨r, hr⟩ : ∃ r, r = m.val - p := ⟨_, rfl⟩
  rw [← hr]
  induction r generalizing a p with
  | zero => rw [ite_eq_right (by omega)]; rfl
  | succ r ih =>
    have hv := place_val (k := p) (by omega)
    have hp : scalarOf .Usize p < m :=
      show (scalarOf .Usize p).val < m.val by rw [hv]; omega
    rw [List.range'_succ, List.foldl_cons, ih _ _ (by omega), set_getD, hv]
    grind

theorem fill_val (hm : m.val ≤ 256) (a : Std.Array α m) (f : Nat → α) :
    (fill a 0 f).val = (List.range m.val).map f := by
  refine List.ext_getElem ?_ fun k h₁ h₂ => ?_
  · rw [(fill a 0 f).property, List.length_map, List.length_range]
  · have hk : k < m.val := by rwa [(fill a 0 f).property] at h₁
    rw [List.getElem_map, List.getElem_range, ← List.getD_eq_getElem _ (f k) h₁, fill_getD hm,
      ite_eq_left ⟨Nat.zero_le _, hk⟩]

theorem fill_zero (a : Std.Array α 4#usize) (f : Nat → α) :
    fill a 0 f = Std.Array.make 4#usize [f 0, f 1, f 2, f 3] :=
  (Array.eq_iff _ _).2 (fill_val (by decide) a f)

theorem fill_zero_six (a : Std.Array α 6#usize) (f : Nat → α) :
    fill a 0 f = Std.Array.make 6#usize [f 0, f 1, f 2, f 3, f 4, f 5] :=
  (Array.eq_iff _ _).2 (fill_val (by decide) a f)

end Fill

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

theorem place_le (h : PlacesShaped a s n) (i : Nat) : placeOf a i ≤ 64 := by
  by_cases hi : placeOf a i = 0
  · omega
  · have := place_lt h hi; omega

/-- The read of slot `i` through the copies, as each of the functions does it, for all arguments:
`g` is what it does with the item. An index beyond the copies is an access out of bounds. -/
theorem read_all {α β : Type} (t : Std.Array α 256#usize) (c : Std.Array α 64#usize) (i : U32)
    (d : α) (g : α → Result β) {e : Result β} (he : 256 ≤ i.val → g d = e) :
    (do
      let index ← lift (UScalar.cast .Usize i)
      if index ≥ 256#usize then e
      else
        let place ← Array.index_usize a index
        if place = 0#u8 then
          let x ← Array.index_usize t index
          g x
        else
          let j ← place - 1#u8
          let k ← lift (UScalar.cast .Usize j)
          let x ← Array.index_usize c k
          g x) =
      if placeOf a i.val ≤ 64 then g (rawAt (placeOf a i.val) t.val c.val i.val d)
      else fail .arrayOutOfBounds := by
  simp only [lift, bind_ok]
  by_cases hi : i.val < 256
  · have hg : ¬UScalar.cast .Usize i ≥ 256#usize := Nat.not_le.2 (ix_lt hi)
    simp only [hg, ↓reduceIte, index_place a hi, bind_ok, place_zero]
    by_cases h0 : placeOf a i.val = 0
    · simp only [h0, ↓reduceIte, read_getD t (ix_lt hi) d, bind_ok, rawAt, ix_val, Nat.zero_le]
    · obtain ⟨x, hx, hc⟩ := place_sub h0
      have hm : placeOf a i.val < 256 := (a.val.getD i.val 0#u8).hmax
      have hv := place_val (k := placeOf a i.val - 1) (by omega)
      have hk : scalarOf .Usize (placeOf a i.val - 1) < 64#usize ↔ placeOf a i.val ≤ 64 :=
        show (scalarOf .Usize (placeOf a i.val - 1)).val < 64 ↔ _ by rw [hv]; omega
      simp only [h0, ↓reduceIte, hx, bind_ok, hc, index_total c _ d, rawAt, hv, hk]
      split
      · exact bind_ok _ _
      · exact bind_fail _ _
  · have hi := Nat.not_lt.1 hi
    have hg : UScalar.cast .Usize i ≥ 256#usize := show 256 ≤ (ix i).val from ix_val i ▸ hi
    have h0 : placeOf a i.val = 0 :=
      Decidable.byContradiction fun hn => Nat.not_lt.2 hi (placeOf_lt hn)
    rw [ite_eq_left hg, rawAt_beyond t _ hi, h0, ite_eq_left (Nat.zero_le _), he hi]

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

/-- A copy that is there has the number of its slot at its place already. -/
theorem slots_set {s : List U32} {i : U32} (h : PlacesShaped a s n) (h0 : placeOf a i.val ≠ 0) :
    s.set (placeOf a i.val - 1) i = s :=
  (congrArg (s.set _) (UScalar.eq_of_val_eq (h.2.2 i.val h0).2).symm).trans
    (list_set_self s _ 0#u32)

/-- The write of slot `i`, over the list of the slot numbers of the copies. -/
theorem taken {s : List U32} {n : Usize} {i : U32} (h : PlacesShaped a s n.val)
    (hl : s.length = 64) (hp : HasPlace a n.val i.val) :
    Taken a s n.val (takeIndex a n i) (s.set (placeTo a n.val i.val) i) (takeLen a n i).val
      i.val := by
  unfold takeIndex takeLen
  by_cases h0 : placeOf a i.val = 0
  · have hn : n.val < 64 := hp.2.resolve_left fun hn => hn h0
    have hk : placeTo a n.val i.val = n.val := by rw [placeTo, ite_eq_left h0]
    simp only [h0, hk, ↓reduceIte]
    have hv : (scalarOf .U8 (n.val + 1)).val = n.val + 1 :=
      scalarOf_val (Nat.lt_of_le_of_lt (show n.val + 1 ≤ 64 by omega) (64#u8 : U8).hmax)
    have hl' := place_val (k := n.val + 1) (by omega)
    have ha : ∀ j, placeOf (a.set (ix i) (scalarOf .U8 (n.val + 1))) j =
        if j = i.val then n.val + 1 else placeOf a j := fun j => by rw [placeOf_set i _ hp.1, hv]
    have hs : ∀ j, (s.set n.val i).getD j 0#u32 = if j = n.val then i else s.getD j 0#u32 :=
      fun j => by rw [list_set_getD]; simp only [hl, hn, and_true]
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨⟨by omega, fun j hj => ?_, fun j hj => ?_⟩, fun j => by rw [ha, hk]⟩
    · rw [hs, ha]
      by_cases hj' : j = n.val
      · simp only [hj', ↓reduceIte]
      · have h2j := h2 j (by omega)
        rw [ite_eq_right hj', ite_eq_right fun he => by rw [he, h0] at h2j; omega, h2j]
    · rw [ha] at hj ⊢
      by_cases hj' : j = i.val
      · simp only [hj', ↓reduceIte, hl', Nat.add_sub_cancel, hs, Nat.le_refl, and_self]
      · rw [ite_eq_right hj'] at hj ⊢
        have h3j := h3 j hj
        exact ⟨by omega, by rw [hs, ite_eq_right (by omega)]; exact h3j.2⟩
  · have hk : placeTo a n.val i.val = placeOf a i.val - 1 := by rw [placeTo, ite_eq_right h0]
    rw [hk, slots_set h h0]
    simp only [h0, ↓reduceIte]
    refine ⟨h, fun j => ?_⟩
    rw [hk]
    split
    · next hj => rw [hj]; omega
    · rfl

/-- The wait records, whose copies have an array of slot numbers. -/
theorem taken_slots {s : Std.Array U32 64#usize} {n : Usize} {i : U32}
    (h : PlacesShaped a s.val n.val) (hp : HasPlace a n.val i.val) :
    Taken a s.val n.val (takeIndex a n i) (takeSlots a s n i).val (takeLen a n i).val i.val := by
  have hs : (takeSlots a s n i).val = s.val.set (placeTo a n.val i.val) i := by
    unfold takeSlots placeTo
    by_cases h0 : placeOf a i.val = 0
    · simp only [h0, ↓reduceIte, Array.set_val_eq]
    · simp only [h0, ↓reduceIte, slots_set h h0]
  rw [hs]
  exact taken h s.property hp

/-- The wait sets and the notifications, whose copies `c` name their slots themselves by `f`. -/
theorem taken_fields {α : Type} {c : Std.Array α 64#usize} {f : α → U32} {n : Usize} {i : U32}
    {x : α} (h : PlacesShaped a (c.val.map f) n.val) (hp : HasPlace a n.val i.val)
    (hx : f x = i) :
    Taken a (c.val.map f) n.val (takeIndex a n i)
      ((c.set (scalarOf .Usize (placeTo a n.val i.val)) x).val.map f) (takeLen a n i).val
      i.val := by
  have hk := placeTo_lt h hp
  rw [Array.set_val_eq, List.map_set, hx, place_val (by omega)]
  exact taken h (by rw [List.length_map]; exact c.property) hp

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
