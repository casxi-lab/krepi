module

public import Krepi.Statements.Vm.WriteSets
public import Krepi.Proofs.Vm.Refinement.ObjectsLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: the write-set buffer

The functions of the buffer that the target reaches, `position`, `stage_in` and `stage`, on the
values of the code: `bufferPlace` is the place of a key and `pushItem` the buffer with an item of
the table added. The lemmas `writeSetRepr_*` say which buffer of the specification the result stands
for.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Vm Krepi.Spec.Objects Krepi.Statements
open Krepi.Statements.Vm.Objects Krepi.Proofs.Objects.Refinement
open Krepi.Proofs.Vm.Refinement.TryLemmas

namespace Krepi.Proofs.Vm.Refinement.ObjectsLemmas

/-! ## The items of a buffer -/

/-- The items of a buffer, each a key with its copy. -/
def itemsOf (ws : objects.WriteSet) : List (objects.WriteKey × objects.WriteCopy) :=
  (ws.keys.val.zip ws.copies.val).take ws.len.val

/-- The keys of the items of a buffer, as those of the specification. -/
def keysOf (ws : objects.WriteSet) : List Key := (itemsOf ws).map (keyOf ·.1)

/-- Items of the code as those of the specification. -/
def itemsAs (l : List (objects.WriteKey × objects.WriteCopy)) : List (Key × Copy) :=
  l.map fun x => (keyOf x.1, copyOf x.2)

theorem itemsOf_getElem? (ws : objects.WriteSet) (j : Nat) :
    (itemsOf ws)[j]? = if j < ws.len.val then
      (ws.keys.val[j]?).bind fun k => (ws.copies.val[j]?).map fun c => (k, c) else none := by
  rw [itemsOf, List.getElem?_take]
  split
  · rw [List.zip_eq_zipWith, List.getElem?_zipWith']
    cases ws.keys.val[j]? <;> cases ws.copies.val[j]? <;> rfl
  · rfl

theorem keysOf_eq (ws : objects.WriteSet) :
    keysOf ws = (ws.keys.val.take ws.len.val).map keyOf := by
  have hl : ws.keys.val.length ≤ ws.copies.val.length := by simp
  rw [keysOf, itemsOf, show (fun x : objects.WriteKey × objects.WriteCopy => keyOf x.1) =
    keyOf ∘ Prod.fst from rfl, ← List.map_map, List.map_take, List.map_fst_zip hl]

theorem keysOf_length (ws : objects.WriteSet) : (keysOf ws).length = min ws.len.val 64 := by
  simp [keysOf_eq]

/-- The place of the first item under a key. -/
def bufferPlace (ws : objects.WriteSet) (K : Key) : Option Nat := (keysOf ws).findIdx? (· == K)

theorem bufferPlace_eq_none {ws : objects.WriteSet} {K : Key} :
    bufferPlace ws K = none ↔ K ∉ keysOf ws := by
  rw [bufferPlace, List.findIdx?_eq_none_iff]
  exact ⟨fun h hm => by simpa using h K hm, fun h x hx => by
    rw [beq_eq_false_iff_ne]; exact fun e => h (e ▸ hx)⟩

/-! ## An item added -/

/-- The buffer with the key `k` and the copy of its item in the table `t`
added at its end, as the staging of a new key leaves it when there is room. -/
def pushItem (t : objects.ObjectTable) (ws : objects.WriteSet) (k : objects.WriteKey) :
    objects.WriteSet :=
  { keys := ws.keys.set ws.len k
    copies := ws.copies.set ws.len (copyIn t k)
    len := Usize.wrapping_add ws.len 1#usize }

section Push

variable (t : objects.ObjectTable) {ws : objects.WriteSet} (hlen : ws.len.val < 64)
  (k : objects.WriteKey)
include hlen

theorem pushItem_len : (pushItem t ws k).len.val = ws.len.val + 1 := by
  have hs : 65 < UScalar.size .Usize := by
    rw [UScalar.size_def, UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  rw [pushItem, Usize.wrapping_add_val_eq, show (1#usize).val = 1 from rfl,
    Nat.mod_eq_of_lt (by omega)]

theorem itemsOf_pushItem : itemsOf (pushItem t ws k) = itemsOf ws ++ [(k, copyIn t k)] := by
  have hl : (itemsOf ws).length = ws.len.val := by simp [itemsOf]; omega
  refine List.ext_getElem? fun j => ?_
  rw [List.getElem?_append, itemsOf_getElem?, itemsOf_getElem?, pushItem_len t hlen k, hl]
  simp only [pushItem, Array.set_val_eq]
  by_cases hj : j < ws.len.val
  · simp only [hj, show j < ws.len.val + 1 by omega, ↓reduceIte,
      List.getElem?_set_ne (show ws.len.val ≠ j by omega)]
  · by_cases hj' : j = ws.len.val
    · subst hj'
      rw [List.getElem?_set_self (by simpa using hlen),
        List.getElem?_set_self (by simpa using hlen)]
      simp
    · simp only [hj, show ¬ j < ws.len.val + 1 by omega, ↓reduceIte]
      rw [List.getElem?_eq_none (by simp; omega)]

end Push

/-! ## The buffer of the specification -/

section Repr

variable {ws : objects.WriteSet} {B : WriteSet}

theorem writeSetRepr_entries (h : WriteSetRepr ws B) :
    B.entries = (itemsOf ws).map fun x => (keyOf x.1, copyOf x.2) := h.2

theorem writeSetRepr_len (h : WriteSetRepr ws B) : B.entries.length = ws.len.val := by
  have := h.1
  rw [writeSetRepr_entries h]; simp [itemsOf, W] at *; omega

theorem writeSetRepr_le (h : WriteSetRepr ws B) : B.entries.length ≤ W :=
  writeSetRepr_len h ▸ h.1

/-- The keys of the buffer of the specification. -/
theorem writeSetRepr_keysOf (h : WriteSetRepr ws B) : B.keys = keysOf ws := by
  rw [WriteSet.keys, writeSetRepr_entries h, List.map_map]; rfl

/-- A buffer whose items are those of `B`, place by place. -/
theorem writeSetRepr_of_getElem? (hw : ws.len.val ≤ 64)
    (h : ∀ j : Nat, B.entries[j]? = ((itemsOf ws)[j]?).map
      fun x : objects.WriteKey × objects.WriteCopy => (keyOf x.1, copyOf x.2)) :
    WriteSetRepr ws B := by
  refine ⟨hw, List.ext_getElem? fun j => ?_⟩
  rw [h j, ← List.getElem?_map]; rfl

/-- An item added is the item that `WriteSet.stage` adds. -/
theorem writeSetRepr_pushItem (h : WriteSetRepr ws B) (t : objects.ObjectTable)
    (hlen : ws.len.val < 64) (k : objects.WriteKey) :
    WriteSetRepr (pushItem t ws k)
      ⟨B.entries ++ [(keyOf k, (tableOf t).item (keyOf k))]⟩ := by
  refine writeSetRepr_of_getElem? (by rw [pushItem_len t hlen]; omega) fun j => ?_
  rw [← List.getElem?_map, itemsOf_pushItem t hlen, List.map_append, ← writeSetRepr_entries h]
  simp only [List.map_cons, List.map_nil, copyOf_copyIn]

end Repr

/-! ## The functions of the buffer -/

/-- The loop of `position` from place `index`: the place of the first key equal to `k` from there
on, none beyond the keys. -/
theorem write_set_position_loop_spec (ws : objects.WriteSet) (k : objects.WriteKey)
    (index : Usize) :
    objects.write_set.WriteSet.position_loop ws k index ⦃ o => o.map (·.val) =
      (((keysOf ws).drop index.val).findIdx? (· == keyOf k)).map (· + index.val) ⦄ := by
  have hlen := keysOf_length ws
  unfold objects.write_set.WriteSet.position_loop
  apply loop.spec_decr_nat (measure := fun (i : Usize) => 64 - i.val)
    (inv := fun (i : Usize) =>
      (((keysOf ws).drop i.val).findIdx? (· == keyOf k)).map (· + i.val) =
        (((keysOf ws).drop index.val).findIdx? (· == keyOf k)).map (· + index.val))
  · intro i hinv
    unfold objects.write_set.WriteSet.position_loop.body
    simp only [write_set_capacity_eq]
    by_cases h1 : i < ws.len
    · by_cases h2 : i < 64#usize
      · have hi : i.val < (keysOf ws).length := by rw [hlen]; scalar_tac
        have hw : i.val < ws.keys.val.length := by simp; scalar_tac
        have hv : (keysOf ws)[i.val] = keyOf ws.keys.val[i.val] := by
          simp only [keysOf_eq, List.getElem_map, List.getElem_take]
        rw [List.drop_eq_getElem_cons hi, List.findIdx?_cons, hv] at hinv
        simp only [h1, h2, ↓reduceIte, index_usize_eq ws.keys i hw, bind_ok, same_key_eq]
        by_cases he : (keyOf ws.keys.val[i.val] == keyOf k) = true
        · simp only [he, ↓reduceIte, Option.map_some, Nat.zero_add] at hinv
          simp only [he, ↓reduceIte, spec_ok, Option.map_some]
          exact hinv
        · obtain ⟨n, hn, hnv⟩ := spec_iff.1 (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
          have hnv' : n.val = i.val + 1 := hnv
          simp only [he, Bool.false_eq_true, ↓reduceIte, Option.map_map] at hinv
          simp only [he, Bool.false_eq_true, ↓reduceIte, hn, bind_ok, spec_ok, hnv']
          refine ⟨Eq.trans ?_ hinv, by scalar_tac⟩
          congr 1
          funext x
          exact (Nat.add_right_comm x 1 i.val).symm
      · simp only [h1, h2, ↓reduceIte, spec_ok, Option.map_none]
        rw [← hinv, List.drop_eq_nil_of_le (by rw [hlen]; scalar_tac)]; rfl
    · simp only [h1, ↓reduceIte, spec_ok, Option.map_none]
      rw [← hinv, List.drop_eq_nil_of_le (by rw [hlen]; scalar_tac)]; rfl
  · rfl

/-- `WriteSet::position`: the place of the first key equal to `k`, none when
the buffer does not hold it. -/
theorem write_set_position_spec (ws : objects.WriteSet) (k : objects.WriteKey) :
    objects.write_set.WriteSet.position ws k ⦃ o => o.map (·.val) = bufferPlace ws (keyOf k) ⦄ :=
  spec_mono (write_set_position_loop_spec ws k 0#usize) fun _ h => by
    rw [h, show (0#usize).val = 0 from rfl, List.drop_zero]
    exact congrFun Option.map_id _

/-- `stage_in`: the staging of a key from the table of a view. -/
theorem stage_in_eq (ws : objects.WriteSet) (v : objects.table.TableView) (k : objects.WriteKey)
    (hU : Usize64) :
    objects.write_set.WriteSet.stage_in ws v k =
      ok (if keyOf k ∈ keysOf ws then (.Ok (), ws)
        else if 64 ≤ ws.len.val then (.Err .WriteSetFull, ws)
        else (.Ok (), pushItem (viewTable v) ws k)) := by
  unfold objects.write_set.WriteSet.stage_in
  obtain ⟨o, h, hp⟩ := spec_iff.1 (write_set_position_spec ws k)
  cases o with
  | none =>
    have hm : keyOf k ∉ keysOf ws := bufferPlace_eq_none.1 hp.symm
    simp only [h, hm, bind_ok, ↓reduceIte, write_set_capacity_eq]
    by_cases hl : ws.len ≥ 64#usize
    · have hl' : 64 ≤ ws.len.val := by scalar_tac
      simp only [hl, hl', ↓reduceIte]
    · have hl' : ws.len.val < 64 := by scalar_tac
      obtain ⟨n, hn, hnv⟩ := spec_iff.1
        (Usize.add_spec (x := ws.len) (y := 1#usize) (by scalar_tac))
      have he : n = Usize.wrapping_add ws.len 1#usize := by
        refine UScalar.eq_of_val_eq ?_
        rw [hnv]
        exact (pushItem_len (viewTable v) hl' k).symm
      have h1 := fun x => eq_ok_of_spec
        (Array.update_spec ws.copies ws.len x (by simpa using hl'))
      have h2 := eq_ok_of_spec (Array.update_spec ws.keys ws.len k (by simpa using hl'))
      simp only [hl, show ¬ 64 ≤ ws.len.val by omega, ↓reduceIte, item_eq v k hU, bind_ok, h1, h2,
        hn, he, pushItem]
  | some i =>
    have hm : keyOf k ∈ keysOf ws := Classical.byContradiction fun hc => by
      rw [bufferPlace_eq_none.2 hc] at hp; cases hp
    simp only [h, hm, bind_ok, ↓reduceIte]

/-- `WriteSet::stage`: a key that the buffer holds keeps its copy, a new key
in a full buffer is `WriteSetFull`, and a new key otherwise is added with the
copy of its item. -/
theorem stage_eq (ws : objects.WriteSet) (t : objects.ObjectTable) (k : objects.WriteKey)
    (hU : Usize64) :
    objects.write_set.WriteSet.stage ws t k =
      ok (if keyOf k ∈ keysOf ws then (.Ok (), ws)
        else if 64 ≤ ws.len.val then (.Err .WriteSetFull, ws)
        else (.Ok (), pushItem t ws k)) := by
  obtain ⟨v, hv, rfl⟩ := spec_iff.1 (view_spec t)
  unfold objects.write_set.WriteSet.stage
  rw [hv, bind_ok, stage_in_eq ws v k hU]

end Krepi.Proofs.Vm.Refinement.ObjectsLemmas
