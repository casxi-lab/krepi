module

public import Krepi.Proofs.Vm.Refinement.BufferLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: the quota record in a buffer

The functions that read and replace the quota record in the copy that a buffer holds under a key,
`record` and `set_record`, as equations on the values of the code: `heldCopy` is the copy under a
key, `heldRecord` the record in it, and `putCopy` the buffer with the copy replaced. For the item
added last, `heldCopy_pushItem` and `putCopy_pushItem` give both.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Vm Krepi.Spec.Objects Krepi.Statements
open Krepi.Statements.Vm.Objects Krepi.Proofs.Objects.Refinement
open Krepi.Proofs.Vm.Refinement.TryLemmas

namespace Krepi.Proofs.Vm.Refinement.ObjectsLemmas

/-! ## The record of a copy -/

/-- The quota record in a copy: that of a slot, or that of the kernel domain. -/
def recordOfCopy : objects.WriteCopy → Option objects.QuotaRecord
  | .Slot s => some s.record
  | .Record r => some r
  | _ => none

/-- A copy with its quota record replaced: a slot keeps its state and its generation. None for a
copy without a record. -/
def copyWithRecord (r : objects.QuotaRecord) : objects.WriteCopy → Option objects.WriteCopy
  | .Slot s => some (.Slot ⟨s.state, s.generation, r⟩)
  | .Record _ => some (.Record r)
  | _ => none

theorem record_copy_eq (c : objects.WriteCopy) :
    objects.write_set.record_copy c = ok (recordOfCopy c) := by
  cases c <;> rfl

theorem with_record_eq (c : objects.WriteCopy) (r : objects.QuotaRecord) :
    objects.write_set.with_record c r = ok (copyWithRecord r c) := by
  cases c <;> rfl

/-! ## The copy under a key -/

/-- The copy that a buffer holds under a key, none when it does not hold the key. -/
def heldCopy (ws : objects.WriteSet) (K : Key) : Option objects.WriteCopy :=
  (bufferPlace ws K).bind (ws.copies.val[·]?)

/-- The quota record in the copy that a buffer holds under a key. -/
def heldRecord (ws : objects.WriteSet) (k : objects.WriteKey) : Option objects.QuotaRecord :=
  (heldCopy ws (keyOf k)).bind recordOfCopy

/-- The buffer with the copy of the item of `k` replaced by `c`: nothing changes when the buffer
does not hold the key. -/
def putCopy (ws : objects.WriteSet) (k : objects.WriteKey) (c : objects.WriteCopy) :
    objects.WriteSet :=
  match bufferPlace ws (keyOf k) with
  | some j => { ws with copies := .from (ws.copies.val.set j c) (by simp) }
  | none => ws

/-- The buffer that the code writes at the place of a key. -/
theorem putCopy_eq_set {ws : objects.WriteSet} {k : objects.WriteKey} {a : Usize}
    (h : bufferPlace ws (keyOf k) = some a.val) (c : objects.WriteCopy) :
    putCopy ws k c = { ws with copies := ws.copies.set a c } := by
  rw [putCopy, h]; rfl

theorem bufferPlace_lt {ws : objects.WriteSet} {K : Key} {j : Nat}
    (h : bufferPlace ws K = some j) : j < ws.len.val ∧ j < 64 := by
  have := (List.findIdx?_eq_some_iff_getElem.1 h).1
  rw [keysOf_length] at this
  omega

/-- What a function of the buffer finds under a key: nothing, or the place of the copy, within the
arrays. -/
theorem position_cases (ws : objects.WriteSet) (k : objects.WriteKey) :
    (objects.write_set.WriteSet.position ws k = ok none ∧ heldCopy ws (keyOf k) = none) ∨
    ∃ a c, objects.write_set.WriteSet.position ws k = ok (some a) ∧
      bufferPlace ws (keyOf k) = some a.val ∧ heldCopy ws (keyOf k) = some c ∧
      Array.index_usize ws.copies a = ok c ∧
      ∀ x, Array.update ws.copies a x = ok (ws.copies.set a x) := by
  obtain ⟨o, ho, hv⟩ := spec_iff.1 (write_set_position_spec ws k)
  cases o with
  | none =>
    have hp : bufferPlace ws (keyOf k) = none := hv.symm
    exact .inl ⟨ho, by rw [heldCopy, hp]; rfl⟩
  | some a =>
    have hp : bufferPlace ws (keyOf k) = some a.val := hv.symm
    have hj : a.val < ws.copies.val.length := by simpa using (bufferPlace_lt hp).2
    exact .inr ⟨a, _, ho, hp,
      by rw [heldCopy, hp, Option.bind_some, List.getElem?_eq_getElem hj],
      index_usize_eq ws.copies a hj,
      fun x => eq_ok_of_spec (Array.update_spec ws.copies a x (by simpa using hj))⟩

/-! ## The functions of the buffer -/

/-- `WriteSet::record`. -/
theorem record_eq (ws : objects.WriteSet) (k : objects.WriteKey) :
    objects.write_set.WriteSet.record ws k = ok (heldRecord ws k) := by
  rw [heldRecord]
  unfold objects.write_set.WriteSet.record
  rcases position_cases ws k with ⟨h, hc⟩ | ⟨a, c, h, -, hc, hi, -⟩
  · simp only [h, hc, bind_ok, Option.bind_none]
  · simp only [h, hc, hi, bind_ok, record_copy_eq, Option.bind_some]

/-- `WriteSet::set_record`: the record in the copy that the buffer holds under `k` replaced, the
state and the generation of a slot kept; `InvalidState` without a copy that holds a record. -/
theorem set_record_eq (ws : objects.WriteSet) (k : objects.WriteKey) (r : objects.QuotaRecord) :
    objects.write_set.WriteSet.set_record ws k r =
      ok (match (heldCopy ws (keyOf k)).bind (copyWithRecord r) with
        | some c => (.Ok (), putCopy ws k c)
        | none => (.Err .InvalidState, ws)) := by
  unfold objects.write_set.WriteSet.set_record
  rcases position_cases ws k with ⟨h, hc⟩ | ⟨a, c, h, hp, hc, hi, hu⟩
  · simp only [h, hc, bind_ok, Option.bind_none]
  · simp only [h, hc, hi, bind_ok, with_record_eq, Option.bind_some, putCopy_eq_set hp]
    cases copyWithRecord r c with
    | none => rfl
    | some y => simp only [hu, bind_ok]

/-! ## The item added last -/

section Last

variable (t : objects.ObjectTable) {ws : objects.WriteSet} (hlen : ws.len.val < 64)
  {k : objects.WriteKey} (hk : keyOf k ∉ keysOf ws)
include hlen hk

theorem bufferPlace_pushItem : bufferPlace (pushItem t ws k) (keyOf k) = some ws.len.val := by
  have hl : (keysOf ws).length = ws.len.val := by rw [keysOf_length]; omega
  have hn : (keysOf ws).findIdx? (· == keyOf k) = none := bufferPlace_eq_none.2 hk
  rw [bufferPlace, keysOf, itemsOf_pushItem t hlen, List.map_append, List.findIdx?_append,
    show (itemsOf ws).map (keyOf ·.1) = keysOf ws from rfl, hn, hl]
  simp [List.findIdx?_cons]

theorem heldCopy_pushItem : heldCopy (pushItem t ws k) (keyOf k) = some (copyIn t k) := by
  rw [heldCopy, bufferPlace_pushItem t hlen hk, Option.bind_some]
  simp only [pushItem, Array.set_val_eq]
  exact List.getElem?_set_self (by simpa using hlen)

/-- The copy of the item added last replaced: the buffer with the same keys, whose items are those
before it and the key with the new copy. -/
theorem putCopy_pushItem (c : objects.WriteCopy) :
    (putCopy (pushItem t ws k) k c).keys = (pushItem t ws k).keys ∧
      (putCopy (pushItem t ws k) k c).len.val = ws.len.val + 1 ∧
      itemsOf (putCopy (pushItem t ws k) k c) = itemsOf ws ++ [(k, c)] := by
  have hp := bufferPlace_pushItem t hlen hk
  have he : putCopy (pushItem t ws k) k c = { pushItem t ws k with
      copies := (pushItem t ws k).copies.set ws.len c } := putCopy_eq_set hp c
  have hi := itemsOf_pushItem t hlen k
  have hl : (itemsOf ws).length = ws.len.val := by simp [itemsOf]; omega
  refine ⟨by rw [he], by rw [he]; exact pushItem_len t hlen k, List.ext_getElem? fun j => ?_⟩
  have hj := congrArg (·[j]?) hi
  simp only [itemsOf_getElem?, List.getElem?_append, hl, pushItem_len t hlen k] at hj
  rw [he, itemsOf_getElem?, List.getElem?_append, hl]
  simp only [pushItem_len t hlen k, Array.set_val_eq]
  by_cases h : j < ws.len.val
  · simp only [h, show j < ws.len.val + 1 by omega, ↓reduceIte,
      List.getElem?_set_ne (show ws.len.val ≠ j by omega)] at hj ⊢
    rw [itemsOf_getElem?, ite_eq_left h]; exact hj
  · by_cases h' : j = ws.len.val
    · subst h'
      have hs : ws.len.val < (pushItem t ws k).copies.val.length := by simpa using hlen
      have hw : (pushItem t ws k).keys.val[ws.len.val]? = some k := by
        simp only [pushItem, Array.set_val_eq]
        exact List.getElem?_set_self (by simpa using hlen)
      simp [hw, List.getElem?_set_self hs]
    · simp only [h, show ¬ j < ws.len.val + 1 by omega, ↓reduceIte]
      rw [List.getElem?_eq_none (by simp; omega)]

end Last

end Krepi.Proofs.Vm.Refinement.ObjectsLemmas
