module

public import Krepi.Statements.Objects.Representation
public import Krepi.Proofs.Objects.Refinement.AccessLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Objects: refinement of the staging of a key in a buffer

The triples of the generated functions of `WriteSet::stage`, which copies
the item of a key from the object table into a write-set buffer, each stated
as the refinement of its counterpart in the specification.

- `table_item_spec` (`@[step]`): the copy of a key that `item` reads from a
  view is `ObjectTable.item` of the table of the view.
- `stage_in_spec` and `stage_spec`: `WriteSet.stage` under `WriteSetRepr`;
  not `@[step]`, since the buffer of the specification appears in a premise
  only. `stage_spec` is the statement `WriteSetStage`. All three need the
  premise `Usize64`, under which the place of a capability entry fits a
  `usize`.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Objects Krepi.Spec.Objects Krepi.Statements Krepi.Statements.Objects

namespace Krepi.Proofs.Objects.Refinement

/-- `item` copies the slot of a slot key (none beyond its pool), the counts
of a pool and the record of the kernel domain; for the key of another
component its copy, a capability entry or nothing, stands for none:
`ObjectTable.item` of the table of the view. -/
@[step] theorem table_item_spec (v : objects.table.TableView) (key : objects.WriteKey)
    (hU : Usize64) :
    objects.table.item v key ⦃ c => copyOf c = (tableOf (viewTable v)).item (keyOf key) ⦄ := by
  unfold objects.table.item
  rcases key with _ | _ | _ | _ | ⟨p, s⟩ <;> step*
  · simp only [ObjectTable.item, keyOf, ← o_post, ‹o = none›, Option.map_none]; rfl
  · simp only [ObjectTable.item, keyOf, ← o_post, ‹o = some slot1›, Option.map_some]; rfl
  · simp only [ObjectTable.item, keyOf, copyOf]
    subst c_post
    congr 1
    exact tableOf_counts_getElem (viewTable v) _ _ i_post _
  · rfl
  · rfl
  all_goals first
    | rfl
    | (have := usize_entry_le hU (u32_lt p) (u32_lt v.capacities.capability_slots) (u32_lt s)
       subst_vars; simp only [u32_cast_usize_val] at *; omega)

/-- `stage_in` on a buffer that stands for `B`: `WriteSet.stage` of the table
of the view; a key that the buffer holds keeps its copy, a new key in a full
buffer is `WriteSetFull`, and a new key otherwise gets the copy of its item
appended. -/
theorem stage_in_spec (ws : objects.WriteSet) (B : WriteSet) (v : objects.table.TableView)
    (key : objects.WriteKey) (hB : WriteSetRepr ws B) (hU : Usize64) :
    objects.write_set.WriteSet.stage_in ws v key ⦃ r ws' =>
      Writes WriteSetRepr (fun _ _ => True) (errorOf · = ·) ws r ws'
        ((B.stage (tableOf (viewTable v)) (keyOf key)).map (·, ())) ⦄ := by
  unfold objects.write_set.WriteSet.stage_in
  simp only [write_set_capacity_eq]
  have hlen := writeSetRepr_length hB
  have hle := writeSetRepr_len_le hB
  step*
  · -- a new key in a full buffer
    have hc : B.keys.contains (keyOf key) = false := by
      rw [contains_eq_findIdx?_isSome, writeSetRepr_keys hB, ← o_post, ‹o = none›]; rfl
    simp only [WriteSet.stage, hc, Bool.false_eq_true, ↓reduceIte, W, hlen,
      show 64 ≤ ws.len.val by scalar_tac, Except.map, writes_err_error, errorOf, and_self]
  · -- a new key: its copy appended
    have hc : B.keys.contains (keyOf key) = false := by
      rw [contains_eq_findIdx?_isSome, writeSetRepr_keys hB, ← o_post, ‹o = none›]; rfl
    simp only [WriteSet.stage, hc, Bool.false_eq_true, ↓reduceIte, W, hlen,
      show ¬ 64 ≤ ws.len.val by scalar_tac, Except.map, writes_ok_ok, true_and]
    subst a_post a1_post
    rw [← wc_post]
    exact writeSetRepr_push hB (by simp only [W]; scalar_tac) key wc i (by scalar_tac)
  · -- a key that the buffer holds
    have hc : B.keys.contains (keyOf key) = true := by
      rw [contains_eq_findIdx?_isSome, writeSetRepr_keys hB, ← o_post, ‹o = some _›]; rfl
    simp only [WriteSet.stage, hc, ↓reduceIte, Except.map, writes_ok_ok, true_and]
    exact hB

/-- `WriteSet::stage`: the statement `WriteSetStage`. -/
theorem stage_spec (ws : objects.WriteSet) (B : WriteSet) (t : objects.ObjectTable)
    (key : objects.WriteKey) (hB : WriteSetRepr ws B) (hU : Usize64) :
    objects.write_set.WriteSet.stage ws t key ⦃ r ws' =>
      Writes WriteSetRepr (fun _ _ => True) (errorOf · = ·) ws r ws'
        ((B.stage (tableOf t) (keyOf key)).map (·, ())) ⦄ := by
  unfold objects.write_set.WriteSet.stage
  step*
  subst t_post
  exact stage_in_spec ws B tv key hB hU

end Krepi.Proofs.Objects.Refinement
