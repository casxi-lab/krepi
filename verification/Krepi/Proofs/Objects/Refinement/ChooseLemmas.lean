module

public import Krepi.Proofs.Objects.Refinement.AccessLemmas
public import Krepi.Proofs.Objects.Refinement.TableSpecLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Objects: refinement of choosing a slot

The triples of the generated functions of `ObjectTable::choose`, each a
`@[step]` lemma stated as the refinement of its counterpart in the
specification, so that the proof of a caller steps over the call with the
triple of the callee and a mutant of a callee fails the proof of the callee
alone. No triple here needs the premise `Usize64`.

- Ranges: `reserve_spec` (`Capacities.reserve`) and `ordinary_range_spec`
  (the capacity less the reserve, truncated at 0).
- Searches: `lowest_free_object_loop_spec`, `lowest_free_object_spec`,
  `lowest_free_process_loop_spec` and `lowest_free_process_spec` (`firstFree`
  of the slots of a slice: the code stops at the end of the slice, beyond
  which the list holds no slot either), and `lowest_free_spec`
  (`ObjectTable.lowestFree` of the table of a view, for a bound at most the
  capacity of the pool).
- Entries: `choose_in_spec` (`ObjectTable.choose` of the table of a view)
  and `choose_spec` (the statement `ObjectTableChoose` without its
  premise).
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Objects Krepi.Spec.Objects Krepi.Statements Krepi.Statements.Objects

namespace Krepi.Proofs.Objects.Refinement

/-! ## Ranges -/

@[step] theorem reserve_spec (c : objects.Capacities) (p : objects.Pool) :
    objects.table.reserve c p ⦃ n => n.val = (capsOf c).reserve (poolOf p) ⦄ := by
  unfold objects.table.reserve
  cases p <;> simp [poolOf, capsOf, capacityRecordOf, Capacities.reserve]

@[step] theorem ordinary_range_spec (capacity reserve : U32) :
    objects.table.ordinary_range capacity reserve ⦃ o =>
      o.val = capacity.val - reserve.val ⦄ := by
  unfold objects.table.ordinary_range
  step*

/-! ## The searches of a slice -/

/-- The loop of `lowest_free_object`: the lowest free slot of the slice from
the current index below `hi`. Invariant: the answer from the current index
is the answer from the first index. Measure: `hi` less the index. -/
@[step] theorem lowest_free_object_loop_spec (slots : Slice objects.ObjectSlot) (hi : U32)
    (index : Usize) :
    objects.table.lowest_free_object_loop slots hi index ⦃ o =>
      o.map (·.val) = firstFree (slots.val.map objectSlotOf) index.val hi.val ⦄ := by
  unfold objects.table.lowest_free_object_loop
  apply loop.spec_decr_nat (measure := fun (i : Usize) => hi.val - i.val)
    (inv := fun (i : Usize) => firstFree (slots.val.map objectSlotOf) i.val hi.val =
      firstFree (slots.val.map objectSlotOf) index.val hi.val)
  · intro idx hinv
    unfold objects.table.lowest_free_object_loop.body
    step*
    · have hlt : idx.val < hi.val := by scalar_tac
      have hl : idx.val < (slots.val.map objectSlotOf).length := by
        simp only [List.length_map]; scalar_tac
      have he : i2.val = idx.val := by scalar_tac
      have hf : (slots.val.map objectSlotOf)[idx.val].isFree = true := by
        rw [List.getElem_map, isFree_eq_freeState, objectSlotOf_state, ← os_post, ← b_post]
        exact ‹b = true›
      rw [Option.map_some, ← hinv, firstFree_found hlt hl hf, he]
    · have hlt : idx.val < hi.val := by scalar_tac
      have hl : idx.val < (slots.val.map objectSlotOf).length := by
        simp only [List.length_map]; scalar_tac
      have hf : (slots.val.map objectSlotOf)[idx.val].isFree = false := by
        rw [List.getElem_map, isFree_eq_freeState, objectSlotOf_state, ← os_post, ← b_post]
        simpa using ‹¬b = true›
      refine ⟨?_, by omega⟩
      rw [← hinv, firstFree_next hlt hl hf, index1_post]
    · have hl : (slots.val.map objectSlotOf).length ≤ idx.val := by
        simp only [List.length_map]; scalar_tac
      rw [Option.map_none, ← hinv, firstFree_beyond hl]
    · have hlt : hi.val ≤ idx.val := by scalar_tac
      rw [Option.map_none, ← hinv, firstFree_end hlt]
  · rfl

@[step] theorem lowest_free_object_spec (slots : Slice objects.ObjectSlot) (lo hi : U32) :
    objects.table.lowest_free_object slots lo hi ⦃ o =>
      o.map (·.val) = firstFree (slots.val.map objectSlotOf) lo.val hi.val ⦄ := by
  unfold objects.table.lowest_free_object
  step*

/-- The loop of `lowest_free_process`: the lowest free slot of the slice from
the current index below `hi`. Invariant: the answer from the current index
is the answer from the first index. Measure: `hi` less the index. -/
@[step] theorem lowest_free_process_loop_spec (slots : Slice objects.ProcessSlot) (hi : U32)
    (index : Usize) :
    objects.table.lowest_free_process_loop slots hi index ⦃ o =>
      o.map (·.val) = firstFree (slots.val.map processSlotOf) index.val hi.val ⦄ := by
  unfold objects.table.lowest_free_process_loop
  apply loop.spec_decr_nat (measure := fun (i : Usize) => hi.val - i.val)
    (inv := fun (i : Usize) => firstFree (slots.val.map processSlotOf) i.val hi.val =
      firstFree (slots.val.map processSlotOf) index.val hi.val)
  · intro idx hinv
    unfold objects.table.lowest_free_process_loop.body
    step*
    · have hlt : idx.val < hi.val := by scalar_tac
      have hl : idx.val < (slots.val.map processSlotOf).length := by
        simp only [List.length_map]; scalar_tac
      have he : i2.val = idx.val := by scalar_tac
      have hf : (slots.val.map processSlotOf)[idx.val].isFree = true := by
        rw [List.getElem_map, isFree_eq_freeState, processSlotOf_state, ← ps_post, ← b_post]
        exact ‹b = true›
      rw [Option.map_some, ← hinv, firstFree_found hlt hl hf, he]
    · have hlt : idx.val < hi.val := by scalar_tac
      have hl : idx.val < (slots.val.map processSlotOf).length := by
        simp only [List.length_map]; scalar_tac
      have hf : (slots.val.map processSlotOf)[idx.val].isFree = false := by
        rw [List.getElem_map, isFree_eq_freeState, processSlotOf_state, ← ps_post, ← b_post]
        simpa using ‹¬b = true›
      refine ⟨?_, by omega⟩
      rw [← hinv, firstFree_next hlt hl hf, index1_post]
    · have hl : (slots.val.map processSlotOf).length ≤ idx.val := by
        simp only [List.length_map]; scalar_tac
      rw [Option.map_none, ← hinv, firstFree_beyond hl]
    · have hlt : hi.val ≤ idx.val := by scalar_tac
      rw [Option.map_none, ← hinv, firstFree_end hlt]
  · rfl

@[step] theorem lowest_free_process_spec (slots : Slice objects.ProcessSlot) (lo hi : U32) :
    objects.table.lowest_free_process slots lo hi ⦃ o =>
      o.map (·.val) = firstFree (slots.val.map processSlotOf) lo.val hi.val ⦄ := by
  unfold objects.table.lowest_free_process
  step*

/-! ## The lowest free slot of a pool -/

/-- `lowest_free` searches the slice of a carved pool, or tests the one slot
of the device directory: `ObjectTable.lowestFree` of the table of the view,
for a bound at most the capacity of the pool, which every caller passes. -/
@[step] theorem lowest_free_spec (v : objects.table.TableView) (p : objects.Pool) (lo hi : U32)
    (h : hi.val ≤ (capsOf v.capacities).capacity (poolOf p)) :
    objects.table.lowest_free v p lo hi ⦃ o =>
      o.map (·.val) = (tableOf (viewTable v)).lowestFree (poolOf p) lo.val hi.val ⦄ := by
  rw [lowestFree_eq_firstFree _ _ _ _ h]
  unfold objects.table.lowest_free
  cases p
  all_goals simp only [poolOf, tableOf_slots_process, tableOf_slots_thread,
      tableOf_slots_endpoint, tableOf_slots_notification, tableOf_slots_deviceDirectory,
      tableOf_slots_deviceGrant]
  all_goals step*
  · exact o_post
  · exact o_post
  · exact o_post
  · exact o_post
  · have hf : [objectSlotOf (viewTable v).directory][0].isFree = true := by
      rw [List.getElem_cons_zero, isFree_eq_freeState, objectSlotOf_state]
      show freeState (stateOf v.directory.state) = _
      rw [← b_post]
      exact ‹b = true›
    rw [show (0#u32).val = 0 from rfl, firstFree_found (by scalar_tac) (by simp) hf]
    rfl
  · have hf : [objectSlotOf (viewTable v).directory][0].isFree = false := by
      rw [List.getElem_cons_zero, isFree_eq_freeState, objectSlotOf_state]
      show freeState (stateOf v.directory.state) = _
      rw [← b_post]
      simpa using ‹¬b = true›
    rw [show (0#u32).val = 0 from rfl, firstFree_next (by scalar_tac) (by simp) hf,
      firstFree_beyond (by simp)]
    rfl
  · rw [firstFree_end (by scalar_tac)]
    rfl
  · rw [firstFree_beyond (by simp only [List.length_singleton]; scalar_tac)]
    rfl
  · exact o_post

/-! ## Choosing a slot -/

/-- `choose_in` is `ObjectTable.choose` of the table of the view. -/
@[step] theorem choose_in_spec (v : objects.table.TableView) (pool : U64)
    (cls : objects.AllocClass) :
    objects.table.choose_in v pool cls ⦃ r =>
      Agrees (fun i I => word32 i = I) errorOf r
        ((tableOf (viewTable v)).choose (word64 pool) (classOf cls)) ⦄ := by
  unfold objects.table.choose_in
  step*
  · have hp : (tableOf (viewTable v)).poolOf? (word64 pool) = none := by
      show poolNumbered (word64 v.first) _ = _
      rw [← o_post, ‹o = none›]; rfl
    simp only [ObjectTable.choose, hp, agrees_err_error, errorOf]
  · have hp : (tableOf (viewTable v)).poolOf? (word64 pool) = some (poolOf pool1) := by
      show poolNumbered (word64 v.first) _ = _
      rw [← o_post, ‹o = some pool1›]; rfl
    have hc : (tableOf (viewTable v)).capacity (poolOf pool1) = capacity.val :=
      capacity_post.symm
    have hr : (tableOf (viewTable v)).reserve (poolOf pool1) = i.val := i_post.symm
    have ho : ordinary.val ≤ (capsOf v.capacities).capacity (poolOf pool1) := by omega
    cases cls
    · step*
      · have hf : (tableOf (viewTable v)).lowestFree (poolOf pool1) 0
            ((tableOf (viewTable v)).capacity (poolOf pool1) -
              (tableOf (viewTable v)).reserve (poolOf pool1)) = none := by
          rw [hc, hr, ← ordinary_post, ← found_post, ‹found = none›]; rfl
        simp only [ObjectTable.choose, hp, classOf, hf, agrees_err_error, errorOf]
      · have hf : (tableOf (viewTable v)).lowestFree (poolOf pool1) 0
            ((tableOf (viewTable v)).capacity (poolOf pool1) -
              (tableOf (viewTable v)).reserve (poolOf pool1)) = some slot.val := by
          rw [hc, hr, ← ordinary_post, ← found_post, ‹found = some slot›]; rfl
        simp only [ObjectTable.choose, hp, classOf, hf, agrees_ok_ok, word32]
    · step*
      cases x
      all_goals step*
      · have hx : (tableOf (viewTable v)).lowestFree (poolOf pool1)
            ((tableOf (viewTable v)).capacity (poolOf pool1) -
              (tableOf (viewTable v)).reserve (poolOf pool1))
            ((tableOf (viewTable v)).capacity (poolOf pool1)) = none := by
          rw [hc, hr, ← ordinary_post, ← x_post]; rfl
        have hf : (tableOf (viewTable v)).lowestFree (poolOf pool1) 0
            ((tableOf (viewTable v)).capacity (poolOf pool1) -
              (tableOf (viewTable v)).reserve (poolOf pool1)) = none := by
          rw [hc, hr, ← ordinary_post, ← found_post, ‹found = none›]; rfl
        simp only [ObjectTable.choose, hp, classOf, hx, hf, agrees_err_error, errorOf]
      · have hx : (tableOf (viewTable v)).lowestFree (poolOf pool1)
            ((tableOf (viewTable v)).capacity (poolOf pool1) -
              (tableOf (viewTable v)).reserve (poolOf pool1))
            ((tableOf (viewTable v)).capacity (poolOf pool1)) = none := by
          rw [hc, hr, ← ordinary_post, ← x_post]; rfl
        have hf : (tableOf (viewTable v)).lowestFree (poolOf pool1) 0
            ((tableOf (viewTable v)).capacity (poolOf pool1) -
              (tableOf (viewTable v)).reserve (poolOf pool1)) = some slot.val := by
          rw [hc, hr, ← ordinary_post, ← found_post, ‹found = some slot›]; rfl
        simp only [ObjectTable.choose, hp, classOf, hx, hf, agrees_ok_ok, word32]
      · rename_i slot
        have hx : (tableOf (viewTable v)).lowestFree (poolOf pool1)
            ((tableOf (viewTable v)).capacity (poolOf pool1) -
              (tableOf (viewTable v)).reserve (poolOf pool1))
            ((tableOf (viewTable v)).capacity (poolOf pool1)) = some slot.val := by
          rw [hc, hr, ← ordinary_post, ← x_post]; rfl
        simp only [ObjectTable.choose, hp, classOf, hx, agrees_ok_ok, word32]

/-- `ObjectTable::choose`: the statement `ObjectTableChoose` without its
premise. -/
@[step] theorem choose_spec (t : objects.ObjectTable) (pool : U64) (cls : objects.AllocClass) :
    objects.table.ObjectTable.choose t pool cls ⦃ r =>
      Agrees (fun i I => word32 i = I) errorOf r
        ((tableOf t).choose (word64 pool) (classOf cls)) ⦄ := by
  unfold objects.table.ObjectTable.choose
  step*

end Krepi.Proofs.Objects.Refinement
