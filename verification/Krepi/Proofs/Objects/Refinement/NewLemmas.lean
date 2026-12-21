module

public import Krepi.Proofs.Objects.Refinement.AccessLemmas
public import Krepi.Proofs.Objects.Refinement.TableSpecLemmas
import Krepi.Proofs.Objects.Refinement.CapacitiesLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Objects: refinement of building a table

The triples of the generated functions of `ObjectTable::new`, each a
`@[step]` lemma stated as the refinement of its counterpart in the
specification, so that the proof of a caller steps over the call with the
triple of the callee and a mutant of a callee fails the proof of the callee
alone. The check of the capacities is `capacities_valid_spec` of
`CapacitiesLemmas`. No triple here needs the premise `Usize64`: a `usize`
read as 64 bits keeps its value on every platform.

- Words of the code: `table_usize_cast_u64_val`, `table_cast_eq_iff` and
  `table_cast_eq_iff'` (a `usize` and a 32-bit word read as 64 bits are
  equal exactly when their values are), `table_pools_eq` (the constant
  `POOLS`).
- The slots that it writes: `processSlotOf_fresh`, `objectSlotOf_fresh`
  (`FRESH_PROCESS` and `FRESH_OBJECT` stand for `Slot.fresh`),
  `fresh_process_capabilities`, `fresh_object_capabilities` (their count of
  capabilities is 0).
- The table that it builds: `table_storage_len` (the lengths of the storage
  as the code reads them), `new_tableOf` (the table stands for
  `ObjectTable.new`) and `new_capsZero` (every count of capabilities is 0).
- Triples: `fresh_processes_loop_spec`, `fresh_processes_spec`,
  `fresh_objects_loop_spec` and `fresh_objects_spec` (every slot of the
  slice fresh, its length kept), `all_free_spec` (the counts of a pool of
  free slots), `fits_spec` (`Storage.fits`) and `new_spec` (the statement
  `ObjectTableNew` without its premise).
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Objects Krepi.Spec.Objects Krepi.Statements Krepi.Statements.Objects

namespace Krepi.Proofs.Objects.Refinement

/-! ## Words and constants of the code -/

/-- A `usize` read as 64 bits keeps its value: `usize` has at most 64 bits. -/
theorem table_usize_cast_u64_val (x : Usize) : (UScalar.cast .U64 x).val = x.val :=
  UScalar.cast_val_mod_pow_greater_numBits_eq _ _
    (by cases System.Platform.numBits_eq <;> simp [*])

theorem table_cast_eq_iff (x : Usize) (y : U32) :
    UScalar.cast .U64 x = UScalar.cast .U64 y ↔ x.val = y.val := by
  constructor
  · intro h
    have := congrArg UScalar.val h
    rwa [table_usize_cast_u64_val, U32.cast_U64_val_eq] at this
  · intro h
    exact UScalar.eq_of_val_eq (by
      rw [table_usize_cast_u64_val, U32.cast_U64_val_eq]; exact h)

theorem table_cast_eq_iff' (x : Usize) (y : U32) :
    UScalar.cast .U64 y = UScalar.cast .U64 x ↔ y.val = x.val := by
  rw [eq_comm, table_cast_eq_iff, eq_comm]

theorem table_pools_eq : objects.POOLS = 6#usize := by
  unfold objects.POOLS; rfl

/-! ## The slots that it writes -/

theorem processSlotOf_fresh : processSlotOf objects.FRESH_PROCESS = Slot.fresh := by
  unfold objects.FRESH_PROCESS
  simp only [processSlotOf, stateOf, recordOf_no_usage]
  rfl

theorem objectSlotOf_fresh : objectSlotOf objects.FRESH_OBJECT = Slot.fresh := by
  unfold objects.FRESH_OBJECT
  rfl

theorem fresh_process_capabilities : objects.FRESH_PROCESS.capabilities = 0#u64 := by
  unfold objects.FRESH_PROCESS; rfl

theorem fresh_object_capabilities : objects.FRESH_OBJECT.capabilities = 0#u64 := by
  unfold objects.FRESH_OBJECT; rfl

/-! ## Triples -/

/-- The loop of `fresh_processes`: every slot of the slice becomes
`FRESH_PROCESS`. Invariant: the slice keeps its length and every slot below
the current index is `FRESH_PROCESS`. Measure: the length less the index. -/
theorem fresh_processes_loop_spec (slots : Slice objects.ProcessSlot) (index : Usize)
    (h : ∀ j (hj : j < slots.val.length), j < index.val →
      slots.val[j] = objects.FRESH_PROCESS) :
    objects.table.fresh_processes_loop slots index ⦃ s =>
      s.val = List.replicate slots.val.length objects.FRESH_PROCESS ⦄ := by
  unfold objects.table.fresh_processes_loop
  apply loop.spec_decr_nat
    (measure := fun (x : Slice objects.ProcessSlot × Usize) => x.1.val.length - x.2.val)
    (inv := fun (x : Slice objects.ProcessSlot × Usize) => x.1.val.length = slots.val.length ∧
      ∀ j (hj : j < x.1.val.length), j < x.2.val → x.1.val[j] = objects.FRESH_PROCESS)
  · rintro ⟨sl, idx⟩ ⟨hlen, hinv⟩
    unfold objects.table.fresh_processes_loop.body
    simp only at hlen hinv
    step*
    · subst s_post
      have hl : idx.val < sl.val.length := by scalar_tac
      simp only [Slice.set_val_eq, List.length_set]
      refine ⟨hlen, fun j hj hji => ?_, by omega⟩
      rw [List.getElem_set]
      split
      · rfl
      · exact hinv j hj (by omega)
    · have hl : sl.val.length ≤ idx.val := by scalar_tac
      apply List.ext_getElem (by rw [List.length_replicate, hlen])
      intro j hj _
      rw [List.getElem_replicate]
      exact hinv j hj (by omega)
  · exact ⟨rfl, h⟩

@[step] theorem fresh_processes_spec (slots : Slice objects.ProcessSlot) :
    objects.table.fresh_processes slots ⦃ s =>
      s.val = List.replicate slots.val.length objects.FRESH_PROCESS ⦄ :=
  fresh_processes_loop_spec slots 0#usize (fun _ _ h => absurd h (Nat.not_lt_zero _))

/-- The loop of `fresh_objects`: every slot of the slice becomes
`FRESH_OBJECT`. Invariant: the slice keeps its length and every slot below
the current index is `FRESH_OBJECT`. Measure: the length less the index. -/
theorem fresh_objects_loop_spec (slots : Slice objects.ObjectSlot) (index : Usize)
    (h : ∀ j (hj : j < slots.val.length), j < index.val →
      slots.val[j] = objects.FRESH_OBJECT) :
    objects.table.fresh_objects_loop slots index ⦃ s =>
      s.val = List.replicate slots.val.length objects.FRESH_OBJECT ⦄ := by
  unfold objects.table.fresh_objects_loop
  apply loop.spec_decr_nat
    (measure := fun (x : Slice objects.ObjectSlot × Usize) => x.1.val.length - x.2.val)
    (inv := fun (x : Slice objects.ObjectSlot × Usize) => x.1.val.length = slots.val.length ∧
      ∀ j (hj : j < x.1.val.length), j < x.2.val → x.1.val[j] = objects.FRESH_OBJECT)
  · rintro ⟨sl, idx⟩ ⟨hlen, hinv⟩
    unfold objects.table.fresh_objects_loop.body
    simp only at hlen hinv
    step*
    · subst s_post
      have hl : idx.val < sl.val.length := by scalar_tac
      simp only [Slice.set_val_eq, List.length_set]
      refine ⟨hlen, fun j hj hji => ?_, by omega⟩
      rw [List.getElem_set]
      split
      · rfl
      · exact hinv j hj (by omega)
    · have hl : sl.val.length ≤ idx.val := by scalar_tac
      apply List.ext_getElem (by rw [List.length_replicate, hlen])
      intro j hj _
      rw [List.getElem_replicate]
      exact hinv j hj (by omega)
  · exact ⟨rfl, h⟩

@[step] theorem fresh_objects_spec (slots : Slice objects.ObjectSlot) :
    objects.table.fresh_objects slots ⦃ s =>
      s.val = List.replicate slots.val.length objects.FRESH_OBJECT ⦄ :=
  fresh_objects_loop_spec slots 0#usize (fun _ _ h => absurd h (Nat.not_lt_zero _))

@[step] theorem all_free_spec (capacity : U32) :
    objects.table.all_free capacity ⦃ c => countsOf c = ⟨capacity.val, 0, 0⟩ ⦄ := by
  unfold objects.table.all_free
  step*
  simp [countsOf, i_post]

/-- `fits` compares the five lengths with the five capacities of the carved
pools: `Storage.fits` of the storage of those lengths. -/
@[step] theorem fits_spec (c : objects.Capacities) (a b d e f : Usize) :
    objects.table.fits c (Array.make 5#usize [a, b, d, e, f]) ⦃ r =>
      r = (Storage.mk a.val b.val d.val e.val f.val).fits (capsOf c) ⦄ := by
  unfold objects.table.fits
  step*
  all_goals
    subst_vars
    simp only [Array.make_val, List.getElem_cons_zero, List.getElem_cons_succ,
      table_cast_eq_iff, table_cast_eq_iff'] at *
  all_goals simp [Storage.fits, Capacities.capacity, capsOf, capacityRecordOf, *]
  rw [Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq]

/-! ## The table that it builds -/

/-- The sizes of the storage as the code reads them, by `Slice::len`. -/
theorem table_storage_len (st : objects.Storage) :
    Storage.mk st.processes.len.val st.threads.len.val st.endpoints.len.val
      st.notifications.len.val st.device_grants.len.val = storageOf st := by
  simp only [Slice.len_val]; rfl

/-- The table that `ObjectTable::new` builds, from slices of fresh slots of
the capacities and counts of free slots, stands for the table of
`ObjectTable.new`. -/
theorem new_tableOf (caps : objects.Capacities) (first : U64) (s : Slice objects.ProcessSlot)
    (s1 s2 s3 s4 : Slice objects.ObjectSlot) (c c1 c2 c3 c4 : objects.Counts)
    (hs : s.val = List.replicate ((capsOf caps).capacity .process) objects.FRESH_PROCESS)
    (hs1 : s1.val = List.replicate ((capsOf caps).capacity .thread) objects.FRESH_OBJECT)
    (hs2 : s2.val = List.replicate ((capsOf caps).capacity .endpoint) objects.FRESH_OBJECT)
    (hs3 : s3.val = List.replicate ((capsOf caps).capacity .notification) objects.FRESH_OBJECT)
    (hs4 : s4.val = List.replicate ((capsOf caps).capacity .deviceGrant) objects.FRESH_OBJECT)
    (hc : countsOf c = ⟨caps.processes.val, 0, 0⟩) (hc1 : countsOf c1 = ⟨caps.threads.val, 0, 0⟩)
    (hc2 : countsOf c2 = ⟨caps.endpoints.val, 0, 0⟩)
    (hc3 : countsOf c3 = ⟨caps.notifications.val, 0, 0⟩)
    (hc4 : countsOf c4 = ⟨caps.device_grants.val, 0, 0⟩) {e : Slice objects.CapabilityEntry} :
    tableOf ⟨caps, first, s, s1, s2, s3, s4, e, ⟨.Allocated .Kernel, 1#u64, 0#u64⟩,
        Array.make 6#usize [c, c1, c2, c3, ⟨0#u64, 1#u64, 0#u64⟩, c4], objects.NO_USAGE⟩ =
      { caps := capsOf caps, first := word64 first,
        pools := ⟨PoolState.fresh ((capsOf caps).capacity .process),
          PoolState.fresh ((capsOf caps).capacity .thread),
          PoolState.fresh ((capsOf caps).capacity .endpoint),
          PoolState.fresh ((capsOf caps).capacity .notification), PoolState.directory,
          PoolState.fresh ((capsOf caps).capacity .deviceGrant)⟩,
        kernel := .zero } := by
  simp only [tableOf, Array.make_val, List.map_cons, List.map_nil, List.getD_cons_zero,
    List.getD_cons_succ, hs, hs1, hs2, hs3, hs4, List.map_replicate, processSlotOf_fresh,
    objectSlotOf_fresh, hc, hc1, hc2, hc3, hc4, recordOf_no_usage, PoolState.fresh,
    PoolState.directory, capsOf, capacityRecordOf, Capacities.capacity, word32_toNat]
  rfl

/-- Every count of capabilities of a table whose slices hold only fresh slots
and whose device directory holds the count 0 is 0. -/
theorem new_capsZero (caps : objects.Capacities) (first : U64) (s : Slice objects.ProcessSlot)
    (s1 s2 s3 s4 : Slice objects.ObjectSlot) (counts : Array objects.Counts 6#usize)
    (kernel : objects.QuotaRecord) {e : Slice objects.CapabilityEntry} {n n1 n2 n3 n4 : Nat}
    (hs : s.val = List.replicate n objects.FRESH_PROCESS)
    (hs1 : s1.val = List.replicate n1 objects.FRESH_OBJECT)
    (hs2 : s2.val = List.replicate n2 objects.FRESH_OBJECT)
    (hs3 : s3.val = List.replicate n3 objects.FRESH_OBJECT)
    (hs4 : s4.val = List.replicate n4 objects.FRESH_OBJECT) :
    CapsZero
      ⟨caps, first, s, s1, s2, s3, s4, e, ⟨.Allocated .Kernel, 1#u64, 0#u64⟩, counts, kernel⟩ := by
  refine ⟨fun p i x hx => ?_, rfl⟩
  cases p <;> simp only [capabilitiesAt, hs, hs1, hs2, hs3, hs4, List.getElem?_replicate] at hx
  · split at hx
    · simp only [Option.map_some, Option.some.injEq] at hx
      rw [← hx, fresh_process_capabilities]
    · simp only [Option.map_none, reduceCtorEq] at hx
  · split at hx
    · simp only [Option.map_some, Option.some.injEq] at hx
      rw [← hx, fresh_object_capabilities]
    · simp only [Option.map_none, reduceCtorEq] at hx
  · split at hx
    · simp only [Option.map_some, Option.some.injEq] at hx
      rw [← hx, fresh_object_capabilities]
    · simp only [Option.map_none, reduceCtorEq] at hx
  · split at hx
    · simp only [Option.map_some, Option.some.injEq] at hx
      rw [← hx, fresh_object_capabilities]
    · simp only [Option.map_none, reduceCtorEq] at hx
  · cases hx
  · split at hx
    · simp only [Option.map_some, Option.some.injEq] at hx
      rw [← hx, fresh_object_capabilities]
    · simp only [Option.map_none, reduceCtorEq] at hx

/-- `ObjectTable::new`: the statement `ObjectTableNew` without its premise. -/
@[step] theorem new_spec (caps : objects.Capacities) (first : U64) (st : objects.Storage) :
    objects.table.ObjectTable.new caps first st ⦃ r back =>
      match r, ObjectTable.new (capsOf caps) (word64 first) (storageOf st) with
      | .Ok t, .ok T => tableOf t = T ∧ CapsZero t ∧ ∀ t', back (.Ok t') = storageIn t'
      | .Err e, .error E => errorOf e = E ∧ ∀ r', back r' = st
      | _, _ => False ⦄ := by
  unfold objects.table.ObjectTable.new
  simp only [table_pools_eq]
  step*
  · -- the first pool number is 0
    have hv : (capsOf caps).valid = true := by rw [← b_post]; exact ‹b = true›
    have hf : (storageOf st).fits (capsOf caps) = true := by
      rw [← table_storage_len, ← b1_post]; exact ‹b1 = true›
    have hz : (word64 0#u64).toNat = 0 ∨ 2 ^ 64 ≤ (word64 0#u64).toNat + 5 :=
      Or.inl (by rw [word64_toNat]; rfl)
    simp only [ObjectTable.new, hv, hf, hz, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      errorOf, implies_true, and_self]
  · -- the last pool number overflows
    have hv : (capsOf caps).valid = true := by rw [← b_post]; exact ‹b = true›
    have hf : (storageOf st).fits (capsOf caps) = true := by
      rw [← table_storage_len, ← b1_post]; exact ‹b1 = true›
    have h6 : i5.val = 6 := by rw [i5_post, table_usize_cast_u64_val]; rfl
    have hz : (word64 first).toNat = 0 ∨ 2 ^ 64 ≤ (word64 first).toNat + 5 := by
      rw [‹o = none›] at o_post
      right; rw [word64_toNat]; scalar_tac
    simp only [ObjectTable.new, hv, hf, hz, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      errorOf, implies_true, and_self]
  · -- every check passes
    have hv : (capsOf caps).valid = true := by rw [← b_post]; exact ‹b = true›
    have hf : (storageOf st).fits (capsOf caps) = true := by
      rw [← table_storage_len, ← b1_post]; exact ‹b1 = true›
    have h6 : i5.val = 6 := by rw [i5_post, table_usize_cast_u64_val]; rfl
    have hz : ¬((word64 first).toNat = 0 ∨ 2 ^ 64 ≤ (word64 first).toNat + 5) := by
      rw [‹o = some _›] at o_post
      rw [word64_toNat]; scalar_tac
    obtain ⟨h0, h1, h2, h3, h4⟩ := (table_fits_iff _ _).1 hf
    simp only [ObjectTable.new, hv, hf, hz, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hs :
        s.val = List.replicate ((capsOf caps).capacity .process) objects.FRESH_PROCESS := by
      rw [s_post, ← h0]; rfl
    have hs1 :
        s1.val = List.replicate ((capsOf caps).capacity .thread) objects.FRESH_OBJECT := by
      rw [s1_post, ← h1]; rfl
    have hs2 :
        s2.val = List.replicate ((capsOf caps).capacity .endpoint) objects.FRESH_OBJECT := by
      rw [s2_post, ← h2]; rfl
    have hs3 :
        s3.val = List.replicate ((capsOf caps).capacity .notification) objects.FRESH_OBJECT := by
      rw [s3_post, ← h3]; rfl
    have hs4 :
        s4.val = List.replicate ((capsOf caps).capacity .deviceGrant) objects.FRESH_OBJECT := by
      rw [s4_post, ← h4]; rfl
    exact ⟨new_tableOf caps first s s1 s2 s3 s4 c c1 c2 c3 c4 hs hs1 hs2 hs3 hs4 c_post c1_post
      c2_post c3_post c4_post, new_capsZero caps first s s1 s2 s3 s4 _ _ hs hs1 hs2 hs3 hs4,
      fun _ => rfl⟩
  · -- the storage does not fit the capacities
    have hv : (capsOf caps).valid = true := by rw [← b_post]; exact ‹b = true›
    have hf : (storageOf st).fits (capsOf caps) = false := by
      rw [← table_storage_len, ← b1_post]; simpa using ‹¬b1 = true›
    simp only [ObjectTable.new, hv, hf, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte, errorOf, implies_true, and_self]
  · -- the capacities are not valid
    have hv : (capsOf caps).valid = false := by rw [← b_post]; simpa using ‹¬b = true›
    simp only [ObjectTable.new, hv, Bool.not_false, ↓reduceIte, errorOf, implies_true, and_self]

end Krepi.Proofs.Objects.Refinement
