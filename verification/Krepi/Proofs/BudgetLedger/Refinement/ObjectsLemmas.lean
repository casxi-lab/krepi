module

public import Krepi.Statements.BudgetLedger.ObjectsRepresentation
public import Krepi.Proofs.Objects.Refinement.BasicLemmas
public import Krepi.Proofs.Objects.Refinement.AccessSpecLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Budget ledger: refinement of the functions of the objects component

The target `budget-ledger` reaches `ObjectTable::resolve` and
`WriteSet::stage` of the `objects` component with the functions that they
call, on generated types of its own. This module proves each of the 19 on
every path, as the refinement of its counterpart in `Krepi.Spec.Objects`:

- enumerations: `pool_index_spec`, `kind_pool_spec`, `same_pool_spec`,
  `is_allocated_spec`;
- reads of the table: `view_spec`, `capacity_spec`, `numbers_spec`,
  `object_copy_spec`, `object_slot_spec`, `process_slot_spec`,
  `slot_in_spec`, `live_at_spec`, `resolve_in_spec`, `resolve_spec`,
  `item_spec`;
- the buffer: `same_key_spec`, `position_spec`, `stage_in_spec`,
  `stage_spec`.

The proofs are those of `Krepi.Proofs.Objects.Refinement.AccessLemmas` and
`Krepi.Proofs.Objects.Refinement.StageLemmas` on the types of this target.
Three state more, since the representation reads the copy of a capability
entry as no copy: `item_spec` gives the entry that a copy holds, and
`stage_in_spec` and `stage_spec` that of an added item (`Added`) and that the
items which the buffer held stay as they were, copies included (`Kept`).
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.BudgetLedger Krepi.Spec.Objects Krepi.Statements
open Krepi.Statements.BudgetLedger.Objects Krepi.Proofs.Objects.Refinement

namespace Krepi.Proofs.BudgetLedger.Refinement.ObjectsLemmas

/-! ## Constants of the code -/

theorem write_set_capacity_eq : objects.WRITE_SET_CAPACITY = 64#usize := by
  unfold objects.WRITE_SET_CAPACITY; rfl

/-- The record of no usage of the code is the record of 0. -/
theorem recordOf_no_usage : recordOf objects.NO_USAGE = QuotaRecord.zero := by
  unfold objects.NO_USAGE objects.NO_ITEM_USAGE
  rfl

/-! ## Views and tables -/

/-- The table whose fields a view copies: `ObjectTable::view` copies every
field of the table, so the view of a table gives the table back. -/
def viewTable (v : objects.table.TableView) : objects.ObjectTable :=
  ⟨v.capacities, v.first, v.processes, v.threads, v.endpoints, v.notifications,
    v.device_grants, v.capability_tables, v.directory, v.counts, v.kernel⟩

@[step] theorem view_spec (t : objects.ObjectTable) :
    objects.table.ObjectTable.view t ⦃ v => viewTable v = t ⦄ := by
  unfold objects.table.ObjectTable.view
  simp [viewTable]

section Tables

variable (t : objects.ObjectTable)

@[simp] theorem tableOf_first : (tableOf t).first = word64 t.first := rfl

theorem tableOf_capacity (P : Pool) :
    (tableOf t).capacity P = (capsOf t.capacities).capacity P := rfl

theorem tableOf_numberNat (P : Pool) : (tableOf t).numberNat P = t.first.val + P.offset := by
  rw [ObjectTable.numberNat, tableOf_first, word64_toNat]

@[simp] theorem tableOf_slots_process :
    ((tableOf t).pools.get .process).slots = t.processes.val.map processSlotOf := rfl

@[simp] theorem tableOf_slots_thread :
    ((tableOf t).pools.get .thread).slots = t.threads.val.map objectSlotOf := rfl

@[simp] theorem tableOf_slots_endpoint :
    ((tableOf t).pools.get .endpoint).slots = t.endpoints.val.map objectSlotOf := rfl

@[simp] theorem tableOf_slots_notification :
    ((tableOf t).pools.get .notification).slots = t.notifications.val.map objectSlotOf := rfl

@[simp] theorem tableOf_slots_deviceDirectory :
    ((tableOf t).pools.get .deviceDirectory).slots = [objectSlotOf t.directory] := rfl

@[simp] theorem tableOf_slots_deviceGrant :
    ((tableOf t).pools.get .deviceGrant).slots = t.device_grants.val.map objectSlotOf := rfl

/-- The counts of a pool are the counts of the code at its place. -/
theorem tableOf_counts_getElem (P : Pool) (i : Nat) (hi : i = P.offset)
    (h : i < t.counts.val.length) : countsOf t.counts.val[i] = (tableOf t).counts P := by
  subst hi
  have hl : t.counts.val.length = 6 := by simp
  cases P <;>
    simp [tableOf, ObjectTable.counts, PerPool.get, Pool.offset, List.getD_eq_getElem?_getD]

end Tables

@[simp] theorem refOf_pool_toNat (r : objects.ObjectRef) : (refOf r).pool.toNat = r.pool.val :=
  word64_toNat _

@[simp] theorem refOf_slot_toNat (r : objects.ObjectRef) : (refOf r).slot.toNat = r.slot.val :=
  word32_toNat _

@[simp] theorem refOf_generation (r : objects.ObjectRef) :
    (refOf r).generation = word64 r.generation := rfl

/-! ## Enumerations -/

@[step] theorem pool_index_spec (p : objects.Pool) :
    objects.pool_index p ⦃ i => i.val = (poolOf p).offset ∧ i.val < 6 ⦄ := by
  unfold objects.pool_index
  cases p <;> simp [poolOf, Pool.offset]

@[step] theorem kind_pool_spec (k : objects.ObjectKind) :
    objects.kind_pool k ⦃ o => o.map poolOf = (kindOf k).pool? ⦄ := by
  unfold objects.kind_pool
  cases k <;> simp [poolOf, kindOf, Kind.pool?]

@[step] theorem same_pool_spec (a b : objects.Pool) :
    objects.same_pool a b ⦃ r => r = decide (poolOf a = poolOf b) ⦄ := by
  unfold objects.same_pool
  step*
  rw [decide_eq_decide]
  constructor
  · intro h; subst h; exact offset_inj (by omega)
  · intro h; rw [h] at i_post; exact UScalar.eq_of_val_eq (by omega)

@[step] theorem is_allocated_spec (s : objects.SlotState) :
    objects.is_allocated s ⦃ b => b = allocatedState (stateOf s) ⦄ := by
  unfold objects.is_allocated
  cases s <;> simp [stateOf, allocatedState]

/-! ## Reads of the table -/

@[step] theorem capacity_spec (c : objects.Capacities) (p : objects.Pool) :
    objects.table.capacity c p ⦃ n => n.val = (capsOf c).capacity (poolOf p) ⦄ := by
  unfold objects.table.capacity
  cases p <;> simp [poolOf, capsOf, capacityRecordOf, Capacities.capacity]

/-- `numbers` compares the number of a pool, the first number plus its
offset without overflow, with a number: `ObjectTable.numberNat` against the
number (`tableOf_numberNat`). -/
@[step] theorem numbers_spec (first : U64) (p : objects.Pool) (number : U64) :
    objects.table.numbers first p number ⦃ b =>
      b = decide (first.val + (poolOf p).offset = number.val) ⦄ := by
  unfold objects.table.numbers
  step*

@[step] theorem object_copy_spec (s : objects.ObjectSlot) :
    objects.table.object_copy s ⦃ r => slotOf r = objectSlotOf s ⦄ := by
  unfold objects.table.object_copy
  simp [slotOf, objectSlotOf, recordOf_no_usage]

@[step] theorem object_slot_spec (slots : Slice objects.ObjectSlot) (index : Usize) :
    objects.table.object_slot slots index ⦃ o =>
      o.map slotOf = (slots.val.map objectSlotOf)[index.val]? ⦄ := by
  unfold objects.table.object_slot
  step*
  · rw [List.getElem?_map, List.getElem?_eq_getElem (by scalar_tac), Option.map_some,
      Option.map_some, s_post, os_post]
  · simp only [Option.map_none, List.getElem?_map]
    rw [List.getElem?_eq_none (by scalar_tac)]; rfl

@[step] theorem process_slot_spec (slots : Slice objects.ProcessSlot) (index : Usize) :
    objects.table.process_slot slots index ⦃ o =>
      o.map slotOf = (slots.val.map processSlotOf)[index.val]? ⦄ := by
  unfold objects.table.process_slot
  step*
  · rw [List.getElem?_map, List.getElem?_eq_getElem (by scalar_tac), Option.map_some,
      Option.map_some, ps_post]; rfl
  · simp only [Option.map_none, List.getElem?_map]
    rw [List.getElem?_eq_none (by scalar_tac)]; rfl

/-- `slot_in` reads slot `slot` of a pool of a view: `ObjectTable.slot?` of the
table of the view. -/
@[step] theorem slot_in_spec (v : objects.table.TableView) (p : objects.Pool) (slot : U32) :
    objects.table.slot_in v p slot ⦃ o =>
      o.map slotOf = (tableOf (viewTable v)).slot? (poolOf p) slot.val ⦄ := by
  unfold objects.table.slot_in
  step*
  · have h : ¬ slot.val < (capsOf v.capacities).capacity (poolOf p) := by scalar_tac
    simp only [ObjectTable.slot?, tableOf_capacity, viewTable, h, ↓reduceIte, Option.map_none]
  all_goals
    have hlt : slot.val < (capsOf v.capacities).capacity (poolOf p) := by scalar_tac
    subst_vars
    simp only [ObjectTable.slot?, tableOf_capacity, viewTable, poolOf] at hlt ⊢
    simp only [hlt, ↓reduceIte, tableOf_slots_process, tableOf_slots_thread,
      tableOf_slots_endpoint, tableOf_slots_notification, tableOf_slots_deviceDirectory,
      tableOf_slots_deviceGrant]
  · rw [o_post, u32_cast_usize_val]
  · rw [o_post, u32_cast_usize_val]
  · rw [o_post, u32_cast_usize_val]
  · rw [o_post, u32_cast_usize_val]
  · have h0 : slot.val = 0 := by simp only [Capacities.capacity] at hlt; omega
    rw [h0, Option.map_some, s_post]; rfl
  · rw [o_post, u32_cast_usize_val]

@[step] theorem live_at_spec (s : objects.Slot) (g : U64) :
    objects.table.live_at s g ⦃ b => b = (slotOf s).liveAt (word64 g) ⦄ := by
  unfold objects.table.live_at
  step*
  · rw [liveAt_eq]
    simp only [slotOf]
    rw [← b_post, ‹b = true›, Bool.true_and, Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq]
    exact word64_inj.symm
  · have hb : b = false := by simpa using ‹¬b = true›
    rw [liveAt_eq]
    simp only [slotOf]
    rw [← b_post, hb, Bool.false_and]

/-- `resolve_in` is `ObjectTable.resolve` of the table of the view. -/
@[step] theorem resolve_in_spec (v : objects.table.TableView) (r : objects.ObjectRef)
    (k : objects.ObjectKind) :
    objects.table.resolve_in v r k ⦃ x =>
      Agrees (fun s S => slotOf s = S) errorOf x
        ((tableOf (viewTable v)).resolve (refOf r) (kindOf k)) ⦄ := by
  unfold objects.table.resolve_in
  step*
  · have hk : (kindOf k).pool? = none := by rw [← o_post, ‹o = none›]; rfl
    simp only [ObjectTable.resolve, hk, agrees_err_error, errorOf]
  all_goals
    have hk : (kindOf k).pool? = some (poolOf pool) := by rw [← o_post, ‹o = some pool›]; rfl
  · have hn : (tableOf (viewTable v)).numberNat (poolOf pool) = (refOf r).pool.toNat := by
      rw [tableOf_numberNat, refOf_pool_toNat]
      have hb := ‹b = true›
      rw [b_post] at hb
      exact of_decide_eq_true hb
    have hs : (tableOf (viewTable v)).slot? (poolOf pool) (refOf r).slot.toNat = none := by
      rw [refOf_slot_toNat, ← o1_post, ‹o1 = none›]; rfl
    simp only [ObjectTable.resolve, hk, hn, hs, ne_eq, not_true_eq_false, ↓reduceIte,
      agrees_err_error, errorOf]
  · have hn : (tableOf (viewTable v)).numberNat (poolOf pool) = (refOf r).pool.toNat := by
      rw [tableOf_numberNat, refOf_pool_toNat]
      have hb := ‹b = true›
      rw [b_post] at hb
      exact of_decide_eq_true hb
    have hs : (tableOf (viewTable v)).slot? (poolOf pool) (refOf r).slot.toNat =
        some (slotOf slot) := by
      rw [refOf_slot_toNat, ← o1_post, ‹o1 = some slot›]; rfl
    have hl : (slotOf slot).liveAt (refOf r).generation = true := by
      rw [refOf_generation, ← b1_post]; exact ‹b1 = true›
    simp only [ObjectTable.resolve, hk, hn, hs, hl, ne_eq, not_true_eq_false, ↓reduceIte,
      agrees_ok_ok]
  · have hn : (tableOf (viewTable v)).numberNat (poolOf pool) = (refOf r).pool.toNat := by
      rw [tableOf_numberNat, refOf_pool_toNat]
      have hb := ‹b = true›
      rw [b_post] at hb
      exact of_decide_eq_true hb
    have hs : (tableOf (viewTable v)).slot? (poolOf pool) (refOf r).slot.toNat =
        some (slotOf slot) := by
      rw [refOf_slot_toNat, ← o1_post, ‹o1 = some slot›]; rfl
    have hl : (slotOf slot).liveAt (refOf r).generation = false := by
      rw [refOf_generation, ← b1_post]; simpa using ‹¬b1 = true›
    simp only [ObjectTable.resolve, hk, hn, hs, hl, ne_eq, not_true_eq_false, ↓reduceIte,
      Bool.false_eq_true, agrees_err_error, errorOf]
  · have hn : (tableOf (viewTable v)).numberNat (poolOf pool) ≠ (refOf r).pool.toNat := by
      rw [tableOf_numberNat, refOf_pool_toNat]
      have hb : b = false := by simpa using ‹¬b = true›
      rw [b_post] at hb
      exact of_decide_eq_false hb
    simp only [ObjectTable.resolve, hk, hn, ne_eq, not_false_eq_true, ↓reduceIte,
      agrees_err_error, errorOf]

/-- `ObjectTable::resolve`: the slot of `ObjectTable.resolve`, or its error. -/
@[step] theorem resolve_spec (t : objects.ObjectTable) (r : objects.ObjectRef)
    (k : objects.ObjectKind) :
    objects.table.ObjectTable.resolve t r k ⦃ x =>
      Agrees (fun s S => slotOf s = S) errorOf x
        ((tableOf t).resolve (refOf r) (kindOf k)) ⦄ := by
  unfold objects.table.ObjectTable.resolve
  step*

/-- The capability entry that a copy holds, none for a copy of another kind. -/
def entryOf : objects.WriteCopy → Option objects.CapabilityEntry
  | .Entry e => some e
  | _ => none

/-- The capability entry of the item of a key in a table: that of its slot of
the capability tables, within the capacities and the slice; none for a key of
another kind. -/
def entryItem (t : objects.ObjectTable) : objects.WriteKey → Option objects.CapabilityEntry
  | .Entry p s =>
    if p.val < t.capacities.processes.val ∧ s.val < t.capacities.capability_slots.val then
      t.capability_tables.val[p.val * t.capacities.capability_slots.val + s.val]?
    else none
  | _ => none

theorem entryItem_of_lt (t : objects.ObjectTable) {p s : U32}
    (hp : p.val < t.capacities.processes.val) (hs : s.val < t.capacities.capability_slots.val) :
    entryItem t (.Entry p s) =
      t.capability_tables.val[p.val * t.capacities.capability_slots.val + s.val]? := by
  simp only [entryItem, hp, hs, and_self, ↓reduceIte]

theorem entryItem_of_not (t : objects.ObjectTable) {p s : U32}
    (h : ¬ (p.val < t.capacities.processes.val ∧ s.val < t.capacities.capability_slots.val)) :
    entryItem t (.Entry p s) = none := by
  simp only [entryItem, h, ↓reduceIte]

/-- `item` copies the slot of a slot key (none beyond its pool), the counts
of a pool and the record of the kernel domain, `ObjectTable.item` of the table
of the view. The representation reads the copy of a capability entry as no
copy, so the entry that a copy holds is stated of the code: that of the item,
and none for a key of another kind. -/
@[step] theorem item_spec (v : objects.table.TableView) (key : objects.WriteKey)
    (hU : Usize64) :
    objects.table.item v key ⦃ c =>
      copyOf c = (tableOf (viewTable v)).item (keyOf key) ∧
        entryOf c = entryItem (viewTable v) key ⦄ := by
  unfold objects.table.item
  rcases key with _ | _ | _ | _ | ⟨p, s⟩ <;> step*
  · refine ⟨?_, rfl⟩
    simp only [ObjectTable.item, keyOf, ← o_post, ‹o = none›, Option.map_none]; rfl
  · refine ⟨?_, rfl⟩
    simp only [ObjectTable.item, keyOf, ← o_post, ‹o = some slot1›, Option.map_some]; rfl
  · refine ⟨?_, rfl⟩
    simp only [ObjectTable.item, keyOf, copyOf]
    subst c_post
    congr 1
    exact tableOf_counts_getElem (viewTable v) _ _ i_post _
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · -- the place of the entry fits a `usize`
    have := usize_entry_le hU (u32_lt p) (u32_lt v.capacities.capability_slots) (u32_lt s)
    subst_vars; simp only [u32_cast_usize_val] at *; omega
  · have := usize_entry_le hU (u32_lt p) (u32_lt v.capacities.capability_slots) (u32_lt s)
    subst_vars; simp only [u32_cast_usize_val] at *; omega
  · -- the entry of the slot
    have hx : index.val = p.val * v.capacities.capability_slots.val + s.val := by
      rw [index_post, i2_post, i_post, i1_post, i3_post]; simp only [u32_cast_usize_val]
    refine ⟨rfl, ?_⟩
    rw [entryItem_of_lt (viewTable v) (by simp only [viewTable]; scalar_tac)
      (by simp only [viewTable]; scalar_tac)]
    change some ce = v.capability_tables.val[_]?
    simp only [viewTable]
    rw [← hx, List.getElem?_eq_getElem (by scalar_tac), ce_post]
  · -- a place beyond the capability tables
    have hx : index.val = p.val * v.capacities.capability_slots.val + s.val := by
      rw [index_post, i2_post, i_post, i1_post, i3_post]; simp only [u32_cast_usize_val]
    refine ⟨rfl, ?_⟩
    rw [entryItem_of_lt (viewTable v) (by simp only [viewTable]; scalar_tac)
      (by simp only [viewTable]; scalar_tac)]
    change none = v.capability_tables.val[_]?
    simp only [viewTable]
    rw [← hx, List.getElem?_eq_none (by scalar_tac)]
  · -- a slot beyond the table of the process
    exact ⟨rfl, (entryItem_of_not (viewTable v) fun h =>
      ‹¬s < v.capacities.capability_slots› h.2).symm⟩
  · -- a process beyond the pool
    exact ⟨rfl, (entryItem_of_not (viewTable v) fun h =>
      ‹¬p < v.capacities.processes› h.1).symm⟩

/-! ## The keys of a buffer -/

/-- The keys that a buffer of the code stands for: its first `len` keys
(`writeSetRepr_keys`). -/
def keyList (ws : objects.WriteSet) : List Key := (ws.keys.val.take ws.len.val).map keyOf

theorem keyList_length (ws : objects.WriteSet) : (keyList ws).length = min ws.len.val 64 := by
  simp [keyList]

theorem keyList_getElem (ws : objects.WriteSet) (j : Nat) (h : j < (keyList ws).length)
    (h' : j < ws.keys.val.length) : (keyList ws)[j] = keyOf ws.keys.val[j] := by
  simp [keyList]

/-- The entry that a buffer of the code stands for at place `j`: the key and
copy of that place, none at or beyond `len`. -/
def entryAt (ws : objects.WriteSet) (j : Nat) : Option (Key × Copy) :=
  if j < ws.len.val then
    (ws.keys.val[j]?).bind fun k => (ws.copies.val[j]?).map fun c => (keyOf k, copyOf c)
  else none

@[step] theorem same_key_spec (a b : objects.WriteKey) :
    objects.write_set.same_key a b ⦃ r => r = (keyOf a == keyOf b) ⦄ := by
  unfold objects.write_set.same_key
  cases a <;> cases b <;> step*
  · have hb := ‹b1 = true›
    rw [b1_post] at hb
    have hp := of_decide_eq_true hb
    rw [Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq]
    simp only [keyOf, hp, Key.slot.injEq, true_and]
    exact ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩
  · have hb : b1 = false := by simpa using ‹¬b1 = true›
    rw [b1_post] at hb
    have hp := of_decide_eq_false hb
    rw [eq_comm, beq_eq_false_iff_ne]
    simp only [keyOf, ne_eq, Key.slot.injEq, not_and]
    intro h; exact absurd h hp
  all_goals try (simp [keyOf]; done)
  · rw [r_post, Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq]
    simp only [keyOf, Key.counts.injEq]
  · rw [Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq]
    simp only [keyOf, Key.other.injEq]
    exact ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩
  all_goals first
    | (rw [Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq]
       simp only [keyOf, Key.other.injEq, Nat.add_left_cancel_iff]
       exact ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩)
    | (rw [eq_comm, beq_eq_false_iff_ne]
       simp only [keyOf, ne_eq, Key.other.injEq]
       scalar_tac)

/-- The loop of `position` from place `index`, when no key before it is
`key`: the place of the first key equal to `key` among the keys that the
buffer stands for. Invariant: no key below the current place equals `key`;
measure: $64 - $ the place. -/
theorem position_loop_spec (ws : objects.WriteSet) (key : objects.WriteKey) (index : Usize)
    (h : ∀ j (hj : j < (keyList ws).length), j < index.val →
      ((keyList ws)[j] == keyOf key) = false) :
    objects.write_set.WriteSet.position_loop ws key index ⦃ o =>
      o.map (·.val) = (keyList ws).findIdx? (· == keyOf key) ⦄ := by
  unfold objects.write_set.WriteSet.position_loop
  apply loop.spec_decr_nat (measure := fun (i : Usize) => 64 - i.val)
    (inv := fun (i : Usize) => ∀ j (hj : j < (keyList ws).length), j < i.val →
      ((keyList ws)[j] == keyOf key) = false)
  · intro i hinv
    unfold objects.write_set.WriteSet.position_loop.body
    simp only [write_set_capacity_eq]
    step*
    · have hi : i.val < (keyList ws).length := by rw [keyList_length]; scalar_tac
      simp only [Option.map_some]
      refine (findIdx?_some_of hi ?_ hinv).symm
      rw [keyList_getElem _ _ _ (by scalar_tac), ← wk_post, ← b_post]; exact ‹b = true›
    · refine ⟨fun j hj hji => ?_, by scalar_tac⟩
      by_cases hj' : j < i.val
      · exact hinv j hj hj'
      · have hji' : j = i.val := by scalar_tac
        subst hji'
        rw [keyList_getElem _ _ _ (by scalar_tac), ← wk_post, ← b_post]
        simpa using ‹¬b = true›
    · exact (findIdx?_none_of (i := i.val) (by rw [keyList_length]; scalar_tac) hinv).symm
    · exact (findIdx?_none_of (i := i.val) (by rw [keyList_length]; scalar_tac) hinv).symm
  · exact h

/-- `WriteSet::position`: the place of the first key equal to `key` among the
keys that the buffer stands for, none when no key equals it. -/
@[step] theorem position_spec (ws : objects.WriteSet) (key : objects.WriteKey) :
    objects.write_set.WriteSet.position ws key ⦃ o =>
      o.map (·.val) = (keyList ws).findIdx? (· == keyOf key) ⦄ :=
  position_loop_spec ws key 0#usize fun _ _ h => absurd h (Nat.not_lt_zero _)

/-! ## The representation of buffers -/

section Repr

variable {ws : objects.WriteSet} {B : WriteSet}

/-- The keys of the buffer that a buffer of the code stands for. -/
theorem writeSetRepr_keys (h : WriteSetRepr ws B) : B.keys = keyList ws := by
  have hf : (fun e : Key × Copy => e.1) ∘ (fun (x : objects.WriteKey × objects.WriteCopy) =>
      match x with | (k, c) => (keyOf k, copyOf c)) = keyOf ∘ Prod.fst := by
    funext ⟨k, c⟩; rfl
  have hl : ws.keys.val.length ≤ ws.copies.val.length := by simp
  rw [WriteSet.keys, h.2, keyList, List.map_map, hf, ← List.map_map, List.map_take,
    List.map_fst_zip hl]

theorem writeSetRepr_len_le (h : WriteSetRepr ws B) : ws.len.val ≤ 64 := h.1

theorem writeSetRepr_length (h : WriteSetRepr ws B) : B.entries.length = ws.len.val := by
  have := h.1
  rw [h.2]; simp [W] at *; omega

/-- The entries of the buffer, place by place. -/
theorem writeSetRepr_getElem? (h : WriteSetRepr ws B) (j : Nat) :
    B.entries[j]? = entryAt ws j := by
  rw [h.2, List.getElem?_map, List.getElem?_take, entryAt]
  split
  · rw [List.zip_eq_zipWith, List.getElem?_zipWith']
    cases ws.keys.val[j]? <;> cases ws.copies.val[j]? <;> rfl
  · rfl

/-- A buffer of at most $W$ items stands for the buffer of its entries. -/
theorem writeSetRepr_of_getElem? (hw : ws.len.val ≤ W) (h : ∀ j, B.entries[j]? = entryAt ws j) :
    WriteSetRepr ws B := by
  refine ⟨hw, List.ext_getElem? fun j => ?_⟩
  rw [h j]
  have h' : WriteSetRepr ws ⟨((ws.keys.val.zip ws.copies.val).take ws.len.val).map
      fun (k, c) => (keyOf k, copyOf c)⟩ := ⟨hw, rfl⟩
  exact (writeSetRepr_getElem? h' j).symm

/-- A key and its copy appended at place `len` stand for the entry appended
to the buffer. -/
theorem writeSetRepr_push (h : WriteSetRepr ws B) (hlt : ws.len.val < W) (key : objects.WriteKey)
    (c : objects.WriteCopy) (len : Usize) (hlen : len.val = ws.len.val + 1) :
    WriteSetRepr ⟨ws.keys.set ws.len key, ws.copies.set ws.len c, len⟩
      ⟨B.entries ++ [(keyOf key, copyOf c)]⟩ := by
  have hB := writeSetRepr_length h
  refine writeSetRepr_of_getElem? (by simp only [hlen]; omega) fun j => ?_
  simp only [entryAt, Array.set_val_eq, hlen]
  have hk : ws.keys.val.length = 64 := by simp
  have hc : ws.copies.val.length = 64 := by simp
  simp only [W] at hlt
  rw [List.getElem?_append]
  by_cases hj : j < ws.len.val
  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      writeSetRepr_getElem? h, entryAt]
    simp only [hB, hj, ↓reduceIte, show j < ws.len.val + 1 by omega]
  · by_cases hj' : j = ws.len.val
    · subst hj'
      simp only [hB, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, Nat.lt_add_one,
        List.getElem?_set_self (by omega : ws.len.val < ws.keys.val.length),
        List.getElem?_set_self (by omega : ws.len.val < ws.copies.val.length)]
      rfl
    · simp only [hB, hj, ↓reduceIte, show ¬ j < ws.len.val + 1 by omega]
      rw [List.getElem?_eq_none (by simp; omega)]

end Repr

/-! ## Staging -/

/-- The items that the buffer `ws` held are the first items of `ws'`, each
key and each copy as it was. -/
def Kept (ws ws' : objects.WriteSet) : Prop :=
  ws.len.val ≤ ws'.len.val ∧
    (ws'.keys.val.zip ws'.copies.val).take ws.len.val =
      (ws.keys.val.zip ws.copies.val).take ws.len.val

theorem kept_refl (ws : objects.WriteSet) : Kept ws ws := ⟨Nat.le_refl _, rfl⟩

/-- An item written at place `len` keeps the items before it. -/
theorem kept_push (ws : objects.WriteSet) (key : objects.WriteKey) (c : objects.WriteCopy)
    (len : Usize) (hlen : len.val = ws.len.val + 1) :
    Kept ws ⟨ws.keys.set ws.len key, ws.copies.set ws.len c, len⟩ := by
  refine ⟨by simp only [hlen]; omega, List.ext_getElem? fun j => ?_⟩
  rw [List.getElem?_take, List.getElem?_take]
  split
  · simp only [Array.set_val_eq, List.zip_eq_zipWith, List.getElem?_zipWith']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  · rfl

/-- An item that a staging of `key` over the table `t` adds to the buffer `ws`
holds the capability entry of the item of the key, none for a key of another
kind. -/
def Added (t : objects.ObjectTable) (key : objects.WriteKey) (ws ws' : objects.WriteSet) : Prop :=
  ws.len.val < ws'.len.val →
    (ws'.copies.val[ws.len.val]?).bind entryOf = entryItem t key

/-- `stage_in` on a buffer that stands for `B`: `WriteSet.stage` of the table
of the view; a key that the buffer holds keeps its copy, a new key in a full
buffer is `WriteSetFull`, and a new key otherwise gets the copy of its item
appended (`Added` for a capability entry, which the representation does not
read). The items that the buffer held stay as they were. -/
theorem stage_in_spec (ws : objects.WriteSet) (B : WriteSet) (v : objects.table.TableView)
    (key : objects.WriteKey) (hB : WriteSetRepr ws B) (hU : Usize64) :
    objects.write_set.WriteSet.stage_in ws v key ⦃ r ws' =>
      Writes WriteSetRepr (fun _ _ => True) (errorOf · = ·) ws r ws'
        ((B.stage (tableOf (viewTable v)) (keyOf key)).map (·, ())) ∧
        Kept ws ws' ∧ Added (viewTable v) key ws ws' ⦄ := by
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
    exact ⟨trivial, kept_refl ws, fun h => absurd h (Nat.lt_irrefl _)⟩
  · -- a new key: its copy appended
    have hc : B.keys.contains (keyOf key) = false := by
      rw [contains_eq_findIdx?_isSome, writeSetRepr_keys hB, ← o_post, ‹o = none›]; rfl
    simp only [WriteSet.stage, hc, Bool.false_eq_true, ↓reduceIte, W, hlen,
      show ¬ 64 ≤ ws.len.val by scalar_tac, Except.map, writes_ok_ok, true_and]
    subst a_post a1_post
    rw [← wc_post]
    refine ⟨writeSetRepr_push hB (by simp only [W]; scalar_tac) key wc i (by scalar_tac),
      kept_push ws key wc i (by scalar_tac), fun _ => ?_⟩
    simp only [Array.set_val_eq]
    rw [List.getElem?_set_self (by scalar_tac), Option.bind_some, wc_post1]
  · -- a key that the buffer holds
    have hc : B.keys.contains (keyOf key) = true := by
      rw [contains_eq_findIdx?_isSome, writeSetRepr_keys hB, ← o_post, ‹o = some _›]; rfl
    simp only [WriteSet.stage, hc, ↓reduceIte, Except.map, writes_ok_ok, true_and]
    exact ⟨hB, kept_refl ws, fun h => absurd h (Nat.lt_irrefl _)⟩

/-- `WriteSet::stage`: `WriteSet.stage`, or its error with the buffer
unchanged; the items that the buffer held stay as they were, and an item
that it adds holds the capability entry of its key, if any. -/
theorem stage_spec (ws : objects.WriteSet) (B : WriteSet) (t : objects.ObjectTable)
    (key : objects.WriteKey) (hB : WriteSetRepr ws B) (hU : Usize64) :
    objects.write_set.WriteSet.stage ws t key ⦃ r ws' =>
      Writes WriteSetRepr (fun _ _ => True) (errorOf · = ·) ws r ws'
        ((B.stage (tableOf t) (keyOf key)).map (·, ())) ∧ Kept ws ws' ∧ Added t key ws ws' ⦄ := by
  unfold objects.write_set.WriteSet.stage
  step*
  subst t_post
  exact stage_in_spec ws B tv key hB hU

end Krepi.Proofs.BudgetLedger.Refinement.ObjectsLemmas
