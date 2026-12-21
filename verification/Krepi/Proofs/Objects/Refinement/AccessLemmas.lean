module

public import Krepi.Statements.Objects.Representation
public import Krepi.Proofs.Objects.Refinement.BasicLemmas
public import Krepi.Proofs.Objects.Refinement.AccessSpecLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Objects: refinement of the shared reads of the table and the buffer

The triples of the generated functions of the `objects` component that read
the object table and the write-set buffer and that several entries share,
each a `@[step]` lemma stated as the refinement of its counterpart in the
specification, so that the proof of a caller steps over the call with the
triple of the callee and a mutant of a callee fails the proof of the callee
alone; and the facts of the representation of tables and buffers that the
proofs of the entries use. No triple here needs the premise `Usize64`.

- Constants of the code: `write_set_capacity_eq`, `recordOf_no_usage`.
- Views: `viewTable` (the table whose fields a view copies) and `view_spec`
  (`viewTable v = t`).
- Tables: `tableOf_caps`, `tableOf_first`, `tableOf_kernel`,
  `tableOf_capacity`, `tableOf_numberNat`, `tableOf_poolOf?`, the slots of
  each pool (`tableOf_slots_process`, `tableOf_slots_thread`,
  `tableOf_slots_endpoint`, `tableOf_slots_notification`,
  `tableOf_slots_deviceDirectory`, `tableOf_slots_deviceGrant`), and
  `tableOf_counts_getElem` (the counts of a pool are those of its place).
- Slots, records and references: the fields of `slotOf`, `processSlotOf`
  and `objectSlotOf` (`slotOf_state`, `slotOf_generation`, `slotOf_record`
  and the same for the other two), `recordOf_eq` (a record as its seven
  items), `refOf_pool_toNat`, `refOf_slot_toNat`, `refOf_generation`.
- Enumerations: `pool_index_spec` (the offset of the pool),
  `kind_pool_spec` (`Kind.pool?`), `same_pool_spec`, `is_free_spec`
  (`freeState`), `is_allocated_spec` (`allocatedState`).
- Reads of the table: `capacity_spec` (`Capacities.capacity`),
  `pool_of_spec` (`poolNumbered`, the `ObjectTable.poolOf?` of a first pool
  number), `numbers_spec`, `object_copy_spec`, `object_slot_spec`,
  `process_slot_spec`, `slot_in_spec` (`ObjectTable.slot?`), `live_at_spec`
  (`Slot.liveAt`), `resolve_in_spec` and `resolve_spec`
  (`ObjectTable.resolve`), `counts_spec` (`ObjectTable.counts`).
- Write sets: `keyList` (the keys that a buffer stands for), with
  `keyList_length`, `keyList_getElem`, `keyList_getElem?`; `entryAt` (the
  entry of a place); `same_key_spec` (`==` of the keys),
  `position_loop_spec` and `position_spec` (the place of the first equal key
  among the keys, `List.findIdx?`), `position_lt` and
  `position_lt_copies` (the bounds of a place that it finds),
  `discard_spec`; and the facts of
  `WriteSetRepr`: `writeSetRepr_keys`, `writeSetRepr_len_le`,
  `writeSetRepr_length`,
  `writeSetRepr_getElem?`, `writeSetRepr_of_getElem?`,
  `writeSetRepr_unique`, `writeSetRepr_find?_some`,
  `writeSetRepr_find?_none`, `writeSetRepr_set` and
  `writeSetRepr_set_of_findIdx?` (a copy replaced in place is the update of
  its key), `writeSetRepr_push` (a key and copy
  appended) and `writeSetRepr_empty` (a buffer of no items).
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Objects Krepi.Spec.Objects Krepi.Statements Krepi.Statements.Objects

namespace Krepi.Proofs.Objects.Refinement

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

@[simp] theorem tableOf_caps : (tableOf t).caps = capsOf t.capacities := rfl

@[simp] theorem tableOf_first : (tableOf t).first = word64 t.first := rfl

@[simp] theorem tableOf_kernel : (tableOf t).kernel = recordOf t.kernel := rfl

theorem tableOf_capacity (P : Pool) :
    (tableOf t).capacity P = (capsOf t.capacities).capacity P := rfl

theorem tableOf_numberNat (P : Pool) : (tableOf t).numberNat P = t.first.val + P.offset := by
  rw [ObjectTable.numberNat, tableOf_first, word64_toNat]

theorem tableOf_poolOf? (n : UInt64) :
    (tableOf t).poolOf? n = poolNumbered (word64 t.first) n := rfl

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

/-! ## Slots, records and references -/

@[simp] theorem slotOf_state (s : objects.Slot) : (slotOf s).state = stateOf s.state := rfl

@[simp] theorem slotOf_generation (s : objects.Slot) :
    (slotOf s).generation = word64 s.generation := rfl

@[simp] theorem slotOf_record (s : objects.Slot) : (slotOf s).record = recordOf s.record := rfl

@[simp] theorem processSlotOf_state (s : objects.ProcessSlot) :
    (processSlotOf s).state = stateOf s.state := rfl

@[simp] theorem processSlotOf_generation (s : objects.ProcessSlot) :
    (processSlotOf s).generation = word64 s.generation := rfl

@[simp] theorem processSlotOf_record (s : objects.ProcessSlot) :
    (processSlotOf s).record = recordOf s.record := rfl

@[simp] theorem objectSlotOf_state (s : objects.ObjectSlot) :
    (objectSlotOf s).state = stateOf s.state := rfl

@[simp] theorem objectSlotOf_generation (s : objects.ObjectSlot) :
    (objectSlotOf s).generation = word64 s.generation := rfl

@[simp] theorem objectSlotOf_record (s : objects.ObjectSlot) :
    (objectSlotOf s).record = QuotaRecord.zero := rfl

/-- The record of the code as its seven items, in the order of `QuotaItem`. -/
theorem recordOf_eq (r : objects.QuotaRecord) :
    recordOf r =
      ⟨⟨itemQuotaOf (r.items.val[0]'(by simp)), itemQuotaOf (r.items.val[1]'(by simp)),
        itemQuotaOf (r.items.val[2]'(by simp)), itemQuotaOf (r.items.val[3]'(by simp)),
        itemQuotaOf (r.items.val[4]'(by simp)), itemQuotaOf (r.items.val[5]'(by simp)),
        itemQuotaOf (r.items.val[6]'(by simp))⟩⟩ := by
  simp [recordOf, List.getD_eq_getElem?_getD]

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

@[step] theorem is_free_spec (s : objects.SlotState) :
    objects.is_free s ⦃ b => b = freeState (stateOf s) ⦄ := by
  unfold objects.is_free
  cases s <;> simp [stateOf, freeState]

@[step] theorem is_allocated_spec (s : objects.SlotState) :
    objects.is_allocated s ⦃ b => b = allocatedState (stateOf s) ⦄ := by
  unfold objects.is_allocated
  cases s <;> simp [stateOf, allocatedState]

/-! ## Reads of the table -/

@[step] theorem capacity_spec (c : objects.Capacities) (p : objects.Pool) :
    objects.table.capacity c p ⦃ n => n.val = (capsOf c).capacity (poolOf p) ⦄ := by
  unfold objects.table.capacity
  cases p <;> simp [poolOf, capsOf, capacityRecordOf, Capacities.capacity]

/-- `pool_of` finds the pool of a number by its distance from the first
number: `ObjectTable.poolOf?` of a table with that first number
(`tableOf_poolOf?`). -/
@[step] theorem pool_of_spec (first number : U64) :
    objects.table.pool_of first number ⦃ o =>
      o.map poolOf = poolNumbered (word64 first) (word64 number) ⦄ := by
  unfold objects.table.pool_of
  rw [poolNumbered_eq, word64_toNat, word64_toNat]
  by_cases h : number < first
  · have h' : number.val < first.val := h
    simp only [h, ↓reduceIte, h', spec_ok, Option.map_none]
  · have h' : ¬ number.val < first.val := h
    simp only [h, ↓reduceIte, h']
    step
    split
    all_goals rw [← i_post, spec_ok]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rename_i h0 h1 h2 h3 h4 h5
      generalize hv : i.val = v
      rcases v with _ | _ | _ | _ | _ | _ | v
      · exact absurd (UScalar.eq_of_val_eq (by rw [hv]; rfl)) h0
      · exact absurd (UScalar.eq_of_val_eq (by rw [hv]; rfl)) h1
      · exact absurd (UScalar.eq_of_val_eq (by rw [hv]; rfl)) h2
      · exact absurd (UScalar.eq_of_val_eq (by rw [hv]; rfl)) h3
      · exact absurd (UScalar.eq_of_val_eq (by rw [hv]; rfl)) h4
      · exact absurd (UScalar.eq_of_val_eq (by rw [hv]; rfl)) h5
      · rfl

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

/-- `ObjectTable::resolve`: the statement `ObjectTableResolve` without its
premise. -/
@[step] theorem resolve_spec (t : objects.ObjectTable) (r : objects.ObjectRef)
    (k : objects.ObjectKind) :
    objects.table.ObjectTable.resolve t r k ⦃ x =>
      Agrees (fun s S => slotOf s = S) errorOf x
        ((tableOf t).resolve (refOf r) (kindOf k)) ⦄ := by
  unfold objects.table.ObjectTable.resolve
  step*

/-- `ObjectTable::counts`: the statement `ObjectTableCounts` without its
premise. -/
@[step] theorem counts_spec (t : objects.ObjectTable) (p : objects.Pool) :
    objects.table.ObjectTable.counts t p ⦃ c =>
      countsOf c = (tableOf t).counts (poolOf p) ⦄ := by
  unfold objects.table.ObjectTable.counts
  step*
  subst c_post
  exact tableOf_counts_getElem t _ _ i_post _

/-! ## Write sets -/

/-- The keys that a buffer of the code stands for: its first `len` keys
(`writeSetRepr_keys`). -/
def keyList (ws : objects.WriteSet) : List Key := (ws.keys.val.take ws.len.val).map keyOf

theorem keyList_length (ws : objects.WriteSet) : (keyList ws).length = min ws.len.val 64 := by
  simp [keyList]

theorem keyList_getElem (ws : objects.WriteSet) (j : Nat) (h : j < (keyList ws).length)
    (h' : j < ws.keys.val.length) : (keyList ws)[j] = keyOf ws.keys.val[j] := by
  simp [keyList]

theorem keyList_getElem? (ws : objects.WriteSet) (j : Nat) :
    (keyList ws)[j]? = if j < ws.len.val then (ws.keys.val[j]?).map keyOf else none := by
  rw [keyList, List.getElem?_map, List.getElem?_take]
  split <;> rfl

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

/-- A place that `position` finds is below `len` and below $W$: the bound of
the read of the copy at that place. -/
theorem position_lt {ws : objects.WriteSet} {k : Key} {o : Option Usize} {a : Usize}
    (h : o.map (·.val) = (keyList ws).findIdx? (· == k)) (ho : o = some a) :
    a.val < ws.len.val ∧ a.val < 64 := by
  subst ho
  rw [Option.map_some] at h
  have := (List.findIdx?_eq_some_iff_getElem.1 h.symm).1
  rw [keyList_length] at this
  omega

/-- The bound of the read of the copy at a place that `position` finds, the
goal that `step*` leaves at `Array.index_usize buffer.copies at`. -/
theorem position_lt_copies {ws : objects.WriteSet} {k : Key} {o : Option Usize} {a : Usize}
    (h : o.map (·.val) = (keyList ws).findIdx? (· == k)) (ho : o = some a) :
    a.val < ws.copies.length := by
  have := (position_lt h ho).2
  simp only [Array.length, Array.property]
  scalar_tac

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

theorem writeSetRepr_unique {B' : WriteSet} (h : WriteSetRepr ws B) (h' : WriteSetRepr ws B') :
    B = B' := by
  cases B; cases B'; congr; exact h.2.trans h'.2.symm

/-- The copy of a key from its place among the keys (`position_spec`). -/
theorem writeSetRepr_find?_some (h : WriteSetRepr ws B) {k : Key} {j : Nat}
    (hj : (keyList ws).findIdx? (· == k) = some j) :
    j < ws.len.val ∧ B.find? k = (ws.copies.val[j]?).map copyOf := by
  rw [← writeSetRepr_keys h] at hj
  obtain ⟨hl, hk, hf⟩ := find?_of_findIdx? hj
  have hlen := writeSetRepr_length h
  refine ⟨by omega, ?_⟩
  rw [hf]
  have he := writeSetRepr_getElem? h j
  rw [List.getElem?_eq_getElem hl, entryAt] at he
  simp only [show j < ws.len.val by omega, ↓reduceIte] at he
  revert he
  cases ws.keys.val[j]? <;> cases ws.copies.val[j]? <;> simp_all

/-- A key that no key of the buffer equals has no copy (`position_spec`). -/
theorem writeSetRepr_find?_none (h : WriteSetRepr ws B) {k : Key}
    (hj : (keyList ws).findIdx? (· == k) = none) : B.find? k = none := by
  rw [← writeSetRepr_keys h] at hj
  exact find?_none_of_findIdx? hj

/-- A copy replaced at the place of its key stands for the update of the key,
the keys being distinct. -/
theorem writeSetRepr_set (h : WriteSetRepr ws B) (hn : B.keys.Nodup) {i : Usize} {k : Key}
    (hi : i.val < ws.len.val) (hk : (keyList ws)[i.val]? = some k) (c : objects.WriteCopy) :
    WriteSetRepr { ws with copies := ws.copies.set i c } (B.update k (copyOf c)) := by
  have hlen := writeSetRepr_length h
  have hl : i.val < B.entries.length := by omega
  have hk' : B.entries[i.val].1 = k := by
    rw [← writeSetRepr_keys h, WriteSet.keys, List.getElem?_map,
      List.getElem?_eq_getElem hl] at hk
    simpa using hk
  rw [update_eq_set hn hl hk']
  refine writeSetRepr_of_getElem? h.1 fun j => ?_
  rw [List.getElem?_set, writeSetRepr_getElem? h]
  simp only [entryAt, Array.set_val_eq]
  by_cases hij : i.val = j
  · subst hij
    rw [keyList_getElem?] at hk
    simp only [hi, ↓reduceIte, hl] at hk ⊢
    have h1 := h.1
    have hc : ws.copies.val.length = 64 := by simp
    simp only [W] at h1
    rw [List.getElem?_set_self (by omega)]
    revert hk
    cases ws.keys.val[i.val]? <;> simp_all
  · simp only [hij, ↓reduceIte, List.getElem?_set_ne hij]

/-- `writeSetRepr_set` at the place that `position` found for the key. -/
theorem writeSetRepr_set_of_findIdx? (h : WriteSetRepr ws B) (hn : B.keys.Nodup) {i : Usize}
    {k : Key} (hj : (keyList ws).findIdx? (· == k) = some i.val) (c : objects.WriteCopy) :
    WriteSetRepr { ws with copies := ws.copies.set i c } (B.update k (copyOf c)) := by
  obtain ⟨hl, hk, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hj
  have hi : i.val < ws.len.val := by rw [keyList_length] at hl; omega
  refine writeSetRepr_set h hn hi ?_ c
  rw [List.getElem?_eq_getElem hl]
  simpa using hk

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

/-- A buffer of no items stands for the empty buffer. -/
theorem writeSetRepr_empty (ws : objects.WriteSet) :
    WriteSetRepr { ws with len := 0#usize } WriteSet.empty := by
  simp [WriteSetRepr, WriteSet.empty, W]

/-- `WriteSet::discard`: the empty buffer, which `WriteSet.discard` of every
buffer is; the statement `WriteSetDiscard` without its premise. -/
@[step] theorem discard_spec (ws : objects.WriteSet) :
    objects.write_set.WriteSet.discard ws ⦃ ws' => WriteSetRepr ws' WriteSet.empty ⦄ := by
  unfold objects.write_set.WriteSet.discard
  exact spec_of_eq rfl (writeSetRepr_empty ws)

end Krepi.Proofs.Objects.Refinement
