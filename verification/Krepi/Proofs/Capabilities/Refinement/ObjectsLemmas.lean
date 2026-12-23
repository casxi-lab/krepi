module

public import Krepi.Statements.Capabilities.Representation
public import Krepi.Proofs.Objects.Refinement.BasicLemmas
public import Krepi.Proofs.Objects.Refinement.AccessSpecLemmas
public import Krepi.Proofs.Objects.Refinement.QuotaRecordSpecLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.QuotaLemmas
import Krepi.Proofs.Objects.Refinement.BufferSpecLemmas

/-!
# Capabilities: refinement of the reads of the object table

The target `capabilities` reaches 44 functions of the `objects` component on
generated types of its own. This module proves those that read the object
table, a key, a copy or a quota record; the functions of the buffer are in
`BufferLemmas`, the release of an object in `ReleaseLemmas`.

A function that a caller composes has an equation: its value is that of a
definition on the values of the code (`slotIn`, `countIn`, `entryIn`,
`countsIn`, `copyIn`), and a lemma beside the definition relates it to
`Krepi.Spec.Objects` (`slotIn_map`, `countIn_elim`, `copyOf_copyIn`,
`entryIn_eq_storedEntry`). The values of the code matter here: the
representation of `Krepi.Statements.Capabilities.Objects` reads neither the
copy of a capability entry nor the count of capabilities of a slot.

`resolve_spec`, `charge_spec` and `credit_spec` relate an entry of the
component to its specification.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Capabilities Krepi.Spec.Objects Krepi.Statements
open Krepi.Statements.Capabilities (storedEntry storedCount)
open Krepi.Statements.Capabilities.Objects Krepi.Proofs.Objects.Refinement

namespace Krepi.Proofs.Capabilities.Refinement

/-! ## General -/

/-- The equation of a function from the triple that fixes its value. -/
theorem objects_eq_of_spec {α : Type} {f : Result α} {v : α} (h : f ⦃ r => r = v ⦄) :
    f = ok v := by
  obtain ⟨a, ha, rfl⟩ := spec_iff.1 h; exact ha

/-- A read of a slice within a check of its length, by the item of the list. -/
theorem objects_slice_read {α β : Type} (s : Slice α) (i : Usize) (g : α → Result β)
    (z : Result β) :
    (if i < Slice.len s then (do let x ← Slice.index_usize s i; g x) else z) =
      (s.val[i.val]?).elim z g := by
  by_cases h : i < Slice.len s
  · have hl : i.val < s.val.length := by scalar_tac
    simp only [h, ↓reduceIte, objects_eq_of_spec (Slice.index_usize_spec s i hl), bind_ok,
      List.getElem?_eq_getElem hl, Option.elim_some]
  · have hl : s.val.length ≤ i.val := by scalar_tac
    simp only [h, ↓reduceIte, List.getElem?_eq_none hl, Option.elim_none]

theorem objects_elim_map {α β : Type} (o : Option α) (f : α → β) :
    o.elim (ok none) (fun x => ok (some (f x))) = ok (o.map f) := by
  cases o <;> rfl

theorem write_set_capacity_eq : objects.WRITE_SET_CAPACITY = 64#usize := by
  unfold objects.WRITE_SET_CAPACITY; rfl

/-! ## Enumerations and references -/

theorem poolOf_inj {a b : objects.Pool} : poolOf a = poolOf b ↔ a = b := by
  cases a <;> cases b <;> simp [poolOf]

@[simp] theorem refOf_pool_toNat (r : objects.ObjectRef) : (refOf r).pool.toNat = r.pool.val :=
  word64_toNat _

@[simp] theorem refOf_slot_toNat (r : objects.ObjectRef) : (refOf r).slot.toNat = r.slot.val :=
  word32_toNat _

@[simp] theorem refOf_generation (r : objects.ObjectRef) :
    (refOf r).generation = word64 r.generation := rfl

theorem capacities_processes_eq (c : objects.Capacities) :
    objects.capacities.Capacities.processes c = ok c.processes := rfl

theorem capacities_capability_slots_eq (c : objects.Capacities) :
    objects.capacities.Capacities.capability_slots c = ok c.capability_slots := rfl

theorem pool_index_spec (p : objects.Pool) :
    objects.pool_index p ⦃ i => i.val = (poolOf p).offset ∧ i.val < 6 ⦄ := by
  unfold objects.pool_index
  cases p <;> simp [poolOf, Pool.offset]

theorem kind_pool_spec (k : objects.ObjectKind) :
    objects.kind_pool k ⦃ o => o.map poolOf = (kindOf k).pool? ⦄ := by
  unfold objects.kind_pool
  cases k <;> simp [poolOf, kindOf, Kind.pool?]

theorem same_pool_eq (a b : objects.Pool) :
    objects.same_pool a b = ok (decide (poolOf a = poolOf b)) := by
  obtain ⟨i, hi, hiv, -⟩ := spec_iff.1 (pool_index_spec a)
  obtain ⟨j, hj, hjv, -⟩ := spec_iff.1 (pool_index_spec b)
  unfold objects.same_pool
  simp only [hi, hj, bind_ok]
  congr 1
  rw [decide_eq_decide]
  exact ⟨fun h => offset_inj (by rw [← hiv, ← hjv, h]),
    fun h => UScalar.eq_of_val_eq (by rw [hiv, hjv, h])⟩

theorem slot_state_is_allocated_eq (s : objects.SlotState) :
    objects.is_allocated s = ok (allocatedState (stateOf s)) := by
  cases s <;> rfl

/-! ## The table of a view -/

/-- The table whose fields a view copies. -/
def viewTable (v : objects.table.TableView) : objects.ObjectTable :=
  ⟨v.capacities, v.first, v.processes, v.threads, v.endpoints, v.notifications,
    v.device_grants, v.capability_tables, v.directory, v.counts, v.kernel⟩

/-- `ObjectTable::view` copies every field of the table. -/
theorem view_spec (t : objects.ObjectTable) :
    objects.table.ObjectTable.view t ⦃ v => viewTable v = t ⦄ := by
  unfold objects.table.ObjectTable.view
  simp only [viewTable, spec_ok]

theorem entries_eq (t : objects.ObjectTable) :
    objects.table.ObjectTable.entries t = ok t.capability_tables := rfl

theorem tableOf_capacity (t : objects.ObjectTable) (P : Pool) :
    (tableOf t).capacity P = (capsOf t.capacities).capacity P := rfl

theorem tableOf_numberNat (t : objects.ObjectTable) (P : Pool) :
    (tableOf t).numberNat P = t.first.val + P.offset := by
  rw [ObjectTable.numberNat, show (tableOf t).first = word64 t.first from rfl, word64_toNat]

theorem capacity_spec (c : objects.Capacities) (p : objects.Pool) :
    objects.table.capacity c p ⦃ n => n.val = (capsOf c).capacity (poolOf p) ⦄ := by
  unfold objects.table.capacity
  cases p <;> simp [poolOf, capsOf, capacityRecordOf, Capacities.capacity]

/-- The number of a pool, the first number plus its offset without overflow,
compared with a number. -/
theorem numbers_eq (first : U64) (p : objects.Pool) (number : U64) :
    objects.table.numbers first p number =
      ok (decide (first.val + (poolOf p).offset = number.val)) := by
  refine objects_eq_of_spec ?_
  have hp := pool_index_spec p
  unfold objects.table.numbers
  step*

/-! ## Slots -/

/-- A slot of the process pool as a slot, without its count. -/
def processCopyOf (s : objects.ProcessSlot) : objects.Slot := ⟨s.state, s.generation, s.record⟩

/-- A slot of another pool as a slot with the record of no usage, without its
count. -/
def objectCopyOf (s : objects.ObjectSlot) : objects.Slot :=
  ⟨s.state, s.generation, objects.NO_USAGE⟩

/-- Slot `i` of pool `p` of a table: none beyond the capacity and beyond the
slice. The device directory has one slot. -/
def slotIn (t : objects.ObjectTable) (p : objects.Pool) (i : Nat) : Option objects.Slot :=
  if i < (capsOf t.capacities).capacity (poolOf p) then
    match p with
    | .Process => (t.processes.val[i]?).map processCopyOf
    | .Thread => (t.threads.val[i]?).map objectCopyOf
    | .Endpoint => (t.endpoints.val[i]?).map objectCopyOf
    | .Notification => (t.notifications.val[i]?).map objectCopyOf
    | .DeviceDirectory => some (objectCopyOf t.directory)
    | .DeviceGrant => (t.device_grants.val[i]?).map objectCopyOf
  else none

/-- The record of no usage of the code is the record of 0. -/
theorem recordOf_no_usage : recordOf objects.NO_USAGE = QuotaRecord.zero := by
  unfold objects.NO_USAGE objects.NO_ITEM_USAGE
  rfl

theorem slotOf_objectCopyOf (s : objects.ObjectSlot) :
    slotOf (objectCopyOf s) = objectSlotOf s := by
  simp only [slotOf, objectCopyOf, objectSlotOf, recordOf_no_usage]

/-- `slotIn` is `ObjectTable.slot?`. -/
theorem slotIn_map (t : objects.ObjectTable) (p : objects.Pool) (i : Nat) :
    (slotIn t p i).map slotOf = (tableOf t).slot? (poolOf p) i := by
  have hf : slotOf ∘ objectCopyOf = objectSlotOf := funext slotOf_objectCopyOf
  have hg : slotOf ∘ processCopyOf = processSlotOf := rfl
  simp only [slotIn, ObjectTable.slot?, tableOf_capacity]
  by_cases h : i < (capsOf t.capacities).capacity (poolOf p)
  · simp only [h, ↓reduceIte]
    cases p
    case DeviceDirectory =>
      have h0 : i = 0 := by simp only [poolOf, Capacities.capacity] at h; omega
      rw [h0, Option.map_some, slotOf_objectCopyOf]; rfl
    all_goals
      simp only [Option.map_map, hf, hg]
      exact (List.getElem?_map ..).symm
  · simp only [h, ↓reduceIte, Option.map_none]

theorem object_copy_eq (s : objects.ObjectSlot) :
    objects.table.object_copy s = ok (objectCopyOf s) := rfl

theorem object_slot_eq (slots : Slice objects.ObjectSlot) (i : Usize) :
    objects.table.object_slot slots i = ok ((slots.val[i.val]?).map objectCopyOf) := by
  unfold objects.table.object_slot
  simp only [object_copy_eq, bind_ok]
  rw [objects_slice_read, objects_elim_map]

theorem process_slot_eq (slots : Slice objects.ProcessSlot) (i : Usize) :
    objects.table.process_slot slots i = ok ((slots.val[i.val]?).map processCopyOf) := by
  unfold objects.table.process_slot
  dsimp only
  rw [objects_slice_read]
  exact objects_elim_map _ processCopyOf

theorem slot_in_eq (v : objects.table.TableView) (p : objects.Pool) (i : U32) :
    objects.table.slot_in v p i = ok (slotIn (viewTable v) p i.val) := by
  obtain ⟨n, hn, hv⟩ := spec_iff.1 (capacity_spec v.capacities p)
  unfold objects.table.slot_in
  rw [hn, bind_ok]
  by_cases h : i ≥ n
  · have h' : ¬ i.val < (capsOf v.capacities).capacity (poolOf p) := by rw [← hv]; scalar_tac
    simp only [h, ↓reduceIte, slotIn, viewTable, h']
  · have h' : i.val < (capsOf v.capacities).capacity (poolOf p) := by rw [← hv]; scalar_tac
    simp only [h, ↓reduceIte, slotIn, viewTable, h', lift, bind_ok]
    cases p <;>
      simp only [process_slot_eq, object_slot_eq, object_copy_eq, u32_cast_usize_val, bind_ok]

theorem live_at_eq (s : objects.Slot) (g : U64) :
    objects.table.live_at s g = ok ((slotOf s).liveAt (word64 g)) := by
  unfold objects.table.live_at
  rw [slot_state_is_allocated_eq, bind_ok, liveAt_eq]
  simp only [slotOf]
  cases allocatedState (stateOf s.state)
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and]
    congr 1
    rw [Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq]
    exact word64_inj.symm

/-! ## The counts of capabilities -/

/-- The count of capabilities of slot `i` of pool `p`, none where the pool has
no slot. -/
def countIn (t : objects.ObjectTable) (p : objects.Pool) (i : Nat) : Option U64 :=
  match p with
  | .Process => (t.processes.val[i]?).map (·.capabilities)
  | .Thread => (t.threads.val[i]?).map (·.capabilities)
  | .Endpoint => (t.endpoints.val[i]?).map (·.capabilities)
  | .Notification => (t.notifications.val[i]?).map (·.capabilities)
  | .DeviceDirectory => if i = 0 then some t.directory.capabilities else none
  | .DeviceGrant => (t.device_grants.val[i]?).map (·.capabilities)

/-- `countIn` is `storedCount`, which reads 0 for none. -/
theorem countIn_elim (t : objects.ObjectTable) (p : objects.Pool) (i : Nat) :
    (countIn t p i).elim 0 (·.val) = storedCount t (poolOf p) i := by
  cases p <;> simp only [countIn, storedCount, poolOf]
  case DeviceDirectory => split <;> rfl
  all_goals exact Option.elim_map ..

theorem object_count_eq (slots : Slice objects.ObjectSlot) (i : Usize) :
    objects.table.object_count slots i = ok ((slots.val[i.val]?).map (·.capabilities)) := by
  unfold objects.table.object_count
  dsimp only
  rw [objects_slice_read]
  exact objects_elim_map _ _

theorem count_in_eq (v : objects.table.TableView) (p : objects.Pool) (i : U32) :
    objects.table.count_in v p i = ok (countIn (viewTable v) p i.val) := by
  unfold objects.table.count_in
  simp only [lift, bind_ok]
  cases p <;> simp only [countIn, viewTable, object_count_eq, u32_cast_usize_val]
  · rw [objects_slice_read, u32_cast_usize_val]
    exact objects_elim_map _ _
  · by_cases h : i.val = 0
    · have h' : UScalar.cast .Usize i = 0#usize :=
        UScalar.eq_of_val_eq (by rw [u32_cast_usize_val, h]; rfl)
      simp only [h, h', ↓reduceIte]
    · have h' : UScalar.cast .Usize i ≠ 0#usize := fun e =>
        h (by rw [← u32_cast_usize_val, e]; rfl)
      simp only [h, h', ↓reduceIte]

theorem capability_count_eq (t : objects.ObjectTable) (p : objects.Pool) (i : U32) :
    objects.table.ObjectTable.capability_count t p i = ok (countIn t p i.val) := by
  obtain ⟨v, hv, rfl⟩ := spec_iff.1 (view_spec t)
  unfold objects.table.ObjectTable.capability_count
  rw [hv, bind_ok, count_in_eq]

/-- `ObjectTable::capability_count`: the count of the slot, none where the
pool has no slot, which reads as 0. -/
@[step] theorem capability_count_spec (t : objects.ObjectTable) (p : objects.Pool) (i : U32) :
    objects.table.ObjectTable.capability_count t p i ⦃ o =>
      o = countIn t p i.val ∧ o.elim 0 (·.val) = storedCount t (poolOf p) i.val ⦄ :=
  spec_of_eq (capability_count_eq t p i) ⟨rfl, countIn_elim t p i.val⟩

/-! ## Resolution -/

/-- `resolve_in` is `ObjectTable.resolve` of the table of the view. -/
theorem resolve_in_spec (v : objects.table.TableView) (r : objects.ObjectRef)
    (k : objects.ObjectKind) :
    objects.table.resolve_in v r k ⦃ x =>
      Agrees (slotOf · = ·) errorOf x ((tableOf (viewTable v)).resolve (refOf r) (kindOf k)) ⦄ := by
  obtain ⟨o, ho, hk⟩ := spec_iff.1 (kind_pool_spec k)
  unfold objects.table.resolve_in
  rw [ho, bind_ok]
  cases o with
  | none =>
    have hk' : (kindOf k).pool? = none := hk.symm
    simp only [spec_ok, ObjectTable.resolve, hk', agrees_err_error, errorOf]
  | some p =>
    have hk' : (kindOf k).pool? = some (poolOf p) := hk.symm
    have hN : (tableOf (viewTable v)).numberNat (poolOf p) = v.first.val + (poolOf p).offset :=
      tableOf_numberNat _ _
    by_cases hn : v.first.val + (poolOf p).offset = r.pool.val
    · simp only [numbers_eq, hn, decide_true, ↓reduceIte, bind_ok, slot_in_eq,
        ObjectTable.resolve, hk', hN, refOf_pool_toNat, refOf_slot_toNat, ← slotIn_map, ne_eq,
        not_true_eq_false]
      cases slotIn (viewTable v) p r.slot.val with
      | none => simp only [Option.map_none, spec_ok, agrees_err_error, errorOf]
      | some s =>
        simp only [Option.map_some, live_at_eq, bind_ok, refOf_generation]
        by_cases hl : (slotOf s).liveAt (word64 r.generation) = true <;>
          simp only [hl, Bool.false_eq_true, ↓reduceIte, spec_ok, agrees_err_error, agrees_ok_ok,
            errorOf]
    · simp only [numbers_eq, hn, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok,
        ObjectTable.resolve, hk', hN, refOf_pool_toNat, ne_eq, not_false_eq_true, spec_ok,
        agrees_err_error, errorOf]

/-- `ObjectTable::resolve`: the slot of `ObjectTable.resolve`, or its error. -/
@[step] theorem resolve_spec (t : objects.ObjectTable) (r : objects.ObjectRef)
    (k : objects.ObjectKind) :
    objects.table.ObjectTable.resolve t r k ⦃ x =>
      Agrees (slotOf · = ·) errorOf x ((tableOf t).resolve (refOf r) (kindOf k)) ⦄ := by
  obtain ⟨v, hv, rfl⟩ := spec_iff.1 (view_spec t)
  unfold objects.table.ObjectTable.resolve
  rw [hv, bind_ok]
  exact resolve_in_spec v r k

/-! ## Copies -/

/-- The slot that a copy holds. -/
def slotOfCopy : objects.WriteCopy → Option objects.Slot
  | .Slot s => some s
  | _ => none

/-- The counts that a copy holds. -/
def countsOfCopy : objects.WriteCopy → Option objects.Counts
  | .Counts c => some c
  | _ => none

/-- The capability entry that a copy holds. -/
def entryOfCopy : objects.WriteCopy → Option objects.CapabilityEntry
  | .Entry x => some x
  | _ => none

/-- The quota record that a copy holds, that of a slot or a record alone. -/
def recordOfCopy : objects.WriteCopy → Option objects.QuotaRecord
  | .Slot s => some s.record
  | .Record r => some r
  | _ => none

/-- A copy with its quota record replaced: a slot keeps its state and its
generation. None for a copy without a record. -/
def copyWithRecord (r : objects.QuotaRecord) : objects.WriteCopy → Option objects.WriteCopy
  | .Slot s => some (.Slot ⟨s.state, s.generation, r⟩)
  | .Record _ => some (.Record r)
  | _ => none

theorem slot_copy_eq (c : objects.WriteCopy) : objects.table.slot_copy c = ok (slotOfCopy c) := by
  cases c <;> rfl

theorem counts_copy_eq (c : objects.WriteCopy) :
    objects.table.counts_copy c = ok (countsOfCopy c) := by
  cases c <;> rfl

theorem entry_copy_eq (c : objects.WriteCopy) :
    objects.write_set.entry_copy c = ok (entryOfCopy c) := by
  cases c <;> rfl

theorem record_copy_eq (c : objects.WriteCopy) :
    objects.write_set.record_copy c = ok (recordOfCopy c) := by
  cases c <;> rfl

theorem with_record_eq (c : objects.WriteCopy) (r : objects.QuotaRecord) :
    objects.write_set.with_record c r = ok (copyWithRecord r c) := by
  cases c <;> rfl

theorem slotOfCopy_eq_some {c : objects.WriteCopy} {s : objects.Slot} :
    slotOfCopy c = some s ↔ c = .Slot s := by
  cases c <;> simp [slotOfCopy]

theorem countsOfCopy_eq_some {c : objects.WriteCopy} {n : objects.Counts} :
    countsOfCopy c = some n ↔ c = .Counts n := by
  cases c <;> simp [countsOfCopy]

theorem entryOfCopy_eq_some {c : objects.WriteCopy} {x : objects.CapabilityEntry} :
    entryOfCopy c = some x ↔ c = .Entry x := by
  cases c <;> simp [entryOfCopy]

/-! ## The item of a key -/

/-- The counts of a pool in a table. -/
def countsIn (t : objects.ObjectTable) (p : objects.Pool) : objects.Counts :=
  t.counts.val[(poolOf p).offset]'(by have := offset_lt (poolOf p); simp; omega)

/-- The words of entry `i` of the capability table of process slot `p`: none
beyond the process slots, the slots of a table and the storage. -/
def entryIn (t : objects.ObjectTable) (p i : Nat) : Option objects.CapabilityEntry :=
  if p < t.capacities.processes.val ∧ i < t.capacities.capability_slots.val then
    t.capability_tables.val[p * t.capacities.capability_slots.val + i]?
  else none

/-- The copy of the item of a key in a table, which a staging adds: none for a
slot beyond its pool, for an entry beyond the tables and for the number of
another component. -/
def copyIn (t : objects.ObjectTable) : objects.WriteKey → objects.WriteCopy
  | .Slot p i => (slotIn t p i.val).elim .None .Slot
  | .Counts p => .Counts (countsIn t p)
  | .Kernel => .Record t.kernel
  | .Other _ => .None
  | .Entry p i => (entryIn t p.val i.val).elim .None .Entry

theorem countsOf_countsIn (t : objects.ObjectTable) (p : objects.Pool) :
    countsOf (countsIn t p) = (tableOf t).counts (poolOf p) := by
  cases p <;>
    simp [countsIn, tableOf, ObjectTable.counts, PerPool.get, poolOf, Pool.offset,
      List.getD_eq_getElem?_getD]

/-- The storage holds a table for each process slot, so no entry lies beyond
them. -/
theorem entryIn_eq_storedEntry {t : objects.ObjectTable}
    (h : t.capability_tables.val.length =
      t.capacities.processes.val * t.capacities.capability_slots.val) (p i : Nat) :
    entryIn t p i = storedEntry t p i := by
  simp only [entryIn, storedEntry]
  by_cases hi : i < t.capacities.capability_slots.val
  · by_cases hp : p < t.capacities.processes.val
    · simp only [hp, hi, and_self, ↓reduceIte]
    · have := Nat.mul_le_mul_right t.capacities.capability_slots.val (Nat.not_lt.1 hp)
      simp only [hp, hi, false_and, ↓reduceIte]
      rw [List.getElem?_eq_none (by omega)]
  · simp only [hi, and_false, ↓reduceIte]

/-- `copyIn` is `ObjectTable.item`, as far as the representation reads it. -/
theorem copyOf_copyIn (t : objects.ObjectTable) (k : objects.WriteKey) :
    copyOf (copyIn t k) = (tableOf t).item (keyOf k) := by
  cases k with
  | Slot p i =>
    simp only [copyIn, keyOf, ObjectTable.item, ← slotIn_map]
    cases slotIn t p i.val <;> rfl
  | Counts p => simp only [copyIn, keyOf, ObjectTable.item, copyOf, countsOf_countsIn]
  | Kernel => rfl
  | Other n => rfl
  | Entry p i =>
    simp only [copyIn, keyOf, ObjectTable.item]
    cases entryIn t p.val i.val <;> rfl

theorem item_eq (v : objects.table.TableView) (k : objects.WriteKey) (hU : Usize64) :
    objects.table.item v k = ok (copyIn (viewTable v) k) := by
  unfold objects.table.item
  cases k with
  | Slot p i =>
    simp only [slot_in_eq, bind_ok, copyIn]
    cases slotIn (viewTable v) p i.val <;> rfl
  | Counts p =>
    obtain ⟨i, hi, hv, hl⟩ := spec_iff.1 (pool_index_spec p)
    have hr := objects_eq_of_spec (Array.index_usize_spec v.counts i (by simp; omega))
    simp only [hi, hr, bind_ok, copyIn, countsIn, viewTable, hv]
  | Kernel => rfl
  | Other n => rfl
  | Entry p i =>
    dsimp only
    by_cases hp : p < v.capacities.processes
    · by_cases hi : i < v.capacities.capability_slots
      · have hb := usize_entry_le hU (u32_lt p) (u32_lt v.capacities.capability_slots) (u32_lt i)
        obtain ⟨m, hm, hmv⟩ := spec_iff.1 (Usize.mul_spec (x := UScalar.cast .Usize p)
          (y := UScalar.cast .Usize v.capacities.capability_slots)
          (by simp only [u32_cast_usize_val]; omega))
        simp only [u32_cast_usize_val] at hmv
        obtain ⟨x, hx, hxv⟩ := spec_iff.1 (Usize.add_spec (x := m) (y := UScalar.cast .Usize i)
          (by simp only [u32_cast_usize_val]; omega))
        simp only [u32_cast_usize_val] at hxv
        have hc : p.val < v.capacities.processes.val ∧ i.val < v.capacities.capability_slots.val :=
          ⟨hp, hi⟩
        simp only [hp, hi, ↓reduceIte, lift, bind_ok, hm, hx, copyIn, entryIn, viewTable, hc,
          and_self]
        rw [objects_slice_read, hxv, hmv]
        cases v.capability_tables.val[p.val * v.capacities.capability_slots.val + i.val]? <;> rfl
      · have hc : ¬ (p.val < v.capacities.processes.val ∧
            i.val < v.capacities.capability_slots.val) := fun h => hi h.2
        simp only [hp, hi, ↓reduceIte, copyIn, entryIn, viewTable, hc, Option.elim_none]
    · have hc : ¬ (p.val < v.capacities.processes.val ∧
          i.val < v.capacities.capability_slots.val) := fun h => hp h.1
      simp only [hp, ↓reduceIte, copyIn, entryIn, viewTable, hc, Option.elim_none]

/-! ## Keys -/

theorem keyOf_entry_inj {p i q j : U32} (h : 2 ^ 64 + p.val * 2 ^ 32 + i.val =
    2 ^ 64 + q.val * 2 ^ 32 + j.val) : p = q ∧ i = j := by
  have := u32_lt i
  have := u32_lt j
  exact ⟨UScalar.eq_of_val_eq (by omega), UScalar.eq_of_val_eq (by omega)⟩

/-- Two keys of the code are equal when they are the same item. -/
theorem keyOf_inj {a b : objects.WriteKey} : keyOf a = keyOf b ↔ a = b := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  cases a <;> cases b <;>
    simp only [keyOf, Key.slot.injEq, Key.counts.injEq, Key.other.injEq, reduceCtorEq,
      poolOf_inj] at h
  · rw [h.1, UScalar.eq_of_val_eq h.2]
  · rw [h]
  · rfl
  · rw [UScalar.eq_of_val_eq h]
  · rename_i n p i
    have := u64_lt n
    omega
  · rename_i p i n
    have := u64_lt n
    omega
  · obtain ⟨h1, h2⟩ := keyOf_entry_inj h
    rw [h1, h2]

theorem same_key_eq (a b : objects.WriteKey) :
    objects.write_set.same_key a b = ok (keyOf a == keyOf b) := by
  rw [show (keyOf a == keyOf b) = decide (keyOf a = keyOf b) from rfl]
  unfold objects.write_set.same_key
  cases a <;> cases b <;>
    simp only [same_pool_eq, bind_ok, keyOf, Key.slot.injEq, Key.counts.injEq, Key.other.injEq,
      reduceCtorEq, decide_false, decide_true]
  case Slot.Slot p i q j =>
    by_cases h : poolOf p = poolOf q
    · simp only [h, decide_true, ↓reduceIte, true_and, UScalar.eq_equiv]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, false_and]
  case Other.Other m n => simp only [UScalar.eq_equiv]
  case Other.Entry n p i =>
    have := u64_lt n
    rw [decide_eq_false (by omega)]
  case Entry.Other p i n =>
    have := u64_lt n
    rw [decide_eq_false (by omega)]
  case Entry.Entry p i q j =>
    have := u32_lt i
    have := u32_lt j
    by_cases h : p = q
    · subst h
      simp only [↓reduceIte, UScalar.eq_equiv]
      congr 1
      rw [decide_eq_decide]; omega
    · have h' : p.val ≠ q.val := fun e => h (UScalar.eq_of_val_eq e)
      simp only [h, ↓reduceIte]
      rw [decide_eq_false (by omega)]

/-! ## Quota records -/

/-- A quota item of the code as the item of the specification of the same
name. -/
def quotaItemOf : objects.QuotaItem → Item
  | .ChildProcesses => .childProcesses
  | .Endpoints => .endpoints
  | .Notifications => .notifications
  | .CapabilitySlots => .capabilitySlots
  | .CommittedPages => .committedPages
  | .LoadedPages => .loadedPages
  | .PageTables => .pageTables

/-- A class of the code as the class of the specification of the same name. -/
def allocClassOf : objects.AllocClass → AllocClass
  | .Ordinary => .ordinary
  | .Control => .control

theorem objects_word64_add {x y z : U64} (h : z.val = x.val + y.val) :
    word64 z = word64 x + word64 y := by
  rw [word64_eq_iff, UInt64.toNat_add, word64_toNat, word64_toNat, ← h,
    Nat.mod_eq_of_lt (u64_lt z)]

theorem objects_word64_sub {x y z : U64} (h : z.val = x.val - y.val) (hle : y.val ≤ x.val) :
    word64 z = word64 x - word64 y := by
  have hle' : word64 y ≤ word64 x := by
    rw [UInt64.le_iff_toNat_le, word64_toNat, word64_toNat]; exact hle
  rw [word64_eq_iff, UInt64.toNat_sub_of_le _ _ hle', word64_toNat, word64_toNat, h]

/-- The item quota of an item is the entry of its place in the record. -/
theorem objects_get_item {r : objects.QuotaRecord} {k : Nat} {j : Item} {q : objects.ItemQuota}
    {h : k < r.items.val.length} (hk : k = itemPlace j) (hq : q = r.items.val[k]'h) :
    (recordOf r).get j = itemQuotaOf q := by
  subst hq
  rw [show recordOf r = listRecord (r.items.val.map itemQuotaOf) from rfl, listRecord_get, ← hk,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  rfl

/-- A write of the entry of the place of an item is the write of the item. -/
theorem objects_set_item {r : objects.QuotaRecord} {i : Usize} {j : Item}
    (hi : i.val = itemPlace j) (q : objects.ItemQuota) :
    recordOf ⟨r.items.set i q⟩ = (recordOf r).set j (itemQuotaOf q) := by
  rw [show recordOf ⟨r.items.set i q⟩ = listRecord ((r.items.set i q).val.map itemQuotaOf) from rfl,
    show recordOf r = listRecord (r.items.val.map itemQuotaOf) from rfl, Array.set_val_eq,
    List.map_set, hi, listRecord_set _ _ (by simp [itemPlace_lt])]

/-- `item_index`: the place of the item in the order of the item table. -/
@[step] theorem item_index_spec (item : objects.QuotaItem) :
    objects.item_index item ⦃ i => i.val = itemPlace (quotaItemOf item) ∧ i.val < 7 ⦄ := by
  unfold objects.item_index objects.ITEM_CHILD_PROCESSES objects.ITEM_ENDPOINTS
    objects.ITEM_NOTIFICATIONS objects.ITEM_CAPABILITY_SLOTS objects.ITEM_COMMITTED_PAGES
    objects.ITEM_LOADED_PAGES objects.ITEM_PAGE_TABLES
  cases item <;> simp [quotaItemOf, itemPlace]

/-- `within`: the ordinary usage plus `n` is at most the limit, compared as
the room that the limit leaves. -/
@[step] theorem within_spec (q : objects.ItemQuota) (n : U64) :
    objects.quota.within q n ⦃ b => b = decide (q.ordinary.val + n.val ≤ q.limit.val) ⦄ := by
  unfold objects.quota.within
  step*

/-- `QuotaRecord::charge` is `QuotaRecord.charge`. -/
@[step] theorem charge_spec (record : objects.QuotaRecord) (item : objects.QuotaItem)
    (n : U64) (cls : objects.AllocClass) :
    objects.quota.QuotaRecord.charge record item n cls ⦃ r record' =>
      Writes (recordOf · = ·) (fun _ _ => True) (errorOf · = ·) record r record'
        (((recordOf record).charge (quotaItemOf item) (word64 n) (allocClassOf cls)).map
          (·, ())) ⦄ := by
  unfold objects.quota.QuotaRecord.charge
  cases cls
  · step*
    all_goals
      have hq : (recordOf record).get (quotaItemOf item) = itemQuotaOf quota :=
        objects_get_item index_post quota_post
    · have hc : quota.ordinary.val + n.val ≤ quota.limit.val := by
        have hb := ‹b = true›
        rw [b_post, decide_eq_true_iff] at hb
        exact hb
      subst a_post
      simp only [allocClassOf, quota_charge_ordinary_eq, hq, itemQuotaOf, word64_toNat, hc,
        ↓reduceIte, Except.map, writes_ok_ok, true_and]
      rw [objects_set_item index_post]
      simp only [itemQuotaOf, objects_word64_add i_post]
    · have hc : ¬ quota.ordinary.val + n.val ≤ quota.limit.val := by
        have hb := ‹¬b = true›
        rw [b_post, decide_eq_true_iff] at hb
        exact hb
      simp only [allocClassOf, quota_charge_ordinary_eq, hq, itemQuotaOf, word64_toNat, hc,
        ↓reduceIte, Except.map, writes_err_error, errorOf, and_self]
  · step*
    all_goals
      have hq : (recordOf record).get (quotaItemOf item) = itemQuotaOf quota :=
        objects_get_item index_post quota_post
    · simp only [‹o = none›, U64.max_eq] at o_post
      have hc : ¬ quota.control.val + n.val < 2 ^ 64 := by omega
      simp only [allocClassOf, QuotaRecord.charge, hq, itemQuotaOf, word64_toNat, hc, ↓reduceIte,
        Except.map, writes_err_error, errorOf, and_self]
    · simp only [‹o = some control›, U64.max_eq] at o_post
      have hc : quota.control.val + n.val < 2 ^ 64 := by omega
      subst a_post
      simp only [allocClassOf, QuotaRecord.charge, hq, itemQuotaOf, word64_toNat, hc, ↓reduceIte,
        Except.map, writes_ok_ok, true_and]
      rw [objects_set_item index_post]
      simp only [itemQuotaOf, objects_word64_add o_post.2.1]

/-- `QuotaRecord::credit` is `QuotaRecord.credit`. -/
@[step] theorem credit_spec (record : objects.QuotaRecord) (item : objects.QuotaItem)
    (n : U64) (cls : objects.AllocClass) :
    objects.quota.QuotaRecord.credit record item n cls ⦃ r record' =>
      Writes (recordOf · = ·) (fun _ _ => True) (errorOf · = ·) record r record'
        (((recordOf record).credit (quotaItemOf item) (word64 n) (allocClassOf cls)).map
          (·, ())) ⦄ := by
  unfold objects.quota.QuotaRecord.credit
  cases cls
  · step*
    all_goals
      have hq : (recordOf record).get (quotaItemOf item) = itemQuotaOf quota :=
        objects_get_item index_post quota_post
    · have hc : n.val ≤ quota.ordinary.val := i_post1
      subst a_post
      simp only [allocClassOf, QuotaRecord.credit, hq, itemQuotaOf, word64_toNat, hc, ↓reduceIte,
        Except.map, writes_ok_ok, true_and]
      rw [objects_set_item index_post]
      simp only [itemQuotaOf, objects_word64_sub i_post hc]
    · have hc : ¬ n.val ≤ quota.ordinary.val := ‹¬n ≤ quota.ordinary›
      simp only [allocClassOf, QuotaRecord.credit, hq, itemQuotaOf, word64_toNat, hc, ↓reduceIte,
        Except.map, writes_err_error, errorOf, and_self]
  · step*
    all_goals
      have hq : (recordOf record).get (quotaItemOf item) = itemQuotaOf quota :=
        objects_get_item index_post quota_post
    · have hc : n.val ≤ quota.control.val := i_post1
      subst a_post
      simp only [allocClassOf, QuotaRecord.credit, hq, itemQuotaOf, word64_toNat, hc, ↓reduceIte,
        Except.map, writes_ok_ok, true_and]
      rw [objects_set_item index_post]
      simp only [itemQuotaOf, objects_word64_sub i_post hc]
    · have hc : ¬ n.val ≤ quota.control.val := ‹¬n ≤ quota.control›
      simp only [allocClassOf, QuotaRecord.credit, hq, itemQuotaOf, word64_toNat, hc, ↓reduceIte,
        Except.map, writes_err_error, errorOf, and_self]

/-- `unused`: the item has no usage, ordinary or control. -/
@[step] theorem unused_spec (q : objects.ItemQuota) :
    objects.table.unused q ⦃ b => b = ((itemQuotaOf q).used == 0) ⦄ := by
  have h0 : ∀ x : U64, x = 0#u64 ↔ x.val = 0 := fun x =>
    ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq (by rw [h]; rfl)⟩
  unfold objects.table.unused
  simp only [h0, ItemQuota.used, itemQuotaOf, word64_toNat]
  by_cases h : q.ordinary.val = 0
  · simp only [h, ↓reduceIte, Nat.zero_add, spec_ok]; rfl
  · simp only [h, ↓reduceIte, spec_ok]
    rw [eq_comm, beq_eq_false_iff_ne]; omega

/-- `only_tables`: no usage of an item other than the page-table pages. -/
@[step] theorem only_tables_spec (r : objects.QuotaRecord) :
    objects.table.only_tables r ⦃ b => b = (recordOf r).onlyTables ⦄ := by
  have hr : recordOf r =
      ⟨⟨itemQuotaOf (r.items.val[0]'(by simp)), itemQuotaOf (r.items.val[1]'(by simp)),
        itemQuotaOf (r.items.val[2]'(by simp)), itemQuotaOf (r.items.val[3]'(by simp)),
        itemQuotaOf (r.items.val[4]'(by simp)), itemQuotaOf (r.items.val[5]'(by simp)),
        itemQuotaOf (r.items.val[6]'(by simp))⟩⟩ := by
    simp [recordOf, List.getD_eq_getElem?_getD]
  unfold objects.table.only_tables objects.ITEM_CHILD_PROCESSES objects.ITEM_ENDPOINTS
    objects.ITEM_NOTIFICATIONS objects.ITEM_CAPABILITY_SLOTS objects.ITEM_COMMITTED_PAGES
    objects.ITEM_LOADED_PAGES
  rw [buffer_onlyTables_eq, hr]
  simp only [QuotaRecord.get, PerItem.get]
  step*

/-- `less_one`: one less, and 0 for 0. -/
@[step] theorem less_one_spec (n : U64) :
    objects.table.less_one n ⦃ m => m.val = n.val - 1 ⦄ := by
  unfold objects.table.less_one
  step*

end Krepi.Proofs.Capabilities.Refinement
