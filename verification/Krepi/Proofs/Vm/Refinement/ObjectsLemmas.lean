module

public import Krepi.Statements.Vm.ObjectsRepresentation
public import Krepi.Proofs.Objects.Refinement.AccessSpecLemmas
public import Krepi.Proofs.Vm.Refinement.TryLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: the reads of the object table

The functions of the `objects` component that the target reaches and that read the object table or
a key; those of the buffer are in `BufferLemmas`, `RecordLemmas` and `WriteBackLemmas`. A function
that gives a slot or an item has an equation: its value is that of a definition on the values of the
code (`slotIn`, `copyIn`), which a lemma beside it relates to `Krepi.Spec.Objects`. `resolve_spec`
relates `ObjectTable::resolve` to its specification.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Vm Krepi.Spec.Objects Krepi.Statements
open Krepi.Statements.Vm.Objects Krepi.Proofs.Objects.Refinement
open Krepi.Proofs.Vm.Refinement.TryLemmas

namespace Krepi.Proofs.Vm.Refinement.ObjectsLemmas

/-- An error of the code as the error of the specification of the same name. -/
def objectErrorOf : objects.ObjectError → ObjectError
  | .InvalidConfiguration => .invalidConfiguration
  | .InsufficientMemory => .insufficientMemory
  | .WrongPool => .wrongPool
  | .StaleReference => .staleReference
  | .QuotaExceeded => .quotaExceeded
  | .PoolExhausted => .poolExhausted
  | .InvalidState => .invalidState
  | .WriteSetFull => .writeSetFull
  | .InjectedFault => .injectedFault

/-- A kind of the code as the kind of the specification of the same name. -/
def objectKindOf : objects.ObjectKind → Kind
  | .Process => .process
  | .Thread => .thread
  | .Endpoint => .endpoint
  | .Reply => .reply
  | .Notification => .notification
  | .VmRegion => .vmRegion
  | .DeviceDirectory => .deviceDirectory
  | .DeviceGrant => .deviceGrant

/-! ## General -/

/-- A read of a slice within a check of its length, by the item of the list. -/
theorem objects_slice_read {α β : Type} (s : Slice α) (i : Usize) (g : α → Result β)
    (z : Result β) :
    (if i < Slice.len s then (do let x ← Slice.index_usize s i; g x) else z) =
      (s.val[i.val]?).elim z g := by
  by_cases h : i < Slice.len s
  · have hl : i.val < s.val.length := by scalar_tac
    simp only [h, ↓reduceIte, eq_ok_of_spec (Slice.index_usize_spec s i hl), bind_ok,
      List.getElem?_eq_getElem hl, Option.elim_some]
  · have hl : s.val.length ≤ i.val := by scalar_tac
    simp only [h, ↓reduceIte, List.getElem?_eq_none hl, Option.elim_none]

theorem objects_elim_map {α β : Type} (o : Option α) (f : α → β) :
    o.elim (ok none) (fun x => ok (some (f x))) = ok (o.map f) := by
  cases o <;> rfl

/-! ## Enumerations and references -/

theorem refOf_pool_toNat (r : objects.ObjectRef) : (refOf r).pool.toNat = r.pool.val :=
  word64_toNat _

theorem refOf_slot_toNat (r : objects.ObjectRef) : (refOf r).slot.toNat = r.slot.val :=
  word32_toNat _

theorem refOf_generation (r : objects.ObjectRef) :
    (refOf r).generation = word64 r.generation := rfl

theorem pool_index_spec (p : objects.Pool) :
    objects.pool_index p ⦃ i => i.val = (poolOf p).offset ∧ i.val < 6 ⦄ := by
  unfold objects.pool_index
  cases p <;> simp [poolOf, Pool.offset]

theorem kind_pool_spec (k : objects.ObjectKind) :
    objects.kind_pool k ⦃ o => o.map poolOf = (objectKindOf k).pool? ⦄ := by
  unfold objects.kind_pool
  cases k <;> simp [poolOf, objectKindOf, Kind.pool?]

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

theorem is_free_eq (s : objects.SlotState) :
    objects.is_free s = ok (freeState (stateOf s)) := by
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
  refine eq_ok_of_spec ?_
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

/-! ## Resolution -/

/-- `resolve_in` is `ObjectTable.resolve` of the table of the view. -/
theorem resolve_in_spec (v : objects.table.TableView) (r : objects.ObjectRef)
    (k : objects.ObjectKind) :
    objects.table.resolve_in v r k ⦃ x =>
      Agrees (slotOf · = ·) objectErrorOf x
        ((tableOf (viewTable v)).resolve (refOf r) (objectKindOf k)) ⦄ := by
  obtain ⟨o, ho, hk⟩ := spec_iff.1 (kind_pool_spec k)
  unfold objects.table.resolve_in
  rw [ho, bind_ok]
  cases o with
  | none =>
    have hk' : (objectKindOf k).pool? = none := hk.symm
    simp only [spec_ok, ObjectTable.resolve, hk', agrees_err_error, objectErrorOf]
  | some p =>
    have hk' : (objectKindOf k).pool? = some (poolOf p) := hk.symm
    have hN : (tableOf (viewTable v)).numberNat (poolOf p) = v.first.val + (poolOf p).offset :=
      tableOf_numberNat _ _
    by_cases hn : v.first.val + (poolOf p).offset = r.pool.val
    · simp only [numbers_eq, hn, decide_true, ↓reduceIte, bind_ok, slot_in_eq,
        ObjectTable.resolve, hk', hN, refOf_pool_toNat, refOf_slot_toNat, ← slotIn_map, ne_eq,
        not_true_eq_false]
      cases slotIn (viewTable v) p r.slot.val with
      | none => simp only [Option.map_none, spec_ok, agrees_err_error, objectErrorOf]
      | some s =>
        simp only [Option.map_some, live_at_eq, bind_ok, refOf_generation]
        by_cases hl : (slotOf s).liveAt (word64 r.generation) = true <;>
          simp only [hl, Bool.false_eq_true, ↓reduceIte, spec_ok, agrees_err_error, agrees_ok_ok,
            objectErrorOf]
    · simp only [numbers_eq, hn, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok,
        ObjectTable.resolve, hk', hN, refOf_pool_toNat, ne_eq, not_false_eq_true, spec_ok,
        agrees_err_error, objectErrorOf]

/-- `ObjectTable::resolve`: the slot of `ObjectTable.resolve`, or its error. -/
@[step] theorem resolve_spec (t : objects.ObjectTable) (r : objects.ObjectRef)
    (k : objects.ObjectKind) :
    objects.table.ObjectTable.resolve t r k ⦃ x =>
      Agrees (slotOf · = ·) objectErrorOf x
        ((tableOf t).resolve (refOf r) (objectKindOf k)) ⦄ := by
  obtain ⟨v, hv, rfl⟩ := spec_iff.1 (view_spec t)
  unfold objects.table.ObjectTable.resolve
  rw [hv, bind_ok]
  exact resolve_in_spec v r k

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
    have hr := eq_ok_of_spec (Array.index_usize_spec v.counts i (by simp; omega))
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

end Krepi.Proofs.Vm.Refinement.ObjectsLemmas
