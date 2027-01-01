module

public import Krepi.Proofs.Vm.Refinement.BufferLemmas
public import Krepi.Proofs.Objects.Refinement.CommitSpecLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.WriteSetLemmas

/-!
# VM: the write-back of one item into the object table

The functions of the `objects` component that write a slot or an item of a buffer into the table.
`writeSlot` is the table with one slot written and `storeItem` that with one item written back, for
every key and every copy: `set_slot_eq` and `store_spec` say that they are the tables of the code.
The lemmas on `storeItem` give what the representation reads of it (`tableOf_storeItem`), the counts
of capabilities (`capsFrame_storeItem`) and the capability tables (`entries_storeItem`).
`count_spec` gives the audit counters after the write-back of a slot.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Vm Krepi.Spec.Objects Krepi.Statements
open Krepi.Statements.Vm.Objects Krepi.Proofs.Objects Krepi.Proofs.Objects.Refinement
open Krepi.Proofs.Vm.Refinement.TryLemmas

namespace Krepi.Proofs.Vm.Refinement.ObjectsLemmas

/-! ## An item of a slice changed -/

section Slices

variable {α : Type}

/-- A slice with the item of place `i` changed by `f`, the slice itself at or beyond its length. -/
def modifySlice (s : Slice α) (i : Nat) (f : α → α) : Slice α :=
  .from (s.val.modify i f) (by rw [List.length_modify]; exact s.property)

theorem modifySlice_val (s : Slice α) (i : Nat) (f : α → α) :
    (modifySlice s i f).val = s.val.modify i f := Slice.from_val _ _

theorem modifySlice_eq_set {s : Slice α} {i : Usize} (h : i.val < s.val.length) (f : α → α) :
    modifySlice s i.val f = s.set i (f s.val[i.val]) := by
  rw [Slice.eq_iff, modifySlice_val, Slice.set_val_eq, commit_modify_eq_set f h]

theorem modifySlice_of_le {s : Slice α} {i : Nat} (h : s.val.length ≤ i) (f : α → α) :
    modifySlice s i f = s := by
  rw [Slice.eq_iff, modifySlice_val, commit_modify_of_le f h]

theorem slice_index_mut_eq {s : Slice α} {i : Usize} (h : i.val < s.val.length) :
    Slice.index_mut_usize s i = ok (s.val[i.val], s.set i) := by
  obtain ⟨⟨x, back⟩, hx, rfl, rfl⟩ := spec_iff.1 (Slice.index_mut_usize_spec s i h)
  exact hx

/-- A second borrow of the item that the first one wrote. -/
theorem slice_index_mut_set {s : Slice α} {i : Usize} (h : i.val < s.val.length) (x : α) :
    Slice.index_mut_usize (s.set i x) i = ok (x, s.set i) := by
  have hl : i.val < (s.set i x).val.length := by rw [Slice.set_val_eq, List.length_set]; exact h
  have h1 : (s.set i x).val[i.val] = x := by simp only [Slice.set_val_eq, List.getElem_set_self]
  have h2 : (s.set i x).set i = s.set i := funext fun y => by
    rw [Slice.eq_iff]; simp only [Slice.set_val_eq, List.set_set]
  rw [slice_index_mut_eq hl, h1, h2]

end Slices

/-! ## A slot written -/

/-- A slot of a carved pool other than the process pool after `set_object` writes `new`: its count
of capabilities is cleared when `new` is not allocated. -/
def objectWrite (new : objects.Slot) (s : objects.ObjectSlot) : objects.ObjectSlot :=
  { state := new.state, generation := new.generation,
    capabilities := if allocatedState (stateOf new.state) then s.capabilities else 0#u64 }

/-- The same of a slot of the process pool, which keeps a record, after `set_process`. -/
def processWrite (new : objects.Slot) (s : objects.ProcessSlot) : objects.ProcessSlot :=
  { state := new.state, generation := new.generation, record := new.record,
    capabilities := if allocatedState (stateOf new.state) then s.capabilities else 0#u64 }

theorem set_object_eq (slots : Slice objects.ObjectSlot) (i : Usize) (new : objects.Slot) :
    objects.table.set_object slots i new = ok (modifySlice slots i.val (objectWrite new)) := by
  unfold objects.table.set_object
  by_cases h : i < Slice.len slots
  · have hl : i.val < slots.val.length := by scalar_tac
    simp only [h, ↓reduceIte, slice_index_mut_eq hl, slice_index_mut_set hl, bind_ok,
      uncurry_apply_pair, slot_state_is_allocated_eq, modifySlice_eq_set hl, objectWrite]
    cases allocatedState (stateOf new.state) <;> rfl
  · simp only [h, ↓reduceIte, modifySlice_of_le (s := slots) (i := i.val) (by scalar_tac)]

theorem set_process_eq (slots : Slice objects.ProcessSlot) (i : Usize) (new : objects.Slot) :
    objects.table.set_process slots i new = ok (modifySlice slots i.val (processWrite new)) := by
  unfold objects.table.set_process
  by_cases h : i < Slice.len slots
  · have hl : i.val < slots.val.length := by scalar_tac
    simp only [h, ↓reduceIte, slice_index_mut_eq hl, slice_index_mut_set hl, bind_ok,
      uncurry_apply_pair, slot_state_is_allocated_eq, modifySlice_eq_set hl, processWrite]
    cases allocatedState (stateOf new.state) <;> rfl
  · simp only [h, ↓reduceIte, modifySlice_of_le (s := slots) (i := i.val) (by scalar_tac)]

/-- The table with `new` written into slot `i` of pool `p`; the device directory keeps its count of
capabilities. -/
def writeSlot (t : objects.ObjectTable) (p : objects.Pool) (i : Nat) (new : objects.Slot) :
    objects.ObjectTable :=
  match p with
  | .Process => { t with processes := modifySlice t.processes i (processWrite new) }
  | .Thread => { t with threads := modifySlice t.threads i (objectWrite new) }
  | .Endpoint => { t with endpoints := modifySlice t.endpoints i (objectWrite new) }
  | .Notification => { t with notifications := modifySlice t.notifications i (objectWrite new) }
  | .DeviceDirectory =>
    { t with directory := { t.directory with state := new.state, generation := new.generation } }
  | .DeviceGrant => { t with device_grants := modifySlice t.device_grants i (objectWrite new) }

/-- The backward function of `set_slot`: the slices of `t'`, and every other field of `t`. -/
def backTo (t t' : objects.ObjectTable) : objects.ObjectTable :=
  { t' with
    capacities := t.capacities, first := t.first, directory := t.directory, counts := t.counts,
    kernel := t.kernel }

/-- `ObjectTable::set_slot`, whatever the pool and the place. -/
theorem set_slot_eq (t : objects.ObjectTable) (p : objects.Pool) (i : Usize) (new : objects.Slot) :
    objects.table.ObjectTable.set_slot t p i new = ok (writeSlot t p i.val new, backTo t) := by
  unfold objects.table.ObjectTable.set_slot
  cases p <;> simp only [set_process_eq, set_object_eq, bind_ok] <;> rfl

/-- A slot as pool `P` holds it: only a process slot has a record. -/
def slotAs : Pool → Slot → Slot
  | .process, s => s
  | _, s => { s with record := .zero }

/-- The copy of a key as the table holds it. -/
def copyAs : Key → Copy → Copy
  | .slot P _, .slot s => .slot (slotAs P s)
  | _, c => c

section WriteSlot

variable {t : objects.ObjectTable} {p : objects.Pool} {i : Nat} (new : objects.Slot)

theorem tableOf_writeSlot (hi : i < (tableOf t).capacity (poolOf p)) :
    tableOf (writeSlot t p i new) =
      (tableOf t).setSlot (poolOf p) i (slotAs (poolOf p) (slotOf new)) := by
  have hg : ∀ s, processSlotOf (processWrite new s) = slotOf new := fun _ => rfl
  have hf : ∀ s, objectSlotOf (objectWrite new s) = { slotOf new with record := .zero } :=
    fun _ => rfl
  rw [setSlot_of_lt _ hi]
  cases p
  case Process =>
    simp only [tableOf, writeSlot, modifySlice_val, commit_map_modify _ _ _ _ _ hg]; rfl
  case DeviceDirectory =>
    have h0 : i = 0 := by
      simp only [ObjectTable.capacity, poolOf, Capacities.capacity] at hi; omega
    rw [h0]; rfl
  all_goals
    simp only [tableOf, writeSlot, modifySlice_val, commit_map_modify _ _ _ _ _ hf]; rfl

/-- The counts of capabilities after the write of a slot: that of a slot of a carved pool is cleared
when `new` is not allocated, and that of the device directory is kept. -/
theorem capsFrame_writeSlot (t : objects.ObjectTable) (p : objects.Pool) (i : Nat) :
    CapsFrame t ⟨[(.slot (poolOf p) i, .slot (slotOf new))]⟩ (writeSlot t p i new) := by
  refine ⟨by cases p <;> rfl, ?_, fun q j c hc => ?_⟩
  · cases p <;> simp only [storageOf, writeSlot, modifySlice_val, List.length_modify]
  · have hP (s : Slice objects.ProcessSlot) (hs : (s.val[j]?).map (·.capabilities) = some c) :
        ((modifySlice s i (processWrite new)).val[j]?).map (·.capabilities) =
          some (if i = j ∧ allocatedState (stateOf new.state) = false then 0#u64 else c) := by
      rw [modifySlice_val]
      exact commit_modify_any s.val i (processWrite new) (·.capabilities)
        (allocatedState (stateOf new.state)) 0#u64 (fun _ => rfl) j c hs
    have hO (s : Slice objects.ObjectSlot) (hs : (s.val[j]?).map (·.capabilities) = some c) :
        ((modifySlice s i (objectWrite new)).val[j]?).map (·.capabilities) =
          some (if i = j ∧ allocatedState (stateOf new.state) = false then 0#u64 else c) := by
      rw [modifySlice_val]
      exact commit_modify_any s.val i (objectWrite new) (·.capabilities)
        (allocatedState (stateOf new.state)) 0#u64 (fun _ => rfl) j c hs
    rw [commit_slot?_single]
    by_cases h : poolOf p = q
    · subst h
      suffices hs : capabilitiesAt (writeSlot t p i new) (poolOf p) j =
          some (if i = j ∧ allocatedState (stateOf new.state) = false then 0#u64 else c) by
        rw [hs]
        by_cases hi : i = j <;> simp [hi, owner?_isNone_eq_allocatedState, slotOf]
      cases p
      case Process => exact hP t.processes hc
      case Thread => exact hO t.threads hc
      case Endpoint => exact hO t.endpoints hc
      case Notification => exact hO t.notifications hc
      case DeviceDirectory => simp [capabilitiesAt, poolOf] at hc
      case DeviceGrant => exact hO t.device_grants hc
    · have h1 : capabilitiesAt (writeSlot t p i new) q = capabilitiesAt t q := by
        cases p <;> cases q <;> first | rfl | exact absurd rfl h
      rw [h1, hc]
      simp only [h, false_and, ↓reduceIte, Option.any_none, Bool.false_eq_true]

end WriteSlot

/-! ## The audit counters -/

theorem word64_wrapping_add_one (x : U64) :
    word64 (core.num.U64.wrapping_add x 1#u64) = word64 x + 1 := by
  rw [word64_eq_iff, UInt64.toNat_add, word64_toNat, core.num.U64.wrapping_add_val_eq,
    show (1#u64 : U64).val = 1 from rfl,
    show UScalar.size UScalarTy.U64 = 2 ^ 64 by simpa using u64_size]
  rfl

/-- The audit counts of a pool are those of the code at its place. -/
theorem auditOf_get (a : objects.Audit) (P : Pool) {i : Nat} (hi : i = P.offset)
    (h : i < a.pools.val.length) : (auditOf a).get P = auditCountsOf a.pools.val[i] := by
  subst hi
  cases P <;> simp [auditOf, PerPool.get, Pool.offset, List.getD_eq_getElem?_getD]

theorem auditOf_set (a : objects.Audit) (P : Pool) (i : Usize) (hi : i.val = P.offset)
    (x : objects.AuditCounts) :
    auditOf ⟨a.pools.set i x⟩ = (auditOf a).set P (auditCountsOf x) := by
  have hl : a.pools.val.length = 6 := by simp
  cases P <;> simp only [Pool.offset] at hi <;>
    simp [auditOf, PerPool.set, Array.set_val_eq, hi, List.getD_eq_getElem?_getD, hl]

/-- `count`: the counters after the write-back of a copy in state `new` over a slot in state `old`
of the pool. -/
theorem count_spec (audit : objects.Audit) (pool : objects.Pool) (old new : objects.SlotState) :
    objects.table.count audit pool old new ⦃ a' =>
      auditOf a' = auditStep (auditOf audit) (poolOf pool) (stateOf old) (stateOf new) ⦄ := by
  obtain ⟨i, hi, hv, hl⟩ := spec_iff.1 (pool_index_spec pool)
  have hb : i.val < audit.pools.val.length := by simp; omega
  have h1 := index_usize_eq audit.pools i hb
  have h2 : Array.index_mut_usize audit.pools i =
      ok (audit.pools.val[i.val], audit.pools.set i) := by
    obtain ⟨⟨x, back⟩, hx, rfl, rfl⟩ := spec_iff.1 (Array.index_mut_usize_spec audit.pools i hb)
    exact hx
  unfold objects.table.count
  cases old <;> cases new <;>
    simp only [hi, h1, h2, bind_ok, uncurry_apply_pair, is_free_eq, slot_state_is_allocated_eq,
      lift, stateOf, freeState, allocatedState, auditStep, Bool.false_eq_true, ↓reduceIte,
      Bool.and_self, Bool.and_false, Bool.not_true, Bool.not_false, Bool.and_true, spec_ok,
      auditOf_set audit (poolOf pool) i hv, auditCountsOf, auditOf_get audit (poolOf pool) hv hb,
      word64_wrapping_add_one]

/-! ## The write-back of one item -/

/-- The place of a pool in the arrays of six. -/
def poolPlace : objects.Pool → Usize
  | .Process => 0#usize
  | .Thread => 1#usize
  | .Endpoint => 2#usize
  | .Notification => 3#usize
  | .DeviceDirectory => 4#usize
  | .DeviceGrant => 5#usize

theorem pool_index_eq (p : objects.Pool) : objects.pool_index p = ok (poolPlace p) := by
  cases p <;> rfl

theorem poolPlace_val (p : objects.Pool) : (poolPlace p).val = (poolOf p).offset := by
  cases p <;> rfl

/-- The table after the write-back of a copy under a key. A copy of another kind than its key, a
slot beyond its pool and an entry beyond the tables are not written. -/
def storeItem (t : objects.ObjectTable) :
    objects.WriteKey → objects.WriteCopy → objects.ObjectTable
  | .Slot p i, .Slot new => if (slotIn t p i.val).isSome then writeSlot t p i.val new else t
  | .Counts p, .Counts c => { t with counts := t.counts.set (poolPlace p) c }
  | .Kernel, .Record r => { t with kernel := r }
  | .Entry p i, .Entry x =>
    if p.val < t.capacities.processes.val ∧ i.val < t.capacities.capability_slots.val then
      { t with
        capability_tables := modifySlice t.capability_tables
          (p.val * t.capacities.capability_slots.val + i.val) fun _ => x }
    else t
  | _, _ => t

/-- `ObjectTable::store_slot`: a slot that the table does not have is not written. -/
theorem store_slot_spec (t : objects.ObjectTable) (audit : objects.Audit) (p : objects.Pool)
    (i : U32) (new : objects.Slot) :
    objects.table.ObjectTable.store_slot t audit p i new ⦃ t' back audit' =>
      InPlace t back ∧
        t' = (if (slotIn t p i.val).isSome then writeSlot t p i.val new else t) ∧
        auditOf audit' =
          (auditOf audit).count (tableOf t) (.slot (poolOf p) i.val) (.slot (slotOf new)) ⦄ := by
  have hm := slotIn_map t p i.val
  obtain ⟨v, hv, rfl⟩ := spec_iff.1 (view_spec t)
  unfold objects.table.ObjectTable.store_slot
  simp only [hv, bind_ok, slot_in_eq]
  cases ho : slotIn (viewTable v) p i.val with
  | none =>
    rw [ho, Option.map_none] at hm
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, spec_ok, uncurry'_pair]
    refine ⟨fun _ => rfl, by trivial, ?_⟩
    simp only [Audit.count, ← hm]
  | some old =>
    rw [ho, Option.map_some] at hm
    obtain ⟨a', ha, hv'⟩ := spec_iff.1 (count_spec audit p old.state new.state)
    simp only [Option.isSome_some, ha, bind_ok, lift, set_slot_eq, uncurry_apply_pair,
      u32_cast_usize_val, ↓reduceIte, spec_ok, uncurry'_pair]
    refine ⟨fun _ => rfl, by trivial, ?_⟩
    rw [hv']; exact (commit_count_slot hm.symm (auditOf audit) (slotOf new)).symm

/-- `ObjectTable::store`, for every key and every copy: the table of `storeItem`, and the counters
that `Audit.count` gives against the table before it. -/
theorem store_spec (t : objects.ObjectTable) (audit : objects.Audit) (key : objects.WriteKey)
    (copy : objects.WriteCopy) (hU : Usize64) :
    objects.table.ObjectTable.store t audit key copy ⦃ t' back audit' =>
      InPlace t back ∧ t' = storeItem t key copy ∧
        auditOf audit' = (auditOf audit).count (tableOf t) (keyOf key) (copyOf copy) ⦄ := by
  unfold objects.table.ObjectTable.store
  cases key <;> cases copy <;> dsimp only
  case Slot.Slot p i new =>
    obtain ⟨⟨t', back, a'⟩, hx, hb, hs, ha⟩ := spec_iff.1 (store_slot_spec t audit p i new)
    simp only [hx, bind_ok, uncurry_apply_pair, spec_ok, uncurry'_pair]
    exact ⟨fun t2 => by simp only [hb _], hs, ha⟩
  case Counts.Counts p c =>
    have hl : (poolPlace p).val < 6 := by rw [poolPlace_val]; exact offset_lt _
    have hu := eq_ok_of_spec (Array.update_spec t.counts (poolPlace p) c (by simpa using hl))
    simp only [pool_index_eq, hu, bind_ok, spec_ok, uncurry'_pair]
    exact ⟨fun _ => rfl, rfl, rfl⟩
  case Entry.Entry p i x =>
    have hb := usize_entry_le hU (u32_lt p) (u32_lt t.capacities.capability_slots) (u32_lt i)
    by_cases hp : p < t.capacities.processes
    · by_cases hi : i < t.capacities.capability_slots
      · obtain ⟨m, hm, hmv⟩ := spec_iff.1 (Usize.mul_spec (x := UScalar.cast .Usize p)
          (y := UScalar.cast .Usize t.capacities.capability_slots)
          (by simp only [u32_cast_usize_val]; omega))
        simp only [u32_cast_usize_val] at hmv
        obtain ⟨n, hn, hnv⟩ := spec_iff.1 (Usize.add_spec (x := m) (y := UScalar.cast .Usize i)
          (by simp only [u32_cast_usize_val]; omega))
        simp only [u32_cast_usize_val, hmv] at hnv
        have hc : p.val < t.capacities.processes.val ∧ i.val < t.capacities.capability_slots.val :=
          ⟨hp, hi⟩
        simp only [hp, hi, ↓reduceIte, lift, bind_ok, hm, hn]
        by_cases hl : n < Slice.len t.capability_tables
        · have hl' : n.val < t.capability_tables.val.length := by scalar_tac
          simp only [hl, ↓reduceIte, slice_update_eq _ n x hl', bind_ok, spec_ok, uncurry'_pair]
          refine ⟨fun _ => rfl, ?_, rfl⟩
          rw [storeItem, ite_eq_left hc, ← hnv, modifySlice_eq_set hl']
        · simp only [hl, ↓reduceIte, spec_ok, uncurry'_pair]
          refine ⟨fun _ => rfl, ?_, rfl⟩
          rw [storeItem, ite_eq_left hc, modifySlice_of_le (by scalar_tac)]
      · have hc : ¬ (p.val < t.capacities.processes.val ∧
            i.val < t.capacities.capability_slots.val) := fun h => hi h.2
        simp only [hp, hi, ↓reduceIte, spec_ok, uncurry'_pair]
        exact ⟨fun _ => rfl, by rw [storeItem, ite_eq_right hc], rfl⟩
    · have hc : ¬ (p.val < t.capacities.processes.val ∧
          i.val < t.capacities.capability_slots.val) := fun h => hp h.1
      simp only [hp, ↓reduceIte, spec_ok, uncurry'_pair]
      exact ⟨fun _ => rfl, by rw [storeItem, ite_eq_right hc], rfl⟩
  all_goals
    simp only [spec_ok, uncurry'_pair]
    exact ⟨fun _ => rfl, rfl, rfl⟩

/-! ## What the write-back of one item does -/

/-- The table with the counts of the place of a pool replaced. -/
theorem tableOf_setCounts (t : objects.ObjectTable) (P : Pool) (i : Usize) (hi : i.val = P.offset)
    (c : objects.Counts) :
    tableOf { t with counts := t.counts.set i c } = (tableOf t).setCounts P (countsOf c) := by
  have hl : t.counts.val.length = 6 := by simp
  cases P <;> simp only [Pool.offset] at hi <;>
    simp [tableOf, ObjectTable.setCounts, PerPool.set, PerPool.get, Array.set_val_eq, hi,
      List.getD_eq_getElem?_getD, hl]

/-- `storeItem` is `ObjectTable.writeBack` of the copy as the table holds it. -/
theorem tableOf_storeItem (t : objects.ObjectTable) (k : objects.WriteKey)
    (c : objects.WriteCopy) :
    tableOf (storeItem t k c) = (tableOf t).writeBack (keyOf k) (copyAs (keyOf k) (copyOf c)) := by
  cases k <;> cases c
  case Slot.Slot p i new =>
    have hm := slotIn_map t p i.val
    simp only [storeItem]
    cases ho : slotIn t p i.val with
    | none =>
      rw [ho, Option.map_none] at hm
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      refine (table_ext (setSlot_caps ..) (setSlot_first ..) (setSlot_kernel ..) (fun q => ?_)
        fun q => counts_setSlot ..).symm
      rw [slots_setSlot]
      split
      · next h =>
        rw [ObjectTable.slot?, ite_eq_left h.2] at hm
        rw [h.1, List.set_eq_of_length_le (List.getElem?_eq_none_iff.1 hm.symm)]
      · rfl
    | some old =>
      rw [ho, Option.map_some] at hm
      simp only [Option.isSome_some, ↓reduceIte]
      exact tableOf_writeSlot new (commit_lt_of_slot? (by rw [← hm]; rfl))
  case Counts.Counts p c => exact tableOf_setCounts t _ _ (poolPlace_val p) c
  case Entry.Entry p i x => simp only [storeItem]; split <;> rfl
  all_goals rfl

/-- The counts of capabilities after the write-back of an item that is not the copy of a slot,
which writes no slice of slots and not the device directory. -/
theorem capsFrame_other {t t' : objects.ObjectTable} {e : Key × Copy}
    (he : ∀ P I S, e ≠ (.slot P I, .slot S)) (hd : t'.directory = t.directory)
    (h1 : t'.processes = t.processes) (h2 : t'.threads = t.threads)
    (h3 : t'.endpoints = t.endpoints) (h4 : t'.notifications = t.notifications)
    (h5 : t'.device_grants = t.device_grants) : CapsFrame t ⟨[e]⟩ t' := by
  have hc : capabilitiesAt t' = capabilitiesAt t := by
    funext p i; cases p <;> simp only [capabilitiesAt, h1, h2, h3, h4, h5]
  refine ⟨by rw [hd], by simp only [storageOf, h1, h2, h3, h4, h5], fun p i c h => ?_⟩
  rw [hc, h, commit_slot?_single_other he]
  rfl

/-- The counts of capabilities after the write-back of an item whose slot, if it is the copy of
one, is a slot of the table. -/
theorem capsFrame_storeItem (t : objects.ObjectTable) (k : objects.WriteKey)
    (c : objects.WriteCopy) (hs : ∀ P I S, keyOf k = .slot P I → copyOf c = .slot S →
      ((tableOf t).slot? P I).isSome = true) :
    CapsFrame t ⟨[(keyOf k, copyOf c)]⟩ (storeItem t k c) := by
  cases k <;> cases c
  case Slot.Slot p i new =>
    have h := hs _ _ _ rfl rfl
    rw [← slotIn_map, Option.isSome_map] at h
    simp only [storeItem, h, ↓reduceIte]
    exact capsFrame_writeSlot new t p i.val
  case Entry.Entry p i x =>
    simp only [storeItem]
    split <;> exact capsFrame_other (by simp [keyOf]) rfl rfl rfl rfl rfl rfl
  all_goals exact capsFrame_other (by simp [keyOf, copyOf]) rfl rfl rfl rfl rfl rfl

/-- Only an entry is written into the capability tables. -/
theorem entries_storeItem (t : objects.ObjectTable) {k : objects.WriteKey} (c : objects.WriteCopy)
    (hk : ∀ p s, k ≠ .Entry p s) : (storeItem t k c).capability_tables = t.capability_tables := by
  cases k <;> cases c
  case Slot.Slot p i new =>
    simp only [storeItem]
    split
    · cases p <;> rfl
    · rfl
  case Entry.Entry p i x => exact absurd rfl (hk p i)
  all_goals rfl

end Krepi.Proofs.Vm.Refinement.ObjectsLemmas
