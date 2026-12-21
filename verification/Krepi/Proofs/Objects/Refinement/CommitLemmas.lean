module

public import Krepi.Statements.Objects.Representation
public import Krepi.SpecProperties.Objects.Invariants
public import Krepi.Proofs.Objects.Refinement.AccessLemmas
public import Krepi.Proofs.Objects.Refinement.CommitSpecLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.WriteSetLemmas

/-!
# Objects: refinement of the commit of a buffer

The triples of the generated functions behind `WriteSet::commit`, each
stated as the refinement of its counterpart in the specification, so that
the proof of a caller steps over the call with the triple of the callee and
a mutant of a callee fails the proof of the callee alone; with the facts of
the representation that they use. `store_spec` and the triples that call
it need the premise `Usize64`, under which the place of a capability entry
fits a `usize`.

- Audit counters: `count_spec` (`auditStep`, which is `Audit.count` of a
  slot of the table), with `commit_word64_wrapping_add_one`,
  `commit_auditOf_getElem`, `commit_auditOf_set`, `commit_auditOf_occupied`
  and `commit_auditOf_released`.
- Writing a slot: `objectWrite` and `processWrite` (a slot as `set_object`
  and `set_process` write it), `set_object_spec`, `set_process_spec`,
  `objectSlotOf_objectWrite`, `processSlotOf_processWrite`; the table after
  it (`commit_tableOf_processes`, `commit_tableOf_threads`,
  `commit_tableOf_endpoints`, `commit_tableOf_notifications`,
  `commit_tableOf_device_grants`, `commit_tableOf_directory`: the
  `ObjectTable.setSlot` of the slot) and its counts of capabilities
  (`commit_caps_processes`, `commit_caps_threads`, `commit_caps_endpoints`,
  `commit_caps_notifications`, `commit_caps_device_grants`,
  `commit_caps_directory`: `CapsFrame` of the one copy); `set_slot_spec`.
- Backward functions: `commit_inPlace_apply` (a backward function that
  writes the pools in place, applied).
- The write-back of one copy: `store_slot_spec` and `store_spec`
  (`ObjectTable.writeBack` and `Audit.count` against the table before it),
  with `commit_caps_other` and `commit_tableOf_counts`.
- The write-back of the buffer: `commit_capsFrame_append`,
  `commit_capsFrame_nil`, `commit_entry`, `SlicesBack`, `CommitInv` (the
  invariant of the loop) and `commitInv_end`; `write_back_loop_spec`,
  `write_back_spec` (`WriteSet.result` and the audit counts of every entry
  against the table before the commit) and `commit_spec`, the statement
  `WriteSetCommit`.

The copy of a slot that the loop writes back is compared with the slot of
the table being written, which is the slot of the table before the commit:
the keys of the buffer are distinct (`B.WellFormed`), so no earlier entry
wrote it (`commit_count_result`). A copy of a slot of a pool other than the
process pool has the record of 0, which the code does not write, by
`B.Fits` (`commit_record_zero`).
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Objects Krepi.Spec.Objects Krepi.Statements Krepi.Statements.Objects

namespace Krepi.Proofs.Objects.Refinement

/-! ## Words and audit counters -/

/-- A wrapping increment of a 64-bit word is the increment of its word. -/
theorem commit_word64_wrapping_add_one (x : U64) :
    word64 (core.num.U64.wrapping_add x 1#u64) = word64 x + 1 := by
  rw [word64_eq_iff, UInt64.toNat_add, word64_toNat, core.num.U64.wrapping_add_val_eq]
  have h1 : (1#u64 : U64).val = 1 := rfl
  have h2 : UScalar.size UScalarTy.U64 = 2 ^ 64 := by simpa using u64_size
  rw [h1, h2]; rfl

/-- The audit counts of a pool are those of the code at its place. -/
theorem commit_auditOf_getElem (a : objects.Audit) (P : Pool) (i : Nat) (hi : i = P.offset)
    (h : i < a.pools.val.length) : auditCountsOf a.pools.val[i] = (auditOf a).get P := by
  subst hi
  cases P <;> simp [auditOf, PerPool.get, Pool.offset, List.getD_eq_getElem?_getD]

/-- The audit counters with the counts of the place of a pool replaced. -/
theorem commit_auditOf_set (a : objects.Audit) (P : Pool) (i : Usize) (hi : i.val = P.offset)
    (x : objects.AuditCounts) :
    auditOf ⟨a.pools.set i x⟩ = (auditOf a).set P (auditCountsOf x) := by
  have hl : a.pools.val.length = 6 := by simp
  cases P <;> simp only [Pool.offset] at hi <;>
    simp [auditOf, PerPool.set, Array.set_val_eq, hi, List.getD_eq_getElem?_getD, hl]

/-- The audit counters with one more occupied slot of a pool, as `count`
writes them. -/
theorem commit_auditOf_occupied (a : objects.Audit) (P : Pool) (i : Usize) (hi : i.val = P.offset)
    (h : i.val < a.pools.val.length) :
    auditOf ⟨a.pools.set i
      { occupied := core.num.U64.wrapping_add a.pools.val[i.val].occupied 1#u64
        released := a.pools.val[i.val].released }⟩ =
      (auditOf a).set P
        { (auditOf a).get P with occupied := ((auditOf a).get P).occupied + 1 } := by
  rw [commit_auditOf_set a P i hi, ← commit_auditOf_getElem a P i.val hi h]
  simp only [auditCountsOf, commit_word64_wrapping_add_one]

/-- The audit counters with one more released slot of a pool, as `count`
writes them. -/
theorem commit_auditOf_released (a : objects.Audit) (P : Pool) (i : Usize) (hi : i.val = P.offset)
    (h : i.val < a.pools.val.length) :
    auditOf ⟨a.pools.set i
      { occupied := a.pools.val[i.val].occupied
        released := core.num.U64.wrapping_add a.pools.val[i.val].released 1#u64 }⟩ =
      (auditOf a).set P
        { (auditOf a).get P with released := ((auditOf a).get P).released + 1 } := by
  rw [commit_auditOf_set a P i hi, ← commit_auditOf_getElem a P i.val hi h]
  simp only [auditCountsOf, commit_word64_wrapping_add_one]

/-- `count`: the audit counters after the write-back of a copy in state `new`
over a slot in state `old` of the pool (`auditStep`, which is
`Audit.count` of a slot of the table: `commit_count_slot`). -/
@[step] theorem count_spec (audit : objects.Audit) (pool : objects.Pool)
    (old new : objects.SlotState) :
    objects.table.count audit pool old new ⦃ a' =>
      auditOf a' = auditStep (auditOf audit) (poolOf pool) (stateOf old) (stateOf new) ⦄ := by
  unfold objects.table.count
  step*
  · have hf : freeState (stateOf old) = true := by rwa [← b_post]
    have ha : allocatedState (stateOf new) = true := by rwa [← b1_post]
    subst_vars
    rw [commit_auditOf_occupied audit (poolOf pool) index index_post (by simp; omega)]
    simp only [auditStep, hf, ha, Bool.and_self, ↓reduceIte]
  · have hf : freeState (stateOf old) = true := by rwa [← b_post]
    have ha : allocatedState (stateOf new) = false := by rw [← b1_post]; simpa using ‹¬b1 = true›
    have ho : allocatedState (stateOf old) = true := by rwa [← b2_post]
    subst_vars
    rw [commit_auditOf_released audit (poolOf pool) index index_post (by simp; omega)]
    simp only [auditStep, hf, ha, ho, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      Bool.not_false, Bool.and_self]
  · have ha : allocatedState (stateOf new) = false := by rw [← b1_post]; simpa using ‹¬b1 = true›
    have ho : allocatedState (stateOf old) = false := by rw [← b2_post]; simpa using ‹¬b2 = true›
    simp only [auditStep, ha, ho, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · have hf : freeState (stateOf old) = false := by rw [← b_post]; simpa using ‹¬b = true›
    have ho : allocatedState (stateOf old) = true := by rwa [← b1_post]
    have ha : allocatedState (stateOf new) = true := by rwa [← b2_post]
    simp only [auditStep, hf, ha, ho, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Bool.not_true, Bool.and_false]
  · have hf : freeState (stateOf old) = false := by rw [← b_post]; simpa using ‹¬b = true›
    have ho : allocatedState (stateOf old) = true := by rwa [← b1_post]
    have ha : allocatedState (stateOf new) = false := by rw [← b2_post]; simpa using ‹¬b2 = true›
    subst_vars
    rw [commit_auditOf_released audit (poolOf pool) index index_post (by simp; omega)]
    simp only [auditStep, hf, ha, ho, Bool.false_eq_true, ↓reduceIte,
      Bool.not_false, Bool.and_self]
  · have hf : freeState (stateOf old) = false := by rw [← b_post]; simpa using ‹¬b = true›
    have ho : allocatedState (stateOf old) = false := by rw [← b1_post]; simpa using ‹¬b1 = true›
    simp only [auditStep, hf, ho, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-! ## Writing a slot -/

/-- A slot of another carved pool after `set_object` writes `new` into it:
its state and generation, and its count of capabilities cleared when `new`
is not allocated. -/
def objectWrite (new : objects.Slot) (os : objects.ObjectSlot) : objects.ObjectSlot :=
  { state := new.state, generation := new.generation,
    capabilities := if allocatedState (stateOf new.state) then os.capabilities else 0#u64 }

/-- A slot of the process pool after `set_process` writes `new` into it: its
state, generation and record, and its count of capabilities cleared when
`new` is not allocated. -/
def processWrite (new : objects.Slot) (ps : objects.ProcessSlot) : objects.ProcessSlot :=
  { state := new.state, generation := new.generation, record := new.record,
    capabilities := if allocatedState (stateOf new.state) then ps.capabilities else 0#u64 }

/-- A slot of another carved pool written with a copy whose record is 0
stands for the copy. -/
theorem objectSlotOf_objectWrite (new : objects.Slot) (hr : recordOf new.record = .zero)
    (os : objects.ObjectSlot) : objectSlotOf (objectWrite new os) = slotOf new := by
  simp only [objectSlotOf, objectWrite, slotOf, hr]

/-- A slot of the process pool written with a copy stands for the copy. -/
theorem processSlotOf_processWrite (new : objects.Slot) (ps : objects.ProcessSlot) :
    processSlotOf (processWrite new ps) = slotOf new := rfl

/-- `set_object`: slot `index` of the slice modified by `objectWrite`, the
slice unchanged at or beyond its length. -/
@[step] theorem set_object_spec (slots : Slice objects.ObjectSlot) (index : Usize)
    (new : objects.Slot) :
    objects.table.set_object slots index new ⦃ slots' =>
      slots'.val = slots.val.modify index.val (objectWrite new) ⦄ := by
  unfold objects.table.set_object
  by_cases h : index < slots.len
  · have hlt : index.val < slots.val.length := by scalar_tac
    simp only [h, ↓reduceIte]
    step*
    all_goals try (subst_vars; simp only [Slice.length, Slice.set_val_eq, List.length_set]; omega)
    all_goals rw [commit_modify_eq_set (l := slots.val) (i := index.val) _ hlt]
    · have ha : allocatedState (stateOf new.state) = true := by rwa [← b_post]
      subst_vars
      simp only [Slice.set_val_eq, List.set_set, List.getElem_set_self, objectWrite, ha,
        ↓reduceIte]
    · have ha : allocatedState (stateOf new.state) = false := by
        rw [← b_post]; simpa using ‹¬b = true›
      subst_vars
      simp only [Slice.set_val_eq, List.set_set, List.getElem_set_self, objectWrite, ha,
        ↓reduceIte, Bool.false_eq_true]
  · simp only [h, ↓reduceIte, spec_ok]
    rw [commit_modify_of_le (l := slots.val) (i := index.val) _ (by scalar_tac)]

/-- `set_process`: slot `index` of the slice modified by `processWrite`, the
slice unchanged at or beyond its length. -/
@[step] theorem set_process_spec (slots : Slice objects.ProcessSlot) (index : Usize)
    (new : objects.Slot) :
    objects.table.set_process slots index new ⦃ slots' =>
      slots'.val = slots.val.modify index.val (processWrite new) ⦄ := by
  unfold objects.table.set_process
  by_cases h : index < slots.len
  · have hlt : index.val < slots.val.length := by scalar_tac
    simp only [h, ↓reduceIte]
    step*
    all_goals try (subst_vars; simp only [Slice.length, Slice.set_val_eq, List.length_set]; omega)
    all_goals rw [commit_modify_eq_set (l := slots.val) (i := index.val) _ hlt]
    · have ha : allocatedState (stateOf new.state) = true := by rwa [← b_post]
      subst_vars
      simp only [Slice.set_val_eq, List.set_set, List.getElem_set_self, processWrite, ha,
        ↓reduceIte]
    · have ha : allocatedState (stateOf new.state) = false := by
        rw [← b_post]; simpa using ‹¬b = true›
      subst_vars
      simp only [Slice.set_val_eq, List.set_set, List.getElem_set_self, processWrite, ha,
        ↓reduceIte, Bool.false_eq_true]
  · simp only [h, ↓reduceIte, spec_ok]
    rw [commit_modify_of_le (l := slots.val) (i := index.val) _ (by scalar_tac)]

/-! ## Backward functions -/

/-- A backward function that writes the pools of `u` in place gives `u` with
the slices of its argument. -/
theorem commit_inPlace_apply {u : objects.ObjectTable}
    {f : objects.ObjectTable → objects.ObjectTable} (h : InPlace u f) (x : objects.ObjectTable) :
    f x = { u with
      processes := x.processes, threads := x.threads, endpoints := x.endpoints,
      notifications := x.notifications, device_grants := x.device_grants,
      capability_tables := x.capability_tables } :=
  h x

/-! ## The table after a slot is written -/

section Pools

variable (t : objects.ObjectTable) {I : Nat} {S : Slot}

theorem commit_tableOf_processes (s : Slice objects.ProcessSlot)
    (hI : I < (tableOf t).capacity .process)
    (h : s.val.map processSlotOf = (t.processes.val.map processSlotOf).set I S) :
    tableOf { t with processes := s } = (tableOf t).setSlot .process I S := by
  rw [setSlot_of_lt _ hI, tableOf_slots_process, ← h]; rfl

theorem commit_tableOf_threads (s : Slice objects.ObjectSlot)
    (hI : I < (tableOf t).capacity .thread)
    (h : s.val.map objectSlotOf = (t.threads.val.map objectSlotOf).set I S) :
    tableOf { t with threads := s } = (tableOf t).setSlot .thread I S := by
  rw [setSlot_of_lt _ hI, tableOf_slots_thread, ← h]; rfl

theorem commit_tableOf_endpoints (s : Slice objects.ObjectSlot)
    (hI : I < (tableOf t).capacity .endpoint)
    (h : s.val.map objectSlotOf = (t.endpoints.val.map objectSlotOf).set I S) :
    tableOf { t with endpoints := s } = (tableOf t).setSlot .endpoint I S := by
  rw [setSlot_of_lt _ hI, tableOf_slots_endpoint, ← h]; rfl

theorem commit_tableOf_notifications (s : Slice objects.ObjectSlot)
    (hI : I < (tableOf t).capacity .notification)
    (h : s.val.map objectSlotOf = (t.notifications.val.map objectSlotOf).set I S) :
    tableOf { t with notifications := s } = (tableOf t).setSlot .notification I S := by
  rw [setSlot_of_lt _ hI, tableOf_slots_notification, ← h]; rfl

theorem commit_tableOf_device_grants (s : Slice objects.ObjectSlot)
    (hI : I < (tableOf t).capacity .deviceGrant)
    (h : s.val.map objectSlotOf = (t.device_grants.val.map objectSlotOf).set I S) :
    tableOf { t with device_grants := s } = (tableOf t).setSlot .deviceGrant I S := by
  rw [setSlot_of_lt _ hI, tableOf_slots_deviceGrant, ← h]; rfl

theorem commit_tableOf_directory (new : objects.Slot) (hr : recordOf new.record = .zero) :
    tableOf
        { t with
          directory := { t.directory with state := new.state, generation := new.generation } } =
      (tableOf t).setSlot .deviceDirectory 0 (slotOf new) := by
  rw [setSlot_of_lt _ (by simp [ObjectTable.capacity, Capacities.capacity]),
    tableOf_slots_deviceDirectory]
  simp only [List.set_cons_zero]
  simp only [tableOf, slotOf, hr, objectSlotOf]
  rfl

end Pools

/-! ## The counts of capabilities after a slot is written -/

section Caps

variable (t : objects.ObjectTable)

theorem commit_caps_processes (s : Slice objects.ProcessSlot) (I : Nat) (new : objects.Slot)
    (h : s.val = t.processes.val.modify I (processWrite new)) :
    CapsFrame t ⟨[(.slot .process I, .slot (slotOf new))]⟩ { t with processes := s } := by
  refine ⟨rfl, ?_, fun p i c hc => ?_⟩
  · simp only [storageOf, storageIn, h, List.length_modify]
  · rw [commit_slot?_single]
    cases p
    case process =>
      simp only [capabilitiesAt] at hc ⊢
      rw [h, commit_modify_any t.processes.val I (processWrite new) (·.capabilities)
        (allocatedState (stateOf new.state)) 0#u64 (fun _ => rfl) i c hc]
      by_cases hi : I = i <;> simp [hi, owner?_isNone_eq_allocatedState]
    case deviceDirectory => simp [capabilitiesAt] at hc
    all_goals simpa [capabilitiesAt] using hc

theorem commit_caps_threads (s : Slice objects.ObjectSlot) (I : Nat) (new : objects.Slot)
    (h : s.val = t.threads.val.modify I (objectWrite new)) :
    CapsFrame t ⟨[(.slot .thread I, .slot (slotOf new))]⟩ { t with threads := s } := by
  refine ⟨rfl, ?_, fun p i c hc => ?_⟩
  · simp only [storageOf, storageIn, h, List.length_modify]
  · rw [commit_slot?_single]
    cases p
    case thread =>
      simp only [capabilitiesAt] at hc ⊢
      rw [h, commit_modify_any t.threads.val I (objectWrite new) (·.capabilities)
        (allocatedState (stateOf new.state)) 0#u64 (fun _ => rfl) i c hc]
      by_cases hi : I = i <;> simp [hi, owner?_isNone_eq_allocatedState]
    case deviceDirectory => simp [capabilitiesAt] at hc
    all_goals simpa [capabilitiesAt] using hc

theorem commit_caps_endpoints (s : Slice objects.ObjectSlot) (I : Nat) (new : objects.Slot)
    (h : s.val = t.endpoints.val.modify I (objectWrite new)) :
    CapsFrame t ⟨[(.slot .endpoint I, .slot (slotOf new))]⟩ { t with endpoints := s } := by
  refine ⟨rfl, ?_, fun p i c hc => ?_⟩
  · simp only [storageOf, storageIn, h, List.length_modify]
  · rw [commit_slot?_single]
    cases p
    case endpoint =>
      simp only [capabilitiesAt] at hc ⊢
      rw [h, commit_modify_any t.endpoints.val I (objectWrite new) (·.capabilities)
        (allocatedState (stateOf new.state)) 0#u64 (fun _ => rfl) i c hc]
      by_cases hi : I = i <;> simp [hi, owner?_isNone_eq_allocatedState]
    case deviceDirectory => simp [capabilitiesAt] at hc
    all_goals simpa [capabilitiesAt] using hc

theorem commit_caps_notifications (s : Slice objects.ObjectSlot) (I : Nat) (new : objects.Slot)
    (h : s.val = t.notifications.val.modify I (objectWrite new)) :
    CapsFrame t ⟨[(.slot .notification I, .slot (slotOf new))]⟩ { t with notifications := s } := by
  refine ⟨rfl, ?_, fun p i c hc => ?_⟩
  · simp only [storageOf, storageIn, h, List.length_modify]
  · rw [commit_slot?_single]
    cases p
    case notification =>
      simp only [capabilitiesAt] at hc ⊢
      rw [h, commit_modify_any t.notifications.val I (objectWrite new) (·.capabilities)
        (allocatedState (stateOf new.state)) 0#u64 (fun _ => rfl) i c hc]
      by_cases hi : I = i <;> simp [hi, owner?_isNone_eq_allocatedState]
    case deviceDirectory => simp [capabilitiesAt] at hc
    all_goals simpa [capabilitiesAt] using hc

theorem commit_caps_device_grants (s : Slice objects.ObjectSlot) (I : Nat) (new : objects.Slot)
    (h : s.val = t.device_grants.val.modify I (objectWrite new)) :
    CapsFrame t ⟨[(.slot .deviceGrant I, .slot (slotOf new))]⟩ { t with device_grants := s } := by
  refine ⟨rfl, ?_, fun p i c hc => ?_⟩
  · simp only [storageOf, storageIn, h, List.length_modify]
  · rw [commit_slot?_single]
    cases p
    case deviceGrant =>
      simp only [capabilitiesAt] at hc ⊢
      rw [h, commit_modify_any t.device_grants.val I (objectWrite new) (·.capabilities)
        (allocatedState (stateOf new.state)) 0#u64 (fun _ => rfl) i c hc]
      by_cases hi : I = i <;> simp [hi, owner?_isNone_eq_allocatedState]
    case deviceDirectory => simp [capabilitiesAt] at hc
    all_goals simpa [capabilitiesAt] using hc

theorem commit_caps_directory (I : Nat) (new : objects.Slot) :
    CapsFrame t ⟨[(.slot .deviceDirectory I, .slot (slotOf new))]⟩
      { t with
        directory := { t.directory with state := new.state, generation := new.generation } } := by
  refine ⟨rfl, rfl, fun p i c hc => ?_⟩
  rw [commit_slot?_single]
  cases p
  case deviceDirectory => simp [capabilitiesAt] at hc
  all_goals simpa [capabilitiesAt] using hc

end Caps

/-- `ObjectTable::set_slot`: the pools written in place; the count of
capabilities of the slot cleared when the slot written is not allocated
(`CapsFrame` of the one copy); and, for a slot that the table holds whose
copy has the record of 0 unless it is a process slot, `ObjectTable.setSlot`
of the slot. -/
@[step] theorem set_slot_spec (t : objects.ObjectTable) (pool : objects.Pool) (index : Usize)
    (new : objects.Slot) :
    objects.table.ObjectTable.set_slot t pool index new ⦃ t' back =>
      InPlace t back ∧ CapsFrame t ⟨[(.slot (poolOf pool) index.val, .slot (slotOf new))]⟩ t' ∧
        (((tableOf t).slot? (poolOf pool) index.val).isSome →
          (poolOf pool ≠ .process → recordOf new.record = .zero) →
          tableOf t' = (tableOf t).setSlot (poolOf pool) index.val (slotOf new)) ⦄ := by
  unfold objects.table.ObjectTable.set_slot
  cases pool <;> step*
  · refine ⟨fun _ => rfl, commit_caps_processes t s _ new s_post, fun hs _ => ?_⟩
    refine commit_tableOf_processes t s (commit_lt_of_slot? hs) ?_
    rw [s_post]
    exact commit_map_modify _ _ _ _ _ (processSlotOf_processWrite new)
  · refine ⟨fun _ => rfl, commit_caps_threads t s _ new s_post, fun hs hr => ?_⟩
    refine commit_tableOf_threads t s (commit_lt_of_slot? hs) ?_
    rw [s_post]
    exact commit_map_modify _ _ _ _ _ (objectSlotOf_objectWrite new (hr (by decide)))
  · refine ⟨fun _ => rfl, commit_caps_endpoints t s _ new s_post, fun hs hr => ?_⟩
    refine commit_tableOf_endpoints t s (commit_lt_of_slot? hs) ?_
    rw [s_post]
    exact commit_map_modify _ _ _ _ _ (objectSlotOf_objectWrite new (hr (by decide)))
  · refine ⟨fun _ => rfl, commit_caps_notifications t s _ new s_post, fun hs hr => ?_⟩
    refine commit_tableOf_notifications t s (commit_lt_of_slot? hs) ?_
    rw [s_post]
    exact commit_map_modify _ _ _ _ _ (objectSlotOf_objectWrite new (hr (by decide)))
  · refine ⟨fun _ => rfl, commit_caps_directory t _ new, fun hs hr => ?_⟩
    have h0 : index.val = 0 := by
      have := commit_lt_of_slot? hs
      simp only [ObjectTable.capacity, poolOf, Capacities.capacity] at this
      omega
    rw [h0]
    exact commit_tableOf_directory t new (hr (by decide))
  · refine ⟨fun _ => rfl, commit_caps_device_grants t s _ new s_post, fun hs hr => ?_⟩
    refine commit_tableOf_device_grants t s (commit_lt_of_slot? hs) ?_
    rw [s_post]
    exact commit_map_modify _ _ _ _ _ (objectSlotOf_objectWrite new (hr (by decide)))

/-- `ObjectTable::store_slot`: the write-back of the copy of a slot that the
table holds, `ObjectTable.writeBack`, with its audit counts, `Audit.count`
against the table before it; the pools written in place and the count of
capabilities of the slot cleared when the copy is not allocated. -/
theorem store_slot_spec (t : objects.ObjectTable) (audit : objects.Audit) (pool : objects.Pool)
    (slot : U32) (new : objects.Slot)
    (hs : ((tableOf t).slot? (poolOf pool) slot.val).isSome)
    (hr : poolOf pool ≠ .process → recordOf new.record = .zero) :
    objects.table.ObjectTable.store_slot t audit pool slot new ⦃ t' back audit' =>
      InPlace t back ∧
        tableOf t' = (tableOf t).writeBack (.slot (poolOf pool) slot.val) (.slot (slotOf new)) ∧
        auditOf audit' =
          (auditOf audit).count (tableOf t) (.slot (poolOf pool) slot.val) (.slot (slotOf new)) ∧
        CapsFrame t ⟨[(.slot (poolOf pool) slot.val, .slot (slotOf new))]⟩ t' ⦄ := by
  unfold objects.table.ObjectTable.store_slot
  step*
  · exfalso
    rw [‹o = none›, t_post] at o_post
    rw [← o_post] at hs
    simp at hs
  · rw [t_post, ‹o = some old›, Option.map_some] at o_post
    have hi : i.val = slot.val := by rw [i_post, u32_cast_usize_val]
    rw [hi] at self1_post1 self1_post2
    refine ⟨?_, ?_, ?_, self1_post1⟩
    · intro t2; simp only [commit_inPlace_apply self1_post]
    · rw [self1_post2 hs hr]; rfl
    · rw [audit1_post, commit_count_slot o_post.symm]; rfl

/-- The counts of capabilities after the write-back of a copy that is not
the copy of a slot, which writes no slice of slots and not the device
directory. -/
theorem commit_caps_other {t t' : objects.ObjectTable} {e : Key × Copy}
    (he : ∀ P I S, e ≠ (.slot P I, .slot S)) (hd : t'.directory = t.directory)
    (h1 : t'.processes = t.processes) (h2 : t'.threads = t.threads)
    (h3 : t'.endpoints = t.endpoints) (h4 : t'.notifications = t.notifications)
    (h5 : t'.device_grants = t.device_grants) : CapsFrame t ⟨[e]⟩ t' := by
  have hc : capabilitiesAt t' = capabilitiesAt t := by
    funext p i; cases p <;> simp only [capabilitiesAt, h1, h2, h3, h4, h5]
  refine ⟨by rw [hd], by simp only [storageOf, storageIn, h1, h2, h3, h4, h5], fun p i c h => ?_⟩
  rw [hc, h, commit_slot?_single_other he]
  rfl

/-- The table with the counts of the place of a pool replaced. -/
theorem commit_tableOf_counts (t : objects.ObjectTable) (P : Pool) (i : Usize)
    (hi : i.val = P.offset) (c : objects.Counts) :
    tableOf { t with counts := t.counts.set i c } = (tableOf t).setCounts P (countsOf c) := by
  have hl : t.counts.val.length = 6 := by simp
  cases P <;> simp only [Pool.offset] at hi <;>
    simp [tableOf, ObjectTable.setCounts, PerPool.set, PerPool.get, Array.set_val_eq, hi,
      List.getD_eq_getElem?_getD, hl]

/-- `ObjectTable::store`: the write-back of a copy that fits its key in the
table, `ObjectTable.writeBack`, with its audit counts, `Audit.count` against
the table before it; the pools written in place, and the counts of
capabilities of `CapsFrame` of the one copy. A copy of a slot of a pool
other than the process pool has the record of 0. -/
theorem store_spec (t : objects.ObjectTable) (audit : objects.Audit) (key : objects.WriteKey)
    (copy : objects.WriteCopy) (hf : Copy.fits (tableOf t) (keyOf key) (copyOf copy) = true)
    (hr : ∀ p i s, keyOf key = .slot p i → copyOf copy = .slot s → p ≠ .process →
      s.record = .zero) (hU : Usize64) :
    objects.table.ObjectTable.store t audit key copy ⦃ t' back audit' =>
      InPlace t back ∧ tableOf t' = (tableOf t).writeBack (keyOf key) (copyOf copy) ∧
        auditOf audit' = (auditOf audit).count (tableOf t) (keyOf key) (copyOf copy) ∧
        CapsFrame t ⟨[(keyOf key, copyOf copy)]⟩ t' ⦄ := by
  unfold objects.table.ObjectTable.store
  cases key <;> cases copy <;> dsimp only
  case Slot.Slot pool slot new =>
    step with store_slot_spec t audit pool slot new hf (fun hp => hr _ _ _ rfl rfl hp)
    exact ⟨fun t2 => by simp only [commit_inPlace_apply self1_post], self1_post1, self1_post2,
      self1_post3⟩
  case Counts.Counts pool c =>
    step*
    refine ⟨fun _ => rfl, ?_, rfl,
      commit_caps_other (by simp [keyOf, copyOf]) rfl rfl rfl rfl rfl rfl⟩
    rw [a_post]
    exact commit_tableOf_counts t _ i i_post _
  case Entry.Entry p s e =>
    have := usize_entry_le hU (u32_lt p) (u32_lt t.capacities.capability_slots) (u32_lt s)
    step*
    all_goals exact ⟨fun _ => rfl, rfl, rfl,
      commit_caps_other (by simp [keyOf, copyOf]) rfl rfl rfl rfl rfl rfl⟩
  all_goals simp only [spec_ok]
  all_goals exact ⟨fun _ => rfl, rfl, rfl,
    commit_caps_other (by simp [keyOf, copyOf]) rfl rfl rfl rfl rfl rfl⟩

/-! ## The write-back loop -/

/-- The counts of capabilities after the write-back of the entries `l` and
then of one more entry `e` whose key differs from theirs. -/
theorem commit_capsFrame_append {t u v : objects.ObjectTable} {l : List (Key × Copy)}
    {e : Key × Copy} (hn : ((l ++ [e]).map (·.1)).Nodup) (h1 : CapsFrame t ⟨l⟩ u)
    (h2 : CapsFrame u ⟨[e]⟩ v) : CapsFrame t ⟨l ++ [e]⟩ v := by
  refine ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, fun p i c hc => ?_⟩
  rw [h2.2.2 p i _ (h1.2.2 p i c hc), commit_slot?_any_append hn]
  generalize ((⟨l⟩ : WriteSet).slot? p i).any (·.owner?.isNone) = x
  generalize ((⟨[e]⟩ : WriteSet).slot? p i).any (·.owner?.isNone) = y
  cases x <;> cases y <;> rfl

/-- The counts of capabilities before any write-back. -/
theorem commit_capsFrame_nil (t : objects.ObjectTable) : CapsFrame t ⟨[]⟩ t :=
  ⟨rfl, rfl, fun _ _ _ hc => by rw [hc]; rfl⟩

/-- The entry of place `k` of a buffer, below `len`: the key and the copy of
that place of the code. -/
theorem commit_entry {ws : objects.WriteSet} {B : WriteSet} (hr : WriteSetRepr ws B) {k : Nat}
    (hk : k < ws.len.val) (h1 : k < ws.keys.val.length) (h2 : k < ws.copies.val.length) :
    B.entries[k]? = some (keyOf ws.keys.val[k], copyOf ws.copies.val[k]) := by
  rw [writeSetRepr_getElem? hr, entryAt]
  simp only [hk, ↓reduceIte, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]
  rfl

/-- The backward function of the six slices that the loop of `write_back`
carries. -/
abbrev SlicesBack : Type :=
  Slice objects.ProcessSlot → Slice objects.ObjectSlot → Slice objects.ObjectSlot →
    Slice objects.ObjectSlot → Slice objects.ObjectSlot → Slice objects.CapabilityEntry →
    (Slice objects.ProcessSlot) × (Slice objects.ObjectSlot) × (Slice objects.ObjectSlot) ×
      (Slice objects.ObjectSlot) × (Slice objects.ObjectSlot) × (Slice objects.CapabilityEntry)

/-- The invariant of the loop of `write_back` after the first `k` entries of
the buffer `B`, from the table `t0` and the counters `audit0`: the slices
are given back as they are (the backward function is the identity), the
table is the write-back of the first `k` entries, the counters count those
entries against `t0`, and the counts of capabilities follow `CapsFrame` of
those entries. -/
def CommitInv (B : WriteSet) (t0 : objects.ObjectTable) (audit0 : objects.Audit)
    (back : SlicesBack) (x : objects.ObjectTable) (audit : objects.Audit) (k : Nat) : Prop :=
  (∀ s5 s6 s7 s8 s9 s10, back s5 s6 s7 s8 s9 s10 = (s5, s6, s7, s8, s9, s10)) ∧
    tableOf x = (⟨B.entries.take k⟩ : WriteSet).result (tableOf t0) ∧
    auditOf audit = (B.entries.take k).foldl (fun a e => a.count (tableOf t0) e.1 e.2)
      (auditOf audit0) ∧
    CapsFrame t0 ⟨B.entries.take k⟩ x

theorem commitInv_end {B : WriteSet} {t0 : objects.ObjectTable} {audit0 : objects.Audit}
    {back : SlicesBack} {x : objects.ObjectTable} {audit : objects.Audit} {k : Nat}
    (hl : B.entries.length ≤ k) (h : CommitInv B t0 audit0 back x audit k) :
    CommitInv B t0 audit0 back x audit B.entries.length := by
  have e : B.entries.take k = B.entries.take B.entries.length := by
    rw [List.take_of_length_le hl, List.take_of_length_le (Nat.le_refl _)]
  unfold CommitInv at h ⊢
  rw [← e]; exact h

/-- The loop of `write_back` from place `index`, with the invariant there:
the invariant after every entry of the buffer. Invariant: `CommitInv`;
measure: $64 -$ the place. -/
theorem write_back_loop_spec (ws : objects.WriteSet) (B : WriteSet) (t0 : objects.ObjectTable)
    (audit0 : objects.Audit) (hr : WriteSetRepr ws B) (hw : B.WellFormed (tableOf t0))
    (hf : B.Fits (tableOf t0)) (back : SlicesBack) (c : objects.Capacities) (i : U64)
    (s : Slice objects.ProcessSlot) (s1 s2 s3 s4 : Slice objects.ObjectSlot)
    (os : objects.ObjectSlot) (a : Std.Array objects.Counts 6#usize) (qr : objects.QuotaRecord)
    (s5 : Slice objects.CapabilityEntry) (audit : objects.Audit) (index : Usize) (hU : Usize64)
    (h : CommitInv B t0 audit0 back ⟨c, i, s, s1, s2, s3, s4, s5, os, a, qr⟩ audit index.val) :
    objects.write_set.WriteSet.write_back_loop back ws c i s s1 s2 s3 s4 s5 os a qr audit index
      ⦃ c' i' s' s1' s2' s3' s4' s5' os' a' qr' audit' back' =>
        CommitInv B t0 audit0 back' ⟨c', i', s', s1', s2', s3', s4', s5', os', a', qr'⟩ audit'
          B.entries.length ⦄ := by
  unfold objects.write_set.WriteSet.write_back_loop
  apply loop.spec_decr_nat
    (measure := fun (x : SlicesBack × objects.Capacities × U64 × Slice objects.ProcessSlot ×
      Slice objects.ObjectSlot × Slice objects.ObjectSlot × Slice objects.ObjectSlot ×
      Slice objects.ObjectSlot × Slice objects.CapabilityEntry × objects.ObjectSlot ×
      Std.Array objects.Counts 6#usize × objects.QuotaRecord × objects.Audit × Usize) =>
      64 - x.2.2.2.2.2.2.2.2.2.2.2.2.2.val)
    (inv := fun x => CommitInv B t0 audit0 x.1
      ⟨x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1,
        x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.1,
        x.2.2.2.2.2.2.2.2.2.2.2.1⟩
      x.2.2.2.2.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2.2.2.2.2.val)
  · rintro ⟨back, c, i, s, s1, s2, s3, s4, s5, os, a, qr, audit, index⟩ hinv
    dsimp only at hinv ⊢
    unfold objects.write_set.WriteSet.write_back_loop.body
    simp only [write_set_capacity_eq]
    by_cases h1 : index < ws.len
    · have h64 : index < 64#usize := by have := hr.1; simp only [W] at this; scalar_tac
      have hk : index.val < ws.len.val := by scalar_tac
      have hk64 : index.val < 64 := by scalar_tac
      have hlen : index.val < B.entries.length := by rw [writeSetRepr_length hr]; exact hk
      obtain ⟨hb, ht, ha, hc⟩ := hinv
      simp only [h1, h64, ↓reduceIte]
      step*
      have he : B.entries[index.val] = (keyOf wk, copyOf wc) := by
        have := commit_entry hr hk (by simp; omega) (by simp; omega)
        rw [List.getElem?_eq_getElem hlen, Option.some.injEq] at this
        rw [this, wk_post, wc_post]
      have hmem : (keyOf wk, copyOf wc) ∈ B.entries := he ▸ List.getElem_mem hlen
      have hfit : Copy.fits (tableOf ⟨c, i, s, s1, s2, s3, s4, s5, os, a, qr⟩) (keyOf wk)
          (copyOf wc) = true := by
        rw [ht, fits_result]; exact hw.2.2 _ hmem
      have hrec : ∀ p j x, keyOf wk = .slot p j → copyOf wc = .slot x → p ≠ .process →
          x.record = .zero := by
        intro p j x e1 e2 hp
        rw [e1, e2] at hmem
        exact commit_record_zero hw hf hmem hp
      step with store_spec _ audit wk wc hfit hrec hU
      step*
      have hn := commit_nodup_take hw.2.1 (index.val + 1)
      rw [commit_take_succ hlen, he] at hn
      have hnm : keyOf wk ∉ (B.entries.take index.val).map (·.1) := by
        have := commit_not_mem_take hw.2.1 hlen
        rwa [he] at this
      refine ⟨⟨?_, ?_, ?_, ?_⟩, by omega⟩
      · intro x1 x2 x3 x4 x5 x6
        simp only [commit_inPlace_apply table_post, hb]
      · show tableOf table = _
        rw [table_post1, ht, index1_post, commit_take_succ hlen, he, result_append_single]
      · rw [table_post2, ht, commit_count_result hnm, ha, index1_post, commit_take_succ hlen, he,
          List.foldl_append]
        rfl
      · rw [index1_post, commit_take_succ hlen, he]
        exact commit_capsFrame_append hn hc table_post3
    · have hl : B.entries.length ≤ index.val := by rw [writeSetRepr_length hr]; scalar_tac
      simp only [h1, ↓reduceIte]
      exact spec_of_eq rfl (commitInv_end hl hinv)
  · exact h

/-- `WriteSet::write_back`: every entry of a well-formed buffer whose copies
fit the table written back in its order, `WriteSet.result`, with the audit
counts of every entry against the table before the commit; the pools
written in place, and the counts of capabilities of `CapsFrame`. -/
theorem write_back_spec (ws : objects.WriteSet) (B : WriteSet) (t : objects.ObjectTable)
    (audit : objects.Audit) (hr : WriteSetRepr ws B) (hw : B.WellFormed (tableOf t))
    (hf : B.Fits (tableOf t)) (hU : Usize64) :
    objects.write_set.WriteSet.write_back ws t audit ⦃ t' back audit' =>
      InPlace t back ∧ tableOf t' = B.result (tableOf t) ∧
        auditOf audit' = B.entries.foldl (fun a e => a.count (tableOf t) e.1 e.2) (auditOf audit) ∧
        CapsFrame t B t' ⦄ := by
  unfold objects.write_set.WriteSet.write_back
  have h0 : B.entries.take (0#usize : Usize).val = [] := by simp
  have hinit : CommitInv B t audit (fun s5 s6 s7 s8 s9 s10 => (s5, s6, s7, s8, s9, s10))
      ⟨t.capacities, t.first, t.processes, t.threads, t.endpoints, t.notifications,
        t.device_grants, t.capability_tables, t.directory, t.counts, t.kernel⟩ audit
      (0#usize : Usize).val := by
    unfold CommitInv
    rw [h0]
    exact ⟨fun _ _ _ _ _ _ => rfl, rfl, rfl, commit_capsFrame_nil t⟩
  step with write_back_loop_spec ws B t audit hr hw hf _ _ _ _ _ _ _ _ _ _ _ _ _ _ hU hinit
  obtain ⟨hb, ht, ha, hc⟩ := c_post
  rw [List.take_of_length_le (Nat.le_refl _)] at ht ha hc
  exact ⟨fun t1 => by simp only [hb], ht, ha, hc⟩

/-- `WriteSet::commit`: the statement `WriteSetCommit`. At an armed point,
`InjectedFault` with the table and the
counters unchanged; otherwise the table and the counters of
`WriteSet.commit` (`write_back_spec`); the buffer empty in both outcomes,
the pools written in place, and on a success the counts of capabilities of
`CapsFrame`. -/
theorem commit_spec (ws : objects.WriteSet) (B : WriteSet) (t : objects.ObjectTable)
    (audit : objects.Audit) (point : objects.FaultPoint) (hr : WriteSetRepr ws B)
    (hw : B.WellFormed (tableOf t)) (hf : B.Fits (tableOf t)) (hU : Usize64) :
    objects.write_set.WriteSet.commit ws t audit point ⦃ r buffer' t' back audit' =>
      WriteSetRepr buffer' .empty ∧ InPlace t back ∧ (r = .Ok () → CapsFrame t B t') ∧
        Writes (fun (t, a) (T, A) => tableOf t = T ∧ auditOf a = A) (fun _ _ => True)
          (errorOf · = ·) (t, audit) r (t', audit')
          ((B.commit (tableOf t) (auditOf audit) point.armed).map (·, ())) ⦄ := by
  unfold objects.write_set.WriteSet.commit
  by_cases ha : point.armed
  · simp only [ha, ↓reduceIte, spec_ok, uncurry'_pair]
    refine ⟨writeSetRepr_empty ws, fun _ => rfl, fun h => (by cases h), ?_⟩
    simp only [WriteSet.commit, ↓reduceIte, Except.map, writes_err_error, errorOf, and_self]
  · have ha' : point.armed = false := by simpa using ha
    simp only [ha', Bool.false_eq_true, ↓reduceIte]
    step with write_back_spec ws B t audit hr hw hf hU
    refine ⟨writeSetRepr_empty ws, fun t2 => by simp only [commit_inPlace_apply table1_post],
      fun _ => table1_post3, ?_⟩
    simp only [WriteSet.commit, Bool.false_eq_true, ↓reduceIte, Except.map, writes_ok_ok,
      true_and]
    exact ⟨table1_post1, table1_post2⟩

end Krepi.Proofs.Objects.Refinement
