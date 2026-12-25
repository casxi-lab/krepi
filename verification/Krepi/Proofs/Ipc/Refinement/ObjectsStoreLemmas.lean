module

public import Krepi.SpecProperties.Objects.Invariants
public import Krepi.Proofs.Ipc.Refinement.ObjectsLemmas
public import Krepi.Proofs.Objects.Refinement.CommitSpecLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.WriteSetLemmas

/-!
# IPC: the write-back of one item into the object table

The functions of the `objects` component that write a slot, a count of
capabilities or an item of a buffer into the table. `modifySlot` is the table
with one slot changed; `set_slot_eq` and `set_capability_count_eq` give the
table of the code as such a table, `tableOf_modifySlot_*` and
`countIn_modifySlot` what the representation and the counts read of it.
`store_spec` holds for every key and every copy: `StoredItem` states the table,
the audit counters, the entries (`EntriesFrame`) and the counts of capabilities
(`CountsFrame`) after it.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Ipc Krepi.Spec.Objects Krepi.Statements
open Krepi.Statements.Ipc.Caps (storedEntry storedCount isEntry)
open Krepi.Statements.Ipc.Objects Krepi.Proofs.Objects Krepi.Proofs.Objects.Refinement

namespace Krepi.Proofs.Ipc.Refinement.ObjectsLemmas

/-! ## An item of a slice changed -/

section Slices

variable {α : Type}

/-- A slice with the item of place `i` changed by `f`, the slice itself at or
beyond its length. -/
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

/-- A field of the items of a list, one of them changed. -/
theorem map_modify_getElem? {γ : Type} {l : List α} {i : Nat} {f : α → α} {k : α → γ} {u : γ → γ}
    (h : ∀ a, k (f a) = u (k a)) (j : Nat) :
    ((l.modify i f)[j]?).map k = if j = i then ((l[i]?).map k).map u else (l[j]?).map k := by
  rw [List.getElem?_modify]
  by_cases hj : j = i
  · subst hj; cases l[j]? <;> simp [h]
  · cases l[j]? <;> simp [hj, Ne.symm hj]

end Slices

/-! ## A slot of the table changed -/

/-- The table with slot `i` of pool `p` changed: by `g` in the process pool, by
`f` in another carved pool, and the slot of the device directory by `d`. -/
def modifySlot (t : objects.ObjectTable) (p : objects.Pool) (i : Nat)
    (g : objects.ProcessSlot → objects.ProcessSlot)
    (f d : objects.ObjectSlot → objects.ObjectSlot) : objects.ObjectTable :=
  match p with
  | .Process => { t with processes := modifySlice t.processes i g }
  | .Thread => { t with threads := modifySlice t.threads i f }
  | .Endpoint => { t with endpoints := modifySlice t.endpoints i f }
  | .Notification => { t with notifications := modifySlice t.notifications i f }
  | .DeviceDirectory => { t with directory := d t.directory }
  | .DeviceGrant => { t with device_grants := modifySlice t.device_grants i f }

/-- The backward function of the entries that write the table in place. -/
def backTo (t t' : objects.ObjectTable) : objects.ObjectTable :=
  { t' with
    capacities := t.capacities, first := t.first, directory := t.directory, counts := t.counts,
    kernel := t.kernel }

theorem inPlace_backTo (t : objects.ObjectTable) : InPlace t (backTo t) := fun _ => rfl

theorem poolOf_surj (P : Pool) : ∃ p, poolOf p = P := by
  cases P
  exacts [⟨.Process, rfl⟩, ⟨.Thread, rfl⟩, ⟨.Endpoint, rfl⟩, ⟨.Notification, rfl⟩,
    ⟨.DeviceDirectory, rfl⟩, ⟨.DeviceGrant, rfl⟩]

section Modify

variable {t : objects.ObjectTable} {p : objects.Pool} {i : Nat}
  {g : objects.ProcessSlot → objects.ProcessSlot} {f d : objects.ObjectSlot → objects.ObjectSlot}

theorem modifySlot_rest : (modifySlot t p i g f d).capacities = t.capacities ∧
    (modifySlot t p i g f d).capability_tables = t.capability_tables := by
  cases p <;> exact ⟨rfl, rfl⟩

/-- The counts of capabilities when the change of a slot is `u` on its count. -/
theorem countIn_modifySlot {u : U64 → U64}
    (hg : p = .Process → ∀ s, (g s).capabilities = u s.capabilities)
    (hf : p ≠ .DeviceDirectory → ∀ s, (f s).capabilities = u s.capabilities)
    (hd : p = .DeviceDirectory → (d t.directory).capabilities =
      if i = 0 then u t.directory.capabilities else t.directory.capabilities)
    (q : objects.Pool) (j : Nat) :
    countIn (modifySlot t p i g f d) q j =
      if poolOf q = poolOf p ∧ j = i then (countIn t p i).map u else countIn t q j := by
  by_cases hq : q = p
  · subst hq
    cases q
    case Process =>
      simp only [countIn, modifySlot, modifySlice_val, true_and]
      exact map_modify_getElem? (hg rfl) j
    case DeviceDirectory =>
      simp only [countIn, modifySlot, true_and, hd rfl]
      by_cases hi : i = 0 <;> by_cases hj : j = 0
      · simp only [hi, hj, ↓reduceIte, Option.map_some]
      · simp only [hi, hj, ↓reduceIte]
      · simp only [hi, hj, Ne.symm hi, ↓reduceIte]
      · simp only [hi, hj, ↓reduceIte, Option.map_none, ite_self]
    all_goals
      simp only [countIn, modifySlot, modifySlice_val, true_and]
      exact map_modify_getElem? (hf nofun) j
  · rw [ite_eq_right fun e => hq (poolOf_inj.1 e.1)]
    cases p <;> cases q <;> first | rfl | exact absurd rfl hq

/-- The counts of capabilities of `countIn` are those of the storage. -/
theorem storedCount_of_countIn {t' : objects.ObjectTable} {u : U64 → U64}
    (h : ∀ q j, countIn t' q j =
      if poolOf q = poolOf p ∧ j = i then (countIn t p i).map u else countIn t q j)
    (Q : Pool) (j : Nat) :
    storedCount t' Q j =
      if Q = poolOf p ∧ j = i then ((countIn t p i).map u).elim 0 (·.val)
      else storedCount t Q j := by
  obtain ⟨q, rfl⟩ := poolOf_surj Q
  rw [← countIn_elim, h]
  split
  · rfl
  · rw [countIn_elim]

/-- A change that the representation of a slot does not read. -/
theorem tableOf_modifySlot_same (hg : ∀ s, processSlotOf (g s) = processSlotOf s)
    (hf : ∀ s, objectSlotOf (f s) = objectSlotOf s)
    (hd : objectSlotOf (d t.directory) = objectSlotOf t.directory) :
    tableOf (modifySlot t p i g f d) = tableOf t := by
  have hm : ∀ {α : Type} (l : List α) (h : α → α) (k : α → Slot), (∀ a, k (h a) = k a) →
      (l.modify i h).map k = l.map k := fun l h k e => List.ext_getElem? fun j => by
    rw [List.getElem?_map, map_modify_getElem? (u := id) e, List.getElem?_map]
    split
    · next hj => rw [hj, Option.map_id, id]
    · rfl
  cases p <;>
    simp only [tableOf, modifySlot, modifySlice_val, hm _ _ _ hg, hm _ _ _ hf, hd]

/-- A change that gives the slot `S` whatever the slot was. -/
theorem tableOf_modifySlot_set {S : Slot} (hi : i < (tableOf t).capacity (poolOf p))
    (hg : p = .Process → ∀ s, processSlotOf (g s) = S)
    (hf : p ≠ .Process → ∀ s, objectSlotOf (f s) = S)
    (hd : p ≠ .Process → objectSlotOf (d t.directory) = S) :
    tableOf (modifySlot t p i g f d) = (tableOf t).setSlot (poolOf p) i S := by
  rw [setSlot_of_lt _ hi]
  cases p
  case Process =>
    simp only [tableOf, modifySlot, modifySlice_val, commit_map_modify _ _ _ _ _ (hg rfl)]; rfl
  case DeviceDirectory =>
    have h0 : i = 0 := by
      simp only [ObjectTable.capacity, poolOf, Capacities.capacity] at hi; omega
    simp only [tableOf, modifySlot, hd nofun, h0]; rfl
  all_goals
    simp only [tableOf, modifySlot, modifySlice_val, commit_map_modify _ _ _ _ _ (hf nofun)]; rfl

end Modify

/-! ## The count of capabilities of a slot written -/

theorem set_object_count_eq (slots : Slice objects.ObjectSlot) (i : Usize) (n : U64) :
    objects.table.set_object_count slots i n =
      ok (modifySlice slots i.val ({ · with capabilities := n })) := by
  unfold objects.table.set_object_count
  by_cases h : i < Slice.len slots
  · have hl : i.val < slots.val.length := by scalar_tac
    simp only [h, ↓reduceIte, slice_index_mut_eq hl, bind_ok, uncurry_apply_pair,
      modifySlice_eq_set hl]
  · simp only [h, ↓reduceIte, modifySlice_of_le (s := slots) (i := i.val) (by scalar_tac)]

theorem set_process_count_eq (slots : Slice objects.ProcessSlot) (i : Usize) (n : U64) :
    objects.table.set_process_count slots i n =
      ok (modifySlice slots i.val ({ · with capabilities := n })) := by
  unfold objects.table.set_process_count
  by_cases h : i < Slice.len slots
  · have hl : i.val < slots.val.length := by scalar_tac
    simp only [h, ↓reduceIte, slice_index_mut_eq hl, bind_ok, uncurry_apply_pair,
      modifySlice_eq_set hl]
  · simp only [h, ↓reduceIte, modifySlice_of_le (s := slots) (i := i.val) (by scalar_tac)]

/-- `ObjectTable::set_capability_count`: the count of a slot beyond its pool is
nowhere, and the device directory has slot 0 alone. -/
theorem set_capability_count_eq (t : objects.ObjectTable) (p : objects.Pool) (i : U32) (n : U64) :
    objects.table.ObjectTable.set_capability_count t p i n =
      ok (modifySlot t p i.val ({ · with capabilities := n }) ({ · with capabilities := n })
        (fun s => if i.val = 0 then { s with capabilities := n } else s), backTo t) := by
  have h0 : UScalar.cast .Usize i = 0#usize ↔ i.val = 0 := by
    rw [UScalar.eq_equiv, u32_cast_usize_val]; rfl
  unfold objects.table.ObjectTable.set_capability_count
  simp only [lift, bind_ok]
  cases p
  case DeviceDirectory =>
    simp only [h0, modifySlot]
    by_cases h : i.val = 0 <;> simp only [h, ↓reduceIte] <;> rfl
  all_goals
    simp only [set_process_count_eq, set_object_count_eq, u32_cast_usize_val, bind_ok, modifySlot]
    rfl

/-- `ObjectTable::set_capability_count`: the count of a slot that the pool has
is `n`, and nothing else changes. -/
@[step] theorem set_capability_count_spec (t : objects.ObjectTable) (p : objects.Pool) (i : U32)
    (n : U64) :
    objects.table.ObjectTable.set_capability_count t p i n ⦃ t' back =>
      InPlace t back ∧ tableOf t' = tableOf t ∧ t'.capacities = t.capacities ∧
        t'.capability_tables = t.capability_tables ∧
        ∀ q j, storedCount t' q j =
          if q = poolOf p ∧ j = i.val ∧ (countIn t p i.val).isSome then n.val
          else storedCount t q j ⦄ := by
  refine spec_of_eq (set_capability_count_eq t p i n) ⟨inPlace_backTo t,
    tableOf_modifySlot_same (fun _ => rfl) (fun _ => rfl) ?_, modifySlot_rest.1,
    modifySlot_rest.2, fun q j => ?_⟩
  · split <;> rfl
  · rw [storedCount_of_countIn (countIn_modifySlot (u := fun _ => n) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ => by split <;> rfl))]
    by_cases h : q = poolOf p ∧ j = i.val
    · obtain ⟨rfl, rfl⟩ := h
      rw [← countIn_elim]
      cases countIn t p i.val <;> simp
    · have h' : ¬ (q = poolOf p ∧ j = i.val ∧ (countIn t p i.val).isSome) :=
        fun e => h ⟨e.1, e.2.1⟩
      simp only [h, h', ↓reduceIte]

/-! ## A slot written -/

/-- A slot of a carved pool other than the process pool after `set_object`
writes `new`: its count of capabilities is cleared when `new` is not allocated. -/
def objectWrite (new : objects.Slot) (s : objects.ObjectSlot) : objects.ObjectSlot :=
  { state := new.state, generation := new.generation,
    capabilities := if allocatedState (stateOf new.state) then s.capabilities else 0#u64 }

/-- The same of a slot of the process pool, which keeps a record, after
`set_process`. -/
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

/-- The table with `new` written into slot `i` of pool `p`; the device
directory keeps its count of capabilities. -/
def writeSlot (t : objects.ObjectTable) (p : objects.Pool) (i : Nat) (new : objects.Slot) :
    objects.ObjectTable :=
  modifySlot t p i (processWrite new) (objectWrite new)
    ({ · with state := new.state, generation := new.generation })

/-- `ObjectTable::set_slot`, whatever the pool and the place. -/
theorem set_slot_eq (t : objects.ObjectTable) (p : objects.Pool) (i : Usize) (new : objects.Slot) :
    objects.table.ObjectTable.set_slot t p i new = ok (writeSlot t p i.val new, backTo t) := by
  unfold objects.table.ObjectTable.set_slot
  cases p <;> simp only [set_process_eq, set_object_eq, bind_ok] <;> rfl

/-- A slot as pool `P` holds it: only a process slot has a record. -/
def slotAs (P : Pool) (s : Slot) : Slot := if P = .process then s else { s with record := .zero }

/-- The copy of a key as the table holds it. -/
def copyAs : Key → Copy → Copy
  | .slot P _, .slot s => .slot (slotAs P s)
  | _, c => c

section WriteSlot

variable {t : objects.ObjectTable} {p : objects.Pool} {i : Nat} (new : objects.Slot)

theorem tableOf_writeSlot (hi : i < (tableOf t).capacity (poolOf p)) :
    tableOf (writeSlot t p i new) =
      (tableOf t).setSlot (poolOf p) i (slotAs (poolOf p) (slotOf new)) := by
  have hr : p ≠ .Process →
      slotAs (poolOf p) (slotOf new) = { slotOf new with record := .zero } := fun h =>
    ite_eq_right fun e => h ((poolOf_inj (b := .Process)).1 e)
  refine tableOf_modifySlot_set hi (fun h s => ?_) (fun h s => ?_) (fun h => ?_)
  · subst h; rfl
  · rw [hr h]; rfl
  · rw [hr h]; rfl

theorem storedCount_writeSlot (Q : Pool) (j : Nat) :
    storedCount (writeSlot t p i new) Q j =
      if (Q ≠ .deviceDirectory ∧ allocatedState (stateOf new.state) = false) ∧
        Q = poolOf p ∧ j = i then 0 else storedCount t Q j := by
  rw [writeSlot, storedCount_of_countIn (countIn_modifySlot (u := fun c =>
    if poolOf p = .deviceDirectory ∨ allocatedState (stateOf new.state) = true then c else 0#u64)
    (fun h s => ?_) (fun h s => ?_) fun h => ?_)]
  · by_cases h : Q = poolOf p ∧ j = i
    · obtain ⟨rfl, rfl⟩ := h
      rw [← countIn_elim]
      by_cases hc : poolOf p = .deviceDirectory ∨ allocatedState (stateOf new.state) = true
      · have hc' :
            ¬ (poolOf p ≠ .deviceDirectory ∧ allocatedState (stateOf new.state) = false) := by
          rintro ⟨h1, h2⟩
          rcases hc with h | h
          · exact h1 h
          · rw [h2] at h; cases h
        simp only [hc, hc', false_and, and_self, ↓reduceIte, Option.map_id_fun', id]
      · have hc' : poolOf p ≠ .deviceDirectory ∧ allocatedState (stateOf new.state) = false :=
          ⟨fun h => hc (.inl h), Bool.eq_false_iff.2 fun h => hc (.inr h)⟩
        simp only [hc', ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        cases countIn t p j <;> rfl
    · simp only [h, and_false, ↓reduceIte]
  · subst h; simp [processWrite, poolOf]
  · have hp : poolOf p ≠ .deviceDirectory := fun e =>
      h ((poolOf_inj (b := .DeviceDirectory)).1 e)
    simp only [objectWrite, hp, false_or]
  · subst h; simp [poolOf]

end WriteSlot

/-! ## The audit counters -/

/-- The audit counts of one pool of the code. -/
def auditCountsOf (a : objects.AuditCounts) : AuditCounts := ⟨word64 a.occupied, word64 a.released⟩

/-- The audit counters of a CPU: the counts of each pool, in the order of `Pool`. -/
def auditOf (a : objects.Audit) : Audit :=
  let c := fun i => (a.pools.val.map auditCountsOf).getD i ⟨0, 0⟩
  ⟨c 0, c 1, c 2, c 3, c 4, c 5⟩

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

/-- The counters of the code are determined by those of the specification. -/
theorem auditOf_inj {a b : objects.Audit} (h : auditOf a = auditOf b) : a = b := by
  have hv : a.pools.val = b.pools.val := by
    refine List.ext_getElem (by simp) fun n h1 h2 => ?_
    have hn : n < 6 := by simpa using h1
    obtain ⟨P, hP⟩ : ∃ P : Pool, n = P.offset := by
      rcases n with _ | _ | _ | _ | _ | _ | n
      exacts [⟨.process, rfl⟩, ⟨.thread, rfl⟩, ⟨.endpoint, rfl⟩, ⟨.notification, rfl⟩,
        ⟨.deviceDirectory, rfl⟩, ⟨.deviceGrant, rfl⟩, by omega]
    have he := congrArg (PerPool.get · P) h
    simp only [auditOf_get _ P hP h1, auditOf_get _ P hP h2, auditCountsOf, AuditCounts.mk.injEq,
      word64_inj] at he
    generalize a.pools.val[n] = x at he
    generalize b.pools.val[n] = y at he
    cases x; cases y
    simp only at he
    rw [he.1, he.2]
  cases a; cases b
  rw [objects.Audit.mk.injEq, Array.eq_iff]
  exact hv

/-- `count`: the counters after the write-back of a copy in state `new` over a
slot in state `old` of the pool. -/
theorem count_spec (audit : objects.Audit) (pool : objects.Pool) (old new : objects.SlotState) :
    objects.table.count audit pool old new ⦃ a' =>
      auditOf a' = auditStep (auditOf audit) (poolOf pool) (stateOf old) (stateOf new) ⦄ := by
  obtain ⟨i, hi, hv, hl⟩ := spec_iff.1 (pool_index_spec pool)
  have hb : i.val < audit.pools.val.length := by simp; omega
  have h1 := objects_eq_of_spec (Array.index_usize_spec audit.pools i hb)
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

/-! ## What the write-back of items does to the storage of the capabilities -/

/-- The words that the items `l` hold for entry `i` of process slot `p`. -/
def entryAmong (l : List (objects.WriteKey × objects.WriteCopy)) (p i : Nat) :
    Option objects.CapabilityEntry :=
  ((l.find? (isEntry p i ·.1)).map (·.2)).bind entryOfCopy

theorem entryAmong_single (k : objects.WriteKey) (c : objects.WriteCopy) (p i : Nat) :
    entryAmong [(k, c)] p i = if isEntry p i k then entryOfCopy c else none := by
  by_cases h : isEntry p i k <;> simp [entryAmong, h]

/-- The write-back of the items `l` over the storage of `t`: an entry of the
tables that they hold is written, and every other one stays. -/
def EntriesFrame (t : objects.ObjectTable) (l : List (objects.WriteKey × objects.WriteCopy))
    (t' : objects.ObjectTable) : Prop :=
  t'.capacities = t.capacities ∧
    t'.capability_tables.val.length = t.capability_tables.val.length ∧
    ∀ p i, storedEntry t' p i = (storedEntry t p i).map fun x =>
      if p < t.capacities.processes.val then (entryAmong l p i).getD x else x

/-- The write-back of the copies of `B` over the counts of capabilities of `t`:
the count of a slot written not allocated is cleared, never that of the device
directory, and every other one stays. -/
def CountsFrame (t : objects.ObjectTable) (B : WriteSet) (t' : objects.ObjectTable) : Prop :=
  ∀ q i, storedCount t' q i =
    if q ≠ .deviceDirectory ∧ ((tableOf t).slot? q i).isSome ∧
      (B.slot? q i).any (·.owner?.isNone) then 0 else storedCount t q i

/-- The table `t'` and the counters `audit'` after the write-back of the copy
`c` of the key `k` over `t` and `audit`. -/
structure StoredItem (t : objects.ObjectTable) (audit : objects.Audit) (k : objects.WriteKey)
    (c : objects.WriteCopy) (t' : objects.ObjectTable) (audit' : objects.Audit) : Prop where
  table : tableOf t' = (tableOf t).writeBack (keyOf k) (copyAs (keyOf k) (copyOf c))
  audit : auditOf audit' = (auditOf audit).count (tableOf t) (keyOf k) (copyOf c)
  entries : EntriesFrame t [(k, c)] t'
  counts : CountsFrame t ⟨[(keyOf k, copyOf c)]⟩ t'

theorem entriesFrame_same {t t' : objects.ObjectTable}
    {l : List (objects.WriteKey × objects.WriteCopy)} (hc : t'.capacities = t.capacities)
    (hs : t'.capability_tables = t.capability_tables) (hl : ∀ p i, entryAmong l p i = none) :
    EntriesFrame t l t' := by
  refine ⟨hc, by rw [hs], fun p i => ?_⟩
  simp only [hl, Option.getD_none, ite_self, Option.map_id_fun', id, storedEntry, hc, hs]

/-- An item that is not the copy of a slot under the key of a slot. -/
theorem storedItem_other {t t' : objects.ObjectTable} {audit : objects.Audit}
    {k : objects.WriteKey} {c : objects.WriteCopy}
    (hs : ∀ P I S, (keyOf k, copyOf c) ≠ (.slot P I, .slot S))
    (ht : tableOf t' = (tableOf t).writeBack (keyOf k) (copyOf c))
    (he : EntriesFrame t [(k, c)] t') (hc : storedCount t' = storedCount t) :
    StoredItem t audit k c t' audit := by
  refine ⟨?_, ?_, he, fun q i => ?_⟩
  · rw [ht]
    generalize keyOf k = K at hs
    generalize copyOf c = C at hs
    cases K <;> cases C <;> first | rfl | exact absurd rfl (hs _ _ _)
  · generalize keyOf k = K at hs
    generalize copyOf c = C at hs
    cases K <;> cases C <;> first | rfl | exact absurd rfl (hs _ _ _)
  · rw [commit_slot?_single_other hs, hc]
    simp only [Option.any_none, Bool.false_eq_true, and_false, ↓reduceIte]

/-- The places of two entries of the tables differ. -/
theorem entry_place_inj {n p q i j : Nat} (hi : i < n) (hj : j < n) :
    p * n + i = q * n + j ↔ p = q ∧ i = j := by
  refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
  have h1 := congrArg (· % n) h
  simp only [Nat.add_comm _ i, Nat.add_comm _ j, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi,
    Nat.mod_eq_of_lt hj] at h1
  subst h1
  exact ⟨Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel h), rfl⟩

/-- An entry written at its place in the storage. -/
theorem entriesFrame_entry {t t' : objects.ObjectTable} (p i : U32) (x : objects.CapabilityEntry)
    (hc : t'.capacities = t.capacities)
    (hs : t'.capability_tables =
      if p.val < t.capacities.processes.val ∧ i.val < t.capacities.capability_slots.val then
        modifySlice t.capability_tables (p.val * t.capacities.capability_slots.val + i.val)
          fun _ => x
      else t.capability_tables) :
    EntriesFrame t [(.Entry p i, .Entry x)] t' := by
  refine ⟨hc, ?_, fun q j => ?_⟩
  · rw [hs]; split
    · rw [modifySlice_val, List.length_modify]
    · rfl
  · simp only [storedEntry, hc, hs, entryAmong_single, isEntry, entryOfCopy, Bool.and_eq_true,
      beq_iff_eq]
    by_cases hj : j < t.capacities.capability_slots.val
    · by_cases hw : p.val < t.capacities.processes.val ∧ i.val < t.capacities.capability_slots.val
      · simp only [hj, hw, and_self, ↓reduceIte, modifySlice_val, List.getElem?_modify,
          entry_place_inj hw.2 hj]
        cases t.capability_tables.val[q * t.capacities.capability_slots.val + j]? with
        | none => rfl
        | some y =>
          by_cases he : p.val = q ∧ i.val = j
          · obtain ⟨rfl, rfl⟩ := he; simp [hw.1]
          · simp [he]
      · have he : ¬ (q < t.capacities.processes.val ∧ p.val = q ∧ i.val = j) := by
          rintro ⟨h1, rfl, rfl⟩; exact hw ⟨h1, hj⟩
        simp only [hj, hw, ↓reduceIte]
        cases t.capability_tables.val[q * t.capacities.capability_slots.val + j]? with
        | none => rfl
        | some y =>
          by_cases h1 : q < t.capacities.processes.val
          · have h2 : ¬ (p.val = q ∧ i.val = j) := fun h => he ⟨h1, h⟩
            simp [h1, h2]
          · simp [h1]
    · simp only [hj, ↓reduceIte, Option.map_none]

/-! ## The write-back of one item -/

/-- `ObjectTable::store_slot`: a slot beyond its pool is not written. -/
theorem store_slot_spec (t : objects.ObjectTable) (audit : objects.Audit) (p : objects.Pool)
    (i : U32) (new : objects.Slot) :
    objects.table.ObjectTable.store_slot t audit p i new ⦃ t' back audit' =>
      InPlace t back ∧ StoredItem t audit (.Slot p i) (.Slot new) t' audit' ⦄ := by
  have hn : ∀ q j, entryAmong [(.Slot p i, .Slot new)] q j = none := fun q j => by
    rw [entryAmong_single]; simp [isEntry]
  have hm := slotIn_map t p i.val
  obtain ⟨v, hv, rfl⟩ := spec_iff.1 (view_spec t)
  unfold objects.table.ObjectTable.store_slot
  simp only [hv, bind_ok, slot_in_eq]
  cases ho : slotIn (viewTable v) p i.val with
  | none =>
    rw [ho, Option.map_none] at hm
    simp only [spec_ok, uncurry'_pair]
    refine ⟨fun _ => rfl, ⟨?_, ?_, entriesFrame_same rfl rfl hn, fun q j => ?_⟩⟩
    · refine (table_ext (setSlot_caps ..) (setSlot_first ..) (setSlot_kernel ..) (fun q => ?_)
        fun q => counts_setSlot ..).symm
      rw [slots_setSlot]
      split
      · next h =>
        rw [ObjectTable.slot?, ite_eq_left h.2] at hm
        rw [h.1, List.set_eq_of_length_le (List.getElem?_eq_none_iff.1 hm.symm)]
      · rfl
    · simp only [keyOf, copyOf, Audit.count, ← hm]
    · rw [keyOf, copyOf, commit_slot?_single]
      by_cases h : poolOf p = q ∧ i.val = j
      · obtain ⟨rfl, rfl⟩ := h
        simp only [← hm, Option.isSome_none, Bool.false_eq_true, false_and, and_false, ↓reduceIte]
      · simp only [h, ↓reduceIte, Option.any_none, Bool.false_eq_true, and_false]
  | some old =>
    rw [ho, Option.map_some] at hm
    obtain ⟨a', ha, hv'⟩ := spec_iff.1 (count_spec audit p old.state new.state)
    simp only [ha, bind_ok, lift, set_slot_eq, uncurry_apply_pair, u32_cast_usize_val, spec_ok,
      uncurry'_pair]
    refine ⟨fun _ => rfl, ⟨tableOf_writeSlot new (commit_lt_of_slot? (by rw [← hm]; rfl)), ?_,
      entriesFrame_same modifySlot_rest.1 modifySlot_rest.2 hn, fun q j => ?_⟩⟩
    · rw [hv']; exact (commit_count_slot hm.symm (auditOf audit) (slotOf new)).symm
    · rw [storedCount_writeSlot, keyOf, copyOf, commit_slot?_single]
      by_cases h : poolOf p = q ∧ i.val = j
      · obtain ⟨rfl, rfl⟩ := h
        simp only [← hm, and_self, and_true, ↓reduceIte, Option.isSome_some, Option.any_some,
          owner?_isNone_eq_allocatedState, slotOf, Bool.not_eq_true', true_and]
      · have h' : ¬ (q = poolOf p ∧ j = i.val) := fun e => h ⟨e.1.symm, e.2.symm⟩
        simp only [h, h', and_false, ↓reduceIte, Option.any_none, Bool.false_eq_true]

/-- The table with the counts of the place of a pool replaced. -/
theorem tableOf_setCounts (t : objects.ObjectTable) (P : Pool) (i : Usize) (hi : i.val = P.offset)
    (c : objects.Counts) :
    tableOf { t with counts := t.counts.set i c } = (tableOf t).setCounts P (countsOf c) := by
  have hl : t.counts.val.length = 6 := by simp
  cases P <;> simp only [Pool.offset] at hi <;>
    simp [tableOf, ObjectTable.setCounts, PerPool.set, PerPool.get, Array.set_val_eq, hi,
      List.getD_eq_getElem?_getD, hl]

/-- `ObjectTable::store`, for every key and every copy: a copy of another kind
than its key, a slot beyond its pool and an entry beyond the tables are not
written. -/
theorem store_spec (t : objects.ObjectTable) (audit : objects.Audit) (key : objects.WriteKey)
    (copy : objects.WriteCopy) (hU : Usize64) :
    objects.table.ObjectTable.store t audit key copy ⦃ t' back audit' =>
      InPlace t back ∧ StoredItem t audit key copy t' audit' ⦄ := by
  unfold objects.table.ObjectTable.store
  cases key <;> cases copy <;> dsimp only
  case Slot.Slot p i new =>
    obtain ⟨⟨t', back, a'⟩, hx, hb, hs⟩ := spec_iff.1 (store_slot_spec t audit p i new)
    simp only [hx, bind_ok, uncurry_apply_pair, spec_ok, uncurry'_pair]
    exact ⟨fun t2 => by simp only [hb _], hs⟩
  case Counts.Counts p c =>
    obtain ⟨i, hi, hv, hl⟩ := spec_iff.1 (pool_index_spec p)
    have hu := objects_eq_of_spec (Array.update_spec t.counts i c (by simp; omega))
    simp only [hi, hu, bind_ok, spec_ok, uncurry'_pair]
    exact ⟨fun _ => rfl, storedItem_other (by simp [keyOf]) (tableOf_setCounts t _ i hv c)
      (entriesFrame_same rfl rfl fun q j => by rw [entryAmong_single]; simp [isEntry]) rfl⟩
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
          simp only [hl, ↓reduceIte, objects_eq_of_spec (Slice.update_spec _ n x hl'), bind_ok,
            spec_ok, uncurry'_pair]
          refine ⟨fun _ => rfl, storedItem_other (by simp [keyOf]) rfl
            (entriesFrame_entry p i x rfl ?_) rfl⟩
          rw [ite_eq_left hc, ← hnv, modifySlice_eq_set hl']
        · simp only [hl, ↓reduceIte, spec_ok, uncurry'_pair]
          refine ⟨fun _ => rfl, storedItem_other (by simp [keyOf]) rfl
            (entriesFrame_entry p i x rfl ?_) rfl⟩
          rw [ite_eq_left hc, modifySlice_of_le (by scalar_tac)]
      · simp only [hp, hi, ↓reduceIte, spec_ok, uncurry'_pair]
        exact ⟨fun _ => rfl, storedItem_other (by simp [keyOf]) rfl
          (entriesFrame_entry p i x rfl (ite_eq_right fun h => hi h.2).symm) rfl⟩
    · simp only [hp, ↓reduceIte, spec_ok, uncurry'_pair]
      exact ⟨fun _ => rfl, storedItem_other (by simp [keyOf]) rfl
        (entriesFrame_entry p i x rfl (ite_eq_right fun h => hp h.1).symm) rfl⟩
  all_goals
    simp only [spec_ok, uncurry'_pair]
    exact ⟨fun _ => rfl, storedItem_other (by simp [keyOf, copyOf]) rfl (entriesFrame_same rfl rfl
      fun q j => by rw [entryAmong_single]; simp [isEntry, entryOfCopy]) rfl⟩

end Krepi.Proofs.Ipc.Refinement.ObjectsLemmas
