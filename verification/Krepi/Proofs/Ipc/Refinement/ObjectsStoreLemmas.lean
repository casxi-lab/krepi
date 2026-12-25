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
    (g : objects.ProcessSlot → objects.ProcessSlot) (f d : objects.ObjectSlot → objects.ObjectSlot) :
    objects.ObjectTable :=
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
      if Q = poolOf p ∧ j = i then ((countIn t p i).map u).elim 0 (·.val) else storedCount t Q j := by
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
    tableOf_modifySlot_same (fun _ => rfl) (fun _ => rfl) ?_, modifySlot_rest.1, modifySlot_rest.2, fun q j => ?_⟩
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

end Krepi.Proofs.Ipc.Refinement.ObjectsLemmas
