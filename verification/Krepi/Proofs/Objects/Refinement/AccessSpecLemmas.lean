module

public import Krepi.Spec.Objects.WriteSet
import Mathlib.Util.CountHeartbeats

/-!
# Objects: lemmas about the pools, slots and buffers of the specification

Facts of the specification of the `objects` component that the refinement
proofs of its read entries share, for general tables and buffers. The
module imports no generated definitions and no statement of a target, so it
is built once and not again for every mutant of the code.

- The states of slots: `freeState` and `allocatedState`, the tests that
  the code makes on a state, with `isFree_eq_freeState`,
  `owner?_isSome_eq_allocatedState` and `owner?_isNone_eq_allocatedState`;
  `liveAt_eq`.
- Pool numbers: `offset_lt`, `offset_inj`, `poolAt` (the pool of a
  place), `poolAt_offset`, `find?_offset_eq`, `poolNumbered` (the pool of a number for a first
  pool number), `poolOf?_eq_poolNumbered` and `poolNumbered_eq` (the pool
  of a number as the code computes it, by its distance from the first
  number).
- Kinds: `pool?_kind`.
- Buffers: `find?_of_findIdx?` and `find?_none_of_findIdx?` (the copy of a
  key from the place of its first occurrence among the keys),
  `update_eq_set` (with distinct keys, the update of a key is the update of
  its one place), `keys_eq_map`, `contains_eq_findIdx?_isSome` (the test
  of `WriteSet.stage` as a search).
-/

@[expose] public section

open Krepi.Spec.Objects

namespace Krepi.Proofs.Objects.Refinement

/-! ## The states of slots -/

/-- Whether a state is free: the test of `Slot.isFree`. -/
def freeState : SlotState → Bool
  | .free => true
  | _ => false

/-- Whether a state is allocated: the test of `(Slot.owner? s).isSome`. -/
def allocatedState : SlotState → Bool
  | .allocated _ => true
  | _ => false

theorem isFree_eq_freeState (s : Slot) : s.isFree = freeState s.state := by
  rcases s with ⟨st, g, r⟩; cases st <;> rfl

theorem owner?_isSome_eq_allocatedState (s : Slot) :
    s.owner?.isSome = allocatedState s.state := by
  rcases s with ⟨st, g, r⟩; cases st <;> rfl

theorem owner?_isNone_eq_allocatedState (s : Slot) :
    s.owner?.isNone = !allocatedState s.state := by
  rcases s with ⟨st, g, r⟩; cases st <;> rfl

/-- `Slot.liveAt` as the test of the state and the comparison of the
generations. -/
theorem liveAt_eq (s : Slot) (g : UInt64) :
    s.liveAt g = (allocatedState s.state && s.generation == g) := by
  rw [Slot.liveAt, owner?_isSome_eq_allocatedState]

/-! ## Pool numbers -/

theorem offset_lt (p : Pool) : p.offset < 6 := by
  cases p <;> decide

theorem offset_inj {p q : Pool} (h : p.offset = q.offset) : p = q := by
  cases p <;> cases q <;> first | rfl | (simp [Pool.offset] at h)

/-- The pool of a place in the order of the pool numbers: none at or beyond
6. -/
def poolAt : Nat → Option Pool
  | 0 => some .process
  | 1 => some .thread
  | 2 => some .endpoint
  | 3 => some .notification
  | 4 => some .deviceDirectory
  | 5 => some .deviceGrant
  | _ => none

theorem poolAt_offset (p : Pool) : poolAt p.offset = some p := by
  cases p <;> rfl

/-- The pool whose number is `n` in a table whose first pool number is
`first`: `ObjectTable.poolOf?` reads only the first pool number. -/
def poolNumbered (first n : UInt64) : Option Pool :=
  Pool.all.find? fun p => first.toNat + p.offset == n.toNat

theorem poolOf?_eq_poolNumbered (t : ObjectTable) (n : UInt64) :
    t.poolOf? n = poolNumbered t.first n := rfl

/-- The pool of a place, found among the pools by its offset. -/
theorem find?_offset_eq (m : Nat) : Pool.all.find? (fun p => p.offset == m) = poolAt m := by
  rcases m with _ | _ | _ | _ | _ | _ | m <;> rfl

/-- The pool of a number as the code finds it: none below the first number,
otherwise the pool of the place that is its distance from the first. -/
theorem poolNumbered_eq (first n : UInt64) :
    poolNumbered first n =
      if n.toNat < first.toNat then none else poolAt (n.toNat - first.toNat) := by
  unfold poolNumbered
  by_cases h : n.toNat < first.toNat
  · simp only [h, ↓reduceIte, List.find?_eq_none, beq_iff_eq]
    intro p _; omega
  · simp only [h, ↓reduceIte]
    rw [← find?_offset_eq]
    congr 1; funext p
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; omega

/-! ## Kinds -/

/-- The pool of the kind of a pool's objects is that pool. -/
theorem pool?_kind (p : Pool) : p.kind.pool? = some p := by
  cases p <;> rfl

/-! ## Buffers -/

theorem keys_eq_map (B : WriteSet) : B.keys = B.entries.map (·.1) := rfl

/-- The test of `WriteSet.stage` as the search of `position`. -/
theorem contains_eq_findIdx?_isSome (l : List Key) (k : Key) :
    l.contains k = (l.findIdx? (· == k)).isSome := by
  rw [List.findIdx?_isSome, List.contains_eq_any_beq]
  congr 1; funext x
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact eq_comm

/-- The copy of a key at the place of its first occurrence among the keys. -/
theorem find?_of_findIdx? {B : WriteSet} {k : Key} {j : Nat}
    (h : B.keys.findIdx? (· == k) = some j) :
    ∃ hj : j < B.entries.length, B.entries[j].1 = k ∧ B.find? k = some B.entries[j].2 := by
  rw [List.findIdx?_eq_some_iff_getElem] at h
  obtain ⟨hj, hk, hbefore⟩ := h
  have hl : j < B.entries.length := by simpa [WriteSet.keys] using hj
  have hk' : B.entries[j].1 = k := by simpa [WriteSet.keys] using hk
  refine ⟨hl, hk', ?_⟩
  have hf : B.entries.find? (·.1 == k) = some B.entries[j] := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simp [hk'], j, hl, rfl, fun i hi => ?_⟩
    have := hbefore i hi
    simpa [WriteSet.keys] using this
  simp only [WriteSet.find?, hf, Option.map_some]

/-- A key that no key of the buffer equals has no copy. -/
theorem find?_none_of_findIdx? {B : WriteSet} {k : Key}
    (h : B.keys.findIdx? (· == k) = none) : B.find? k = none := by
  rw [List.findIdx?_eq_none_iff] at h
  simp only [WriteSet.find?, Option.map_eq_none_iff, List.find?_eq_none]
  intro e he
  have := h e.1 (List.mem_map_of_mem he)
  simpa using this

/-- With distinct keys, the update of a key is the update of its one place.
-/
theorem update_eq_set {B : WriteSet} {k : Key} {j : Nat} (hn : B.keys.Nodup)
    (hj : j < B.entries.length) (hk : B.entries[j].1 = k) (c : Copy) :
    B.update k c = ⟨B.entries.set j (k, c)⟩ := by
  simp only [WriteSet.update, WriteSet.mk.injEq]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_set]
  by_cases hij : j = i
  · subst hij; simp [hk]
  · simp only [hij, ↓reduceIte, beq_iff_eq, ite_eq_right_iff]
    intro he
    exfalso
    have hl : i < B.entries.length := by simpa using h1
    have := (List.Nodup.getElem_inj (xs := B.keys) hn (i := i) (j := j)
      (hi := by simpa [WriteSet.keys] using hl) (hj := by simpa [WriteSet.keys] using hj)).1
      (by simp [WriteSet.keys, he, hk])
    exact hij this.symm

end Krepi.Proofs.Objects.Refinement
