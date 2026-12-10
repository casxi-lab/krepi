module

public import Krepi.Spec.Objects.Table
import Mathlib.Util.CountHeartbeats

/-!
# Objects: specification lemmas of building a table and choosing a slot

Lemmas about the specification alone, `Krepi.Spec.Objects.Table`, for the
refinement proofs of `ObjectTable::new` and `ObjectTable::choose`. The
module imports no generated definitions and no statement, so it is built
once and not again for every mutant of the code.

- `firstFree`: the lowest index from `lo` below `hi` whose slot of a list of
  slots is free, none at an index that the list does not hold; the search of
  `ObjectTable.lowestFree` read on the list of a pool. Its one-step lemmas,
  the cases of the search loops of the code: `firstFree_end` (the range is
  empty), `firstFree_beyond` (the list holds no slot from `lo` on),
  `firstFree_found` (the slot at `lo` is free) and `firstFree_next` (it is
  not: the answer is the one from `lo + 1`).
- `lowestFree_eq_firstFree`: below the capacity of its pool,
  `ObjectTable.lowestFree` is `firstFree` of the list of the pool, through
  `table_find?_congr` (two searches whose tests agree on the list agree).
- `table_fits_iff`: `Storage.fits` as the five equalities of the sizes of
  the storage and the capacities.
-/

@[expose] public section

open Krepi.Spec.Objects

namespace Krepi.Proofs.Objects.Refinement

/-! ## The lowest free slot of a list -/

/-- The lowest index from `lo` below `hi` whose slot of the list `l` is free,
none when no index of the range holds a free slot of the list. -/
def firstFree (l : List Slot) (lo hi : Nat) : Option Nat :=
  (List.range' lo (hi - lo)).find? fun i =>
    match l[i]? with
    | some s => s.isFree
    | none => false

/-- An empty range has no free slot. -/
theorem firstFree_end {l : List Slot} {lo hi : Nat} (h : hi ≤ lo) : firstFree l lo hi = none := by
  rw [firstFree, Nat.sub_eq_zero_of_le h]; rfl

/-- The search stops at `lo` when its slot is free. -/
theorem firstFree_found {l : List Slot} {lo hi : Nat} (h : lo < hi) (hl : lo < l.length)
    (hf : l[lo].isFree = true) : firstFree l lo hi = some lo := by
  rw [firstFree, show hi - lo = (hi - (lo + 1)) + 1 by omega, List.range'_succ, List.find?_cons,
    List.getElem?_eq_getElem hl]
  simp only [hf]

/-- The search passes `lo` when its slot is not free. -/
theorem firstFree_next {l : List Slot} {lo hi : Nat} (h : lo < hi) (hl : lo < l.length)
    (hf : l[lo].isFree = false) : firstFree l lo hi = firstFree l (lo + 1) hi := by
  rw [firstFree, show hi - lo = (hi - (lo + 1)) + 1 by omega, List.range'_succ, List.find?_cons,
    List.getElem?_eq_getElem hl]
  simp only [hf]
  rfl

/-- The list holds no slot from `lo` on, so none of the range is free. -/
theorem firstFree_beyond {l : List Slot} {lo hi : Nat} (hl : l.length ≤ lo) :
    firstFree l lo hi = none := by
  rw [firstFree, List.find?_eq_none]
  intro i hi
  rw [List.mem_range'_1] at hi
  rw [List.getElem?_eq_none (by omega)]
  simp

/-- Two searches of a list whose tests agree on every item of the list
agree. -/
theorem table_find?_congr {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.find?_cons, List.find?_cons, h a List.mem_cons_self,
      ih fun x hx => h x (List.mem_cons_of_mem a hx)]

/-- Below the capacity of the pool, `lowestFree` reads the list of the pool:
every slot number of the range is below the capacity, where `slot?` is the
item of the list. -/
theorem lowestFree_eq_firstFree (t : ObjectTable) (p : Pool) (lo hi : Nat)
    (h : hi ≤ t.capacity p) : t.lowestFree p lo hi = firstFree (t.pools.get p).slots lo hi := by
  unfold ObjectTable.lowestFree firstFree
  apply table_find?_congr
  intro i hi'
  rw [List.mem_range'_1] at hi'
  have hlt : i < t.capacity p := by omega
  simp only [ObjectTable.slot?, hlt, ↓reduceIte]
  rfl

/-! ## The sizes of the storage -/

/-- The storage fits the capacities exactly when each of its five sizes is
the capacity of its pool. -/
theorem table_fits_iff (st : Storage) (c : Capacities) :
    st.fits c = true ↔ st.processes = c.capacity .process ∧ st.threads = c.capacity .thread ∧
      st.endpoints = c.capacity .endpoint ∧ st.notifications = c.capacity .notification ∧
      st.deviceGrants = c.capacity .deviceGrant := by
  simp only [Storage.fits, Bool.and_eq_true, beq_iff_eq, and_assoc]

end Krepi.Proofs.Objects.Refinement
