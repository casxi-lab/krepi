module

public import Krepi.Statements.Capabilities.WriteEntries
public import Krepi.Proofs.Capabilities.Refinement.ObjectsLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Capabilities: the write-set buffer

What a write-set buffer holds, on the values of the code, and the functions
of the buffer of the `objects` component as equations on it:

- `heldCopy`, the copy under a key, with `heldEntry`, `heldSlot`,
  `heldCounts` and `heldRecord`, what it holds;
- `putCopy`, the buffer with the copy of a key replaced, and `pushItem`, the
  buffer with an item of the table added at its end: these are the only
  changes that the code makes to a buffer;
- what a reader sees after each of them: `heldCopy_putCopy`,
  `heldCopy_pushItem`, and the same of `heldEntry` and of `readEntry`, with
  the keys (`keysOf_putCopy`, `keysOf_pushItem`) and the items that stay
  (`kept_putCopy`, `kept_pushItem`);
- the same of the buffer of the specification that a buffer stands for
  (`writeSetRepr_*`);
- the functions: `write_set_position_spec`, `entry_eq`, `slot_eq`,
  `record_eq`, `set_entry_eq`, `set_record_eq`, `stage_in_eq`, `stage_eq`.

Every key of the code is one key of the specification (`keyOf_inj`), so the
lemmas name an item by `keyOf`.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Capabilities Krepi.Spec.Objects Krepi.Statements
open Krepi.Statements.Capabilities (itemsOf keysOf Kept isEntry readEntry storedEntry itemKey)
open Krepi.Statements.Capabilities.Objects Krepi.Proofs.Objects.Refinement

namespace Krepi.Proofs.Capabilities.Refinement

/-! ## The items of a buffer -/

theorem itemsOf_getElem? (ws : objects.WriteSet) (j : Nat) :
    (itemsOf ws)[j]? = if j < ws.len.val then
      (ws.keys.val[j]?).bind fun k => (ws.copies.val[j]?).map fun c => (k, c) else none := by
  rw [itemsOf, List.getElem?_take]
  split
  · rw [List.zip_eq_zipWith, List.getElem?_zipWith']
    cases ws.keys.val[j]? <;> cases ws.copies.val[j]? <;> rfl
  · rfl

theorem keysOf_eq (ws : objects.WriteSet) :
    keysOf ws = (ws.keys.val.take ws.len.val).map keyOf := by
  have hl : ws.keys.val.length ≤ ws.copies.val.length := by simp
  rw [keysOf, itemsOf, show (fun x : objects.WriteKey × objects.WriteCopy => keyOf x.1) =
    keyOf ∘ Prod.fst from rfl, ← List.map_map, List.map_take, List.map_fst_zip hl]

theorem keysOf_length (ws : objects.WriteSet) : (keysOf ws).length = min ws.len.val 64 := by
  simp [keysOf_eq]

/-- The place of the first item under a key. -/
def placeOf (ws : objects.WriteSet) (K : Key) : Option Nat := (keysOf ws).findIdx? (· == K)

/-- The copy that a buffer holds under a key, none when it does not hold the
key. -/
def heldCopy (ws : objects.WriteSet) (K : Key) : Option objects.WriteCopy :=
  ((itemsOf ws).find? (keyOf ·.1 == K)).map (·.2)

theorem placeOf_eq_none {ws : objects.WriteSet} {K : Key} :
    placeOf ws K = none ↔ K ∉ keysOf ws := by
  rw [placeOf, List.findIdx?_eq_none_iff]
  exact ⟨fun h hm => by simpa using h K hm, fun h x hx => by
    rw [beq_eq_false_iff_ne]; exact fun e => h (e ▸ hx)⟩

theorem placeOf_lt {ws : objects.WriteSet} {K : Key} {j : Nat} (h : placeOf ws K = some j) :
    j < ws.len.val ∧ j < 64 := by
  have := (List.findIdx?_eq_some_iff_getElem.1 h).1
  rw [keysOf_length] at this
  omega

theorem keysOf_placeOf {ws : objects.WriteSet} {K : Key} {j : Nat} (h : placeOf ws K = some j) :
    (keysOf ws)[j]? = some K := by
  obtain ⟨hl, hk, -⟩ := List.findIdx?_eq_some_iff_getElem.1 h
  rw [List.getElem?_eq_getElem hl]
  simpa using hk

theorem objects_find?_eq {α : Type} (l : List α) (p : α → Bool) :
    l.find? p = (l.findIdx? p).bind (l[·]?) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.find?_cons, List.findIdx?_cons]
    cases p a
    · simp only [Bool.false_eq_true, ↓reduceIte, ih]
      cases l.findIdx? p <;> rfl
    · rfl

theorem heldCopy_eq (ws : objects.WriteSet) (K : Key) :
    heldCopy ws K = (placeOf ws K).bind (ws.copies.val[·]?) := by
  have hp : placeOf ws K = (itemsOf ws).findIdx? (keyOf ·.1 == K) := by
    rw [placeOf, keysOf, List.findIdx?_map]; rfl
  rw [heldCopy, objects_find?_eq, ← hp]
  cases h : placeOf ws K with
  | none => rfl
  | some j =>
    obtain ⟨h1, h2⟩ := placeOf_lt h
    have hk : j < ws.keys.val.length := by simpa using h2
    have hc : j < ws.copies.val.length := by simpa using h2
    simp only [Option.bind_some, itemsOf_getElem?, h1, ↓reduceIte, List.getElem?_eq_getElem hk,
      List.getElem?_eq_getElem hc, Option.map_some]

/-- The copy under a key is that at its place. -/
theorem heldCopy_of_placeOf {ws : objects.WriteSet} {K : Key} {j : Nat}
    (h : placeOf ws K = some j) :
    ∃ hj : j < ws.copies.val.length, heldCopy ws K = some ws.copies.val[j] := by
  have hj : j < ws.copies.val.length := by simpa using (placeOf_lt h).2
  exact ⟨hj, by rw [heldCopy_eq, h, Option.bind_some, List.getElem?_eq_getElem hj]⟩

theorem heldCopy_eq_none {ws : objects.WriteSet} {K : Key} :
    heldCopy ws K = none ↔ K ∉ keysOf ws := by
  rw [← placeOf_eq_none]
  cases h : placeOf ws K with
  | none => simp [heldCopy_eq, h]
  | some j =>
    obtain ⟨hj, hc⟩ := heldCopy_of_placeOf h
    simp [hc]

theorem heldCopy_isSome {ws : objects.WriteSet} {K : Key} :
    (heldCopy ws K).isSome = true ↔ K ∈ keysOf ws := by
  rw [Option.isSome_iff_ne_none, ne_eq, heldCopy_eq_none, Decidable.not_not]

/-! ## What the copies hold -/

/-- The words of entry `i` of the table of process slot `p` that a buffer
holds as a copy. -/
def heldEntry (ws : objects.WriteSet) (p i : Nat) : Option objects.CapabilityEntry :=
  (((itemsOf ws).find? (isEntry p i ·.1)).map (·.2)).bind entryOfCopy

/-- The copy of slot `i` of a pool that a buffer holds. -/
def heldSlot (ws : objects.WriteSet) (p : objects.Pool) (i : Nat) : Option objects.Slot :=
  (heldCopy ws (.slot (poolOf p) i)).bind slotOfCopy

/-- The copy of the counts of a pool that a buffer holds. -/
def heldCounts (ws : objects.WriteSet) (p : objects.Pool) : Option objects.Counts :=
  (heldCopy ws (.counts (poolOf p))).bind countsOfCopy

/-- The quota record in the copy that a buffer holds under a key. -/
def heldRecord (ws : objects.WriteSet) (k : objects.WriteKey) : Option objects.QuotaRecord :=
  (heldCopy ws (keyOf k)).bind recordOfCopy

theorem isEntry_eq {p i : Nat} (hi : i < 2 ^ 32) (k : objects.WriteKey) :
    isEntry p i k = (keyOf k == itemKey (.entry p i)) := by
  rw [show (keyOf k == itemKey (.entry p i)) = decide (keyOf k = itemKey (.entry p i)) from rfl]
  cases k <;> simp only [isEntry, keyOf, itemKey, Key.other.injEq, reduceCtorEq, decide_false]
  case Other n =>
    have := u64_lt n
    rw [decide_eq_false (by omega)]
  case Entry q j =>
    have := u32_lt j
    rw [Bool.eq_iff_iff, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, decide_eq_true_eq]
    omega

theorem isEntry_eq_false {p i : Nat} (hi : ¬ i < 2 ^ 32) (k : objects.WriteKey) :
    isEntry p i k = false := by
  cases k <;> simp only [isEntry]
  case Entry q j =>
    have := u32_lt j
    rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
    omega

theorem objects_find_isEntry (ws : objects.WriteSet) (p i : Nat) :
    ((itemsOf ws).find? (isEntry p i ·.1)).map (·.2) =
      if i < 2 ^ 32 then heldCopy ws (itemKey (.entry p i)) else none := by
  by_cases hi : i < 2 ^ 32
  · simp only [hi, ↓reduceIte, heldCopy, isEntry_eq hi]
  · simp only [hi, ↓reduceIte, isEntry_eq_false hi, Option.map_eq_none_iff, List.find?_eq_none,
      Bool.false_eq_true, not_false_eq_true, implies_true]

/-- `heldEntry` by the copy under the key of the entry; a slot number of more
than 32 bits has no key. -/
theorem heldEntry_eq (ws : objects.WriteSet) (p i : Nat) :
    heldEntry ws p i =
      if i < 2 ^ 32 then (heldCopy ws (itemKey (.entry p i))).bind entryOfCopy else none := by
  rw [heldEntry, objects_find_isEntry]
  split <;> rfl

theorem heldEntry_val (ws : objects.WriteSet) (p i : U32) :
    heldEntry ws p.val i.val = (heldCopy ws (keyOf (.Entry p i))).bind entryOfCopy := by
  rw [heldEntry_eq, ite_eq_left (u32_lt i)]; rfl

/-- `readEntry` by the copy under the key of the entry: the copy when the
buffer holds the key, and the words of the table otherwise. -/
theorem readEntry_eq (t : objects.ObjectTable) (ws : objects.WriteSet) (p i : Nat) :
    readEntry t ws p i =
      if i < 2 ^ 32 ∧ itemKey (.entry p i) ∈ keysOf ws then heldEntry ws p i
      else storedEntry t p i := by
  have hm : (i < 2 ^ 32 ∧ itemKey (.entry p i) ∈ keysOf ws) ↔
      (((itemsOf ws).find? (isEntry p i ·.1)).map (·.2)).isSome = true := by
    rw [objects_find_isEntry]
    by_cases hi : i < 2 ^ 32
    · simp only [hi, true_and, ↓reduceIte, heldCopy_isSome]
    · simp only [hi, false_and, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]
  simp only [hm, readEntry, heldEntry]
  cases (itemsOf ws).find? (isEntry p i ·.1) with
  | none => rfl
  | some x =>
    obtain ⟨k, c⟩ := x
    cases c <;> rfl

/-! ## A copy replaced -/

/-- The buffer with the copy of the item of `k` replaced by `c`: nothing
changes when the buffer does not hold the key. -/
def putCopy (ws : objects.WriteSet) (k : objects.WriteKey) (c : objects.WriteCopy) :
    objects.WriteSet :=
  match placeOf ws (keyOf k) with
  | some j => { ws with copies := .from (ws.copies.val.set j c) (by simp) }
  | none => ws

theorem putCopy_of_not_mem {ws : objects.WriteSet} {k : objects.WriteKey}
    (h : keyOf k ∉ keysOf ws) (c : objects.WriteCopy) : putCopy ws k c = ws := by
  rw [putCopy, placeOf_eq_none.2 h]

/-- The buffer that the code writes at the place of a key. -/
theorem putCopy_eq_set {ws : objects.WriteSet} {k : objects.WriteKey} {a : Usize}
    (h : placeOf ws (keyOf k) = some a.val) (c : objects.WriteCopy) :
    putCopy ws k c = { ws with copies := ws.copies.set a c } := by
  rw [putCopy, h]; rfl

theorem putCopy_len (ws : objects.WriteSet) (k : objects.WriteKey) (c : objects.WriteCopy) :
    (putCopy ws k c).len = ws.len := by
  rw [putCopy]; split <;> rfl

theorem putCopy_keys (ws : objects.WriteSet) (k : objects.WriteKey) (c : objects.WriteCopy) :
    (putCopy ws k c).keys = ws.keys := by
  rw [putCopy]; split <;> rfl

theorem putCopy_copies (ws : objects.WriteSet) (k : objects.WriteKey) (c : objects.WriteCopy)
    (j : Nat) :
    (putCopy ws k c).copies.val[j]? =
      if placeOf ws (keyOf k) = some j then some c else ws.copies.val[j]? := by
  rw [putCopy]
  cases h : placeOf ws (keyOf k) with
  | none => simp only [reduceCtorEq, ↓reduceIte]
  | some i =>
    have hi : i < ws.copies.val.length := by simpa using (placeOf_lt h).2
    simp only [Array.from_val, Option.some.injEq]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, List.getElem?_set_self hi]
    · simp only [hij, ↓reduceIte, List.getElem?_set_ne hij]

@[simp] theorem keysOf_putCopy (ws : objects.WriteSet) (k : objects.WriteKey)
    (c : objects.WriteCopy) : keysOf (putCopy ws k c) = keysOf ws := by
  rw [keysOf_eq, keysOf_eq, putCopy_len, putCopy_keys]

/-- The items of a buffer after a write: the copy at the place of the key is
the new one. -/
theorem itemsOf_putCopy (ws : objects.WriteSet) (k : objects.WriteKey) (c : objects.WriteCopy)
    (j : Nat) :
    (itemsOf (putCopy ws k c))[j]? =
      if placeOf ws (keyOf k) = some j then ((itemsOf ws)[j]?).map fun x => (x.1, c)
      else (itemsOf ws)[j]? := by
  simp only [itemsOf_getElem?, putCopy_len, putCopy_keys, putCopy_copies]
  by_cases h : placeOf ws (keyOf k) = some j
  · obtain ⟨h1, h2⟩ := placeOf_lt h
    have hc : j < ws.copies.val.length := by simpa using h2
    simp only [h, h1, ↓reduceIte, List.getElem?_eq_getElem hc]
    cases ws.keys.val[j]? <;> rfl
  · simp only [h, ↓reduceIte]

/-- What a reader sees under a key after a write. -/
theorem heldCopy_putCopy (ws : objects.WriteSet) (k : objects.WriteKey) (c : objects.WriteCopy)
    (K : Key) :
    heldCopy (putCopy ws k c) K =
      if K = keyOf k ∧ K ∈ keysOf ws then some c else heldCopy ws K := by
  have hp : placeOf (putCopy ws k c) K = placeOf ws K := by
    simp only [placeOf, keysOf_putCopy]
  rw [heldCopy_eq, heldCopy_eq, hp]
  cases h : placeOf ws K with
  | none =>
    simp only [placeOf_eq_none.1 h, and_false, ↓reduceIte, Option.bind_none]
  | some j =>
    have hm : K ∈ keysOf ws := Decidable.not_not.1 fun hn => by
      rw [placeOf_eq_none.2 hn] at h; cases h
    simp only [hm, and_true, Option.bind_some, putCopy_copies]
    by_cases hK : K = keyOf k
    · subst hK; simp only [h, ↓reduceIte]
    · have hne : placeOf ws (keyOf k) ≠ some j := fun e => hK <| by
        have h1 := keysOf_placeOf h
        rw [keysOf_placeOf e] at h1
        exact (Option.some.inj h1).symm
      simp only [hK, hne, ↓reduceIte]

theorem heldCopy_putCopy_self {ws : objects.WriteSet} {k : objects.WriteKey}
    (h : keyOf k ∈ keysOf ws) (c : objects.WriteCopy) :
    heldCopy (putCopy ws k c) (keyOf k) = some c := by
  rw [heldCopy_putCopy, ite_eq_left ⟨rfl, h⟩]

theorem heldCopy_putCopy_ne (ws : objects.WriteSet) {k : objects.WriteKey} {K : Key}
    (h : K ≠ keyOf k) (c : objects.WriteCopy) :
    heldCopy (putCopy ws k c) K = heldCopy ws K := by
  rw [heldCopy_putCopy, ite_eq_right fun e => h e.1]

/-- The key of an entry is that of its process slot and its slot number. -/
theorem objects_entry_key {q j : Nat} (hj : j < 2 ^ 32) (p i : U32) :
    itemKey (.entry q j) = keyOf (.Entry p i) ↔ q = p.val ∧ j = i.val := by
  have := u32_lt i
  simp only [itemKey, keyOf, Key.other.injEq]
  omega

/-- The entries that a buffer holds after the write of one. -/
theorem heldEntry_putEntry (ws : objects.WriteSet) (p i : U32) (x : objects.CapabilityEntry)
    (q j : Nat) :
    heldEntry (putCopy ws (.Entry p i) (.Entry x)) q j =
      if (q = p.val ∧ j = i.val) ∧ keyOf (.Entry p i) ∈ keysOf ws then some x
      else heldEntry ws q j := by
  rw [heldEntry_eq, heldEntry_eq]
  by_cases hj : j < 2 ^ 32
  · simp only [hj, ↓reduceIte, heldCopy_putCopy]
    by_cases he : q = p.val ∧ j = i.val
    · have hk := (objects_entry_key hj p i).2 he
      rw [hk]
      by_cases hm : keyOf (.Entry p i) ∈ keysOf ws
      · simp only [he, hm, and_self, ↓reduceIte, Option.bind_some, entryOfCopy]
      · simp only [hm, and_false, ↓reduceIte]
    · have hk : itemKey (.entry q j) ≠ keyOf (.Entry p i) := fun e =>
        he ((objects_entry_key hj p i).1 e)
      simp only [hk, he, false_and, ↓reduceIte]
  · have he : ¬ (q = p.val ∧ j = i.val) := fun e => hj (e.2 ▸ u32_lt i)
    simp only [hj, he, false_and, ↓reduceIte]

/-- A write under a key that is not that of an entry changes no entry. -/
theorem heldEntry_putCopy_of_ne (ws : objects.WriteSet) {k : objects.WriteKey}
    (hk : ∀ p i, k ≠ .Entry p i) (c : objects.WriteCopy) (q j : Nat) :
    heldEntry (putCopy ws k c) q j = heldEntry ws q j := by
  rw [heldEntry_eq, heldEntry_eq]
  by_cases hj : j < 2 ^ 32
  · have hne : itemKey (.entry q j) ≠ keyOf k := fun e => by
      have h := isEntry_eq (p := q) hj k
      rw [e, beq_self_eq_true] at h
      cases k with
      | Entry p i => exact hk p i rfl
      | _ => cases h
    simp only [hj, ↓reduceIte, heldCopy_putCopy_ne ws hne]
  · simp only [hj, ↓reduceIte]

/-- What a write entry reads after the write of an entry. -/
theorem readEntry_putEntry (t : objects.ObjectTable) {ws : objects.WriteSet} {p i : U32}
    (h : keyOf (.Entry p i) ∈ keysOf ws) (x : objects.CapabilityEntry) (q j : Nat) :
    readEntry t (putCopy ws (.Entry p i) (.Entry x)) q j =
      if q = p.val ∧ j = i.val then some x else readEntry t ws q j := by
  rw [readEntry_eq, readEntry_eq, keysOf_putCopy, heldEntry_putEntry]
  by_cases he : q = p.val ∧ j = i.val
  · obtain ⟨rfl, rfl⟩ := he
    have hm : itemKey (.entry p.val i.val) ∈ keysOf ws := h
    simp only [u32_lt i, hm, h, and_self, ↓reduceIte]
  · simp only [he, false_and, ↓reduceIte]

theorem readEntry_putCopy_of_ne (t : objects.ObjectTable) (ws : objects.WriteSet)
    {k : objects.WriteKey} (hk : ∀ p i, k ≠ .Entry p i) (c : objects.WriteCopy) (q j : Nat) :
    readEntry t (putCopy ws k c) q j = readEntry t ws q j := by
  rw [readEntry_eq, readEntry_eq, keysOf_putCopy, heldEntry_putCopy_of_ne ws hk]

/-! ## An item added -/

/-- The buffer with the key `k` and the copy of its item in the table `t`
added at its end, as the staging of a new key leaves it when there is room. -/
def pushItem (t : objects.ObjectTable) (ws : objects.WriteSet) (k : objects.WriteKey) :
    objects.WriteSet :=
  { keys := ws.keys.set ws.len k
    copies := ws.copies.set ws.len (copyIn t k)
    len := Usize.wrapping_add ws.len 1#usize }

section Push

variable (t : objects.ObjectTable) {ws : objects.WriteSet} (hlen : ws.len.val < 64)
  (k : objects.WriteKey)
include hlen

theorem pushItem_len : (pushItem t ws k).len.val = ws.len.val + 1 := by
  have hs : 65 < UScalar.size .Usize := by
    rw [UScalar.size_def, UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  rw [pushItem, Usize.wrapping_add_val_eq, show (1#usize).val = 1 from rfl,
    Nat.mod_eq_of_lt (by omega)]

theorem itemsOf_pushItem : itemsOf (pushItem t ws k) = itemsOf ws ++ [(k, copyIn t k)] := by
  have hl : (itemsOf ws).length = ws.len.val := by simp [itemsOf]; omega
  refine List.ext_getElem? fun j => ?_
  rw [List.getElem?_append, itemsOf_getElem?, itemsOf_getElem?, pushItem_len t hlen k, hl]
  simp only [pushItem, Array.set_val_eq]
  by_cases hj : j < ws.len.val
  · simp only [hj, show j < ws.len.val + 1 by omega, ↓reduceIte,
      List.getElem?_set_ne (show ws.len.val ≠ j by omega)]
  · by_cases hj' : j = ws.len.val
    · subst hj'
      rw [List.getElem?_set_self (by simpa using hlen),
        List.getElem?_set_self (by simpa using hlen)]
      simp
    · simp only [hj, show ¬ j < ws.len.val + 1 by omega, ↓reduceIte]
      rw [List.getElem?_eq_none (by simp; omega)]

theorem keysOf_pushItem : keysOf (pushItem t ws k) = keysOf ws ++ [keyOf k] := by
  rw [keysOf, itemsOf_pushItem t hlen, List.map_append]; rfl

/-- What a reader sees under a key after an item is added: the copy that the
buffer held, and that of the table for the new key. -/
theorem heldCopy_pushItem (K : Key) :
    heldCopy (pushItem t ws k) K =
      (heldCopy ws K).or (if K = keyOf k then some (copyIn t k) else none) := by
  simp only [heldCopy, itemsOf_pushItem t hlen, List.find?_append]
  cases (itemsOf ws).find? (keyOf ·.1 == K) with
  | some x => rfl
  | none =>
    by_cases h : K = keyOf k
    · simp [h]
    · have h' : (keyOf k == K) = false := by rw [beq_eq_false_iff_ne]; exact fun e => h e.symm
      simp [h, h']

/-- The words that a write entry reads stay when an item is added, whatever
its key: the copy of an entry is that of the storage, which holds a table for
each process slot. -/
theorem readEntry_pushItem (hs : t.capability_tables.val.length =
      t.capacities.processes.val * t.capacities.capability_slots.val) (q j : Nat) :
    readEntry t (pushItem t ws k) q j = readEntry t ws q j := by
  rw [readEntry_eq, readEntry_eq, keysOf_pushItem t hlen, heldEntry_eq, heldEntry_eq]
  by_cases hj : j < 2 ^ 32
  · simp only [hj, true_and, ↓reduceIte, heldCopy_pushItem t hlen, List.mem_append,
      List.mem_singleton]
    by_cases hm : itemKey (.entry q j) ∈ keysOf ws
    · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (heldCopy_isSome.2 hm)
      simp only [hm, true_or, ↓reduceIte, hc, Option.some_or]
    · by_cases he : itemKey (.entry q j) = keyOf k
      · have hm' : keyOf k ∉ keysOf ws := he ▸ hm
        simp only [he, hm', or_true, ↓reduceIte, heldCopy_eq_none.2 hm', Option.none_or,
          Option.bind_some]
        have hk := isEntry_eq (p := q) hj k
        rw [he, beq_self_eq_true] at hk
        cases k with
        | Entry p i =>
          obtain ⟨rfl, rfl⟩ : p.val = q ∧ i.val = j := by simpa [isEntry] using hk
          simp only [copyIn, entryIn_eq_storedEntry hs]
          cases storedEntry t p.val i.val <;> rfl
        | _ => cases hk
      · simp only [hm, he, or_self, ↓reduceIte]
  · simp only [hj, false_and, ↓reduceIte]

end Push

/-! ## The items that stay -/

theorem kept_refl (ws : objects.WriteSet) (ks : List Key) : Kept ws ws ks :=
  fun _ _ c h => ⟨c, h, fun _ => rfl⟩

theorem kept_mono {ws ws' : objects.WriteSet} {ks ks' : List Key} (h : Kept ws ws' ks)
    (hs : ∀ k ∈ ks, k ∈ ks') : Kept ws ws' ks' := fun i k c hi => by
  obtain ⟨c', hc, he⟩ := h i k c hi
  exact ⟨c', hc, fun hk => he fun hm => hk (hs _ hm)⟩

theorem kept_trans {a b c : objects.WriteSet} {ks : List Key} (h : Kept a b ks)
    (h' : Kept b c ks) : Kept a c ks := fun i k x hi => by
  obtain ⟨x', hx, he⟩ := h i k x hi
  obtain ⟨x'', hx', he'⟩ := h' i k x' hx
  exact ⟨x'', hx', fun hk => (he' hk).trans (he hk)⟩

theorem kept_putCopy (ws : objects.WriteSet) (k : objects.WriteKey) (c : objects.WriteCopy) :
    Kept ws (putCopy ws k c) [keyOf k] := fun i k' c' hi => by
  rw [itemsOf_putCopy, hi]
  by_cases h : placeOf ws (keyOf k) = some i
  · have hk := keysOf_placeOf h
    rw [keysOf, List.getElem?_map, hi, Option.map_some, Option.some.injEq] at hk
    exact ⟨c, by simp only [h, ↓reduceIte, Option.map_some],
      fun hn => absurd hk (by simpa using hn)⟩
  · exact ⟨c', by simp only [h, ↓reduceIte], fun _ => rfl⟩

theorem kept_pushItem (t : objects.ObjectTable) {ws : objects.WriteSet} (hlen : ws.len.val < 64)
    (k : objects.WriteKey) (ks : List Key) : Kept ws (pushItem t ws k) ks := fun i k' c hi => by
  refine ⟨c, ?_, fun _ => rfl⟩
  have hl := (List.getElem?_eq_some_iff.1 hi).1
  rw [itemsOf_pushItem t hlen, List.getElem?_append_left hl, hi]

/-- The copy under a key that a call does not change stays. -/
theorem heldCopy_of_kept {ws ws' : objects.WriteSet} {ks : List Key} (h : Kept ws ws' ks) {K : Key}
    {c : objects.WriteCopy} (hc : heldCopy ws K = some c) (hK : K ∉ ks) :
    heldCopy ws' K = some c := by
  simp only [heldCopy, Option.map_eq_some_iff] at hc ⊢
  obtain ⟨⟨k, c⟩, hf, rfl⟩ := hc
  obtain ⟨hk, i, hi, he, hb⟩ := List.find?_eq_some_iff_getElem.1 hf
  have hk' : keyOf k = K := by simpa using hk
  obtain ⟨c', hc', hs⟩ := h i k c (by rw [List.getElem?_eq_getElem hi, he])
  obtain ⟨hi', he'⟩ := List.getElem?_eq_some_iff.1 hc'
  refine ⟨(k, c), List.find?_eq_some_iff_getElem.2 ⟨hk, i, hi', ?_, fun j hj => ?_⟩, rfl⟩
  · rw [he', hs (hk' ▸ hK)]
  · obtain ⟨d, hd, -⟩ := h j _ _ (List.getElem?_eq_getElem (Nat.lt_trans hj hi))
    have := hb j hj
    rw [(List.getElem?_eq_some_iff.1 hd).2]
    exact this

/-! ## The buffer of the specification -/

section Repr

variable {ws : objects.WriteSet} {B : WriteSet}

theorem writeSetRepr_entries (h : WriteSetRepr ws B) :
    B.entries = (itemsOf ws).map fun x => (keyOf x.1, copyOf x.2) := h.2

theorem writeSetRepr_len (h : WriteSetRepr ws B) : B.entries.length = ws.len.val := by
  have := h.1
  rw [writeSetRepr_entries h]; simp [itemsOf, W] at *; omega

/-- The keys of the buffer of the specification. -/
theorem writeSetRepr_keysOf (h : WriteSetRepr ws B) : B.keys = keysOf ws := by
  rw [WriteSet.keys, writeSetRepr_entries h, List.map_map]; rfl

theorem writeSetRepr_unique {B' : WriteSet} (h : WriteSetRepr ws B) (h' : WriteSetRepr ws B') :
    B = B' := by
  cases B; cases B'; congr; exact h.2.trans h'.2.symm

/-- The copy that the specification finds under a key. -/
theorem writeSetRepr_find? (h : WriteSetRepr ws B) (K : Key) :
    B.find? K = (heldCopy ws K).map copyOf := by
  rw [WriteSet.find?, writeSetRepr_entries h, List.find?_map, heldCopy, Option.map_map,
    Option.map_map]
  rfl

theorem writeSetRepr_slot? (h : WriteSetRepr ws B) (p : objects.Pool) (i : Nat) :
    B.slot? (poolOf p) i = (heldSlot ws p i).map slotOf := by
  rw [WriteSet.slot?, writeSetRepr_find? h, heldSlot]
  rcases heldCopy ws (.slot (poolOf p) i) with _ | c
  · rfl
  · cases c <;> rfl

theorem writeSetRepr_counts? (h : WriteSetRepr ws B) (p : objects.Pool) :
    B.counts? (poolOf p) = (heldCounts ws p).map countsOf := by
  rw [WriteSet.counts?, writeSetRepr_find? h, heldCounts]
  rcases heldCopy ws (.counts (poolOf p)) with _ | c
  · rfl
  · cases c <;> rfl

/-- In a well-formed buffer each copy is of the kind of its key. -/
theorem writeSetRepr_fits {T : ObjectTable} (h : WriteSetRepr ws B) (hw : B.WellFormed T) {K : Key}
    {c : objects.WriteCopy} (hc : heldCopy ws K = some c) : Copy.fits T K (copyOf c) = true := by
  have hf := writeSetRepr_find? h K
  rw [hc, Option.map_some, WriteSet.find?, Option.map_eq_some_iff] at hf
  obtain ⟨e, hm, hd⟩ := hf
  have hk : e.1 = K := by simpa using List.find?_some hm
  rw [← hk, ← hd]
  exact hw.2.2 e (List.mem_of_find?_eq_some hm)

/-- The record of the kernel domain and that of a process slot. -/
theorem writeSetRepr_record? {T : ObjectTable} (h : WriteSetRepr ws B) (hw : B.WellFormed T)
    {k : objects.WriteKey} (hk : k = .Kernel ∨ ∃ i, k = .Slot .Process i) :
    B.record? (keyOf k) = (heldRecord ws k).map recordOf := by
  rcases hk with rfl | ⟨i, rfl⟩
  · unfold WriteSet.record? heldRecord
    rw [writeSetRepr_find? h]
    simp only [keyOf]
    rcases hc : heldCopy ws .kernel with _ | c
    · rfl
    · cases c
      case Slot s => exact absurd (writeSetRepr_fits h hw hc) (by simp [copyOf, Copy.fits])
      all_goals rfl
  · unfold WriteSet.record? heldRecord
    rw [writeSetRepr_find? h]
    simp only [keyOf, poolOf]
    rcases hc : heldCopy ws (.slot .process i.val) with _ | c
    · rfl
    · cases c
      case Record r => exact absurd (writeSetRepr_fits h hw hc) (by simp [copyOf, Copy.fits])
      all_goals rfl

/-- A buffer whose items are those of `B`, place by place. -/
theorem writeSetRepr_of_getElem? (hw : ws.len.val ≤ 64)
    (h : ∀ j : Nat, B.entries[j]? = ((itemsOf ws)[j]?).map
      fun x : objects.WriteKey × objects.WriteCopy => (keyOf x.1, copyOf x.2)) :
    WriteSetRepr ws B := by
  refine ⟨hw, List.ext_getElem? fun j => ?_⟩
  rw [h j, ← List.getElem?_map]; rfl

/-- A copy replaced is the update of its key. -/
theorem writeSetRepr_putCopy (h : WriteSetRepr ws B) (hn : B.keys.Nodup) (k : objects.WriteKey)
    (c : objects.WriteCopy) :
    WriteSetRepr (putCopy ws k c) (B.update (keyOf k) (copyOf c)) := by
  refine writeSetRepr_of_getElem? (by rw [putCopy_len]; exact h.1) fun j => ?_
  rw [writeSetRepr_keysOf h] at hn
  simp only [WriteSet.update, writeSetRepr_entries h, List.getElem?_map, itemsOf_putCopy]
  rcases hj : (itemsOf ws)[j]? with _ | ⟨k', c'⟩
  · split <;> rfl
  · have hjk : (keysOf ws)[j]? = some (keyOf k') := by
      rw [keysOf, List.getElem?_map, hj]; rfl
    by_cases hp : placeOf ws (keyOf k) = some j
    · have he : keyOf k' = keyOf k := by
        rw [keysOf_placeOf hp] at hjk; exact (Option.some.inj hjk).symm
      simp only [hp, ↓reduceIte, Option.map_some, he, beq_self_eq_true]
    · have he : (keyOf k' == keyOf k) = false := by
        rw [beq_eq_false_iff_ne]
        intro e
        rw [e] at hjk
        have hm := List.mem_of_getElem? hjk
        cases hq : placeOf ws (keyOf k) with
        | none => exact placeOf_eq_none.1 hq hm
        | some i =>
          have hi := keysOf_placeOf hq
          have hl := (List.getElem?_eq_some_iff.1 hi).1
          exact hp (hq.trans (congrArg some
            ((List.Nodup.getElem?_inj hl hn).1 (hi.trans hjk.symm))))
      simp only [hp, he, Bool.false_eq_true, ↓reduceIte, Option.map_some]

/-- A copy that stands for the same copy leaves the buffer of the
specification as it is. -/
theorem writeSetRepr_putCopy_same (h : WriteSetRepr ws B) {k : objects.WriteKey}
    {c c' : objects.WriteCopy} (hc : heldCopy ws (keyOf k) = some c') (he : copyOf c = copyOf c') :
    WriteSetRepr (putCopy ws k c) B := by
  refine writeSetRepr_of_getElem? (by rw [putCopy_len]; exact h.1) fun j => ?_
  simp only [writeSetRepr_entries h, List.getElem?_map, itemsOf_putCopy]
  by_cases hp : placeOf ws (keyOf k) = some j
  · obtain ⟨h1, h2⟩ := placeOf_lt hp
    have hk : j < ws.keys.val.length := by simpa using h2
    obtain ⟨hj, hv⟩ := heldCopy_of_placeOf hp
    rw [hc, Option.some.injEq] at hv
    simp only [hp, ↓reduceIte, itemsOf_getElem?, h1, List.getElem?_eq_getElem hk,
      List.getElem?_eq_getElem hj, Option.bind_some, Option.map_some, ← hv, he]
  · simp only [hp, ↓reduceIte]

/-- The write of an entry, whose copy the representation does not read. -/
theorem writeSetRepr_putEntry (h : WriteSetRepr ws B) {p i : U32}
    (hs : (heldEntry ws p.val i.val).isSome) (x : objects.CapabilityEntry) :
    WriteSetRepr (putCopy ws (.Entry p i) (.Entry x)) B := by
  rw [heldEntry_val] at hs
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨c, hc, he⟩ := Option.bind_eq_some_iff.1 hy
  rw [entryOfCopy_eq_some] at he
  exact writeSetRepr_putCopy_same h hc (by rw [he]; rfl)

/-- An item added is the item that `WriteSet.stage` adds. -/
theorem writeSetRepr_pushItem (h : WriteSetRepr ws B) (t : objects.ObjectTable)
    (hlen : ws.len.val < 64) (k : objects.WriteKey) :
    WriteSetRepr (pushItem t ws k)
      ⟨B.entries ++ [(keyOf k, (tableOf t).item (keyOf k))]⟩ := by
  refine writeSetRepr_of_getElem? (by rw [pushItem_len t hlen]; omega) fun j => ?_
  rw [← List.getElem?_map, itemsOf_pushItem t hlen, List.map_append, ← writeSetRepr_entries h]
  simp only [List.map_cons, List.map_nil, copyOf_copyIn]

/-- `WriteSet.stage` of a new key with room for it. -/
theorem writeSetRepr_push (h : WriteSetRepr ws B) (t : objects.ObjectTable)
    (hlen : ws.len.val < 64) {k : objects.WriteKey} (hk : keyOf k ∉ keysOf ws) :
    ∃ B', WriteSetRepr (pushItem t ws k) B' ∧ B.stage (tableOf t) (keyOf k) = .ok B' := by
  refine ⟨_, writeSetRepr_pushItem h t hlen k, ?_⟩
  have hc : B.keys.contains (keyOf k) = false := by
    rw [writeSetRepr_keysOf h]; simpa using hk
  simp only [WriteSet.stage, hc, Bool.false_eq_true, ↓reduceIte, W, writeSetRepr_len h,
    show ¬ 64 ≤ ws.len.val by omega]

end Repr

/-! ## The functions of the buffer -/

/-- The loop of `position` from place `index`, when no key before it is
`k`: the place of the first key equal to `k`. -/
theorem write_set_position_loop_spec (ws : objects.WriteSet) (k : objects.WriteKey) (index : Usize)
    (h : ∀ j (hj : j < (keysOf ws).length), j < index.val →
      ((keysOf ws)[j] == keyOf k) = false) :
    objects.write_set.WriteSet.position_loop ws k index ⦃ o =>
      o.map (·.val) = placeOf ws (keyOf k) ⦄ := by
  have hkey : ∀ (i : Usize) (hi : i.val < (keysOf ws).length),
      ∃ x, Array.index_usize ws.keys i = ok x ∧ (keysOf ws)[i.val] = keyOf x := by
    intro i hi
    have hl := hi
    rw [keysOf_length] at hl
    refine ⟨_, objects_eq_of_spec (Array.index_usize_spec ws.keys i (by simp; omega)), ?_⟩
    simp only [keysOf_eq, List.getElem_map, List.getElem_take]
  unfold objects.write_set.WriteSet.position_loop
  apply loop.spec_decr_nat (measure := fun (i : Usize) => 64 - i.val)
    (inv := fun (i : Usize) => ∀ j (hj : j < (keysOf ws).length), j < i.val →
      ((keysOf ws)[j] == keyOf k) = false)
  · intro i hinv
    have hlen := keysOf_length ws
    unfold objects.write_set.WriteSet.position_loop.body
    simp only [write_set_capacity_eq]
    by_cases h1 : i < ws.len
    · by_cases h2 : i < 64#usize
      · have hi : i.val < (keysOf ws).length := by rw [hlen]; scalar_tac
        obtain ⟨x, hx, hv⟩ := hkey i hi
        simp only [h1, h2, ↓reduceIte, hx, bind_ok, same_key_eq, ← hv]
        by_cases he : ((keysOf ws)[i.val] == keyOf k) = true
        · simp only [he, ↓reduceIte, spec_ok, Option.map_some]
          exact (findIdx?_some_of hi he hinv).symm
        · obtain ⟨n, hn, hnv⟩ := spec_iff.1 (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
          simp only [he, Bool.false_eq_true, ↓reduceIte, hn, bind_ok, spec_ok]
          refine ⟨fun j hj hji => ?_, by scalar_tac⟩
          by_cases hj' : j < i.val
          · exact hinv j hj hj'
          · have hji' : j = i.val := by scalar_tac
            subst hji'
            simpa using he
      · simp only [h1, h2, ↓reduceIte, spec_ok, Option.map_none]
        exact (findIdx?_none_of (i := i.val) (by rw [hlen]; scalar_tac) hinv).symm
    · simp only [h1, ↓reduceIte, spec_ok, Option.map_none]
      exact (findIdx?_none_of (i := i.val) (by rw [hlen]; scalar_tac) hinv).symm
  · exact h

/-- `WriteSet::position`: the place of the first key equal to `k`, none when
the buffer does not hold it. -/
theorem write_set_position_spec (ws : objects.WriteSet) (k : objects.WriteKey) :
    objects.write_set.WriteSet.position ws k ⦃ o => o.map (·.val) = placeOf ws (keyOf k) ⦄ :=
  write_set_position_loop_spec ws k 0#usize fun _ _ h => absurd h (Nat.not_lt_zero _)

/-- What a function of the buffer finds under a key: nothing, or the place of
the copy, within the arrays. -/
theorem objects_position_cases (ws : objects.WriteSet) (k : objects.WriteKey) :
    (objects.write_set.WriteSet.position ws k = ok none ∧ keyOf k ∉ keysOf ws ∧
      heldCopy ws (keyOf k) = none) ∨
    ∃ a c, objects.write_set.WriteSet.position ws k = ok (some a) ∧
      placeOf ws (keyOf k) = some a.val ∧ heldCopy ws (keyOf k) = some c ∧
      Array.index_usize ws.copies a = ok c ∧
      ∀ (l : Array objects.WriteCopy 64#usize) x, Array.update l a x = ok (l.set a x) := by
  obtain ⟨o, ho, hv⟩ := spec_iff.1 (write_set_position_spec ws k)
  cases o with
  | none =>
    have hm := placeOf_eq_none.1 hv.symm
    exact .inl ⟨ho, hm, heldCopy_eq_none.2 hm⟩
  | some a =>
    have hp : placeOf ws (keyOf k) = some a.val := hv.symm
    obtain ⟨hj, hc⟩ := heldCopy_of_placeOf hp
    exact .inr ⟨a, _, ho, hp, hc, objects_eq_of_spec (Array.index_usize_spec ws.copies a hj),
      fun l x => objects_eq_of_spec (Array.update_spec l a x (by simpa using (placeOf_lt hp).2))⟩

/-- `WriteSet::entry`. -/
theorem entry_eq (ws : objects.WriteSet) (p i : U32) :
    objects.write_set.WriteSet.entry ws p i = ok (heldEntry ws p.val i.val) := by
  rw [heldEntry_val]
  unfold objects.write_set.WriteSet.entry
  rcases objects_position_cases ws (.Entry p i) with ⟨h, -, hc⟩ | ⟨a, c, h, -, hc, hi, -⟩
  · simp only [h, hc, bind_ok, Option.bind_none]
  · simp only [h, hc, hi, bind_ok, entry_copy_eq, Option.bind_some]

/-- `WriteSet::slot`. -/
theorem slot_eq (ws : objects.WriteSet) (p : objects.Pool) (i : U32) :
    objects.write_set.WriteSet.slot ws p i = ok (heldSlot ws p i.val) := by
  rw [heldSlot, show Key.slot (poolOf p) i.val = keyOf (.Slot p i) from rfl]
  unfold objects.write_set.WriteSet.slot
  rcases objects_position_cases ws (.Slot p i) with ⟨h, -, hc⟩ | ⟨a, c, h, -, hc, hi, -⟩
  · simp only [h, hc, bind_ok, Option.bind_none]
  · simp only [h, hc, hi, bind_ok, slot_copy_eq, Option.bind_some]

/-- `WriteSet::record`. -/
theorem record_eq (ws : objects.WriteSet) (k : objects.WriteKey) :
    objects.write_set.WriteSet.record ws k = ok (heldRecord ws k) := by
  rw [heldRecord]
  unfold objects.write_set.WriteSet.record
  rcases objects_position_cases ws k with ⟨h, -, hc⟩ | ⟨a, c, h, -, hc, hi, -⟩
  · simp only [h, hc, bind_ok, Option.bind_none]
  · simp only [h, hc, hi, bind_ok, record_copy_eq, Option.bind_some]

/-- `WriteSet::set_entry`: the copy of an entry that the buffer holds
replaced; `InvalidState` without such a copy. -/
theorem set_entry_eq (ws : objects.WriteSet) (p i : U32) (x : objects.CapabilityEntry) :
    objects.write_set.WriteSet.set_entry ws p i x =
      ok (if (heldEntry ws p.val i.val).isSome then
        (.Ok (), putCopy ws (.Entry p i) (.Entry x)) else (.Err .InvalidState, ws)) := by
  rw [heldEntry_val]
  unfold objects.write_set.WriteSet.set_entry
  rcases objects_position_cases ws (.Entry p i) with ⟨h, -, hc⟩ | ⟨a, c, h, hp, hc, hi, hu⟩
  · simp only [h, hc, bind_ok, Option.bind_none, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte]
  · simp only [h, hc, hi, bind_ok, entry_copy_eq, Option.bind_some, putCopy_eq_set hp]
    cases entryOfCopy c with
    | none => simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    | some y => simp only [hu, bind_ok, Option.isSome_some, ↓reduceIte]

/-- `WriteSet::set_record`: the record in the copy that the buffer holds
under `k` replaced, the state and the generation of a slot kept;
`InvalidState` without a copy that holds a record. -/
theorem set_record_eq (ws : objects.WriteSet) (k : objects.WriteKey) (r : objects.QuotaRecord) :
    objects.write_set.WriteSet.set_record ws k r =
      ok (match (heldCopy ws (keyOf k)).bind (copyWithRecord r) with
        | some c => (.Ok (), putCopy ws k c)
        | none => (.Err .InvalidState, ws)) := by
  unfold objects.write_set.WriteSet.set_record
  rcases objects_position_cases ws k with ⟨h, -, hc⟩ | ⟨a, c, h, hp, hc, hi, hu⟩
  · simp only [h, hc, bind_ok, Option.bind_none]
  · simp only [h, hc, hi, bind_ok, with_record_eq, Option.bind_some, putCopy_eq_set hp]
    cases copyWithRecord r c with
    | none => rfl
    | some y => simp only [hu, bind_ok]

/-- `stage_in`: the staging of a key from the table of a view. -/
theorem stage_in_eq (ws : objects.WriteSet) (v : objects.table.TableView) (k : objects.WriteKey)
    (hU : Usize64) :
    objects.write_set.WriteSet.stage_in ws v k =
      ok (if keyOf k ∈ keysOf ws then (.Ok (), ws)
        else if 64 ≤ ws.len.val then (.Err .WriteSetFull, ws)
        else (.Ok (), pushItem (viewTable v) ws k)) := by
  unfold objects.write_set.WriteSet.stage_in
  rcases objects_position_cases ws k with ⟨h, hm, -⟩ | ⟨a, c, h, -, hc, -, -⟩
  · simp only [h, hm, bind_ok, ↓reduceIte, write_set_capacity_eq]
    by_cases hl : ws.len ≥ 64#usize
    · have hl' : 64 ≤ ws.len.val := by scalar_tac
      simp only [hl, hl', ↓reduceIte]
    · have hl' : ws.len.val < 64 := by scalar_tac
      obtain ⟨n, hn, hnv⟩ := spec_iff.1
        (Usize.add_spec (x := ws.len) (y := 1#usize) (by scalar_tac))
      have he : n = Usize.wrapping_add ws.len 1#usize := by
        refine UScalar.eq_of_val_eq ?_
        rw [hnv]
        exact (pushItem_len (viewTable v) hl' k).symm
      have h1 := fun x => objects_eq_of_spec
        (Array.update_spec ws.copies ws.len x (by simpa using hl'))
      have h2 := objects_eq_of_spec (Array.update_spec ws.keys ws.len k (by simpa using hl'))
      simp only [hl, show ¬ 64 ≤ ws.len.val by omega, ↓reduceIte, item_eq v k hU, bind_ok, h1, h2,
        hn, he, pushItem]
  · have hm : keyOf k ∈ keysOf ws := heldCopy_isSome.1 (by rw [hc]; rfl)
    simp only [h, hm, bind_ok, ↓reduceIte]

/-- `WriteSet::stage`: a key that the buffer holds keeps its copy, a new key
in a full buffer is `WriteSetFull`, and a new key otherwise is added with the
copy of its item. -/
theorem stage_eq (ws : objects.WriteSet) (t : objects.ObjectTable) (k : objects.WriteKey)
    (hU : Usize64) :
    objects.write_set.WriteSet.stage ws t k =
      ok (if keyOf k ∈ keysOf ws then (.Ok (), ws)
        else if 64 ≤ ws.len.val then (.Err .WriteSetFull, ws)
        else (.Ok (), pushItem t ws k)) := by
  obtain ⟨v, hv, rfl⟩ := spec_iff.1 (view_spec t)
  unfold objects.write_set.WriteSet.stage
  rw [hv, bind_ok, stage_in_eq ws v k hU]

/-- `WriteSet::stage` is `WriteSet.stage`. -/
theorem stage_spec (ws : objects.WriteSet) {B : WriteSet} (t : objects.ObjectTable)
    (k : objects.WriteKey) (hB : WriteSetRepr ws B) (hU : Usize64) :
    objects.write_set.WriteSet.stage ws t k ⦃ r ws' =>
      Writes WriteSetRepr (fun _ _ => True) (errorOf · = ·) ws r ws'
        ((B.stage (tableOf t) (keyOf k)).map (·, ())) ⦄ := by
  refine spec_of_eq (stage_eq ws t k hU) ?_
  have hc : B.keys.contains (keyOf k) = decide (keyOf k ∈ keysOf ws) := by
    rw [writeSetRepr_keysOf hB, List.contains_eq_mem]
  by_cases hm : keyOf k ∈ keysOf ws
  · simp only [WriteSet.stage, hc, hm, decide_true, ↓reduceIte, Except.map, uncurry'_pair,
      writes_ok_ok, true_and]
    exact hB
  · by_cases hl : 64 ≤ ws.len.val
    · simp only [WriteSet.stage, hc, hm, decide_false, Bool.false_eq_true, ↓reduceIte, W,
        writeSetRepr_len hB, hl, Except.map, uncurry'_pair, writes_err_error, errorOf, and_self]
    · obtain ⟨B', hB', he⟩ := writeSetRepr_push hB t (by omega) hm
      simp only [he, hm, hl, ↓reduceIte, Except.map, uncurry'_pair, writes_ok_ok, true_and]
      exact hB'

end Krepi.Proofs.Capabilities.Refinement
