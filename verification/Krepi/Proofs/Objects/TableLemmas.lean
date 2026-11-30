module

public import Krepi.SpecProperties.Objects.Invariants
import Mathlib.Util.CountHeartbeats

/-!
# Objects: lemmas about the object table

Lemmas about the object table of the specification of the `objects`
component, for general tables, that the proofs of the write entries and of
the transitions of the composed layer share:

- results: `except_bind_ok`, `except_pure_ok` and `except_throw_ne` take
  apart a `do` block of `Except` that succeeds;
- values per pool and per item: `perPool_get_set`, `perItem_get_set` and
  their cases;
- the fields of a table after `setSlot`, `setCounts` and a new record of the
  kernel domain: capacities, pool numbers, slots, counts and `slot?`
  (`slot?_setSlot`, `slots_setSlot`, `counts_setCounts`);
- the counts of a list of slots after one slot is replaced (`tally_set`),
  and the well-formed tables after `setSlot` and `setCounts`
  (`wellFormed_setSlot_setCounts`, `wellFormed_setSlot`,
  `wellFormed_setKernel`), with the facts that a well-formed table gives:
  the length of each pool, its counts, the shape of its slots, the device
  directory and the pool numbers (`wf_slot?_isSome`, `wf_poolOf?_number`);
- the owners of a pool after `setSlot` (`ownersIn_setSlot`,
  `ownersIn_setSlot_of_owner`, `ownedIn_setSlot`, `allocatedIn_setSlot`);
- the live domains: membership (`mem_domains`, `wf_mem_domains`), sums over
  them (`sum_domains`), and their change under `setSlot` of a process slot
  and a new record of the kernel domain (`mem_domains_setSlot_process`,
  `sum_domains_setSlot_process`, `map_domains_setSlot_process`,
  `domains_setKernel`, `sum_domains_setKernel`), and a sum over them of a
  function of their slot numbers that changes at one slot
  (`sum_domains_slot_update`);
- the read entries that succeed: `resolve_ok`, `recordKey_ok`,
  `lowestFree_some`, `choose_ok`, and the reference of the process of a slot
  (`processRef_slot`, `processRef_inj`, `processRef_of_resolve`,
  `resolve_processRef`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Objects

open Krepi.Spec.Objects

/-! ## Results -/

/-- A bind succeeds exactly when its first step succeeds and its continuation
succeeds on that value. -/
theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    x >>= f = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

/-- `pure a` succeeds with `a` alone. -/
theorem except_pure_ok {ε α : Type} {a b : α} : (pure a : Except ε α) = .ok b ↔ a = b := by
  simp [pure, Except.pure]

/-- A throw never succeeds. -/
theorem except_throw_ne {ε α : Type} (e : ε) (b : α) : (throw e : Except ε α) ≠ .ok b := by
  simp [throw, throwThe, MonadExceptOf.throw]

/-- An error never succeeds. -/
theorem except_error_ne {ε α : Type} (e : ε) (b : α) : (Except.error e : Except ε α) ≠ .ok b := by
  simp

/-! ## Values per pool and per item -/

theorem perPool_get_set {α : Type} (v : PerPool α) (p q : Pool) (a : α) :
    (v.set p a).get q = if q = p then a else v.get q := by
  cases p <;> cases q <;> rfl

@[simp] theorem perPool_get_set_self {α : Type} (v : PerPool α) (p : Pool) (a : α) :
    (v.set p a).get p = a := by
  cases p <;> rfl

theorem perPool_get_set_ne {α : Type} (v : PerPool α) {p q : Pool} (a : α) (h : q ≠ p) :
    (v.set p a).get q = v.get q := by
  rw [perPool_get_set, ite_eq_right h]

@[simp] theorem perPool_set_get {α : Type} (v : PerPool α) (p : Pool) : v.set p (v.get p) = v := by
  cases p <;> rfl

@[simp] theorem perPool_set_set {α : Type} (v : PerPool α) (p : Pool) (a b : α) :
    (v.set p a).set p b = v.set p b := by
  cases p <;> rfl

theorem perItem_get_set {α : Type} (v : PerItem α) (i j : Item) (a : α) :
    (v.set i a).get j = if j = i then a else v.get j := by
  cases i <;> cases j <;> rfl

@[simp] theorem perItem_get_set_self {α : Type} (v : PerItem α) (i : Item) (a : α) :
    (v.set i a).get i = a := by
  cases i <;> rfl

theorem perItem_get_set_ne {α : Type} (v : PerItem α) {i j : Item} (a : α) (h : j ≠ i) :
    (v.set i a).get j = v.get j := by
  rw [perItem_get_set, ite_eq_right h]

theorem mem_pool_all (p : Pool) : p ∈ Pool.all := by
  cases p <;> simp [Pool.all]

theorem mem_item_all (i : Item) : i ∈ Item.all := by
  cases i <;> simp [Item.all]

theorem mem_splitItem_all (i : SplitItem) : i ∈ SplitItem.all := by
  cases i <;> simp [SplitItem.all]

theorem splitItem_item_inj {i j : SplitItem} : i.item = j.item ↔ i = j := by
  cases i <;> cases j <;> simp [SplitItem.item]

/-! ## Slots -/

theorem isFree_iff (s : Slot) : s.isFree = true ↔ s.state = .free := by
  rcases s with ⟨_ | _ | _, _, _⟩ <;> simp [Slot.isFree]

theorem owner?_isSome_iff (s : Slot) : s.owner?.isSome = true ↔ ∃ o, s.state = .allocated o := by
  rcases s with ⟨_ | _ | _, _, _⟩ <;> simp [Slot.owner?]

theorem isRetired_iff (s : Slot) : s.isRetired = true ↔ s.state = .retired := by
  rcases s with ⟨_ | _ | _, _, _⟩ <;> simp [Slot.isRetired]

/-- A slot is free, allocated or retired, exactly one of the three. -/
theorem slot_one_state (s : Slot) :
    (if s.isFree then 1 else 0) + (if s.owner?.isSome then 1 else 0) +
      (if s.isRetired then 1 else 0) = 1 := by
  rcases s with ⟨_ | _ | _, _, _⟩ <;> simp [Slot.isFree, Slot.owner?, Slot.isRetired]

theorem owner?_none_of_isFree {s : Slot} (h : s.isFree = true) : s.owner? = none := by
  rcases s with ⟨_ | _ | _, _, _⟩ <;> simp_all [Slot.isFree, Slot.owner?]

theorem liveAt_iff (s : Slot) (g : UInt64) :
    s.liveAt g = true ↔ s.owner?.isSome = true ∧ s.generation = g := by
  simp [Slot.liveAt]

/-! ## The fields of a table after a write -/

@[simp] theorem setSlot_caps (t : ObjectTable) (p : Pool) (i : Nat) (s : Slot) :
    (t.setSlot p i s).caps = t.caps := by
  unfold ObjectTable.setSlot; split <;> rfl

@[simp] theorem setSlot_first (t : ObjectTable) (p : Pool) (i : Nat) (s : Slot) :
    (t.setSlot p i s).first = t.first := by
  unfold ObjectTable.setSlot; split <;> rfl

@[simp] theorem setSlot_kernel (t : ObjectTable) (p : Pool) (i : Nat) (s : Slot) :
    (t.setSlot p i s).kernel = t.kernel := by
  unfold ObjectTable.setSlot; split <;> rfl

@[simp] theorem setCounts_caps (t : ObjectTable) (p : Pool) (c : Counts) :
    (t.setCounts p c).caps = t.caps := rfl

@[simp] theorem setCounts_first (t : ObjectTable) (p : Pool) (c : Counts) :
    (t.setCounts p c).first = t.first := rfl

@[simp] theorem setCounts_kernel (t : ObjectTable) (p : Pool) (c : Counts) :
    (t.setCounts p c).kernel = t.kernel := rfl

@[simp] theorem capacity_setSlot (t : ObjectTable) (p : Pool) (i : Nat) (s : Slot) (q : Pool) :
    (t.setSlot p i s).capacity q = t.capacity q := by
  simp [ObjectTable.capacity]

@[simp] theorem capacity_setCounts (t : ObjectTable) (p : Pool) (c : Counts) (q : Pool) :
    (t.setCounts p c).capacity q = t.capacity q := rfl

@[simp] theorem numberNat_setSlot (t : ObjectTable) (p : Pool) (i : Nat) (s : Slot) (q : Pool) :
    (t.setSlot p i s).numberNat q = t.numberNat q := by
  simp [ObjectTable.numberNat]

@[simp] theorem numberNat_setCounts (t : ObjectTable) (p : Pool) (c : Counts) (q : Pool) :
    (t.setCounts p c).numberNat q = t.numberNat q := rfl

@[simp] theorem number_setSlot (t : ObjectTable) (p : Pool) (i : Nat) (s : Slot) (q : Pool) :
    (t.setSlot p i s).number q = t.number q := by
  simp [ObjectTable.number]

@[simp] theorem number_setCounts (t : ObjectTable) (p : Pool) (c : Counts) (q : Pool) :
    (t.setCounts p c).number q = t.number q := rfl

@[simp] theorem poolOf?_setSlot (t : ObjectTable) (p : Pool) (i : Nat) (s : Slot) (n : UInt64) :
    (t.setSlot p i s).poolOf? n = t.poolOf? n := by
  simp [ObjectTable.poolOf?]

@[simp] theorem poolOf?_setCounts (t : ObjectTable) (p : Pool) (c : Counts) (n : UInt64) :
    (t.setCounts p c).poolOf? n = t.poolOf? n := rfl

@[simp] theorem processRef_setSlot (t : ObjectTable) (p : Pool) (i : Nat) (s : Slot) (j : Nat)
    (x : Slot) : (t.setSlot p i s).processRef j x = t.processRef j x := by
  simp [ObjectTable.processRef]

@[simp] theorem processRef_setCounts (t : ObjectTable) (p : Pool) (c : Counts) (j : Nat) (x : Slot) :
    (t.setCounts p c).processRef j x = t.processRef j x := rfl

theorem slots_setSlot (t : ObjectTable) (p : Pool) (i : Nat) (s : Slot) (q : Pool) :
    ((t.setSlot p i s).pools.get q).slots =
      if q = p ∧ i < t.capacity p then (t.pools.get p).slots.set i s else (t.pools.get q).slots := by
  unfold ObjectTable.setSlot
  by_cases hi : i < t.capacity p
  · rw [ite_eq_left hi]
    by_cases hq : q = p
    · subst hq; simp [hi]
    · simp [perPool_get_set_ne _ _ hq, hq]
  · rw [ite_eq_right hi]; simp [hi]

@[simp] theorem slots_setCounts (t : ObjectTable) (p : Pool) (c : Counts) (q : Pool) :
    ((t.setCounts p c).pools.get q).slots = (t.pools.get q).slots := by
  unfold ObjectTable.setCounts
  by_cases hq : q = p
  · subst hq; simp
  · simp [perPool_get_set_ne _ _ hq]

@[simp] theorem counts_setSlot (t : ObjectTable) (p : Pool) (i : Nat) (s : Slot) (q : Pool) :
    (t.setSlot p i s).counts q = t.counts q := by
  unfold ObjectTable.setSlot ObjectTable.counts
  split
  · by_cases hq : q = p
    · subst hq; simp
    · simp [perPool_get_set_ne _ _ hq]
  · rfl

theorem counts_setCounts (t : ObjectTable) (p : Pool) (c : Counts) (q : Pool) :
    (t.setCounts p c).counts q = if q = p then c else t.counts q := by
  unfold ObjectTable.setCounts ObjectTable.counts
  by_cases hq : q = p
  · subst hq; simp
  · simp [perPool_get_set_ne _ _ hq, hq]

@[simp] theorem counts_setCounts_self (t : ObjectTable) (p : Pool) (c : Counts) :
    (t.setCounts p c).counts p = c := by
  simp [counts_setCounts]

@[simp] theorem setCounts_self (t : ObjectTable) (p : Pool) : t.setCounts p (t.counts p) = t := by
  unfold ObjectTable.setCounts ObjectTable.counts
  have : ({ t.pools.get p with counts := (t.pools.get p).counts } : PoolState) = t.pools.get p := rfl
  rw [this, perPool_set_get]

@[simp] theorem setCounts_setCounts (t : ObjectTable) (p : Pool) (c c' : Counts) :
    (t.setCounts p c).setCounts p c' = t.setCounts p c' := by
  simp [ObjectTable.setCounts]

theorem slot?_eq_some_iff {t : ObjectTable} {p : Pool} {i : Nat} {s : Slot} :
    t.slot? p i = some s ↔ i < t.capacity p ∧ (t.pools.get p).slots[i]? = some s := by
  unfold ObjectTable.slot?
  by_cases h : i < t.capacity p <;> simp [h]

theorem slot?_isSome_iff {t : ObjectTable} {p : Pool} {i : Nat} :
    (t.slot? p i).isSome ↔ i < t.capacity p ∧ i < (t.pools.get p).slots.length := by
  unfold ObjectTable.slot?
  by_cases h : i < t.capacity p <;> simp [h]

@[simp] theorem slot?_setCounts (t : ObjectTable) (p : Pool) (c : Counts) (q : Pool) (j : Nat) :
    (t.setCounts p c).slot? q j = t.slot? q j := by
  simp [ObjectTable.slot?]

theorem slot?_setSlot (t : ObjectTable) (p : Pool) (i : Nat) (s : Slot) (q : Pool) (j : Nat) :
    (t.setSlot p i s).slot? q j =
      if q = p ∧ j = i ∧ (t.slot? p i).isSome then some s else t.slot? q j := by
  have lhs : (t.setSlot p i s).slot? q j =
      if j < t.capacity q then ((t.setSlot p i s).pools.get q).slots[j]? else none := by
    simp [ObjectTable.slot?]
  rw [lhs, slots_setSlot]
  by_cases hq : q = p
  · subst hq
    by_cases hi : i < t.capacity q
    · by_cases hj : j = i
      · subst hj
        by_cases hl : j < (t.pools.get q).slots.length
        · simp [ObjectTable.slot?, hi, hl]
        · simp [ObjectTable.slot?, hi, hl]
      · simp [ObjectTable.slot?, hi, hj, Ne.symm hj]
    · simp [ObjectTable.slot?, hi]
  · simp [ObjectTable.slot?, hq]

theorem slot?_setSlot_self {t : ObjectTable} {p : Pool} {i : Nat} (s : Slot)
    (h : (t.slot? p i).isSome) : (t.setSlot p i s).slot? p i = some s := by
  simp [slot?_setSlot, h]

theorem slot?_setSlot_ne {t : ObjectTable} {p q : Pool} {i j : Nat} (s : Slot)
    (h : q ≠ p ∨ j ≠ i) : (t.setSlot p i s).slot? q j = t.slot? q j := by
  rw [slot?_setSlot, ite_eq_right]
  rintro ⟨h₁, h₂, -⟩
  rcases h with h | h <;> contradiction

theorem setSlot_of_lt {t : ObjectTable} {p : Pool} {i : Nat} (s : Slot) (hi : i < t.capacity p) :
    t.setSlot p i s =
      { t with pools := t.pools.set p { t.pools.get p with slots := (t.pools.get p).slots.set i s } } := by
  unfold ObjectTable.setSlot; rw [ite_eq_left hi]

theorem setSlot_of_not_lt {t : ObjectTable} {p : Pool} {i : Nat} (s : Slot)
    (hi : ¬ i < t.capacity p) : t.setSlot p i s = t := by
  unfold ObjectTable.setSlot; rw [ite_eq_right hi]

theorem setSlot_of_slot? {t : ObjectTable} {p : Pool} {i : Nat} {s : Slot}
    (h : t.slot? p i = some s) : t.setSlot p i s = t := by
  rw [slot?_eq_some_iff] at h
  obtain ⟨hi, hs⟩ := h
  obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.1 hs
  rw [setSlot_of_lt s hi, ← he, List.set_getElem_self hl]
  have : ({ t.pools.get p with slots := (t.pools.get p).slots } : PoolState) = t.pools.get p := rfl
  rw [this, perPool_set_get]

theorem setSlot_setSlot (t : ObjectTable) (p : Pool) (i : Nat) (s s' : Slot) :
    (t.setSlot p i s).setSlot p i s' = t.setSlot p i s' := by
  by_cases hi : i < t.capacity p
  · rw [setSlot_of_lt s hi, setSlot_of_lt s' (by simpa [ObjectTable.capacity] using hi),
      setSlot_of_lt s' hi]
    simp [List.set_set]
  · rw [setSlot_of_not_lt s hi]

/-! ## Counts of slots -/

theorem tally_cons (s : Slot) (l : List Slot) :
    Counts.tally (s :: l) =
      ⟨(Counts.tally l).free + (if s.isFree then 1 else 0),
        (Counts.tally l).allocated + (if s.owner?.isSome then 1 else 0),
        (Counts.tally l).retired + (if s.isRetired then 1 else 0)⟩ := by
  simp [Counts.tally, List.countP_cons]

theorem tally_replicate (n : Nat) (s : Slot) :
    Counts.tally (List.replicate n s) =
      ⟨if s.isFree then n else 0, if s.owner?.isSome then n else 0, if s.isRetired then n else 0⟩ := by
  simp [Counts.tally, List.countP_replicate]

/-- The counts of a list of slots after slot `i`, which was `s`, is replaced
by `s'`. -/
theorem tally_set {l : List Slot} {i : Nat} {s s' : Slot} (h : l[i]? = some s) :
    Counts.tally (l.set i s') =
      ⟨(Counts.tally l).free - (if s.isFree then 1 else 0) + (if s'.isFree then 1 else 0),
        (Counts.tally l).allocated - (if s.owner?.isSome then 1 else 0) +
          (if s'.owner?.isSome then 1 else 0),
        (Counts.tally l).retired - (if s.isRetired then 1 else 0) +
          (if s'.isRetired then 1 else 0)⟩ := by
  have hl : i < l.length := (List.getElem?_eq_some_iff.1 h).1
  have he : l[i] = s := (List.getElem?_eq_some_iff.1 h).2
  simp only [Counts.tally, List.countP_set hl, he]

/-- Replacing a slot by one of the same state keeps the counts. -/
theorem tally_set_same {l : List Slot} {i : Nat} {s s' : Slot} (h : l[i]? = some s)
    (hf : s'.isFree = s.isFree) (ho : s'.owner?.isSome = s.owner?.isSome)
    (hr : s'.isRetired = s.isRetired) : Counts.tally (l.set i s') = Counts.tally l := by
  obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.1 h
  have h₁ := List.boole_getElem_le_countP (p := fun x : Slot => x.isFree) hl
  have h₂ := List.boole_getElem_le_countP (p := fun x : Slot => x.owner?.isSome) hl
  have h₃ := List.boole_getElem_le_countP (p := fun x : Slot => x.isRetired) hl
  simp only [he] at h₁ h₂ h₃
  rw [tally_set h, hf, ho, hr]
  simp only [Counts.tally]
  congr 1 <;> omega

/-! ## Well-formed tables -/

theorem wf_slots_length {t : ObjectTable} (ht : t.WellFormed) (p : Pool) :
    (t.pools.get p).slots.length = t.capacity p :=
  (ht.2.2.2.1 p (mem_pool_all p)).1

theorem wf_counts {t : ObjectTable} (ht : t.WellFormed) (p : Pool) :
    t.counts p = Counts.tally (t.pools.get p).slots :=
  (ht.2.2.2.1 p (mem_pool_all p)).2.1

theorem wf_shaped_mem {t : ObjectTable} (ht : t.WellFormed) {p : Pool} {s : Slot}
    (hs : s ∈ (t.pools.get p).slots) : s.Shaped p :=
  (ht.2.2.2.1 p (mem_pool_all p)).2.2 s hs

theorem wf_shaped {t : ObjectTable} (ht : t.WellFormed) {p : Pool} {i : Nat} {s : Slot}
    (hs : t.slot? p i = some s) : s.Shaped p :=
  wf_shaped_mem ht (List.mem_of_getElem? (slot?_eq_some_iff.1 hs).2)

theorem wf_slot?_isSome {t : ObjectTable} (ht : t.WellFormed) {p : Pool} {i : Nat} :
    (t.slot? p i).isSome ↔ i < t.capacity p := by
  rw [slot?_isSome_iff, wf_slots_length ht]; simp

/-- On a well-formed table, `slot?` is the slot of the list of the pool. -/
theorem wf_slot? {t : ObjectTable} (ht : t.WellFormed) (p : Pool) (i : Nat) :
    t.slot? p i = (t.pools.get p).slots[i]? := by
  unfold ObjectTable.slot?
  split
  · rfl
  · rename_i h
    rw [List.getElem?_eq_none]
    rw [wf_slots_length ht]; omega

theorem wf_directory {t : ObjectTable} (ht : t.WellFormed) :
    (t.pools.get .deviceDirectory).slots = [⟨.allocated .kernel, 1, .zero⟩] :=
  ht.2.2.2.2

/-- The capacity of a pool fits the 32 bits of a slot number. -/
theorem capacity_lt (t : ObjectTable) (p : Pool) : t.capacity p < 2 ^ 32 := by
  cases p <;> simp only [ObjectTable.capacity, Capacities.capacity] <;>
    first | exact UInt32.toNat_lt _ | decide

theorem toNat_ofNat_of_lt_capacity {t : ObjectTable} {p : Pool} {i : Nat} (h : i < t.capacity p) :
    (UInt32.ofNat i).toNat = i := by
  exact UInt32.toNat_ofNat_of_lt' (Nat.lt_trans h (capacity_lt t p))

theorem wf_numberNat_lt {t : ObjectTable} (ht : t.WellFormed) (p : Pool) :
    t.numberNat p < 2 ^ 64 := by
  have := ht.2.2.1
  cases p <;> simp [ObjectTable.numberNat, Pool.offset] <;> omega

theorem wf_number_toNat {t : ObjectTable} (ht : t.WellFormed) (p : Pool) :
    (t.number p).toNat = t.numberNat p := by
  exact UInt64.toNat_ofNat_of_lt' (wf_numberNat_lt ht p)

theorem numberNat_inj {t : ObjectTable} {p q : Pool} (h : t.numberNat p = t.numberNat q) :
    p = q := by
  cases p <;> cases q <;> simp_all [ObjectTable.numberNat, Pool.offset]

theorem poolOf?_eq_some_iff {t : ObjectTable} {n : UInt64} {p : Pool} :
    t.poolOf? n = some p ↔ t.numberNat p = n.toNat := by
  unfold ObjectTable.poolOf?
  constructor
  · intro h
    have := List.find?_some h
    simpa using this
  · intro h
    have key : ∀ q, (t.numberNat q == n.toNat) = decide (q = p) := by
      intro q
      rw [← h]
      by_cases hq : q = p
      · subst hq; simp
      · have : t.numberNat q ≠ t.numberNat p := fun e => hq (numberNat_inj e)
        simp [hq, this]
    simp only [key]
    cases p <;> rfl

theorem wf_poolOf?_number {t : ObjectTable} (ht : t.WellFormed) (p : Pool) :
    t.poolOf? (t.number p) = some p := by
  rw [poolOf?_eq_some_iff, wf_number_toNat ht]

theorem wellFormed_setSlot_setCounts {t : ObjectTable} {p : Pool} {i : Nat} {s s' : Slot}
    {c : Counts} (ht : t.WellFormed) (hp : p ≠ .deviceDirectory) (hs : t.slot? p i = some s)
    (hs' : s'.Shaped p) (hc : c = Counts.tally ((t.pools.get p).slots.set i s')) :
    ((t.setSlot p i s').setCounts p c).WellFormed := by
  have hi : i < t.capacity p := (slot?_eq_some_iff.1 hs).1
  obtain ⟨h1, h2, h3, h4, h5⟩ := ht
  refine ⟨by simpa using h1, by simpa using h2, by simpa using h3, ?_, ?_⟩
  · intro q _
    obtain ⟨hl, hcq, hsh⟩ := h4 q (mem_pool_all q)
    simp only [slots_setCounts, slots_setSlot, counts_setCounts, counts_setSlot, capacity_setCounts,
      capacity_setSlot]
    by_cases hq : q = p
    · subst hq
      simp only [hi, and_self, ite_true]
      refine ⟨by simpa using hl, hc, ?_⟩
      intro x hx
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact hsh x hx
      · exact hs'
    · simp only [hq, false_and, ite_false]
      exact ⟨hl, hcq, hsh⟩
  · simp only [slots_setCounts, slots_setSlot, Ne.symm hp, false_and, ite_false]
    simpa [Ne.symm hp] using h5

theorem wellFormed_setSlot {t : ObjectTable} {p : Pool} {i : Nat} {s s' : Slot}
    (ht : t.WellFormed) (hp : p ≠ .deviceDirectory) (hs : t.slot? p i = some s)
    (hs' : s'.Shaped p) (hf : s'.isFree = s.isFree) (ho : s'.owner?.isSome = s.owner?.isSome)
    (hr : s'.isRetired = s.isRetired) : (t.setSlot p i s').WellFormed := by
  have h := wellFormed_setSlot_setCounts (c := t.counts p) ht hp hs hs' (by
    rw [wf_counts ht p, tally_set_same (slot?_eq_some_iff.1 hs).2 hf ho hr])
  have he : (t.setSlot p i s').setCounts p (t.counts p) = t.setSlot p i s' := by
    rw [← counts_setSlot t p i s' p, setCounts_self]
  rwa [he] at h

theorem wellFormed_setKernel {t : ObjectTable} (ht : t.WellFormed) (r : QuotaRecord) :
    ({ t with kernel := r } : ObjectTable).WellFormed := ht

/-! ## Owners -/

theorem mem_ownersIn {t : ObjectTable} {p : Pool} {o : Owner} :
    o ∈ t.ownersIn p ↔ ∃ s ∈ (t.pools.get p).slots, s.owner? = some o := by
  simp [ObjectTable.ownersIn, List.mem_filterMap]

theorem ownersIn_setSlot (t : ObjectTable) (p : Pool) (i : Nat) (s : Slot) (q : Pool) :
    (t.setSlot p i s).ownersIn q =
      if q = p ∧ i < t.capacity p then ((t.pools.get p).slots.set i s).filterMap (·.owner?)
      else t.ownersIn q := by
  unfold ObjectTable.ownersIn
  rw [slots_setSlot]
  split <;> rfl

@[simp] theorem ownersIn_setCounts (t : ObjectTable) (p : Pool) (c : Counts) (q : Pool) :
    (t.setCounts p c).ownersIn q = t.ownersIn q := by
  simp [ObjectTable.ownersIn]

theorem ownersIn_setSlot_ne (t : ObjectTable) {p q : Pool} (i : Nat) (s : Slot) (h : q ≠ p) :
    (t.setSlot p i s).ownersIn q = t.ownersIn q := by
  simp [ownersIn_setSlot, h]

theorem filterMap_set_of_eq {α β : Type} (f : α → Option β) (a : α) :
    ∀ (l : List α) (i : Nat) (hi : i < l.length), f a = f l[i] →
      (l.set i a).filterMap f = l.filterMap f
  | [], _, hi, _ => absurd hi (by simp)
  | x :: xs, 0, _, h => by
    simp only [List.getElem_cons_zero] at h
    simp only [List.set_cons_zero, List.filterMap_cons, h]
  | x :: xs, i + 1, hi, h => by
    simp only [List.set_cons_succ, List.filterMap_cons]
    rw [filterMap_set_of_eq f a xs i (by simpa using hi) (by simpa using h)]

/-- A slot replaced by one with the same owner keeps the owners of every pool. -/
theorem ownersIn_setSlot_of_owner {t : ObjectTable} {p : Pool} {i : Nat} {s₀ s : Slot}
    (hs : t.slot? p i = some s₀) (ho : s.owner? = s₀.owner?) (q : Pool) :
    (t.setSlot p i s).ownersIn q = t.ownersIn q := by
  obtain ⟨hi, hg⟩ := slot?_eq_some_iff.1 hs
  have hl : i < (t.pools.get p).slots.length := (List.getElem?_eq_some_iff.1 hg).1
  have he : (t.pools.get p).slots[i] = s₀ := (List.getElem?_eq_some_iff.1 hg).2
  rw [ownersIn_setSlot]
  split
  · rename_i h
    obtain ⟨rfl, -⟩ := h
    exact filterMap_set_of_eq _ _ _ _ hl (by rw [he]; exact ho)
  · rfl

theorem ownedIn_eq_countP (t : ObjectTable) (p : Pool) (o : Owner) :
    t.ownedIn p o = (t.pools.get p).slots.countP (fun s => s.owner? == some o) := by
  simp [ObjectTable.ownedIn, ObjectTable.ownersIn, List.count_filterMap]

theorem allocatedIn_eq_length (t : ObjectTable) (p : Pool) :
    t.allocatedIn p = (t.ownersIn p).length := by
  simp [ObjectTable.allocatedIn, ObjectTable.ownersIn, List.length_filterMap_eq_countP]

theorem ownedIn_setSlot {t : ObjectTable} {p : Pool} {i : Nat} {s₀ : Slot}
    (hs : t.slot? p i = some s₀) (s : Slot) (o : Owner) :
    (t.setSlot p i s).ownedIn p o =
      t.ownedIn p o - (if s₀.owner? = some o then 1 else 0) + (if s.owner? = some o then 1 else 0) := by
  obtain ⟨hi, hg⟩ := slot?_eq_some_iff.1 hs
  have hl : i < (t.pools.get p).slots.length := (List.getElem?_eq_some_iff.1 hg).1
  have he : (t.pools.get p).slots[i] = s₀ := (List.getElem?_eq_some_iff.1 hg).2
  rw [ownedIn_eq_countP, ownedIn_eq_countP, slots_setSlot, ite_eq_left ⟨rfl, hi⟩,
    List.countP_set hl, he]
  simp

theorem allocatedIn_setSlot {t : ObjectTable} {p : Pool} {i : Nat} {s₀ : Slot}
    (hs : t.slot? p i = some s₀) (s : Slot) :
    (t.setSlot p i s).allocatedIn p =
      t.allocatedIn p - (if s₀.owner?.isSome then 1 else 0) + (if s.owner?.isSome then 1 else 0) := by
  obtain ⟨hi, hg⟩ := slot?_eq_some_iff.1 hs
  have hl : i < (t.pools.get p).slots.length := (List.getElem?_eq_some_iff.1 hg).1
  have he : (t.pools.get p).slots[i] = s₀ := (List.getElem?_eq_some_iff.1 hg).2
  unfold ObjectTable.allocatedIn
  rw [slots_setSlot, ite_eq_left ⟨rfl, hi⟩, List.countP_set hl, he]

theorem ownedIn_le_of_slot? {t : ObjectTable} {p : Pool} {i : Nat} {s : Slot} {o : Owner}
    (hs : t.slot? p i = some s) (ho : s.owner? = some o) : 1 ≤ t.ownedIn p o := by
  obtain ⟨-, hg⟩ := slot?_eq_some_iff.1 hs
  rw [ownedIn_eq_countP]
  exact List.countP_pos_iff.2 ⟨s, List.mem_of_getElem? hg, by simp [ho]⟩

theorem allocatedIn_le_of_slot? {t : ObjectTable} {p : Pool} {i : Nat} {s : Slot}
    (hs : t.slot? p i = some s) (ho : s.owner?.isSome = true) : 1 ≤ t.allocatedIn p := by
  obtain ⟨-, hg⟩ := slot?_eq_some_iff.1 hs
  exact List.countP_pos_iff.2 ⟨s, List.mem_of_getElem? hg, ho⟩

/-! ## Live domains -/

/-- The live domains: the kernel domain, then the process of each allocated
slot of the process pool. -/
theorem domains_eq (t : ObjectTable) :
    t.domains = ⟨.kernel, t.kernel, none⟩ :: ((t.pools.get .process).slots.zipIdx.filterMap
      fun x => if x.1.owner?.isSome then some ⟨.process (t.processRef x.2 x.1), x.1.record, some x.2⟩
        else none) := rfl

theorem domains_setSlot_ne (t : ObjectTable) {p : Pool} (i : Nat) (s : Slot) (hp : p ≠ .process) :
    (t.setSlot p i s).domains = t.domains := by
  rw [domains_eq, domains_eq, slots_setSlot, ite_eq_right (fun h => hp h.1.symm)]
  simp

@[simp] theorem domains_setCounts (t : ObjectTable) (p : Pool) (c : Counts) :
    (t.setCounts p c).domains = t.domains := by
  rw [domains_eq, domains_eq]
  simp

theorem domains_setKernel (t : ObjectTable) (r : QuotaRecord) :
    ({ t with kernel := r } : ObjectTable).domains = ⟨.kernel, r, none⟩ :: t.domains.tail := rfl

theorem mem_domains {t : ObjectTable} {d : Domain} :
    d ∈ t.domains ↔ d = ⟨.kernel, t.kernel, none⟩ ∨
      ∃ i s, (t.pools.get .process).slots[i]? = some s ∧ s.owner?.isSome = true ∧
        d = ⟨.process (t.processRef i s), s.record, some i⟩ := by
  rw [domains_eq, List.mem_cons, List.mem_filterMap]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨⟨s, i⟩, hx, hd⟩
    rw [List.mem_zipIdx_iff_getElem?] at hx
    by_cases ho : s.owner?.isSome = true
    · simp only [ho, ite_true, Option.some.injEq] at hd
      exact ⟨i, s, hx, ho, hd.symm⟩
    · simp [ho] at hd
  · rintro ⟨i, s, hx, ho, rfl⟩
    exact ⟨(s, i), List.mem_zipIdx_iff_getElem?.2 hx, by simp [ho]⟩

theorem kernel_mem_domains (t : ObjectTable) : (⟨.kernel, t.kernel, none⟩ : Domain) ∈ t.domains :=
  mem_domains.2 (Or.inl rfl)

theorem wf_mem_domains {t : ObjectTable} (ht : t.WellFormed) {d : Domain} :
    d ∈ t.domains ↔ d = ⟨.kernel, t.kernel, none⟩ ∨
      ∃ i s, t.slot? .process i = some s ∧ s.owner?.isSome = true ∧
        d = ⟨.process (t.processRef i s), s.record, some i⟩ := by
  rw [mem_domains]
  simp only [wf_slot? ht]

theorem sum_zipIdx_set {α : Type} (f : α × Nat → Nat) :
    ∀ (l : List α) (n i : Nat) (a : α) (h : i < l.length),
      (((l.set i a).zipIdx n).map f).sum + f (l[i], n + i) =
        ((l.zipIdx n).map f).sum + f (a, n + i)
  | [], _, _, _, h => absurd h (by simp)
  | x :: xs, n, 0, a, _ => by
    simp only [List.set_cons_zero, List.zipIdx_cons, List.map_cons, List.sum_cons,
      List.getElem_cons_zero, Nat.add_zero]
    omega
  | x :: xs, n, i + 1, a, h => by
    have ih := sum_zipIdx_set f xs (n + 1) i a (by simpa using h)
    simp only [List.set_cons_succ, List.zipIdx_cons, List.map_cons, List.sum_cons,
      List.getElem_cons_succ]
    rw [show n + (i + 1) = n + 1 + i by omega]
    omega

/-- A sum over the live domains: the kernel domain and each allocated process
slot. -/
theorem sum_domains (t : ObjectTable) (g : Domain → Nat) :
    (t.domains.map g).sum = g ⟨.kernel, t.kernel, none⟩ +
      ((t.pools.get .process).slots.zipIdx.map fun x =>
        if x.1.owner?.isSome then g ⟨.process (t.processRef x.2 x.1), x.1.record, some x.2⟩
        else 0).sum := by
  rw [domains_eq, List.map_cons, List.sum_cons]
  congr 1
  generalize (t.pools.get .process).slots.zipIdx = l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases ho : x.1.owner?.isSome = true
    · simp [ho, ih]
    · simp [ho, ih]

theorem sum_domains_setSlot_process {t : ObjectTable} {i : Nat} {s₀ : Slot}
    (hs : t.slot? .process i = some s₀) (s : Slot) (g : Domain → Nat) :
    ((t.setSlot .process i s).domains.map g).sum +
        (if s₀.owner?.isSome then g ⟨.process (t.processRef i s₀), s₀.record, some i⟩ else 0) =
      (t.domains.map g).sum +
        (if s.owner?.isSome then g ⟨.process (t.processRef i s), s.record, some i⟩ else 0) := by
  obtain ⟨hi, hg⟩ := slot?_eq_some_iff.1 hs
  have hl : i < (t.pools.get .process).slots.length := (List.getElem?_eq_some_iff.1 hg).1
  have he : (t.pools.get .process).slots[i] = s₀ := (List.getElem?_eq_some_iff.1 hg).2
  rw [sum_domains, sum_domains, slots_setSlot, ite_eq_left ⟨rfl, hi⟩]
  simp only [setSlot_kernel, processRef_setSlot]
  have := sum_zipIdx_set (fun x : Slot × Nat =>
    if x.1.owner?.isSome then g ⟨.process (t.processRef x.2 x.1), x.1.record, some x.2⟩ else 0)
    _ 0 i s hl
  simp only [he, Nat.zero_add] at this
  omega

theorem sum_domains_setKernel (t : ObjectTable) (r : QuotaRecord) (g : Domain → Nat) :
    (({ t with kernel := r } : ObjectTable).domains.map g).sum + g ⟨.kernel, t.kernel, none⟩ =
      (t.domains.map g).sum + g ⟨.kernel, r, none⟩ := by
  rw [sum_domains, sum_domains]
  simp only [ObjectTable.processRef, ObjectTable.number, ObjectTable.numberNat]
  omega

theorem mem_domains_setSlot_process {t : ObjectTable} {i : Nat} {s₀ : Slot}
    (hs : t.slot? .process i = some s₀) (s : Slot) {d : Domain} :
    d ∈ (t.setSlot .process i s).domains ↔
      (d ∈ t.domains ∧ d.slot ≠ some i) ∨
        (s.owner?.isSome = true ∧ d = ⟨.process (t.processRef i s), s.record, some i⟩) := by
  obtain ⟨hi, hg⟩ := slot?_eq_some_iff.1 hs
  have hl : i < (t.pools.get .process).slots.length := (List.getElem?_eq_some_iff.1 hg).1
  rw [mem_domains, mem_domains, slots_setSlot, ite_eq_left ⟨rfl, hi⟩]
  simp only [setSlot_kernel, processRef_setSlot, List.getElem?_set]
  constructor
  · rintro (rfl | ⟨j, x, hx, ho, rfl⟩)
    · exact Or.inl ⟨Or.inl rfl, by simp⟩
    · by_cases hj : i = j
      · subst hj
        simp only [hl, ite_true, Option.some.injEq] at hx
        subst hx
        exact Or.inr ⟨ho, rfl⟩
      · simp only [hj, ite_false] at hx
        exact Or.inl ⟨Or.inr ⟨j, x, hx, ho, rfl⟩, by simp [Ne.symm hj]⟩
  · rintro (⟨rfl | ⟨j, x, hx, ho, rfl⟩, hd⟩ | ⟨ho, rfl⟩)
    · exact Or.inl rfl
    · have hj : i ≠ j := fun h => hd (by simp [h])
      exact Or.inr ⟨j, x, by simp [hj, hx], ho, rfl⟩
    · exact Or.inr ⟨i, s, by simp [hl], ho, rfl⟩

theorem zipIdx_set {α : Type} : ∀ (l : List α) (n i : Nat) (a : α),
    (l.set i a).zipIdx n = (l.zipIdx n).set i (a, n + i)
  | [], _, _, _ => rfl
  | x :: xs, n, 0, a => by simp
  | x :: xs, n, i + 1, a => by
    simp only [List.set_cons_succ, List.zipIdx_cons, zipIdx_set xs (n + 1) i a]
    rw [show n + (i + 1) = n + 1 + i by omega]

/-- A map of the live domains is unchanged by a process slot replaced by one
of the same ownership whose domain the map does not tell apart. -/
theorem map_domains_setSlot_process {β : Type} (g : Domain → β) {t : ObjectTable} {i : Nat}
    {s₀ s : Slot} (hs : t.slot? .process i = some s₀) (ho : s.owner?.isSome = s₀.owner?.isSome)
    (hg : s.owner?.isSome = true →
      g ⟨.process (t.processRef i s), s.record, some i⟩ =
        g ⟨.process (t.processRef i s₀), s₀.record, some i⟩) :
    (t.setSlot .process i s).domains.map g = t.domains.map g := by
  obtain ⟨hi, hgi⟩ := slot?_eq_some_iff.1 hs
  obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.1 hgi
  rw [domains_eq, domains_eq, slots_setSlot, ite_eq_left ⟨rfl, hi⟩]
  simp only [setSlot_kernel, processRef_setSlot, List.map_cons, List.map_filterMap]
  congr 1
  rw [zipIdx_set]
  refine filterMap_set_of_eq _ _ _ _ (by simpa using hl) ?_
  simp only [List.getElem_zipIdx, Nat.zero_add, he]
  by_cases h₁ : s.owner?.isSome = true
  · simp [h₁, ← ho, hg h₁]
  · have h₂ : s₀.owner?.isSome = false := by rw [← ho]; simpa using h₁
    simp [h₂, Bool.eq_false_iff.2 h₁]

/-! ## The read entries -/

theorem resolve_ok {t : ObjectTable} {r : ObjectRef} {k : Kind} {s : Slot}
    (h : t.resolve r k = .ok s) :
    ∃ p, k.pool? = some p ∧ t.numberNat p = r.pool.toNat ∧ t.slot? p r.slot.toNat = some s ∧
      s.liveAt r.generation = true := by
  unfold ObjectTable.resolve at h
  split at h
  · exact absurd h (by simp)
  · rename_i p hp
    by_cases h₁ : t.numberNat p ≠ r.pool.toNat
    · simp [h₁] at h
    · rw [ite_eq_right h₁] at h
      split at h
      · rename_i x hx
        by_cases h₂ : x.liveAt r.generation = true
        · simp only [h₂, ite_true, Except.ok.injEq] at h
          subst h
          exact ⟨p, hp, by simpa using h₁, hx, h₂⟩
        · simp [h₂] at h
      · exact absurd h (by simp)

theorem recordKey_ok {t : ObjectTable} {o : Owner} {k : Key} (h : t.recordKey o = .ok k) :
    (o = .kernel ∧ k = .kernel) ∨
      ∃ r s, o = .process r ∧ t.resolve r .process = .ok s ∧ k = .slot .process r.slot.toNat := by
  cases o with
  | kernel =>
    simp only [ObjectTable.recordKey, Except.ok.injEq] at h
    exact Or.inl ⟨rfl, h.symm⟩
  | process r =>
    simp only [ObjectTable.recordKey] at h
    rw [except_bind_ok] at h
    obtain ⟨s, h₁, h₂⟩ := h
    simp only [pure, Except.pure, Except.ok.injEq] at h₂
    exact Or.inr ⟨r, s, rfl, h₁, h₂.symm⟩

theorem lowestFree_some {t : ObjectTable} {p : Pool} {lo hi j : Nat}
    (h : t.lowestFree p lo hi = some j) :
    lo ≤ j ∧ j < hi ∧ ∃ s, t.slot? p j = some s ∧ s.isFree = true := by
  unfold ObjectTable.lowestFree at h
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  rw [List.mem_range'_1] at hm
  refine ⟨hm.1, by omega, ?_⟩
  revert hp
  cases hs : t.slot? p j with
  | none => simp
  | some s => intro hp; exact ⟨s, rfl, hp⟩

theorem choose_ok {t : ObjectTable} {n : UInt64} {cls : AllocClass} {i : UInt32}
    (h : t.choose n cls = .ok i) :
    ∃ p j s, t.poolOf? n = some p ∧ t.slot? p j = some s ∧ s.isFree = true ∧ j < t.capacity p ∧
      i = UInt32.ofNat j ∧ i.toNat = j := by
  have key : ∀ found : Option Nat,
      (match found with
        | some i => Except.ok (UInt32.ofNat i)
        | none => Except.error ObjectError.poolExhausted : Except ObjectError UInt32) = .ok i →
      ∃ j, found = some j ∧ i = UInt32.ofNat j := by
    intro found hf
    cases found with
    | none => simp at hf
    | some j => simp only [Except.ok.injEq] at hf; exact ⟨j, rfl, hf.symm⟩
  unfold ObjectTable.choose at h
  cases hp : t.poolOf? n with
  | none => simp [hp] at h
  | some p =>
    simp only [hp] at h
    have hj' : ∃ j lo hi, t.lowestFree p lo hi = some j ∧ hi ≤ t.capacity p ∧ i = UInt32.ofNat j := by
      cases cls with
      | ordinary =>
        obtain ⟨j, hj, rfl⟩ := key _ h
        exact ⟨j, _, _, hj, Nat.sub_le _ _, rfl⟩
      | control =>
        obtain ⟨j, hj, rfl⟩ := key _ h
        revert hj
        cases hc : t.lowestFree p (t.capacity p - t.reserve p) (t.capacity p) with
        | some j' =>
          intro hj; simp only [Option.some.injEq] at hj; subst hj
          exact ⟨_, _, _, hc, Nat.le_refl _, rfl⟩
        | none => intro hj; exact ⟨_, _, _, hj, Nat.sub_le _ _, rfl⟩
    obtain ⟨j, lo, hi, hl, hhi, rfl⟩ := hj'
    obtain ⟨-, hjh, s, hs, hf⟩ := lowestFree_some hl
    have hjc : j < t.capacity p := by omega
    exact ⟨p, j, s, rfl, hs, hf, hjc, rfl, toNat_ofNat_of_lt_capacity hjc⟩

theorem processRef_slot {t : ObjectTable} {i : Nat} (s : Slot) (hi : i < t.capacity .process) :
    (t.processRef i s).slot.toNat = i :=
  toNat_ofNat_of_lt_capacity hi

/-- The reference of the process of an allocated slot resolves to that slot. -/
theorem resolve_processRef {t : ObjectTable} (ht : t.WellFormed) {i : Nat} {s : Slot}
    (hs : t.slot? .process i = some s) (ho : s.owner?.isSome = true) :
    t.resolve (t.processRef i s) .process = .ok s := by
  have hi := (slot?_eq_some_iff.1 hs).1
  simp only [ObjectTable.resolve, Kind.pool?, ObjectTable.processRef, wf_number_toNat ht,
    ne_eq, not_true_eq_false, ite_false, toNat_ofNat_of_lt_capacity hi, hs]
  simp [Slot.liveAt, ho]

/-- The reference that `resolve` accepts for a process is that of its slot. -/
theorem processRef_of_resolve {t : ObjectTable} {r : ObjectRef} {s : Slot}
    (h : t.resolve r .process = .ok s) : t.processRef r.slot.toNat s = r := by
  obtain ⟨p, hp, hn, -, hl⟩ := resolve_ok h
  simp only [Kind.pool?, Option.some.injEq] at hp
  subst hp
  have hg := ((liveAt_iff _ _).1 hl).2
  simp only [ObjectTable.processRef, ObjectTable.number, hn, UInt64.ofNat_toNat,
    UInt32.ofNat_toNat, hg]

theorem processRef_inj {t : ObjectTable} {i j : Nat} {s x : Slot} (hi : i < t.capacity .process)
    (hj : j < t.capacity .process) (h : t.processRef i s = t.processRef j x) :
    i = j ∧ s.generation = x.generation := by
  simp only [ObjectTable.processRef, ObjectRef.mk.injEq] at h
  refine ⟨?_, h.2.2⟩
  rw [← toNat_ofNat_of_lt_capacity hi, ← toNat_ofNat_of_lt_capacity hj, h.2.1]

private theorem sum_zipIdx_slot_update (f g : Nat → Nat) (k : Nat) (hfg : ∀ j, j ≠ k → f j = g j) :
    ∀ (l : List Slot) (n : Nat),
      ((l.zipIdx n).map fun x => if x.1.owner?.isSome then f x.2 else 0).sum +
          (if n ≤ k ∧ (l[k - n]?.any (·.owner?.isSome)) then g k else 0) =
        ((l.zipIdx n).map fun x => if x.1.owner?.isSome then g x.2 else 0).sum +
          (if n ≤ k ∧ (l[k - n]?.any (·.owner?.isSome)) then f k else 0)
  | [], n => by simp
  | x :: xs, n => by
    have ih := sum_zipIdx_slot_update f g k hfg xs (n + 1)
    simp only [List.zipIdx_cons, List.map_cons, List.sum_cons]
    by_cases hk : n = k
    · subst hk
      have h₁ : ¬ (n + 1 ≤ n) := by omega
      simp only [h₁, false_and, ite_false, Nat.add_zero] at ih
      simp only [Nat.le_refl, Nat.sub_self, List.getElem?_cons_zero, Option.any_some, true_and]
      by_cases ho : x.owner?.isSome = true <;> simp [ho] <;> omega
    · have e : f n = g n := hfg n hk
      by_cases hn : n ≤ k
      · have hn' : n + 1 ≤ k := by omega
        have e' : k - n = (k - (n + 1)) + 1 := by omega
        simp only [hn', true_and] at ih
        simp only [hn, true_and, e', List.getElem?_cons_succ]
        by_cases ho : x.owner?.isSome = true <;> simp [ho, e] <;> omega
      · have hn' : ¬ (n + 1 ≤ k) := by omega
        simp only [hn', false_and, ite_false] at ih
        simp only [hn, false_and, ite_false]
        by_cases ho : x.owner?.isSome = true <;> simp [ho, e] <;> omega

/-- A sum over the live domains of a function of their slot numbers, after
the function changes at slot `k` alone: the change counts once when the
process slot `k` holds a process. -/
theorem sum_domains_slot_update (t : ObjectTable) (f g : Nat → Nat) (k : Nat)
    (hfg : ∀ j, j ≠ k → f j = g j) :
    (t.domains.map fun d => d.slot.elim 0 f).sum +
        (if ((t.pools.get .process).slots[k]?.any (·.owner?.isSome)) then g k else 0) =
      (t.domains.map fun d => d.slot.elim 0 g).sum +
        (if ((t.pools.get .process).slots[k]?.any (·.owner?.isSome)) then f k else 0) := by
  rw [sum_domains, sum_domains]
  have := sum_zipIdx_slot_update f g k hfg (t.pools.get .process).slots 0
  simp only [Nat.zero_le, true_and, Nat.sub_zero] at this
  simp only [Option.elim]
  omega

end Krepi.Proofs.Objects
