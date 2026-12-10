module

public import Krepi.Spec.Objects.Quota
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.QuotaLemmas

/-!
# Objects: facts of the quota records of the specification for the refinement

Facts of the quota records of `Krepi.Spec.Objects` that the refinement
proofs of `QuotaRecord::check`, `charge`, `credit`, `split`, `merge`,
`start_root` and `usage` use. The module imports no generated definitions
and no statement, so it is built once and not again for every mutant of the
code.

- Places of items: `itemPlace` (the place of an item in the order of the
  item table, the index of its limit and usages in the array of seven of a
  record of the code), `itemPlace_all` (the item of that place of
  `Item.all`), `itemPlace_lt` and `itemPlace_inj`.
- Records of lists: `listRecord` (the record whose item of each place is
  the entry of that place of a list), `quota_record_ext` (records with equal
  items are equal), `listRecord_get` and `listRecord_set` (a read and a
  write of a record of a list are a read and a write of the list at the
  place of the item).
- Options: `quota_map_some` and `quota_map_none` (the value and the
  condition of an option whose map is a conditional value).
- The entries as the code computes them: `quota_charge_ordinary_eq` (an
  ordinary charge as one condition), `quota_merge_used`,
  `quota_merge_overflow` and `quota_merge_fits` (the three outcomes of
  `merge`, with the items it writes computed from the records it takes),
  `quota_split_items_clear_eq` and `quota_holds_split_usage_eq` (the tests
  of `startRoot` and `merge` item by item), and `quota_startRoot_eq` (the
  limits that `startRoot` writes, item by item).
-/

@[expose] public section

open Krepi.Spec.Objects

namespace Krepi.Proofs.Objects.Refinement

/-! ## Places of items -/

/-- The place of an item in the order of the item table (`Item.all`): the
index of its limit and usages in the array of seven of a record of the
code. -/
def itemPlace : Item → Nat
  | .childProcesses => 0
  | .endpoints => 1
  | .notifications => 2
  | .capabilitySlots => 3
  | .committedPages => 4
  | .loadedPages => 5
  | .pageTables => 6

/-- The item at the place of an item in `Item.all` is the item. -/
theorem itemPlace_all (i : Item) : Item.all[itemPlace i]? = some i := by
  cases i <;> rfl

theorem itemPlace_lt (i : Item) : itemPlace i < 7 := by
  cases i <;> decide

theorem itemPlace_inj {i j : Item} : itemPlace i = itemPlace j ↔ i = j := by
  constructor
  · intro h
    cases i <;> cases j <;> first | rfl | exact absurd h (by decide)
  · rintro rfl; rfl

/-! ## Records of lists -/

/-- The record whose item of each place is the entry of that place of a
list, and 0 beyond its end. -/
def listRecord (l : List ItemQuota) : QuotaRecord :=
  ⟨⟨l.getD 0 .zero, l.getD 1 .zero, l.getD 2 .zero, l.getD 3 .zero, l.getD 4 .zero,
    l.getD 5 .zero, l.getD 6 .zero⟩⟩

/-- Records with the same item quota for every item are equal. -/
theorem quota_record_ext {r r' : QuotaRecord} (h : ∀ j, r.get j = r'.get j) : r = r' := by
  obtain ⟨⟨a, b, c, d, e, f, g⟩⟩ := r
  obtain ⟨⟨a', b', c', d', e', f', g'⟩⟩ := r'
  have h0 := h .childProcesses
  have h1 := h .endpoints
  have h2 := h .notifications
  have h3 := h .capabilitySlots
  have h4 := h .committedPages
  have h5 := h .loadedPages
  have h6 := h .pageTables
  simp only [QuotaRecord.get, PerItem.get] at h0 h1 h2 h3 h4 h5 h6
  subst h0 h1 h2 h3 h4 h5 h6
  rfl

theorem listRecord_get (l : List ItemQuota) (j : Item) :
    (listRecord l).get j = l.getD (itemPlace j) .zero := by
  cases j <;> rfl

/-- A write of a record of a list is the write of the list at the place of
the item. -/
theorem listRecord_set (l : List ItemQuota) (j : Item) (hj : itemPlace j < l.length)
    (q : ItemQuota) : listRecord (l.set (itemPlace j) q) = (listRecord l).set j q := by
  apply quota_record_ext
  intro k
  rw [listRecord_get, quota_get_set, listRecord_get, List.getD_eq_getElem?_getD,
    List.getElem?_set]
  by_cases hk : k = j
  · subst hk
    simp [hj]
  · have hne : itemPlace j ≠ itemPlace k := fun h => hk (itemPlace_inj.1 h.symm)
    simp [hk, hne, List.getD_eq_getElem?_getD]

/-! ## Options -/

/-- The value of an option whose map is a conditional value. -/
theorem quota_map_some {α β : Type} {f : α → β} {o : Option α} {a : α} {c : Prop}
    [Decidable c] {v : β} (ho : o = some a) (h : o.map f = if c then some v else none) :
    c ∧ f a = v := by
  subst ho
  by_cases hc : c
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), Option.map_some, Option.some.injEq] at h
    exact ⟨hc, h⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), Option.map_some] at h
    cases h

/-- The condition of an option of no value whose map is a conditional value. -/
theorem quota_map_none {α β : Type} {f : α → β} {o : Option α} {c : Prop} [Decidable c]
    {v : β} (ho : o = none) (h : o.map f = if c then some v else none) : ¬ c := by
  subst ho
  intro hc
  rw [ite_eq_left_of_eq_true _ _ (eq_true hc), Option.map_none] at h
  cases h

/-! ## The entries as the code computes them -/

/-- An ordinary charge as one condition. -/
theorem quota_charge_ordinary_eq (r : QuotaRecord) (i : Item) (n : UInt64) :
    r.charge i n .ordinary =
      if (r.get i).ordinary.toNat + n.toNat ≤ (r.get i).limit.toNat then
        .ok (r.set i { r.get i with ordinary := (r.get i).ordinary + n })
      else .error .quotaExceeded := by
  simp only [QuotaRecord.charge, QuotaRecord.check]
  split <;> rfl

/-- The test of `merge` on the usages of the child, item by item. -/
theorem quota_holds_split_usage_eq (c : QuotaRecord) :
    SplitItem.all.any (fun i => (c.get i.item).used ≠ 0) =
      (decide ((c.get .childProcesses).used ≠ 0) || decide ((c.get .endpoints).used ≠ 0) ||
        decide ((c.get .notifications).used ≠ 0) || decide ((c.get .committedPages).used ≠ 0) ||
        decide ((c.get .loadedPages).used ≠ 0)) := by
  simp only [SplitItem.all, List.any_cons, List.any_nil, SplitItem.item, Bool.or_false,
    Bool.or_assoc]
  rfl

/-- A merge refused for a usage of the child. -/
theorem quota_merge_used (p c : QuotaRecord)
    (h : SplitItem.all.any (fun i => (c.get i.item).used ≠ 0) = true) :
    p.merge c = .error .invalidState := by
  simp only [QuotaRecord.merge, h, ↓reduceIte]

/-- A merge refused for a limit of the parent that would leave 64 bits. -/
theorem quota_merge_overflow (p c : QuotaRecord)
    (h : SplitItem.all.any (fun i => (c.get i.item).used ≠ 0) = false) (k : SplitItem)
    (hk : 2 ^ 64 ≤ (p.get k.item).limit.toNat + (c.get k.item).limit.toNat) :
    p.merge c = .error .invalidState := by
  have h₂ : SplitItem.all.any (fun i =>
      2 ^ 64 ≤ (p.get i.item).limit.toNat + (c.get i.item).limit.toNat) = true :=
    List.any_eq_true.2 ⟨k, mem_splitItem_all k, decide_eq_true hk⟩
  simp only [QuotaRecord.merge, h, h₂, Bool.false_eq_true, ↓reduceIte]

/-- A merge that succeeds: the parent's limits of the five split items, each
the sum of the parent's and the child's limits of that item, written over the
parent, and the child's limits of them set to 0. -/
theorem quota_merge_fits (p c : QuotaRecord)
    (h : SplitItem.all.any (fun i => (c.get i.item).used ≠ 0) = false)
    (hk : ∀ k : SplitItem, (p.get k.item).limit.toNat + (c.get k.item).limit.toNat < 2 ^ 64) :
    p.merge c =
      .ok (((((p.set .childProcesses { p.get .childProcesses with
              limit := (p.get .childProcesses).limit + (c.get .childProcesses).limit }).set
            .endpoints { p.get .endpoints with
              limit := (p.get .endpoints).limit + (c.get .endpoints).limit }).set
            .notifications { p.get .notifications with
              limit := (p.get .notifications).limit + (c.get .notifications).limit }).set
            .committedPages { p.get .committedPages with
              limit := (p.get .committedPages).limit + (c.get .committedPages).limit }).set
            .loadedPages { p.get .loadedPages with
              limit := (p.get .loadedPages).limit + (c.get .loadedPages).limit },
        ((((c.set .childProcesses { c.get .childProcesses with limit := 0 }).set
            .endpoints { c.get .endpoints with limit := 0 }).set
            .notifications { c.get .notifications with limit := 0 }).set
            .committedPages { c.get .committedPages with limit := 0 }).set
            .loadedPages { c.get .loadedPages with limit := 0 }) := by
  have h₂ : SplitItem.all.any (fun i =>
      2 ^ 64 ≤ (p.get i.item).limit.toNat + (c.get i.item).limit.toNat) = false := by
    rw [Bool.eq_false_iff]
    intro h'
    obtain ⟨k, -, hk'⟩ := List.any_eq_true.1 h'
    exact absurd (of_decide_eq_true hk') (Nat.not_le.2 (hk k))
  unfold QuotaRecord.merge
  rw [h, h₂]
  simp only [Bool.false_eq_true, ↓reduceIte, SplitItem.all, List.foldl_cons, List.foldl_nil,
    SplitItem.item]
  simp [quota_get_set_ne]

/-- The test of `startRoot`, item by item. -/
theorem quota_split_items_clear_eq (r : QuotaRecord) :
    SplitItem.all.all (fun i => r.get i.item == ItemQuota.zero) =
      ((r.get .childProcesses == ItemQuota.zero) && (r.get .endpoints == ItemQuota.zero) &&
        (r.get .notifications == ItemQuota.zero) && (r.get .committedPages == ItemQuota.zero) &&
        (r.get .loadedPages == ItemQuota.zero)) := by
  simp only [SplitItem.all, List.all_cons, List.all_nil, SplitItem.item, Bool.and_true,
    Bool.and_assoc]

/-- The record that `startRoot` writes: the starting limit of each of the five
split items with no usage, written one after the other. -/
theorem quota_startRoot_eq (r : QuotaRecord) (l : Limits) :
    r.startRoot l =
      if SplitItem.all.all (fun i => r.get i.item == ItemQuota.zero) then
        .ok (((((r.set .childProcesses ⟨l.childProcesses, 0, 0⟩).set .endpoints
          ⟨l.endpoints, 0, 0⟩).set .notifications ⟨l.notifications, 0, 0⟩).set
          .committedPages ⟨l.committedPages, 0, 0⟩).set .loadedPages ⟨l.loadedPages, 0, 0⟩)
      else .error .invalidState := by
  unfold QuotaRecord.startRoot
  split
  · rename_i h
    simp only [List.all_eq_true, beq_iff_eq] at h
    have hz : ∀ k : SplitItem, r.get k.item = ItemQuota.zero :=
      fun k => h k (mem_splitItem_all k)
    have h0 := hz .childProcesses
    have h1 := hz .endpoints
    have h2 := hz .notifications
    have h3 := hz .committedPages
    have h4 := hz .loadedPages
    simp only [SplitItem.item] at h0 h1 h2 h3 h4
    simp [SplitItem.all, SplitItem.item, Limits.get, quota_get_set_ne, h0, h1, h2, h3, h4,
      ItemQuota.zero]
  · rfl

end Krepi.Proofs.Objects.Refinement
