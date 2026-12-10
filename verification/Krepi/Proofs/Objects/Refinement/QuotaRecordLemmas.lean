module

public import Krepi.Statements.Objects.Representation
public import Krepi.Proofs.Objects.Refinement.AccessLemmas
public import Krepi.Proofs.Objects.Refinement.QuotaRecordSpecLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.QuotaLemmas

/-!
# Objects: refinement of the quota records

The triples of the generated functions of `QuotaRecord::check`, `charge`,
`credit`, `split`, `merge`, `start_root` and `usage` and of their helpers,
each a `@[step]` lemma stated as the refinement of its counterpart in the
specification, so that the proof of a caller steps over the call with the
triple of the callee and a mutant of a callee fails the proof of the callee
alone. No triple here needs the premise `Usize64`, and none takes a premise
on its records: the code compares a sum with a limit as the room that the
limit leaves and checks every result that could leave 64 bits.

- Constants of the code: `quota_item_child_processes_eq` to
  `quota_item_page_tables_eq` (the places of the seven items).
- Words: `quota_word64_add`, `quota_word64_sub` (a sum or a difference that
  stays in 64 bits), `quota_word64_zero`, `quota_u64_eq_zero`.
- Records: `recordOf_listRecord` (a record of the code is the record of the
  list of its items), `quota_get_of` and `quota_get_rec` (the item quota of
  an item is the entry of its place in an array, or in the array of a
  record), `quota_set_of` and `quota_set_rec` (a write of the entry of the
  place of an item is the write of the item), `quota_place_0`,
  `quota_place_1`, `quota_place_2`, `quota_place_4` and `quota_place_5`
  (the places of the five split items as `usize` literals), and `quota_itemQuotaOf_zero_iff`.
- Places: `item_index_spec` and `split_index_spec` (`itemPlace` of the item).
- Helpers: `quota_within_spec` (the test of `check`), `quota_used_spec`
  (`ItemQuota.used` is not 0), `holds_split_usage_spec` (the test of
  `merge` on the usages), `quota_merged_spec` (the parent's item of `merge`,
  none when its limit would leave 64 bits), `quota_no_limit_spec`,
  `quota_only_limit_spec`, `quota_clear_spec` (an item is 0) and
  `split_items_clear_spec` (the test of `startRoot`).
- The entries: `quota_check_spec` (`QuotaRecord.check`),
  `quota_charge_spec` (`QuotaRecord.charge`), `quota_credit_spec`
  (`QuotaRecord.credit`), `quota_split_spec` (`QuotaRecord.split`),
  `quota_merge_spec` (`QuotaRecord.merge`), `quota_start_root_spec`
  (`QuotaRecord.startRoot`) and `quota_usage_spec` (`QuotaRecord.usage`).
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Objects Krepi.Spec.Objects Krepi.Statements Krepi.Statements.Objects

namespace Krepi.Proofs.Objects.Refinement

/-! ## Constants of the code -/

theorem quota_item_child_processes_eq : objects.ITEM_CHILD_PROCESSES = 0#usize := by
  unfold objects.ITEM_CHILD_PROCESSES; rfl

theorem quota_item_endpoints_eq : objects.ITEM_ENDPOINTS = 1#usize := by
  unfold objects.ITEM_ENDPOINTS; rfl

theorem quota_item_notifications_eq : objects.ITEM_NOTIFICATIONS = 2#usize := by
  unfold objects.ITEM_NOTIFICATIONS; rfl

theorem quota_item_capability_slots_eq : objects.ITEM_CAPABILITY_SLOTS = 3#usize := by
  unfold objects.ITEM_CAPABILITY_SLOTS; rfl

theorem quota_item_committed_pages_eq : objects.ITEM_COMMITTED_PAGES = 4#usize := by
  unfold objects.ITEM_COMMITTED_PAGES; rfl

theorem quota_item_loaded_pages_eq : objects.ITEM_LOADED_PAGES = 5#usize := by
  unfold objects.ITEM_LOADED_PAGES; rfl

theorem quota_item_page_tables_eq : objects.ITEM_PAGE_TABLES = 6#usize := by
  unfold objects.ITEM_PAGE_TABLES; rfl

/-! ## Words -/

theorem quota_word64_add {x y z : U64} (h : z.val = x.val + y.val) :
    word64 z = word64 x + word64 y := by
  rw [word64_eq_iff, UInt64.toNat_add, word64_toNat, word64_toNat, ← h,
    Nat.mod_eq_of_lt (u64_lt z)]

theorem quota_word64_sub {x y z : U64} (h : z.val = x.val - y.val) (hle : y.val ≤ x.val) :
    word64 z = word64 x - word64 y := by
  have hle' : word64 y ≤ word64 x := by
    rw [UInt64.le_iff_toNat_le, word64_toNat, word64_toNat]; exact hle
  rw [word64_eq_iff, UInt64.toNat_sub_of_le _ _ hle', word64_toNat, word64_toNat, h]

theorem quota_word64_zero : word64 0#u64 = 0 := by
  rw [word64_eq_iff]; rfl

/-- A word is 0 exactly when its value is. -/
theorem quota_u64_eq_zero {x : U64} : x = 0#u64 ↔ x.val = 0 :=
  ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq (by rw [h]; rfl)⟩

/-! ## Records -/

/-- A record of the code is the record of the list of its seven items. -/
theorem recordOf_listRecord (r : objects.QuotaRecord) :
    recordOf r = listRecord (r.items.val.map itemQuotaOf) := rfl

/-- The item quota of an item is the entry of its place in the array. -/
theorem quota_get_of {a : Array objects.ItemQuota 7#usize} {k : Nat} {j : Item}
    {q : objects.ItemQuota} {h : k < a.val.length} (hk : k = itemPlace j)
    (hq : q = a.val[k]'h) : (recordOf ⟨a⟩).get j = itemQuotaOf q := by
  subst hq
  rw [recordOf_listRecord, listRecord_get, ← hk, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_eq_getElem h]
  rfl

/-- A write of the entry of the place of an item is the write of the item. -/
theorem quota_set_of {a : Array objects.ItemQuota 7#usize} {i : Usize} {j : Item}
    (hi : i.val = itemPlace j) (q : objects.ItemQuota) :
    recordOf ⟨a.set i q⟩ = (recordOf ⟨a⟩).set j (itemQuotaOf q) := by
  rw [recordOf_listRecord, recordOf_listRecord, Array.set_val_eq, List.map_set, hi,
    listRecord_set _ _ (by simp [itemPlace_lt])]

/-- `quota_get_of` for the array of a record. -/
theorem quota_get_rec {r : objects.QuotaRecord} {k : Nat} {j : Item} {q : objects.ItemQuota}
    {h : k < r.items.val.length} (hk : k = itemPlace j) (hq : q = r.items.val[k]'h) :
    (recordOf r).get j = itemQuotaOf q :=
  quota_get_of hk hq

/-- `quota_set_of` for the array of a record. -/
theorem quota_set_rec {r : objects.QuotaRecord} {i : Usize} {j : Item}
    (hi : i.val = itemPlace j) (q : objects.ItemQuota) :
    recordOf ⟨r.items.set i q⟩ = (recordOf r).set j (itemQuotaOf q) :=
  quota_set_of hi q

theorem quota_place_0 : (0#usize).val = itemPlace .childProcesses := by simp [itemPlace]

theorem quota_place_1 : (1#usize).val = itemPlace .endpoints := by simp [itemPlace]

theorem quota_place_2 : (2#usize).val = itemPlace .notifications := by simp [itemPlace]

theorem quota_place_4 : (4#usize).val = itemPlace .committedPages := by simp [itemPlace]

theorem quota_place_5 : (5#usize).val = itemPlace .loadedPages := by simp [itemPlace]

theorem quota_itemQuotaOf_zero_iff (q : objects.ItemQuota) :
    itemQuotaOf q = ItemQuota.zero ↔
      q.limit.val = 0 ∧ q.ordinary.val = 0 ∧ q.control.val = 0 := by
  simp only [itemQuotaOf, ItemQuota.zero, ItemQuota.mk.injEq, word64_eq_iff,
    UInt64.toNat_zero]

/-! ## Places -/

/-- `item_index(item)`: the place of the item in the order of the item
table. -/
@[step] theorem item_index_spec (item : objects.QuotaItem) :
    objects.item_index item ⦃ i => i.val = itemPlace (itemOf item) ∧ i.val < 7 ⦄ := by
  unfold objects.item_index
  cases item <;>
    simp [itemOf, itemPlace, quota_item_child_processes_eq, quota_item_endpoints_eq,
      quota_item_notifications_eq, quota_item_capability_slots_eq,
      quota_item_committed_pages_eq, quota_item_loaded_pages_eq, quota_item_page_tables_eq]

/-- `split_index(item)`: the place of the quota item of the split item. -/
@[step] theorem split_index_spec (item : objects.SplitItem) :
    objects.split_index item ⦃ i =>
      i.val = itemPlace (splitItemOf item).item ∧ i.val < 7 ⦄ := by
  unfold objects.split_index
  cases item <;>
    simp [splitItemOf, SplitItem.item, itemPlace, quota_item_child_processes_eq,
      quota_item_endpoints_eq, quota_item_notifications_eq, quota_item_committed_pages_eq,
      quota_item_loaded_pages_eq]

/-! ## Helpers -/

/-- `within(quota, n)` is the test of `check`: the ordinary usage plus `n` is
at most the limit, compared as the room that the limit leaves. -/
@[step] theorem quota_within_spec (q : objects.ItemQuota) (n : U64) :
    objects.quota.within q n ⦃ b => b = decide (q.ordinary.val + n.val ≤ q.limit.val) ⦄ := by
  unfold objects.quota.within
  step*

/-- `used(quota)`: the item has a usage, ordinary or control. -/
@[step] theorem quota_used_spec (q : objects.ItemQuota) :
    objects.quota.used q ⦃ b => b = decide ((itemQuotaOf q).used ≠ 0) ⦄ := by
  unfold objects.quota.used
  step*
  · have h := ‹(q.ordinary != 0#u64) = true›
    simp only [bne_iff_ne, ne_eq, quota_u64_eq_zero] at h
    rw [eq_comm, decide_eq_true_iff]
    simp only [ItemQuota.used, itemQuotaOf, word64_toNat]
    omega
  · have h := ‹¬(q.ordinary != 0#u64) = true›
    simp only [bne_iff_ne, ne_eq, quota_u64_eq_zero, Decidable.not_not] at h
    rw [Bool.eq_iff_iff, bne_iff_ne, ne_eq, quota_u64_eq_zero, decide_eq_true_iff]
    simp only [ItemQuota.used, itemQuotaOf, word64_toNat]
    omega

/-- `no_limit(quota)`: the item with its limit 0, as `merge` leaves the
child's. -/
@[step] theorem quota_no_limit_spec (q : objects.ItemQuota) :
    objects.quota.no_limit q ⦃ q' => itemQuotaOf q' = { itemQuotaOf q with limit := 0 } ⦄ := by
  unfold objects.quota.no_limit
  simp [itemQuotaOf, quota_word64_zero]

/-- `only_limit(limit)`: an item with the limit and no usage, as `startRoot`
writes. -/
@[step] theorem quota_only_limit_spec (l : U64) :
    objects.quota.only_limit l ⦃ q => itemQuotaOf q = ⟨word64 l, 0, 0⟩ ⦄ := by
  unfold objects.quota.only_limit
  simp [itemQuotaOf, quota_word64_zero]

/-- `merged(parent, child)`: the parent's item with the sum of the two limits,
none when the sum would leave 64 bits. -/
@[step] theorem quota_merged_spec (p c : objects.ItemQuota) :
    objects.quota.merged p c ⦃ o => o.map itemQuotaOf =
      if (itemQuotaOf p).limit.toNat + (itemQuotaOf c).limit.toNat < 2 ^ 64 then
        some { itemQuotaOf p with limit := (itemQuotaOf p).limit + (itemQuotaOf c).limit }
      else none ⦄ := by
  unfold objects.quota.merged
  step*
  · simp only [‹o = none›, U64.max_eq] at o_post
    have h : ¬ (itemQuotaOf p).limit.toNat + (itemQuotaOf c).limit.toNat < 2 ^ 64 := by
      simp only [itemQuotaOf, word64_toNat]; omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), Option.map_none]
  · simp only [‹o = some limit›, U64.max_eq] at o_post
    have h : (itemQuotaOf p).limit.toNat + (itemQuotaOf c).limit.toNat < 2 ^ 64 := by
      simp only [itemQuotaOf, word64_toNat]; omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), Option.map_some]
    simp only [itemQuotaOf, quota_word64_add o_post.2.1]

/-- `clear(quota)`: the limit and both usages of the item are 0. -/
@[step] theorem quota_clear_spec (q : objects.ItemQuota) :
    objects.quota.clear q ⦃ b => b = (itemQuotaOf q == ItemQuota.zero) ⦄ := by
  unfold objects.quota.clear
  step*
  · rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, quota_itemQuotaOf_zero_iff]
    simp only [quota_u64_eq_zero] at *
    omega
  all_goals
    rw [eq_comm, beq_eq_false_iff_ne, ne_eq, quota_itemQuotaOf_zero_iff]
    simp only [quota_u64_eq_zero] at *
    omega

/-- `holds_split_usage(record)` is the test of `merge` on the usages of the
child. -/
@[step] theorem holds_split_usage_spec (r : objects.QuotaRecord) :
    objects.quota.holds_split_usage r ⦃ b =>
      b = SplitItem.all.any (fun i => ((recordOf r).get i.item).used ≠ 0) ⦄ := by
  unfold objects.quota.holds_split_usage
  simp only [quota_item_child_processes_eq, quota_item_endpoints_eq,
    quota_item_notifications_eq, quota_item_committed_pages_eq, quota_item_loaded_pages_eq]
  rw [quota_holds_split_usage_eq]
  simp only [recordOf_eq, QuotaRecord.get, PerItem.get]
  step*

/-- `split_items_clear(record)` is the test of `startRoot`: each split item
of the record is 0. -/
@[step] theorem split_items_clear_spec (r : objects.QuotaRecord) :
    objects.quota.split_items_clear r ⦃ b =>
      b = SplitItem.all.all (fun i => (recordOf r).get i.item == ItemQuota.zero) ⦄ := by
  unfold objects.quota.split_items_clear
  simp only [quota_item_child_processes_eq, quota_item_endpoints_eq,
    quota_item_notifications_eq, quota_item_committed_pages_eq, quota_item_loaded_pages_eq]
  rw [quota_split_items_clear_eq]
  simp only [recordOf_eq, QuotaRecord.get, PerItem.get]
  step*

/-! ## The entries -/

/-- `QuotaRecord::check(item, n)` is `QuotaRecord.check`. -/
@[step] theorem quota_check_spec (record : objects.QuotaRecord) (item : objects.QuotaItem)
    (n : U64) :
    objects.quota.QuotaRecord.check record item n ⦃ r =>
      Agrees (fun _ _ => True) errorOf r
        ((recordOf record).check (itemOf item) (word64 n)) ⦄ := by
  unfold objects.quota.QuotaRecord.check
  step*
  all_goals
    have hq : (recordOf record).get (itemOf item) = itemQuotaOf iq := quota_get_rec i_post iq_post
    simp only [QuotaRecord.check, hq, itemQuotaOf, word64_toNat]
  · have hb := ‹b = true›
    rw [b_post, decide_eq_true_iff] at hb
    simp only [hb, ↓reduceIte, agrees_ok_ok]
  · have hb := ‹¬b = true›
    rw [b_post, decide_eq_true_iff] at hb
    simp only [hb, ↓reduceIte, agrees_err_error, errorOf]

/-- `QuotaRecord::usage(item)` is `QuotaRecord.usage`. -/
@[step] theorem quota_usage_spec (record : objects.QuotaRecord) (item : objects.QuotaItem) :
    objects.quota.QuotaRecord.usage record item ⦃ q =>
      itemQuotaOf q = (recordOf record).usage (itemOf item) ⦄ := by
  unfold objects.quota.QuotaRecord.usage
  step*
  exact (quota_get_rec i_post q_post).symm

/-- `QuotaRecord::charge(item, n, class)` is `QuotaRecord.charge`. -/
@[step] theorem quota_charge_spec (record : objects.QuotaRecord) (item : objects.QuotaItem)
    (n : U64) (cls : objects.AllocClass) :
    objects.quota.QuotaRecord.charge record item n cls ⦃ r record' =>
      Writes (recordOf · = ·) (fun _ _ => True) (errorOf · = ·) record r record'
        (((recordOf record).charge (itemOf item) (word64 n) (classOf cls)).map (·, ())) ⦄ := by
  unfold objects.quota.QuotaRecord.charge
  cases cls
  · step*
    all_goals
      have hq : (recordOf record).get (itemOf item) = itemQuotaOf quota :=
        quota_get_rec index_post quota_post
    · have hc : quota.ordinary.val + n.val ≤ quota.limit.val := by
        have hb := ‹b = true›
        rw [b_post, decide_eq_true_iff] at hb
        exact hb
      subst a_post
      simp only [classOf, quota_charge_ordinary_eq, hq, itemQuotaOf, word64_toNat, hc,
        ↓reduceIte, Except.map, writes_ok_ok, true_and]
      rw [quota_set_rec index_post]
      simp only [itemQuotaOf, quota_word64_add i_post]
    · have hc : ¬ quota.ordinary.val + n.val ≤ quota.limit.val := by
        have hb := ‹¬b = true›
        rw [b_post, decide_eq_true_iff] at hb
        exact hb
      simp only [classOf, quota_charge_ordinary_eq, hq, itemQuotaOf, word64_toNat, hc,
        ↓reduceIte, Except.map, writes_err_error, errorOf, and_self]
  · step*
    all_goals
      have hq : (recordOf record).get (itemOf item) = itemQuotaOf quota :=
        quota_get_rec index_post quota_post
    · simp only [‹o = none›, U64.max_eq] at o_post
      have hc : ¬ quota.control.val + n.val < 2 ^ 64 := by omega
      simp only [classOf, QuotaRecord.charge, hq, itemQuotaOf, word64_toNat, hc, ↓reduceIte,
        Except.map, writes_err_error, errorOf, and_self]
    · simp only [‹o = some control›, U64.max_eq] at o_post
      have hc : quota.control.val + n.val < 2 ^ 64 := by omega
      subst a_post
      simp only [classOf, QuotaRecord.charge, hq, itemQuotaOf, word64_toNat, hc, ↓reduceIte,
        Except.map, writes_ok_ok, true_and]
      rw [quota_set_rec index_post]
      simp only [itemQuotaOf, quota_word64_add o_post.2.1]

/-- `QuotaRecord::credit(item, n, class)` is `QuotaRecord.credit`. -/
@[step] theorem quota_credit_spec (record : objects.QuotaRecord) (item : objects.QuotaItem)
    (n : U64) (cls : objects.AllocClass) :
    objects.quota.QuotaRecord.credit record item n cls ⦃ r record' =>
      Writes (recordOf · = ·) (fun _ _ => True) (errorOf · = ·) record r record'
        (((recordOf record).credit (itemOf item) (word64 n) (classOf cls)).map (·, ())) ⦄ := by
  unfold objects.quota.QuotaRecord.credit
  cases cls
  · step*
    all_goals
      have hq : (recordOf record).get (itemOf item) = itemQuotaOf quota :=
        quota_get_rec index_post quota_post
    · have hc : n.val ≤ quota.ordinary.val := i_post1
      subst a_post
      simp only [classOf, QuotaRecord.credit, hq, itemQuotaOf, word64_toNat, hc, ↓reduceIte,
        Except.map, writes_ok_ok, true_and]
      rw [quota_set_rec index_post]
      simp only [itemQuotaOf, quota_word64_sub i_post hc]
    · have hc : ¬ n.val ≤ quota.ordinary.val := ‹¬n ≤ quota.ordinary›
      simp only [classOf, QuotaRecord.credit, hq, itemQuotaOf, word64_toNat, hc, ↓reduceIte,
        Except.map, writes_err_error, errorOf, and_self]
  · step*
    all_goals
      have hq : (recordOf record).get (itemOf item) = itemQuotaOf quota :=
        quota_get_rec index_post quota_post
    · have hc : n.val ≤ quota.control.val := i_post1
      subst a_post
      simp only [classOf, QuotaRecord.credit, hq, itemQuotaOf, word64_toNat, hc, ↓reduceIte,
        Except.map, writes_ok_ok, true_and]
      rw [quota_set_rec index_post]
      simp only [itemQuotaOf, quota_word64_sub i_post hc]
    · have hc : ¬ n.val ≤ quota.control.val := ‹¬n ≤ quota.control›
      simp only [classOf, QuotaRecord.credit, hq, itemQuotaOf, word64_toNat, hc, ↓reduceIte,
        Except.map, writes_err_error, errorOf, and_self]

/-- `QuotaRecord::split(child, item, share)` is `QuotaRecord.split`. -/
@[step] theorem quota_split_spec (self child : objects.QuotaRecord) (item : objects.SplitItem)
    (share : U64) :
    objects.quota.QuotaRecord.split self child item share ⦃ r parent' child' =>
      Writes (fun (p, c) (P, C) => recordOf p = P ∧ recordOf c = C) (fun _ _ => True)
        (errorOf · = ·) (self, child) r (parent', child')
        (((recordOf self).split (recordOf child) (splitItemOf item) (word64 share)).map
          (·, ())) ⦄ := by
  unfold objects.quota.QuotaRecord.split
  step*
  all_goals
    have hp : (recordOf self).get (splitItemOf item).item = itemQuotaOf parent :=
      quota_get_rec index_post parent_post
    have hc : (recordOf child).get (splitItemOf item).item = itemQuotaOf own :=
      quota_get_rec index_post own_post
  · have h1 : ¬ parent.limit.val < parent.ordinary.val + share.val := by
      have hb := ‹b = true›
      rw [b_post, decide_eq_true_iff] at hb
      omega
    simp only [‹o = none›, U64.max_eq] at o_post
    have h2 : 2 ^ 64 ≤ own.limit.val + share.val := by omega
    simp only [QuotaRecord.split, hp, hc, itemQuotaOf, word64_toNat, h1, h2, ↓reduceIte,
      Except.map, writes_err_error, errorOf, and_self]
  · have h1 : ¬ parent.limit.val < parent.ordinary.val + share.val := by
      have hb := ‹b = true›
      rw [b_post, decide_eq_true_iff] at hb
      omega
    simp only [‹o = some limit›, U64.max_eq] at o_post
    have h2 : ¬ 2 ^ 64 ≤ own.limit.val + share.val := by omega
    subst a_post a1_post
    simp only [QuotaRecord.split, hp, hc, itemQuotaOf, word64_toNat, h1, h2, ↓reduceIte,
      Except.map, writes_ok_ok, true_and]
    rw [quota_set_rec index_post, quota_set_rec index_post]
    simp only [itemQuotaOf, quota_word64_sub i_post i_post1, quota_word64_add o_post.2.1,
      and_self]
  · have h1 : parent.limit.val < parent.ordinary.val + share.val := by
      have hb := ‹¬b = true›
      rw [b_post, decide_eq_true_iff] at hb
      omega
    simp only [QuotaRecord.split, hp, itemQuotaOf, word64_toNat, h1, ↓reduceIte,
      Except.map, writes_err_error, errorOf, and_self]

/-- `QuotaRecord::start_root(limits)` is `QuotaRecord.startRoot`. -/
@[step] theorem quota_start_root_spec (record : objects.QuotaRecord) (limits : objects.Limits) :
    objects.quota.QuotaRecord.start_root record limits ⦃ r record' =>
      Writes (recordOf · = ·) (fun _ _ => True) (errorOf · = ·) record r record'
        (((recordOf record).startRoot (limitsOf limits)).map (·, ())) ⦄ := by
  unfold objects.quota.QuotaRecord.start_root
  simp only [quota_item_child_processes_eq, quota_item_endpoints_eq,
    quota_item_notifications_eq, quota_item_committed_pages_eq, quota_item_loaded_pages_eq]
  step*
  · have hb : SplitItem.all.all (fun i => (recordOf record).get i.item == ItemQuota.zero) =
        true := by
      rw [← b_post]; exact ‹b = true›
    simp only [quota_startRoot_eq, hb, ↓reduceIte, Except.map, writes_ok_ok, true_and]
    rw [a4_post, quota_set_of quota_place_5, a3_post, quota_set_of quota_place_4, a2_post,
      quota_set_of quota_place_2, a1_post, quota_set_of quota_place_1, a_post,
      quota_set_rec quota_place_0, iq_post, iq1_post, iq2_post, iq3_post, iq4_post]
    rfl
  · have hb : SplitItem.all.all (fun i => (recordOf record).get i.item == ItemQuota.zero) =
        false := by
      rw [← b_post]; simpa using ‹¬b = true›
    simp only [quota_startRoot_eq, hb, Bool.false_eq_true, ↓reduceIte, Except.map,
      writes_err_error, errorOf, and_self]

/-- `QuotaRecord::merge(child)` is `QuotaRecord.merge`. -/
@[step] theorem quota_merge_spec (parent child : objects.QuotaRecord) :
    objects.quota.QuotaRecord.merge parent child ⦃ r parent' child' =>
      Writes (fun (p, c) (P, C) => recordOf p = P ∧ recordOf c = C) (fun _ _ => True)
        (errorOf · = ·) (parent, child) r (parent', child')
        (((recordOf parent).merge (recordOf child)).map (·, ())) ⦄ := by
  unfold objects.quota.QuotaRecord.merge
  simp only [quota_item_child_processes_eq, quota_item_endpoints_eq,
    quota_item_notifications_eq, quota_item_committed_pages_eq, quota_item_loaded_pages_eq]
  step*
  · have hb : SplitItem.all.any (fun i => ((recordOf child).get i.item).used ≠ 0) = true := by
      rw [← b_post]; exact ‹b = true›
    rw [quota_merge_used _ _ hb]
    simp only [Except.map, writes_err_error, errorOf, and_self]
  all_goals
    have hb : SplitItem.all.any (fun i => ((recordOf child).get i.item).used ≠ 0) = false := by
      rw [← b_post]; simpa using ‹¬b = true›
    have g0 : (recordOf parent).get .childProcesses = itemQuotaOf iq := quota_get_rec rfl iq_post
    have c0 : (recordOf child).get .childProcesses = itemQuotaOf iq1 := quota_get_rec rfl iq1_post
  · have hk := quota_map_none ‹o = none› o_post
    rw [quota_merge_overflow (recordOf parent) (recordOf child) hb .childProcesses
      (by simp only [SplitItem.item, g0, c0]; omega)]
    simp only [Except.map, writes_err_error, errorOf, and_self]
  all_goals
    obtain ⟨f0, q0⟩ := quota_map_some ‹o = some quota› o_post
    have g1 : (recordOf parent).get .endpoints = itemQuotaOf iq2 := quota_get_rec rfl iq2_post
    have c1 : (recordOf child).get .endpoints = itemQuotaOf iq3 := quota_get_rec rfl iq3_post
  · have hk := quota_map_none ‹o1 = none› o1_post
    rw [quota_merge_overflow (recordOf parent) (recordOf child) hb .endpoints
      (by simp only [SplitItem.item, g1, c1]; omega)]
    simp only [Except.map, writes_err_error, errorOf, and_self]
  all_goals
    obtain ⟨f1, q1⟩ := quota_map_some ‹o1 = some quota1› o1_post
    have g2 : (recordOf parent).get .notifications = itemQuotaOf iq4 := quota_get_rec rfl iq4_post
    have c2 : (recordOf child).get .notifications = itemQuotaOf iq5 := quota_get_rec rfl iq5_post
  · have hk := quota_map_none ‹o2 = none› o2_post
    rw [quota_merge_overflow (recordOf parent) (recordOf child) hb .notifications
      (by simp only [SplitItem.item, g2, c2]; omega)]
    simp only [Except.map, writes_err_error, errorOf, and_self]
  all_goals
    obtain ⟨f2, q2⟩ := quota_map_some ‹o2 = some quota2› o2_post
    have g3 : (recordOf parent).get .committedPages = itemQuotaOf iq6 :=
      quota_get_rec rfl iq6_post
    have c3 : (recordOf child).get .committedPages = itemQuotaOf iq7 :=
      quota_get_rec rfl iq7_post
  · have hk := quota_map_none ‹o3 = none› o3_post
    rw [quota_merge_overflow (recordOf parent) (recordOf child) hb .committedPages
      (by simp only [SplitItem.item, g3, c3]; omega)]
    simp only [Except.map, writes_err_error, errorOf, and_self]
  all_goals
    obtain ⟨f3, q3⟩ := quota_map_some ‹o3 = some quota3› o3_post
    have g4 : (recordOf parent).get .loadedPages = itemQuotaOf iq8 := quota_get_rec rfl iq8_post
    have c4 : (recordOf child).get .loadedPages = itemQuotaOf iq9 := quota_get_rec rfl iq9_post
  · have hk := quota_map_none ‹o4 = none› o4_post
    rw [quota_merge_overflow (recordOf parent) (recordOf child) hb .loadedPages
      (by simp only [SplitItem.item, g4, c4]; omega)]
    simp only [Except.map, writes_err_error, errorOf, and_self]
  · obtain ⟨f4, q4⟩ := quota_map_some ‹o4 = some quota4› o4_post
    have hfits : ∀ k : SplitItem,
        ((recordOf parent).get k.item).limit.toNat + ((recordOf child).get k.item).limit.toNat <
          2 ^ 64 := by
      intro k
      cases k
      · simp only [SplitItem.item, g0, c0]; exact f0
      · simp only [SplitItem.item, g1, c1]; exact f1
      · simp only [SplitItem.item, g2, c2]; exact f2
      · simp only [SplitItem.item, g3, c3]; exact f3
      · simp only [SplitItem.item, g4, c4]; exact f4
    have e11 : itemQuotaOf iq11 = (recordOf child).get .endpoints := by
      rw [← quota_get_of (j := .endpoints) rfl iq11_post, a5_post, quota_set_rec quota_place_0]
      simp only [quota_get_set_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    have e13 : itemQuotaOf iq13 = (recordOf child).get .notifications := by
      rw [← quota_get_of (j := .notifications) rfl iq13_post, a6_post,
        quota_set_of quota_place_1, a5_post, quota_set_rec quota_place_0]
      simp only [quota_get_set_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    have e15 : itemQuotaOf iq15 = (recordOf child).get .committedPages := by
      rw [← quota_get_of (j := .committedPages) rfl iq15_post, a7_post,
        quota_set_of quota_place_2, a6_post, quota_set_of quota_place_1, a5_post,
        quota_set_rec quota_place_0]
      simp only [quota_get_set_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    have e17 : itemQuotaOf iq17 = (recordOf child).get .loadedPages := by
      rw [← quota_get_of (j := .loadedPages) rfl iq17_post, a8_post,
        quota_set_of quota_place_4, a7_post, quota_set_of quota_place_2, a6_post,
        quota_set_of quota_place_1, a5_post, quota_set_rec quota_place_0]
      simp only [quota_get_set_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    rw [quota_merge_fits _ _ hb hfits]
    simp only [Except.map, writes_ok_ok, true_and]
    refine ⟨?_, ?_⟩
    · rw [a4_post, quota_set_of quota_place_5, a3_post, quota_set_of quota_place_4, a2_post,
        quota_set_of quota_place_2, a1_post, quota_set_of quota_place_1, a_post,
        quota_set_rec quota_place_0, q0, q1, q2, q3, q4, g0, c0, g1, c1, g2, c2, g3, c3, g4, c4]
    · rw [a9_post, quota_set_of quota_place_5, a8_post, quota_set_of quota_place_4, a7_post,
        quota_set_of quota_place_2, a6_post, quota_set_of quota_place_1, a5_post,
        quota_set_rec quota_place_0, iq18_post, iq16_post, iq14_post, iq12_post, iq10_post, e17,
        e15, e13, e11, c0]

end Krepi.Proofs.Objects.Refinement
