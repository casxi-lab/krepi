module

public import Krepi.Proofs.Vm.Refinement.ObjectsLemmas
public import Krepi.Proofs.Objects.Refinement.QuotaRecordSpecLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: the quota records

The functions of a quota record that the target reaches: `check`, `usage`, `charge` and `credit`,
each against the function of `Krepi.Spec.Objects` of the same name, for every record and every
item, with the place of an item in the array of seven (`item_index_spec`) and the test of `check`
(`quota_within_spec`).
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Vm Krepi.Spec.Objects Krepi.Statements
open Krepi.Statements.Vm.Objects Krepi.Proofs.Objects.Refinement
open Krepi.Proofs.Vm.Refinement.TryLemmas

namespace Krepi.Proofs.Vm.Refinement.ObjectsLemmas

/-! ## Enumerations -/

/-- A class of charge of the code as the class of the specification of the same name. -/
def allocClassOf : objects.AllocClass → AllocClass
  | .Ordinary => .ordinary
  | .Control => .control

/-- A quota item of the code as the item of the specification of the same name. -/
def quotaItemOf : objects.QuotaItem → Item
  | .ChildProcesses => .childProcesses
  | .Endpoints => .endpoints
  | .Notifications => .notifications
  | .CapabilitySlots => .capabilitySlots
  | .CommittedPages => .committedPages
  | .LoadedPages => .loadedPages
  | .PageTables => .pageTables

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

/-! ## Places -/

/-- `item_index(item)`: the place of the item in the order of the item
table. -/
@[step] theorem item_index_spec (item : objects.QuotaItem) :
    objects.item_index item ⦃ i => i.val = itemPlace (quotaItemOf item) ∧ i.val < 7 ⦄ := by
  unfold objects.item_index
  cases item <;>
    simp [quotaItemOf, itemPlace, quota_item_child_processes_eq, quota_item_endpoints_eq,
      quota_item_notifications_eq, quota_item_capability_slots_eq,
      quota_item_committed_pages_eq, quota_item_loaded_pages_eq, quota_item_page_tables_eq]

/-! ## The functions of a record -/

/-- `within(quota, n)` is the test of `check`: the ordinary usage plus `n` is
at most the limit, compared as the room that the limit leaves. -/
@[step] theorem quota_within_spec (q : objects.ItemQuota) (n : U64) :
    objects.quota.within q n ⦃ b => b = decide (q.ordinary.val + n.val ≤ q.limit.val) ⦄ := by
  unfold objects.quota.within
  step*

/-- `QuotaRecord::check(item, n)` is `QuotaRecord.check`. -/
@[step] theorem quota_check_spec (record : objects.QuotaRecord) (item : objects.QuotaItem)
    (n : U64) :
    objects.quota.QuotaRecord.check record item n ⦃ r =>
      Agrees (fun _ _ => True) objectErrorOf r
        ((recordOf record).check (quotaItemOf item) (word64 n)) ⦄ := by
  unfold objects.quota.QuotaRecord.check
  step*
  all_goals
    have hq : (recordOf record).get (quotaItemOf item) = itemQuotaOf iq :=
      quota_get_rec i_post iq_post
    simp only [QuotaRecord.check, hq, itemQuotaOf, word64_toNat]
  · have hb := ‹b = true›
    rw [b_post, decide_eq_true_iff] at hb
    simp only [hb, ↓reduceIte, agrees_ok_ok]
  · have hb := ‹¬b = true›
    rw [b_post, decide_eq_true_iff] at hb
    simp only [hb, ↓reduceIte, agrees_err_error, objectErrorOf]

/-- `QuotaRecord::check` by the item of the record: the ordinary usage plus `n` is at most the
limit, or `QuotaExceeded`. -/
theorem quota_check_eq (record : objects.QuotaRecord) (item : objects.QuotaItem) (n : U64) :
    objects.quota.QuotaRecord.check record item n =
      ok (if ((recordOf record).get (quotaItemOf item)).ordinary.toNat + n.val ≤
          ((recordOf record).get (quotaItemOf item)).limit.toNat then .Ok ()
        else .Err .QuotaExceeded) := by
  obtain ⟨r, hr, h⟩ := spec_iff.1 (quota_check_spec record item n)
  rw [hr]
  by_cases hc : ((recordOf record).get (quotaItemOf item)).ordinary.toNat + n.val ≤
      ((recordOf record).get (quotaItemOf item)).limit.toNat
  · simp only [QuotaRecord.check, word64_toNat, hc, ↓reduceIte] at h ⊢
    cases r with
    | Ok u => rfl
    | Err e => exact False.elim h
  · simp only [QuotaRecord.check, word64_toNat, hc, ↓reduceIte] at h ⊢
    cases r with
    | Ok u => exact False.elim h
    | Err e =>
      rw [agrees_err_error] at h
      cases e <;> first | rfl | exact absurd h (by simp [objectErrorOf])

/-- `QuotaRecord::usage(item)`: the item of the record, as `QuotaRecord.usage` gives it. -/
@[step] theorem quota_usage_spec (record : objects.QuotaRecord) (item : objects.QuotaItem) :
    objects.quota.QuotaRecord.usage record item ⦃ q =>
      itemQuotaOf q = (recordOf record).get (quotaItemOf item) ⦄ := by
  unfold objects.quota.QuotaRecord.usage
  step*
  exact (quota_get_rec i_post q_post).symm

/-- `QuotaRecord::charge(item, n, class)` is `QuotaRecord.charge`. -/
@[step] theorem quota_charge_spec (record : objects.QuotaRecord) (item : objects.QuotaItem)
    (n : U64) (cls : objects.AllocClass) :
    objects.quota.QuotaRecord.charge record item n cls ⦃ r record' =>
      Writes (recordOf · = ·) (fun _ _ => True) (objectErrorOf · = ·) record r record'
        (((recordOf record).charge (quotaItemOf item) (word64 n) (allocClassOf cls)).map
          (·, ())) ⦄ := by
  unfold objects.quota.QuotaRecord.charge
  cases cls
  · step*
    all_goals
      have hq : (recordOf record).get (quotaItemOf item) = itemQuotaOf quota :=
        quota_get_rec index_post quota_post
    · have hc : quota.ordinary.val + n.val ≤ quota.limit.val := by
        have hb := ‹b = true›
        rw [b_post, decide_eq_true_iff] at hb
        exact hb
      subst a_post
      simp only [allocClassOf, quota_charge_ordinary_eq, hq, itemQuotaOf, word64_toNat, hc,
        ↓reduceIte, Except.map, writes_ok_ok, true_and]
      rw [quota_set_rec index_post]
      simp only [itemQuotaOf, quota_word64_add i_post]
    · have hc : ¬ quota.ordinary.val + n.val ≤ quota.limit.val := by
        have hb := ‹¬b = true›
        rw [b_post, decide_eq_true_iff] at hb
        exact hb
      simp only [allocClassOf, quota_charge_ordinary_eq, hq, itemQuotaOf, word64_toNat, hc,
        ↓reduceIte, Except.map, writes_err_error, objectErrorOf, and_self]
  · step*
    all_goals
      have hq : (recordOf record).get (quotaItemOf item) = itemQuotaOf quota :=
        quota_get_rec index_post quota_post
    · simp only [‹o = none›, U64.max_eq] at o_post
      have hc : ¬ quota.control.val + n.val < 2 ^ 64 := by omega
      simp only [allocClassOf, QuotaRecord.charge, hq, itemQuotaOf, word64_toNat, hc, ↓reduceIte,
        Except.map, writes_err_error, objectErrorOf, and_self]
    · simp only [‹o = some control›, U64.max_eq] at o_post
      have hc : quota.control.val + n.val < 2 ^ 64 := by omega
      subst a_post
      simp only [allocClassOf, QuotaRecord.charge, hq, itemQuotaOf, word64_toNat, hc, ↓reduceIte,
        Except.map, writes_ok_ok, true_and]
      rw [quota_set_rec index_post]
      simp only [itemQuotaOf, quota_word64_add o_post.2.1]

/-- `QuotaRecord::credit(item, n, class)` is `QuotaRecord.credit`. -/
@[step] theorem quota_credit_spec (record : objects.QuotaRecord) (item : objects.QuotaItem)
    (n : U64) (cls : objects.AllocClass) :
    objects.quota.QuotaRecord.credit record item n cls ⦃ r record' =>
      Writes (recordOf · = ·) (fun _ _ => True) (objectErrorOf · = ·) record r record'
        (((recordOf record).credit (quotaItemOf item) (word64 n) (allocClassOf cls)).map
          (·, ())) ⦄ := by
  unfold objects.quota.QuotaRecord.credit
  cases cls
  · step*
    all_goals
      have hq : (recordOf record).get (quotaItemOf item) = itemQuotaOf quota :=
        quota_get_rec index_post quota_post
    · have hc : n.val ≤ quota.ordinary.val := i_post1
      subst a_post
      simp only [allocClassOf, QuotaRecord.credit, hq, itemQuotaOf, word64_toNat, hc, ↓reduceIte,
        Except.map, writes_ok_ok, true_and]
      rw [quota_set_rec index_post]
      simp only [itemQuotaOf, quota_word64_sub i_post hc]
    · have hc : ¬ n.val ≤ quota.ordinary.val := ‹¬n ≤ quota.ordinary›
      simp only [allocClassOf, QuotaRecord.credit, hq, itemQuotaOf, word64_toNat, hc, ↓reduceIte,
        Except.map, writes_err_error, objectErrorOf, and_self]
  · step*
    all_goals
      have hq : (recordOf record).get (quotaItemOf item) = itemQuotaOf quota :=
        quota_get_rec index_post quota_post
    · have hc : n.val ≤ quota.control.val := i_post1
      subst a_post
      simp only [allocClassOf, QuotaRecord.credit, hq, itemQuotaOf, word64_toNat, hc, ↓reduceIte,
        Except.map, writes_ok_ok, true_and]
      rw [quota_set_rec index_post]
      simp only [itemQuotaOf, quota_word64_sub i_post hc]
    · have hc : ¬ n.val ≤ quota.control.val := ‹¬n ≤ quota.control›
      simp only [allocClassOf, QuotaRecord.credit, hq, itemQuotaOf, word64_toNat, hc, ↓reduceIte,
        Except.map, writes_err_error, objectErrorOf, and_self]

end Krepi.Proofs.Vm.Refinement.ObjectsLemmas
