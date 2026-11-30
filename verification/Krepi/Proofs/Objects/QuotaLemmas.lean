module

public import Krepi.SpecProperties.Objects.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.TableLemmas

/-!
# Objects: lemmas about quota records

Lemmas about the quota records of the specification of the `objects`
component, for general records:

- `quota_get_set` and its cases, `quota_get_zero`, `start_get`: the items of
  a record after `set`, of the record of 0 and of the starting state;
- what each entry that succeeds gives, item by item: `check_ok`,
  `charge_ordinary_ok`, `charge_control_ok`, `charge_get`, `credit_ordinary_ok`,
  `credit_control_ok`, `credit_get`, `split_ok`, `split_get`, `merge_ok`,
  `startRoot_ok`;
- the limits: `withinLimits_iff`, `withinLimits_set`, and the preservation of
  `QuotaRecord.WithinLimits` by each entry (`charge_withinLimits` to
  `startRoot_withinLimits`), the record of 0 and the starting state
  (`zero_withinLimits`, `start_withinLimits`), and the transfer of limits by
  `split` and `merge` (`split_keepsLimits`, `merge_keepsLimits`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Objects

open Krepi.Spec.Objects

/-! ## Items of a record -/

theorem quota_get_set (r : QuotaRecord) (i j : Item) (q : ItemQuota) :
    (r.set i q).get j = if j = i then q else r.get j := by
  simp only [QuotaRecord.set, QuotaRecord.get, perItem_get_set]

@[simp] theorem quota_get_set_self (r : QuotaRecord) (i : Item) (q : ItemQuota) :
    (r.set i q).get i = q := by
  simp [quota_get_set]

theorem quota_get_set_ne (r : QuotaRecord) {i j : Item} (q : ItemQuota) (h : j ≠ i) :
    (r.set i q).get j = r.get j := by
  simp [quota_get_set, h]

@[simp] theorem quota_get_zero (i : Item) : QuotaRecord.zero.get i = ItemQuota.zero := by
  cases i <;> rfl

@[simp] theorem itemQuota_used_zero : ItemQuota.zero.used = 0 := rfl

theorem start_get (c tp : UInt64) (j : Item) :
    (QuotaRecord.start c tp).get j =
      if j = .pageTables then ⟨tp, tp, 0⟩ else if j = .capabilitySlots then ⟨c, 0, 0⟩
      else ItemQuota.zero := by
  cases j <;> rfl

/-! ## The entries item by item -/

theorem check_ok {r : QuotaRecord} {i : Item} {n : UInt64} :
    r.check i n = .ok () ↔ (r.get i).ordinary.toNat + n.toNat ≤ (r.get i).limit.toNat := by
  unfold QuotaRecord.check
  by_cases h : (r.get i).ordinary.toNat + n.toNat ≤ (r.get i).limit.toNat <;> simp [h]

theorem charge_ordinary_ok {r r' : QuotaRecord} {i : Item} {n : UInt64} :
    r.charge i n .ordinary = .ok r' ↔
      (r.get i).ordinary.toNat + n.toNat ≤ (r.get i).limit.toNat ∧
        r' = r.set i { r.get i with ordinary := (r.get i).ordinary + n } := by
  simp only [QuotaRecord.charge, QuotaRecord.check]
  by_cases h : (r.get i).ordinary.toNat + n.toNat ≤ (r.get i).limit.toNat <;>
    simp [h, bind, Except.bind, pure, Except.pure, eq_comm]

theorem charge_control_ok {r r' : QuotaRecord} {i : Item} {n : UInt64} :
    r.charge i n .control = .ok r' ↔
      (r.get i).control.toNat + n.toNat < 2 ^ 64 ∧
        r' = r.set i { r.get i with control := (r.get i).control + n } := by
  simp only [QuotaRecord.charge]
  by_cases h : (r.get i).control.toNat + n.toNat < 2 ^ 64 <;> simp [h, eq_comm]

/-- A charge that succeeds adds `n` to the usage of its item, of the class of
the call, and changes no limit. -/
theorem charge_get {r r' : QuotaRecord} {i : Item} {n : UInt64} {c : AllocClass}
    (h : r.charge i n c = .ok r') (j : Item) :
    (r'.get j).limit = (r.get j).limit ∧
      (r'.get j).used = (r.get j).used + (if j = i then n.toNat else 0) ∧
      (r'.get j).ordinary.toNat =
        (r.get j).ordinary.toNat + (if j = i ∧ c = .ordinary then n.toNat else 0) := by
  have hl := UInt64.toNat_lt ((r.get i).limit)
  cases c
  · obtain ⟨hc, rfl⟩ := charge_ordinary_ok.1 h
    by_cases hj : j = i
    · subst hj
      have e : ((r.get j).ordinary + n).toNat = (r.get j).ordinary.toNat + n.toNat := by
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
      refine ⟨by simp, ?_, by simp [e]⟩
      simp [ItemQuota.used, e]; omega
    · simp [quota_get_set_ne _ _ hj, hj]
  · obtain ⟨hc, rfl⟩ := charge_control_ok.1 h
    by_cases hj : j = i
    · subst hj
      have e : ((r.get j).control + n).toNat = (r.get j).control.toNat + n.toNat := by
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt hc]
      refine ⟨by simp, ?_, by simp⟩
      simp [ItemQuota.used, e]; omega
    · simp [quota_get_set_ne _ _ hj, hj]

theorem credit_ordinary_ok {r r' : QuotaRecord} {i : Item} {n : UInt64} :
    r.credit i n .ordinary = .ok r' ↔
      n.toNat ≤ (r.get i).ordinary.toNat ∧
        r' = r.set i { r.get i with ordinary := (r.get i).ordinary - n } := by
  simp only [QuotaRecord.credit]
  by_cases h : n.toNat ≤ (r.get i).ordinary.toNat <;> simp [h, eq_comm]

theorem credit_control_ok {r r' : QuotaRecord} {i : Item} {n : UInt64} :
    r.credit i n .control = .ok r' ↔
      n.toNat ≤ (r.get i).control.toNat ∧
        r' = r.set i { r.get i with control := (r.get i).control - n } := by
  simp only [QuotaRecord.credit]
  by_cases h : n.toNat ≤ (r.get i).control.toNat <;> simp [h, eq_comm]

/-- A credit that succeeds takes `n` from the usage of its item, of the class
of the call, which was at least `n`, and changes no limit. -/
theorem credit_get {r r' : QuotaRecord} {i : Item} {n : UInt64} {c : AllocClass}
    (h : r.credit i n c = .ok r') (j : Item) :
    (r'.get j).limit = (r.get j).limit ∧
      (r'.get j).used + (if j = i then n.toNat else 0) = (r.get j).used ∧
      (r'.get j).ordinary.toNat ≤ (r.get j).ordinary.toNat := by
  cases c
  · obtain ⟨hc, rfl⟩ := credit_ordinary_ok.1 h
    by_cases hj : j = i
    · subst hj
      have e := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 hc)
      refine ⟨by simp, ?_, by simp [e]⟩
      simp [ItemQuota.used, e]; omega
    · simp [quota_get_set_ne _ _ hj, hj]
  · obtain ⟨hc, rfl⟩ := credit_control_ok.1 h
    by_cases hj : j = i
    · subst hj
      have e := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 hc)
      refine ⟨by simp, ?_, by simp⟩
      simp [ItemQuota.used, e]; omega
    · simp [quota_get_set_ne _ _ hj, hj]

theorem split_ok {p c p' c' : QuotaRecord} {i : SplitItem} {n : UInt64}
    (h : p.split c i n = .ok (p', c')) :
    (p.get i.item).ordinary.toNat + n.toNat ≤ (p.get i.item).limit.toNat ∧
      (c.get i.item).limit.toNat + n.toNat < 2 ^ 64 ∧
      p' = p.set i.item { p.get i.item with limit := (p.get i.item).limit - n } ∧
      c' = c.set i.item { c.get i.item with limit := (c.get i.item).limit + n } := by
  unfold QuotaRecord.split at h
  by_cases h₁ : (p.get i.item).limit.toNat < (p.get i.item).ordinary.toNat + n.toNat
  · simp [h₁] at h
  · by_cases h₂ : 2 ^ 64 ≤ (c.get i.item).limit.toNat + n.toNat
    · simp [h₁, h₂] at h
    · simp only [h₁, h₂, ite_false, Except.ok.injEq, Prod.mk.injEq] at h
      exact ⟨by omega, by omega, h.1.symm, h.2.symm⟩

/-- A split that succeeds moves `n` of limit of its item from the parent to the
child and changes no usage. -/
theorem split_get {p c p' c' : QuotaRecord} {i : SplitItem} {n : UInt64}
    (h : p.split c i n = .ok (p', c')) (j : Item) :
    p'.get j = (if j = i.item then { p.get j with limit := (p.get j).limit - n } else p.get j) ∧
      c'.get j = (if j = i.item then { c.get j with limit := (c.get j).limit + n } else c.get j) ∧
      (p'.get j).used = (p.get j).used ∧ (c'.get j).used = (c.get j).used ∧
      (p'.get j).ordinary = (p.get j).ordinary ∧ (c'.get j).ordinary = (c.get j).ordinary ∧
      (p'.get j).limit.toNat + (if j = i.item then n.toNat else 0) = (p.get j).limit.toNat ∧
      (c'.get j).limit.toNat = (c.get j).limit.toNat + (if j = i.item then n.toNat else 0) := by
  obtain ⟨h₁, h₂, rfl, rfl⟩ := split_ok h
  by_cases hj : j = i.item
  · subst hj
    simp only [quota_get_set_self, ite_true, ItemQuota.used, true_and]
    have hn : n ≤ (p.get i.item).limit := UInt64.le_iff_toNat_le.2 (by omega)
    rw [UInt64.toNat_sub_of_le _ _ hn, UInt64.toNat_add, Nat.mod_eq_of_lt h₂]
    omega
  · simp [quota_get_set_ne _ _ hj, hj]

/-- A merge that succeeds: the child's usages of the five split items are 0,
the parent's limits of them rise by the child's, which are 0 afterwards, and
the two other items of both records are unchanged. -/
theorem merge_ok {p c p' c' : QuotaRecord} (h : p.merge c = .ok (p', c')) :
    (∀ k : SplitItem, (c.get k.item).used = 0) ∧
      (∀ k : SplitItem, (p.get k.item).limit.toNat + (c.get k.item).limit.toNat < 2 ^ 64) ∧
      (∀ k : SplitItem, p'.get k.item =
        { p.get k.item with limit := (p.get k.item).limit + (c.get k.item).limit }) ∧
      (∀ k : SplitItem, c'.get k.item = { c.get k.item with limit := 0 }) ∧
      p'.get .capabilitySlots = p.get .capabilitySlots ∧ p'.get .pageTables = p.get .pageTables ∧
      c'.get .capabilitySlots = c.get .capabilitySlots ∧ c'.get .pageTables = c.get .pageTables := by
  unfold QuotaRecord.merge at h
  split at h
  · exact absurd h (by simp)
  · rename_i h₁
    split at h
    · exact absurd h (by simp)
    · rename_i h₂
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [List.any_eq_true, not_exists, not_and, decide_eq_true_eq] at h₁ h₂
      refine ⟨fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_, ?_, ?_, ?_, ?_⟩
      · have := h₁ k (mem_splitItem_all k); simpa using this
      · have := h₂ k (mem_splitItem_all k); omega
      · cases k <;> simp [SplitItem.all, SplitItem.item, quota_get_set]
      · cases k <;> simp [SplitItem.all, SplitItem.item, quota_get_set]
      all_goals simp [SplitItem.all, SplitItem.item, quota_get_set]

/-- A `start_root` that succeeds: the five split items were 0 and get the
root's starting limits with no usage, and the two other items are unchanged. -/
theorem startRoot_ok {r r' : QuotaRecord} {l : Limits} (h : r.startRoot l = .ok r') :
    (∀ k : SplitItem, r.get k.item = ItemQuota.zero) ∧
      (∀ k : SplitItem, r'.get k.item = ⟨l.get k, 0, 0⟩) ∧
      r'.get .capabilitySlots = r.get .capabilitySlots ∧ r'.get .pageTables = r.get .pageTables := by
  unfold QuotaRecord.startRoot at h
  split at h
  · rename_i h₁
    simp only [Except.ok.injEq] at h
    subst h
    simp only [List.all_eq_true, beq_iff_eq] at h₁
    have hz : ∀ k : SplitItem, r.get k.item = ItemQuota.zero := fun k => h₁ k (mem_splitItem_all k)
    refine ⟨hz, fun k => ?_, ?_, ?_⟩
    · have := hz k
      cases k <;> simp_all [SplitItem.all, SplitItem.item, quota_get_set, ItemQuota.zero]
    all_goals simp [SplitItem.all, SplitItem.item, quota_get_set]
  · exact absurd h (by simp)

/-! ## Limits -/

theorem withinLimits_iff (r : QuotaRecord) :
    r.WithinLimits ↔ ∀ i, (r.get i).ordinary.toNat ≤ (r.get i).limit.toNat :=
  ⟨fun h i => h i (mem_item_all i), fun h i _ => h i⟩

theorem withinLimits_set {r : QuotaRecord} (h : r.WithinLimits) (i : Item) {q : ItemQuota}
    (hq : q.ordinary.toNat ≤ q.limit.toNat) : (r.set i q).WithinLimits := by
  rw [withinLimits_iff] at h ⊢
  intro j
  by_cases hj : j = i
  · subst hj; simpa using hq
  · rw [quota_get_set_ne _ _ hj]; exact h j

theorem zero_withinLimits : QuotaRecord.zero.WithinLimits := by
  rw [withinLimits_iff]; intro i; simp [ItemQuota.zero]

theorem start_withinLimits (c tp : UInt64) : (QuotaRecord.start c tp).WithinLimits := by
  rw [withinLimits_iff]; intro j
  rw [start_get]
  split
  · simp
  · split <;> simp [ItemQuota.zero]

theorem charge_withinLimits {r r' : QuotaRecord} {i : Item} {n : UInt64} {c : AllocClass}
    (hr : r.WithinLimits) (h : r.charge i n c = .ok r') : r'.WithinLimits := by
  rw [withinLimits_iff] at hr ⊢
  intro j
  obtain ⟨hl, -, ho⟩ := charge_get h j
  rw [hl, ho]
  by_cases hj : j = i ∧ c = .ordinary
  · obtain ⟨rfl, rfl⟩ := hj
    obtain ⟨hc, -⟩ := charge_ordinary_ok.1 h
    simpa using hc
  · simpa [hj] using hr j

theorem credit_withinLimits {r r' : QuotaRecord} {i : Item} {n : UInt64} {c : AllocClass}
    (hr : r.WithinLimits) (h : r.credit i n c = .ok r') : r'.WithinLimits := by
  rw [withinLimits_iff] at hr ⊢
  intro j
  obtain ⟨hl, -, ho⟩ := credit_get h j
  rw [hl]
  exact Nat.le_trans ho (hr j)

theorem split_withinLimits {p c p' c' : QuotaRecord} {i : SplitItem} {n : UInt64}
    (hp : p.WithinLimits) (hc : c.WithinLimits) (h : p.split c i n = .ok (p', c')) :
    p'.WithinLimits ∧ c'.WithinLimits := by
  rw [withinLimits_iff] at hp hc ⊢
  rw [withinLimits_iff]
  obtain ⟨h₁, -, -, -⟩ := split_ok h
  refine ⟨fun j => ?_, fun j => ?_⟩
  · obtain ⟨-, -, -, -, ho, -, hl, -⟩ := split_get h j
    rw [ho]
    by_cases hj : j = i.item
    · subst hj; simp only [ite_true] at hl; omega
    · simp only [hj, ite_false, Nat.add_zero] at hl; rw [hl]; exact hp j
  · obtain ⟨-, -, -, -, -, ho, -, hl⟩ := split_get h j
    rw [ho, hl]
    exact Nat.le_trans (hc j) (Nat.le_add_right _ _)

theorem merge_withinLimits {p c p' c' : QuotaRecord} (hp : p.WithinLimits) (hc : c.WithinLimits)
    (h : p.merge c = .ok (p', c')) : p'.WithinLimits ∧ c'.WithinLimits := by
  rw [withinLimits_iff] at hp hc
  rw [withinLimits_iff, withinLimits_iff]
  obtain ⟨hu, ho, hp', hc', h₁, h₂, h₃, h₄⟩ := merge_ok h
  have hp'' : ∀ k : SplitItem, (p'.get k.item).ordinary.toNat ≤ (p'.get k.item).limit.toNat := by
    intro k
    rw [hp' k]
    have := hp k.item; have := ho k
    simp only [UInt64.toNat_add]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hc'' : ∀ k : SplitItem, (c'.get k.item).ordinary.toNat ≤ (c'.get k.item).limit.toNat := by
    intro k
    rw [hc' k]
    have := hu k
    simp only [ItemQuota.used] at this
    simp; omega
  refine ⟨fun j => ?_, fun j => ?_⟩
  · cases j
    · exact hp'' .childProcesses
    · exact hp'' .endpoints
    · exact hp'' .notifications
    · rw [h₁]; exact hp _
    · exact hp'' .committedPages
    · exact hp'' .loadedPages
    · rw [h₂]; exact hp _
  · cases j
    · exact hc'' .childProcesses
    · exact hc'' .endpoints
    · exact hc'' .notifications
    · rw [h₃]; exact hc _
    · exact hc'' .committedPages
    · exact hc'' .loadedPages
    · rw [h₄]; exact hc _

theorem startRoot_withinLimits {r r' : QuotaRecord} {l : Limits} (hr : r.WithinLimits)
    (h : r.startRoot l = .ok r') : r'.WithinLimits := by
  rw [withinLimits_iff] at hr ⊢
  obtain ⟨-, hk, h₁, h₂⟩ := startRoot_ok h
  have hk' : ∀ k : SplitItem, (r'.get k.item).ordinary.toNat ≤ (r'.get k.item).limit.toNat := by
    intro k; rw [hk k]; simp
  intro j
  cases j
  · exact hk' .childProcesses
  · exact hk' .endpoints
  · exact hk' .notifications
  · rw [h₁]; exact hr _
  · exact hk' .committedPages
  · exact hk' .loadedPages
  · rw [h₂]; exact hr _

/-! ## Transfers of limits -/

theorem split_keepsLimits {p c p' c' : QuotaRecord} {i : SplitItem} {n : UInt64}
    (h : p.split c i n = .ok (p', c')) (j : SplitItem) :
    (p'.get j.item).limit.toNat + (c'.get j.item).limit.toNat =
        (p.get j.item).limit.toNat + (c.get j.item).limit.toNat ∧
      ∀ k : Item, (p'.get k).used = (p.get k).used ∧ (c'.get k).used = (c.get k).used := by
  refine ⟨?_, fun k => ⟨(split_get h k).2.2.1, (split_get h k).2.2.2.1⟩⟩
  obtain ⟨-, -, -, -, -, -, h₁, h₂⟩ := split_get h j.item
  omega

theorem merge_keepsLimits {p c p' c' : QuotaRecord} (h : p.merge c = .ok (p', c')) (j : SplitItem) :
    (p'.get j.item).limit.toNat = (p.get j.item).limit.toNat + (c.get j.item).limit.toNat ∧
      (c'.get j.item).limit = 0 ∧
      ∀ k : Item, (p'.get k).used = (p.get k).used ∧ (c'.get k).used = (c.get k).used := by
  obtain ⟨-, ho, hp', hc', h₁, h₂, h₃, h₄⟩ := merge_ok h
  refine ⟨?_, by rw [hc' j], fun k => ?_⟩
  · rw [hp' j]
    simp only [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt (ho j)
  · have e : ∀ k : SplitItem, (p'.get k.item).used = (p.get k.item).used ∧
        (c'.get k.item).used = (c.get k.item).used := fun k => by
      rw [hp' k, hc' k]; exact ⟨rfl, rfl⟩
    cases k
    · exact e .childProcesses
    · exact e .endpoints
    · exact e .notifications
    · exact ⟨by rw [h₁], by rw [h₃]⟩
    · exact e .committedPages
    · exact e .loadedPages
    · exact ⟨by rw [h₂], by rw [h₄]⟩

end Krepi.Proofs.Objects
