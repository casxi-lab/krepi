module

public import Krepi.SpecProperties.BudgetLedger.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.BudgetLedger.StateLemmas

/-!
# Budget ledger: the arithmetic of charging and replenishment

Lemmas about the arithmetic that the charge and the replenishment of the
specification of the `budget-ledger` component share, for general values:

- machine widths: a value written back as 64 bits is at most its exact
  value, and equal to it below $2^{64}$ (`toNat_ofNat_le`,
  `toNat_ofNat_of_lt`);
- the period index: monotone in the time, at most the time less the epoch,
  and the boundaries around a time (`periodIndex_mul_le`,
  `lt_periodIndex_mul_add`, `index_mono`, `index_le`);
- bringing up to date: `replenished` lowers a `spent`, composes over
  boundaries (`replenished_add`), and a record or a class ledger brought up
  to date has a `spent` at most its old one and the stamp of the time
  (`upToDate_spent_le`, `upToDate_stamp_le`, and the same for
  `classUpToDate`);
- the closed form of a charge adds at most the length of the interval to the
  `spent` (`chargedSpent_le`), so a charged record or class ledger does too
  (`chargeRecord_spent_le`, `chargeClass_spent_le`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.BudgetLedger

open Krepi.Spec.BudgetLedger

/-! ## Machine widths -/

theorem toNat_ofNat_le (n : Nat) : (UInt64.ofNat n).toNat ≤ n := by
  rw [UInt64.toNat_ofNat']; exact Nat.mod_le _ _

theorem toNat_ofNat_of_lt {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n :=
  UInt64.toNat_ofNat_of_lt' h

/-! ## The period index -/

theorem periodIndex_mul_le (E P t : Nat) : periodIndex E P t * P ≤ t - E :=
  Nat.div_mul_le_self _ _

theorem lt_periodIndex_mul_add (E t : Nat) {P : Nat} (hP : 0 < P) :
    t - E < periodIndex E P t * P + P :=
  Nat.lt_div_mul_add hP

theorem periodIndex_le (E P t : Nat) : periodIndex E P t ≤ t - E := Nat.div_le_self _ _

theorem periodIndex_mono (E P : Nat) {t t' : Nat} (h : t ≤ t') :
    periodIndex E P t ≤ periodIndex E P t' :=
  Nat.div_le_div_right (by omega)

theorem index_mono (l : Ledger) {t t' : Nat} (h : t ≤ t') : l.index t ≤ l.index t' :=
  periodIndex_mono _ _ h

theorem index_le (l : Ledger) (t : Nat) : l.index t ≤ t - l.E := periodIndex_le _ _ _

/-- With a period of at least 1 tick, a time from the epoch lies in its
period: from its start to before the end of the period. -/
theorem index_bounds (l : Ledger) {t : Nat} (hP : 1 ≤ l.P) (hE : l.E ≤ t) :
    l.E + l.index t * l.P ≤ t ∧ t < l.periodEnd t := by
  have h1 := periodIndex_mul_le l.E l.P t
  have h2 := lt_periodIndex_mul_add l.E t (P := l.P) (by omega)
  simp only [Ledger.periodEnd, Krepi.Spec.BudgetLedger.periodEnd, Ledger.index] at h1 h2 ⊢
  rw [Nat.succ_mul]
  omega

/-! ## Bringing up to date -/

theorem replenished_le (s b k : Nat) : replenished s b k ≤ s := Nat.sub_le _ _

/-- Bringing a `spent` across `k` boundaries and then `k'` more is bringing it
across `k + k'` at once. -/
theorem replenished_add (s b k k' : Nat) :
    replenished (replenished s b k) b k' = replenished s b (k + k') := by
  simp only [replenished, Nat.add_mul, Nat.sub_sub]

theorem upToDate_spent_toNat (l : Ledger) (r : Record) (t : Nat) :
    (l.upToDate r t).spent.toNat =
      replenished r.spent.toNat r.budget (l.index t - r.stamp.toNat) := by
  rw [upToDate_spent, toNat_ofNat_of_lt]
  exact Nat.lt_of_le_of_lt (replenished_le _ _ _) (UInt64.toNat_lt _)

theorem upToDate_spent_le (l : Ledger) (r : Record) (t : Nat) :
    (l.upToDate r t).spent.toNat ≤ r.spent.toNat := by
  rw [upToDate_spent_toNat]; exact replenished_le _ _ _

theorem upToDate_stamp_le (l : Ledger) (r : Record) (t : Nat) :
    (l.upToDate r t).stamp.toNat ≤ l.index t := by
  rw [upToDate_stamp]; exact toNat_ofNat_le _

theorem upToDate_stamp_toNat (l : Ledger) (r : Record) {t : Nat} (h : t < 2 ^ 64) :
    (l.upToDate r t).stamp.toNat = l.index t := by
  rw [upToDate_stamp, toNat_ofNat_of_lt]
  have := index_le l t
  omega

@[simp] theorem upToDate_budget (l : Ledger) (r : Record) (t : Nat) :
    (l.upToDate r t).budget = r.budget := rfl

theorem classUpToDate_spent_toNat (l : Ledger) (k : Class) (c : ClassLedger) (t : Nat) :
    (l.classUpToDate k c t).spent.toNat =
      replenished c.spent.toNat (l.cap k) (l.index t - c.stamp.toNat) := by
  simp only [Ledger.classUpToDate]
  rw [toNat_ofNat_of_lt]
  exact Nat.lt_of_le_of_lt (replenished_le _ _ _) (UInt64.toNat_lt _)

theorem classUpToDate_spent_le (l : Ledger) (k : Class) (c : ClassLedger) (t : Nat) :
    (l.classUpToDate k c t).spent.toNat ≤ c.spent.toNat := by
  rw [classUpToDate_spent_toNat]; exact replenished_le _ _ _

theorem classUpToDate_stamp_le (l : Ledger) (k : Class) (c : ClassLedger) (t : Nat) :
    (l.classUpToDate k c t).stamp.toNat ≤ l.index t :=
  toNat_ofNat_le _

theorem classUpToDate_stamp_toNat (l : Ledger) (k : Class) (c : ClassLedger) {t : Nat}
    (h : t < 2 ^ 64) : (l.classUpToDate k c t).stamp.toNat = l.index t := by
  simp only [Ledger.classUpToDate]
  rw [toNat_ofNat_of_lt]
  have := index_le l t
  omega

/-! ## The closed form of a charge -/

/-- The closed form adds at most the length of the interval to the `spent`,
for an interval from the epoch or later: what crosses a boundary is the
interval less the replenishments. -/
theorem chargedSpent_le {E P b s since now : Nat} (hE : E ≤ since) (hs : since ≤ now) :
    chargedSpent E P b s since now ≤ s + (now - since) := by
  unfold chargedSpent
  simp only
  split
  · omega
  · rename_i hne
    have hP : 0 < P := by
      rcases Nat.eq_zero_or_pos P with h | h
      · subst h; simp [periodIndex] at hne
      · exact h
    have h1 := periodIndex_mul_le E P since
    have h2 := lt_periodIndex_mul_add E since hP
    have h3 := periodIndex_mul_le E P now
    have hle := periodIndex_mono E P hs
    generalize periodIndex E P since = ps at *
    generalize periodIndex E P now = pn at *
    have hlt : ps + 1 ≤ pn := by omega
    have e1 : (ps + 1) * P = ps * P + P := Nat.succ_mul ps P
    have e2 : (pn - ps - 1) * (P - b) ≤ (pn - ps - 1) * P := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have e3 : (pn - ps - 1) * P + (ps + 1) * P = pn * P := by
      rw [← Nat.add_mul]
      congr 1
      omega
    rw [e1] at e3 ⊢
    generalize (pn - ps - 1) * (P - b) = X at *
    generalize (pn - ps - 1) * P = Y at *
    generalize ps * P = A at *
    generalize pn * P = B at *
    omega

theorem chargeRecord_spent_le (l : Ledger) (r : Record) {since now : Nat} (hE : l.E ≤ since)
    (hs : since ≤ now) :
    (l.chargeRecord r since now).spent.toNat ≤ r.spent.toNat + (now - since) := by
  simp only [Ledger.chargeRecord]
  refine Nat.le_trans (toNat_ofNat_le _) (Nat.le_trans (chargedSpent_le hE hs) ?_)
  have := upToDate_spent_le l r since
  omega

theorem chargeRecord_stamp_le (l : Ledger) (r : Record) (since now : Nat) :
    (l.chargeRecord r since now).stamp.toNat ≤ l.index now :=
  toNat_ofNat_le _

theorem chargeClass_spent_le (l : Ledger) (k : Class) (c : ClassLedger) {since now : Nat}
    (hE : l.E ≤ since) (hs : since ≤ now) :
    (l.chargeClass k c since now).spent.toNat ≤ c.spent.toNat + (now - since) := by
  simp only [Ledger.chargeClass]
  refine Nat.le_trans (toNat_ofNat_le _) (Nat.le_trans (chargedSpent_le hE hs) ?_)
  have := classUpToDate_spent_le l k c since
  omega

theorem chargeClass_stamp_le (l : Ledger) (k : Class) (c : ClassLedger) (since now : Nat) :
    (l.chargeClass k c since now).stamp.toNat ≤ l.index now :=
  toNat_ofNat_le _

end Krepi.Proofs.BudgetLedger
