module

public import Krepi.SpecProperties.BudgetLedger.Properties
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.BudgetLedger.ArithLemmas

/-!
# Budget ledger: the closed form and bringing up to date

Lemmas about the arithmetic of time of the specification of the
`budget-ledger` component, for general values:

- the closed form of a charge over an empty interval is the `spent` it
  starts from (`closedForm_self`), and over a longer one it equals the
  closed form from the next tick after one tick of the tick model
  (`closedForm_step`); by induction on the length of the interval it equals
  the tick model (`closedForm_tickModel`, `closedForm_eq`);
- bringing a record or a class ledger up to date at one time and then at a
  later one is bringing it up to date at the later one
  (`upToDate_composes`, `classUpToDate_composes`).

The step splits on whether the tick that starts at `since` ends at a
boundary, which is whether the period index grows by 1 from `since` to
`since + 1` (`closedForm_next`), and then on whether `now` lies in the
period of `since`; the products of a period index and the period are atoms
for `omega`.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.BudgetLedger

open Krepi.Spec.BudgetLedger

/-! ## The closed form against the tick model -/

/-- The closed form over an empty interval leaves the `spent` as it is. -/
theorem closedForm_self (E P b s t : Nat) : chargedSpent E P b s t t = s := by
  simp [chargedSpent]

/-- The tick that starts at `since` either ends at the boundary after
`since`, where the period index grows by 1, or inside the period of
`since`, where it stays. -/
theorem closedForm_next {E P since : Nat} (hP : 1 ≤ P) (hE : E ≤ since) :
    ((since + 1 - E) % P = 0 ∧ periodIndex E P (since + 1) = periodIndex E P since + 1 ∧
        E + (periodIndex E P since + 1) * P = since + 1) ∨
      (¬ (since + 1 - E) % P = 0 ∧ periodIndex E P (since + 1) = periodIndex E P since ∧
        since + 1 < E + (periodIndex E P since + 1) * P) := by
  have hd := Nat.div_add_mod (since - E) P
  have hm := Nat.mod_lt (since - E) (show 0 < P by omega)
  have hd1 := Nat.div_add_mod (since + 1 - E) P
  have hm1 := Nat.mod_lt (since + 1 - E) (show 0 < P by omega)
  have h1 : (since - E) / P ≤ (since + 1 - E) / P := Nat.div_le_div_right (by omega)
  have h2 : (since + 1 - E) / P ≤ (since - E) / P + 1 := by
    have := Nat.add_div_right (since - E) (show 0 < P by omega)
    have h3 : (since + 1 - E) / P ≤ (since - E + P) / P := Nat.div_le_div_right (by omega)
    omega
  unfold periodIndex
  generalize (since - E) / P = ps at *
  generalize (since + 1 - E) / P = ps1 at *
  have e1 : (ps + 1) * P = P * ps + P := by rw [Nat.succ_mul, Nat.mul_comm]
  rw [e1]
  rcases (show ps1 = ps ∨ ps1 = ps + 1 by omega) with h | h <;> subst ps1
  · right
    generalize P * ps = A at *
    omega
  · left
    rw [Nat.mul_succ] at hd1
    generalize P * ps = A at *
    omega

/-- One tick of the tick model: for a period of at least 1 tick and a budget
or cap at most the period, the closed form from `since` equals the closed
form from `since + 1` of the `spent` after the tick that starts at `since`. -/
theorem closedForm_step {E P b s since now : Nat} (hP : 1 ≤ P) (hb : b ≤ P) (hE : E ≤ since)
    (hs : since < now) :
    chargedSpent E P b s since now =
      chargedSpent E P b (tickStep E P b s since) (since + 1) now := by
  have hmono := periodIndex_mono E P (show since + 1 ≤ now by omega)
  unfold chargedSpent tickStep oneBoundary
  simp only
  rcases closedForm_next hP hE with ⟨hz, hi, he⟩ | ⟨hz, hi, he⟩ <;>
    rw [hi] at hmono ⊢ <;> simp only [hz, ↓reduceIte] <;>
    generalize periodIndex E P since = ps at * <;> generalize periodIndex E P now = pn at *
  · -- the tick ends at the boundary after `since`
    have hne : ¬ pn = ps := by omega
    simp only [hne, ↓reduceIte]
    split
    · rename_i hpn
      subst hpn
      rw [show ps + 1 - ps - 1 = 0 by omega, Nat.zero_mul]
      generalize (ps + 1) * P = Q at *
      omega
    · have e3 : (pn - ps - 1) * (P - b) = (pn - (ps + 1) - 1) * (P - b) + (P - b) := by
        rw [show pn - ps - 1 = pn - (ps + 1) - 1 + 1 by omega, Nat.succ_mul]
      have e4 : (ps + 1 + 1) * P = (ps + 1) * P + P := Nat.succ_mul _ _
      rw [e3, e4]
      generalize (pn - (ps + 1) - 1) * (P - b) = X
      generalize (ps + 1) * P = Q at *
      generalize pn * P = B
      omega
  · -- the tick ends inside the period of `since`
    split
    · omega
    · generalize (pn - ps - 1) * (P - b) = X
      generalize (ps + 1) * P = Q at *
      generalize pn * P = B
      omega

/-- The closed form over `n` ticks from `since` is the tick model over `n`
ticks, by induction on `n`. -/
theorem closedForm_tickModel {E P b : Nat} (hP : 1 ≤ P) (hb : b ≤ P) :
    ∀ (n s since : Nat), E ≤ since →
      chargedSpent E P b s since (since + n) = tickModel E P b s since n
  | 0, s, since, _ => by simp [chargedSpent, tickModel]
  | n + 1, s, since, hE => by
    rw [closedForm_step hP hb hE (by omega), tickModel,
      show since + (n + 1) = since + 1 + n by omega]
    exact closedForm_tickModel hP hb n _ _ (by omega)

/-- The closed form equals the tick model over the interval from `since` to
`now`. -/
theorem closedForm_eq {E P b s since now : Nat} (hP : 1 ≤ P) (hb : b ≤ P) (hE : E ≤ since)
    (hs : since ≤ now) :
    chargedSpent E P b s since now = tickModel E P b s since (now - since) := by
  have h := closedForm_tickModel hP hb (now - since) s since hE
  rwa [show since + (now - since) = now by omega] at h

/-! ## Bringing up to date twice -/

/-- A record whose stamp is at most the period index of `t₁`, brought up to
date at `t₁` and then at a later `t₂` below $2^{64}$, is the record brought
up to date at `t₂`. -/
theorem upToDate_composes (l : Ledger) {t₁ t₂ : Nat} (h12 : t₁ ≤ t₂) (h2 : t₂ < 2 ^ 64)
    (r : Record) (hq : r.stamp.toNat ≤ l.index t₁) :
    l.upToDate (l.upToDate r t₁) t₂ = l.upToDate r t₂ := by
  have hs := upToDate_spent_toNat l r t₁
  have ht := upToDate_stamp_toNat l r (t := t₁) (by omega)
  have hm := index_mono l h12
  conv => lhs; rw [Ledger.upToDate]
  rw [hs, ht, upToDate_budget, replenished_add,
    show l.index t₁ - r.stamp.toNat + (l.index t₂ - l.index t₁) = l.index t₂ - r.stamp.toNat by
      omega]
  rfl

/-- The same for the class ledger of a class. -/
theorem classUpToDate_composes (l : Ledger) {t₁ t₂ : Nat} (h12 : t₁ ≤ t₂) (h2 : t₂ < 2 ^ 64)
    (k : Class) (c : ClassLedger) (hq : c.stamp.toNat ≤ l.index t₁) :
    l.classUpToDate k (l.classUpToDate k c t₁) t₂ = l.classUpToDate k c t₂ := by
  have hs := classUpToDate_spent_toNat l k c t₁
  have ht := classUpToDate_stamp_toNat l k c (t := t₁) (by omega)
  have hm := index_mono l h12
  conv => lhs; rw [Ledger.classUpToDate]
  rw [hs, ht, replenished_add,
    show l.index t₁ - c.stamp.toNat + (l.index t₂ - l.index t₁) = l.index t₂ - c.stamp.toNat by
      omega]
  rfl

end Krepi.Proofs.BudgetLedger
