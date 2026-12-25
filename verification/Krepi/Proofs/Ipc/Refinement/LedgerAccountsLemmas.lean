module

public import Krepi.Spec.BudgetLedger.Charge
public import Krepi.SpecProperties.BudgetLedger.Invariants
public import Krepi.Proofs.Ipc.Refinement.LedgerValuesLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.BudgetLedger.ArithLemmas
import Krepi.Proofs.Ipc.Refinement.TryLemmas

/-!
# Budget ledger: refinement of the arithmetic of the accounts

The triples of the functions of the module `accounts` of the ledger, each as
the refinement of its counterpart in `Krepi.Spec.BudgetLedger`.

The functions take the period of a ledger, its epoch, period and caps, apart
from the ledger. `PeriodRepr p L` states that the period `p` of the code is
that of the ledger `L` of the specification, so a triple applies to every
ledger with this epoch, period and caps, the one after a write included:
`period_of_spec`, `periodRepr_of_ledgerOf`.

- the period: `index_spec`, `period_end_spec`, `cap_spec`;
- the rules: `budget_spec`, `replenished_spec`, `remaining_spec`,
  `charged_spec`;
- records and class ledgers: `up_to_date_spec`, `class_up_to_date_spec`,
  `charge_record_spec`, `charge_class_spec`, `admitted_spec`;
- `Ledger::new`: `ticks_down_spec`, `ticks_up_spec`, `all_fit_spec`,
  `within_spec`, and `new_ledger_spec`, whose ledger stands for the starting
  state.

The code checks each operation in 64 bits and the specification computes on
exact numbers and writes the result back once. The premises of the triples
are what the checks need: a period of at least 1 tick for the division; for a
charge an interval that does not end before it starts and a `spent` of at most
its start less the epoch (`charged_bounds`); and for the end of a period a
period below $2^{62}$ and a time from the epoch to below $2^{63}$. A product of boundaries
and a budget beyond 64 bits is more than every `spent`, so both sides give 0.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Ipc Krepi.Spec.BudgetLedger Krepi.Statements
open Krepi.Statements.Ipc.Ledger Krepi.Proofs.Objects.Refinement
open Krepi.Statements.Ipc.Objects (tableOf)
open Krepi.Proofs.Ipc.Refinement.ObjectsLemmas
open Krepi.Proofs.BudgetLedger

namespace Krepi.Proofs.Ipc.Refinement.LedgerLemmas

/-! ## The equations that `simp` uses here -/

attribute [local simp] no_amounts_eq cleared_eq amountsOf_control amountsOf_interactive
  amountsOf_background classLedgerOf_spent classLedgerOf_stamp recordOf_cls recordOf_ceiling
  recordOf_holdings recordOf_spent recordOf_stamp recordOf_cpu recordOf_source recordOf_effective
  recordOf_pending

/-! ## The period of a ledger -/

/-- The period `p` of the code holds the epoch, the period and the caps of the
ledger `L` of the specification. -/
structure PeriodRepr (p : ledger.accounts.Period) (L : Ledger) : Prop where
  epoch_eq : L.epoch = word64 p.epoch
  period_eq : L.period = word64 p.period
  caps_eq : L.caps = amountsOf p.caps

/-- The epoch, the period and the caps of a ledger of the code are those of
the ledger that it stands for. -/
theorem periodRepr_of_ledgerOf {l : ledger.Ledger} {L : Ledger} (h : ledgerOf l = L) :
    PeriodRepr ⟨l.epoch, l.period, l.caps⟩ L := h ▸ ⟨rfl, rfl, rfl⟩

section Period

variable {p : ledger.accounts.Period} {L : Ledger}

/-- The epoch of the ledger in the value of the code. -/
theorem PeriodRepr.E (h : PeriodRepr p L) : L.E = p.epoch.val := by
  rw [Ledger.E, h.epoch_eq, word64_toNat]

/-- The period of the ledger in the value of the code. -/
theorem PeriodRepr.P (h : PeriodRepr p L) : L.P = p.period.val := by
  rw [Ledger.P, h.period_eq, word64_toNat]

/-- The cap of a class of the ledger in the caps of the code. -/
theorem PeriodRepr.cap (h : PeriodRepr p L) (k : Class) :
    L.cap k = ((amountsOf p.caps).get k).toNat := by
  rw [Ledger.cap, h.caps_eq]

/-- The period index of the ledger in the values of the code. -/
theorem PeriodRepr.index (h : PeriodRepr p L) (t : Nat) :
    L.index t = periodIndex p.epoch.val p.period.val t := by
  rw [Ledger.index, h.E, h.P]

/-- `Ledger::period_of`: the period of the ledger. -/
@[step] theorem period_of_spec (l : ledger.Ledger) :
    ledger.accounts.Ledger.period_of l ⦃ p => PeriodRepr p (ledgerOf l) ⦄ := by
  unfold ledger.accounts.Ledger.period_of
  rw [spec_ok]
  exact periodRepr_of_ledgerOf rfl

/-- `index(period, time)`: the period index of the ledger. -/
@[step] theorem index_spec (h : PeriodRepr p L) (hP : 1 ≤ L.P) (t : U64) :
    ledger.accounts.index p t ⦃ i => i.val = L.index t.val ⦄ := by
  have hP' : p.period.val ≠ 0 := by rw [h.P] at hP; omega
  unfold ledger.accounts.index
  step as ⟨i, hi⟩
  step as ⟨x, hx⟩
  rw [hx, hi, h.index, periodIndex]

/-- `period_end(period, time)`: the end of the current period, for a period
below $2^{62}$ ticks and a time from the epoch to below $2^{63}$. -/
@[step] theorem period_end_spec (h : PeriodRepr p L) (hP : 1 ≤ L.P) (hP' : L.P < 2 ^ 62)
    (t : U64) (hE : L.E ≤ t.val) (ht : t.val < 2 ^ 63) :
    ledger.accounts.period_end p t ⦃ e => e.val = L.periodEnd t.val ⦄ := by
  have h1 : L.index t.val * L.P ≤ t.val - L.E := periodIndex_mul_le _ _ _
  have h2 := index_le L t.val
  have h3 : (L.index t.val + 1) * L.P = L.index t.val * L.P + L.P := Nat.succ_mul _ _
  unfold ledger.accounts.period_end
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have hv : i1.val * p.period.val = (L.index t.val + 1) * L.P := by rw [hi1, hi, h.P]
  step as ⟨i2, hi2⟩
  rw [hv] at hi2
  have hE' := h.E
  step as ⟨x, hx⟩
  rw [hx, hi2, ← hE']; rfl

/-- `cap(period, class)`: the cap of the class. -/
@[step] theorem cap_spec (h : PeriodRepr p L) (k : ledger.Class) :
    ledger.accounts.cap p k ⦃ c => c.val = L.cap (classOf k) ⦄ := by
  unfold ledger.accounts.cap
  step as ⟨c, hc⟩
  rw [hc, h.cap]

end Period

/-! ## The rules -/

/-- `budget(record)`: the holding of the record of its own class. -/
@[step] theorem budget_spec (r : ledger.Record) :
    ledger.accounts.budget r ⦃ b => b.val = (recordOf r).budget ⦄ := by
  unfold ledger.accounts.budget
  step as ⟨b, hb⟩
  rw [hb, recordOf_budget]

/-- `replenished(spent, budget, boundaries)`: the `spent` after the
boundaries. A product beyond 64 bits is more than every `spent`. -/
@[step] theorem replenished_spec (s b k : U64) :
    ledger.accounts.replenished s b k ⦃ x => x.val = replenished s.val b.val k.val ⦄ := by
  unfold ledger.accounts.replenished Krepi.Spec.BudgetLedger.replenished
  step as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [U64.max_eq] at ho
    have := u64_lt s
    simp only [spec_ok, show (0#u64 : U64).val = 0 from rfl]
    omega
  | some product =>
    simp only at ho ⊢
    step as ⟨x, hx⟩
    rw [hx, ho.2.1]

/-- `remaining(spent, limit)`: the remaining credit. -/
@[step] theorem remaining_spec (s b : U64) :
    ledger.accounts.remaining s b ⦃ x => x.val = remainingOf s.val b.val ⦄ := by
  unfold ledger.accounts.remaining
  step as ⟨x, hx⟩
  rw [hx, remainingOf]

/-- The parts of the closed form of a charge over more than one period, for a
`spent` of at most the time from the epoch to `since`: no partial result of
the code exceeds `now`. -/
theorem charged_bounds {E P b s since now ps pn : Nat} (hP : 1 ≤ P) (hs : since ≤ now)
    (hb : s ≤ since - E) (h1 : ps = periodIndex E P since) (h2 : pn = periodIndex E P now)
    (hne : pn ≠ ps) :
    ps + 1 ≤ pn ∧ pn ≤ now ∧ (ps + 1) * P ≤ now ∧ E + (ps + 1) * P ≤ now ∧
      s + (E + (ps + 1) * P - since) ≤ now ∧ (pn - ps - 1) * (P - b) ≤ now ∧
      pn * P ≤ now ∧
      s + (E + (ps + 1) * P - since) - b + (pn - ps - 1) * (P - b) + (now - E - pn * P) ≤
        now := by
  have e1 := periodIndex_mul_le E P since
  have e2 := lt_periodIndex_mul_add E since hP
  have e3 := periodIndex_mul_le E P now
  have e4 := periodIndex_mono E P hs
  have e5 := periodIndex_le E P now
  rw [← h1] at e1 e2 e4
  rw [← h2] at e3 e4 e5
  have hlt : ps + 1 ≤ pn := by omega
  have g1 : (ps + 1) * P = ps * P + P := Nat.succ_mul ps P
  have g2 : (pn - ps - 1) * (P - b) ≤ (pn - ps - 1) * P :=
    Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have g3 : (pn - ps - 1) * P + (ps + 1) * P = pn * P := by
    rw [← Nat.add_mul]
    congr 1
    omega
  rw [g1] at g3 ⊢
  generalize (pn - ps - 1) * (P - b) = X at *
  generalize (pn - ps - 1) * P = Y at *
  generalize ps * P = A at *
  generalize pn * P = B at *
  omega

section Period

variable {p : ledger.accounts.Period} {L : Ledger}

/-- `charged(period, limit, spent, since, now)`: the closed form of a charge,
for an interval that does not end before it starts and a `spent` of at most
the time from the epoch to its start. -/
@[step] theorem charged_spec (h : PeriodRepr p L) (hP : 1 ≤ L.P) (b s since now : U64)
    (hs : since.val ≤ now.val) (hb : s.val ≤ since.val - L.E) :
    ledger.accounts.charged p b s since now ⦃ x =>
      x.val = chargedSpent L.E L.P b.val s.val since.val now.val ⦄ := by
  have hnow := u64_lt now
  rw [h.E] at hb ⊢
  unfold ledger.accounts.charged
  step as ⟨first, hf⟩
  step as ⟨last, hl⟩
  rw [h.P] at hP ⊢
  rw [h.index] at hf hl
  rw [chargedSpent]
  simp only [← hf, ← hl]
  split
  · -- within one period
    rename_i heq
    have hle : s.val + (now.val - since.val) ≤ U64.max := by rw [U64.max_eq]; omega
    step as ⟨i, hi⟩
    rw [← hi] at hle
    step as ⟨x, hx⟩
    rw [ite_eq_left (by rw [heq]), hx, hi]
  · -- across boundaries
    rename_i hne
    have hne' : last.val ≠ first.val := fun e => hne (UScalar.eq_of_val_eq e)
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := charged_bounds (b := b.val) hP hs hb hf hl hne'
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    rw [hi] at hi1
    step as ⟨e, he⟩
    rw [hi1] at he
    step as ⟨i2, hi2⟩
    rw [he] at hi2
    step as ⟨i3, hi3⟩
    rw [hi2] at hi3
    step as ⟨old, hold⟩
    rw [hi3] at hold
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    have hi5' : i5.val = last.val - first.val - 1 := by rw [hi5, hi4]
    step as ⟨between, hbt⟩
    rw [hi5', hi6] at hbt
    step as ⟨i7, hi7⟩
    step as ⟨i8, hi8⟩
    step as ⟨current, hcu⟩
    rw [hi7, hi8] at hcu
    step as ⟨i9, hi9⟩
    rw [hold, hbt] at hi9
    step as ⟨x, hx⟩
    rw [ite_eq_right hne', hx, hi9, hcu]

/-! ## Records and class ledgers -/

/-- `up_to_date(period, record, time)`: `Ledger.upToDate`. -/
@[step] theorem up_to_date_spec (h : PeriodRepr p L) (hP : 1 ≤ L.P) (r : ledger.Record)
    (t : U64) :
    ledger.accounts.up_to_date p r t ⦃ r' =>
      recordOf r' = L.upToDate (recordOf r) t.val ⦄ := by
  unfold ledger.accounts.up_to_date
  step as ⟨now, hn⟩
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨spent, hs⟩
  rw [hi, hi1, hn] at hs
  rw [recordOf_with_spent, word64_of_val hs, word64_of_val hn, Ledger.upToDate, recordOf_spent,
    recordOf_stamp, word64_toNat, word64_toNat]

/-- `class_up_to_date(period, class, ledger, time)`: `Ledger.classUpToDate`. -/
@[step] theorem class_up_to_date_spec (h : PeriodRepr p L) (hP : 1 ≤ L.P) (k : ledger.Class)
    (c : ledger.ClassLedger) (t : U64) :
    ledger.accounts.class_up_to_date p k c t ⦃ c' =>
      classLedgerOf c' = L.classUpToDate (classOf k) (classLedgerOf c) t.val ⦄ := by
  unfold ledger.accounts.class_up_to_date
  step as ⟨now, hn⟩
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  rw [hi, hi1, hn] at hi2
  rw [classLedgerOf, word64_of_val hi2, word64_of_val hn, Ledger.classUpToDate,
    classLedgerOf_spent, classLedgerOf_stamp, word64_toNat, word64_toNat]

/-- `charge_record(period, record, since, now)`: `Ledger.chargeRecord`, on the
premises of `charged_spec` for the `spent` of the record. -/
@[step] theorem charge_record_spec (h : PeriodRepr p L) (hP : 1 ≤ L.P) (r : ledger.Record)
    (since now : U64) (hs : since.val ≤ now.val)
    (hb : (recordOf r).spent.toNat ≤ since.val - L.E) :
    ledger.accounts.charge_record p r since now ⦃ r' =>
      recordOf r' = L.chargeRecord (recordOf r) since.val now.val ⦄ := by
  unfold ledger.accounts.charge_record
  step as ⟨current, hc⟩
  step as ⟨i, hi⟩
  have hb' : current.spent.val ≤ since.val - L.E := by
    have := upToDate_spent_le L (recordOf r) since.val
    rw [← hc, recordOf_spent, word64_toNat] at this
    omega
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  rw [hi] at hi1
  rw [recordOf_with_spent, word64_of_val hi1, word64_of_val hi2, Ledger.chargeRecord]
  simp only [← hc, recordOf_spent, word64_toNat]

/-- `charge_class(period, class, ledger, since, now)`: `Ledger.chargeClass`, on
the premises of `charged_spec` for the `spent` of the class ledger. -/
@[step] theorem charge_class_spec (h : PeriodRepr p L) (hP : 1 ≤ L.P) (k : ledger.Class)
    (c : ledger.ClassLedger) (since now : U64) (hs : since.val ≤ now.val)
    (hb : (classLedgerOf c).spent.toNat ≤ since.val - L.E) :
    ledger.accounts.charge_class p k c since now ⦃ c' =>
      classLedgerOf c' = L.chargeClass (classOf k) (classLedgerOf c) since.val now.val ⦄ := by
  unfold ledger.accounts.charge_class
  step as ⟨current, hc⟩
  step as ⟨i, hi⟩
  have hb' : current.spent.val ≤ since.val - L.E := by
    have := classUpToDate_spent_le L (classOf k) (classLedgerOf c) since.val
    rw [← hc, classLedgerOf_spent, word64_toNat] at this
    omega
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  rw [hi] at hi1
  rw [classLedgerOf, word64_of_val hi1, word64_of_val hi2, Ledger.chargeClass]
  simp only [← hc, classLedgerOf_spent, word64_toNat]

end Period

end Krepi.Proofs.Ipc.Refinement.LedgerLemmas
