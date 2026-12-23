module

public import Krepi.Proofs.BudgetLedger.Refinement.ValuesLemmas
public import Krepi.Spec.BudgetLedger.Charge
public import Krepi.SpecProperties.BudgetLedger.Invariants
import Krepi.Proofs.BudgetLedger.ArithLemmas
import Mathlib.Util.CountHeartbeats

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
open KrepiGen.BudgetLedger Krepi.Spec.BudgetLedger Krepi.Statements
open Krepi.Statements.BudgetLedger Krepi.Proofs.Objects.Refinement
open Krepi.Proofs.BudgetLedger.Refinement.ValuesLemmas
open Krepi.Statements.BudgetLedger.Objects (tableOf)

namespace Krepi.Proofs.BudgetLedger.Refinement.AccountsLemmas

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

/-- `admitted(period, class, ceiling, holdings, time)`: `Ledger.admitted`, the
record of an admitted thread. -/
@[step] theorem admitted_spec (h : PeriodRepr p L) (hP : 1 ≤ L.P) (k ceiling : ledger.Class)
    (a : ledger.Amounts) (t : U64) :
    ledger.accounts.admitted p k ceiling a t ⦃ r =>
      recordOf r = L.admitted (classOf k) (classOf ceiling) (amountsOf a) t.val ⦄ := by
  unfold ledger.accounts.admitted
  step as ⟨i, hi⟩
  simp only [recordOf, word64_of_val hi, Ledger.admitted]
  rfl

end Period

/-! ## Constants of `Ledger::new` -/

/-- `MICROS`: the microseconds of a second. -/
theorem micros_val : ledger.accounts.MICROS.val = MICROS := by
  unfold ledger.accounts.MICROS MICROS; simp

/-- `WORD`: the largest value of 64 bits. -/
@[step] theorem word_spec : ledger.accounts.WORD ⦃ w => w.val = 2 ^ 64 - 1 ⦄ := by
  unfold ledger.accounts.WORD
  rw [spec_ok, U64.cast_U128_val_eq]
  rfl

/-- `PERIOD_BOUND`: $2^{62}$. -/
@[step] theorem period_bound_spec : ledger.accounts.PERIOD_BOUND ⦃ b => b.val = 2 ^ 62 ⦄ := by
  unfold ledger.accounts.PERIOD_BOUND
  step as ⟨b, hb, _⟩
  rw [hb, u64_size]
  rfl

/-! ## Conversions and checks of `Ledger::new` -/

/-- A product of two words fits 128 bits, with room for the rounding of
`ticks_up`. -/
theorem mul_words_le (u f : U64) : u.val * f.val + 1000000 ≤ U128.max := by
  have hm := Nat.mul_le_mul (Nat.le_sub_one_of_lt (u64_lt u)) (Nat.le_sub_one_of_lt (u64_lt f))
  rw [U128.max_eq]
  omega

/-- A value below $2^{64}$ keeps its value in 64 bits. -/
theorem cast64_val {x : U128} (h : x.val < 2 ^ 64) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt h

/-- `ticks_down(micros, frequency)`: the ticks, rounded down, exact. -/
@[step] theorem ticks_down_spec (u f : U64) :
    ledger.accounts.ticks_down u f ⦃ x => x.val = ticksDown u.val f.val ⦄ := by
  have hm := mul_words_le u f
  unfold ledger.accounts.ticks_down
  have hv := micros_val
  rw [MICROS] at hv
  simp only [lift, bind_ok]
  step as ⟨i, hi⟩
  rw [U64.cast_U128_val_eq, U64.cast_U128_val_eq] at hi
  step as ⟨x, hx⟩
  rw [hx, hi, micros_val, ticksDown]

/-- `ticks_up(micros, frequency)`: the ticks, rounded up, exact. -/
@[step] theorem ticks_up_spec (u f : U64) :
    ledger.accounts.ticks_up u f ⦃ x => x.val = ticksUp u.val f.val ⦄ := by
  have hm := mul_words_le u f
  unfold ledger.accounts.ticks_up
  have hv := micros_val
  rw [MICROS] at hv
  simp only [lift, bind_ok]
  step as ⟨i, hi⟩
  rw [U64.cast_U128_val_eq, U64.cast_U128_val_eq] at hi
  step as ⟨i1, hi1⟩
  have hi1' : i1.val = 999999 := by scalar_tac
  step as ⟨i2, hi2⟩
  have hi2' : i2.val = u.val * f.val + MICROS - 1 := by rw [hi2, hi, hi1', MICROS]; omega
  step as ⟨x, hx⟩
  rw [hx, hi2', micros_val, ticksUp]

/-- `all_fit(period, control, interactive, background, margin)`: whether each
of the five converted values fits 64 bits. -/
@[step] theorem all_fit_spec (p c i b m : U128) :
    ledger.accounts.all_fit p c i b m ⦃ x =>
      x = decide (p.val < 2 ^ 64 ∧ c.val < 2 ^ 64 ∧ i.val < 2 ^ 64 ∧ b.val < 2 ^ 64 ∧
        m.val < 2 ^ 64) ⦄ := by
  unfold ledger.accounts.all_fit
  step*

/-- `within(caps, margin, period)`: whether the caps and the margin add up to
at most the period. A sum beyond 64 bits is more than every period. -/
@[step] theorem within_spec (a : ledger.Amounts) (m p : U64) :
    ledger.accounts.within a m p ⦃ x =>
      x = decide (a.control.val + a.interactive.val + a.background.val + m.val ≤ p.val) ⦄ := by
  unfold ledger.accounts.within
  step*

/-- `Ledger.new` of the specification on the values of the code: its four
checks in terms of the converted values. -/
theorem ledger_new_eq (q : ledger.Parameters) (f now : U64) {P C I B M : Nat}
    (hP : P = ticksDown q.replenish_period.val f.val) (hC : C = ticksDown q.control_cap.val f.val)
    (hI : I = ticksDown q.interactive_cap.val f.val)
    (hB : B = ticksDown q.background_cap.val f.val) (hM : M = ticksUp q.kernel_margin.val f.val) :
    Ledger.new (parametersOf q) (word64 f) (word64 now) =
      if f.val = 0 then .error .invalidConfiguration
      else if ¬ (P < 2 ^ 64 ∧ C < 2 ^ 64 ∧ I < 2 ^ 64 ∧ B < 2 ^ 64 ∧ M < 2 ^ 64) then
        .error .overflow
      else if P = 0 ∨ 2 ^ 62 ≤ P then .error .invalidConfiguration
      else if P < C + I + B + M then .error .invalidConfiguration
      else .ok ⟨word64 now, .ofNat P, ⟨.ofNat C, .ofNat I, .ofNat B⟩, .ofNat M,
        PerClass.const ⟨0, 0⟩, ⟨.ofNat C, .ofNat I, .ofNat B⟩, false⟩ := by
  have hany : ([P, C, I, B, M].any (2 ^ 64 ≤ ·) = true) =
      ¬ (P < 2 ^ 64 ∧ C < 2 ^ 64 ∧ I < 2 ^ 64 ∧ B < 2 ^ 64 ∧ M < 2 ^ 64) := by
    simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq,
      eq_iff_iff]
    omega
  simp only [Ledger.new, Parameters.periodTicks, Parameters.capTicks, Parameters.marginTicks,
    parametersOf, Parameters.cap, PerClass.ofFn, PerClass.get, word64_toNat, ← hP, ← hC, ← hI,
    ← hB, ← hM, hany]

/-! ## The starting state -/

/-- Copies whose `at` is 0 everywhere hold no record. -/
theorem atOf_empty {c : ledger.Copies} (h : c.at = Array.repeat 256#usize 0#u8) (i : Nat) :
    atOf c i = 0 := by
  rw [atOf, h, Array.repeat_val, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

/-- A ledger with empty copies and a cleared record table stands for the
starting state of its ledger, over every table within the record table. -/
theorem stateRepr_init {l : ledger.Ledger} {L : Ledger} (hl : ledgerOf l = L)
    (hr : l.records = Array.repeat 256#usize ledger.CLEARED)
    (ha : l.copies.at = Array.repeat 256#usize 0#u8) (hn : l.copies.len.val = 0)
    {t : objects.ObjectTable} (ht : (tableOf t).capacity .thread ≤ 256) :
    StateRepr l t (State.init L (tableOf t)) where
  table_eq := rfl
  ledger_eq := hl
  length_eq := by simp [State.init]
  capacity_le := ht
  record_eq i := by
    rw [readRecord, ite_eq_left (atOf_empty ha i), hr, Array.repeat_val, List.map_replicate,
      cleared_eq, State.recordAt, State.init, List.getD_eq_getElem?_getD,
      List.getD_eq_getElem?_getD, List.getElem?_replicate, List.getElem?_replicate]
    split <;> split <;> rfl
  shaped := ⟨by omega, fun j hj => absurd hj (by omega),
    fun i hi => absurd (atOf_empty ha i) hi⟩

/-- `new_ledger(parameters, frequency, now)`: a ledger that stands for the
starting state of `Ledger.new` over every object table within the record
table, with empty copies equal to the ledger, or its error. -/
@[step] theorem new_ledger_spec (q : ledger.Parameters) (f now : U64) :
    ledger.accounts.new_ledger q f now ⦃ r =>
      Agrees (fun l L =>
          (∀ t, (tableOf t).capacity .thread ≤ 256 →
            StateRepr l t (State.init L (tableOf t))) ∧
          l.copies.len.val = 0 ∧ (∀ i, atOf l.copies i = 0) ∧
          l.classes = l.copies.classes ∧ l.unallocated = l.copies.unallocated ∧
          l.root = l.copies.root)
        errorOf r (Ledger.new (parametersOf q) (word64 f) (word64 now)) ⦄ := by
  unfold ledger.accounts.new_ledger
  step*
  · -- a frequency of 0
    rw [ledger_new_eq q 0#u64 now rfl rfl rfl rfl rfl,
      ite_eq_left (show (0#u64 : U64).val = 0 from rfl)]
    rfl
  all_goals
    have hf : ¬ f.val = 0 := fun e => ‹¬f = 0#u64› (u64_eq_zero.2 e)
    rw [ledger_new_eq q f now period_post control_post interactive_post background_post
      margin_post, ite_eq_right hf]
  · -- a period of 0 ticks
    have hb := of_decide_eq_true (b_post.symm.trans ‹b = true›)
    have hp : period1.val = period.val := by rw [period1_post, cast64_val hb.1]
    have h0 : period.val = 0 := by rw [← hp]; exact u64_eq_zero.1 ‹period1 = 0#u64›
    rw [ite_eq_right (not_not_intro hb), ite_eq_left (Or.inl h0)]
    rfl
  · -- a period of 2 ^ 62 ticks or more
    have hb := of_decide_eq_true (b_post.symm.trans ‹b = true›)
    have hp : period1.val = period.val := by rw [period1_post, cast64_val hb.1]
    have h0 : 2 ^ 62 ≤ period.val := by rw [← hp, ← i3_post]; exact ‹period1 ≥ i3›
    rw [ite_eq_right (not_not_intro hb), ite_eq_left (Or.inr h0)]
    rfl
  · -- the ledger
    have hb := of_decide_eq_true (b_post.symm.trans ‹b = true›)
    have hp : period1.val = period.val := by rw [period1_post, cast64_val hb.1]
    have hc : i.val = control.val := by rw [i_post, cast64_val hb.2.1]
    have hi : i1.val = interactive.val := by rw [i1_post, cast64_val hb.2.2.1]
    have hg : i2.val = background.val := by rw [i2_post, cast64_val hb.2.2.2.1]
    have hm : margin1.val = margin.val := by rw [margin1_post, cast64_val hb.2.2.2.2]
    have h0 : ¬ (period.val = 0 ∨ 2 ^ 62 ≤ period.val) := by
      rw [← hp, ← i3_post]
      rintro (h | h)
      · exact ‹¬period1 = 0#u64› (u64_eq_zero.2 h)
      · exact ‹¬period1 ≥ i3› h
    have h1 := of_decide_eq_true (b1_post.symm.trans ‹b1 = true›)
    rw [hc, hi, hg, hm, hp] at h1
    rw [ite_eq_right (not_not_intro hb), ite_eq_right h0, ite_eq_right (Nat.not_lt.2 h1),
      agrees_ok_ok]
    refine ⟨fun t ht => stateRepr_init ?_ (by rfl) (by rfl) (by rfl) ht, rfl,
      atOf_empty (by rfl), rfl, rfl, rfl⟩
    simp only [ledgerOf, amountsOf, classesOf, fresh_class_eq, word64_of_val hp,
      word64_of_val hc, word64_of_val hi, word64_of_val hg, word64_of_val hm]
    rfl
  · -- caps and a margin beyond the period
    have hb := of_decide_eq_true (b_post.symm.trans ‹b = true›)
    have hp : period1.val = period.val := by rw [period1_post, cast64_val hb.1]
    have h0 : ¬ (period.val = 0 ∨ 2 ^ 62 ≤ period.val) := by
      rw [← hp, ← i3_post]
      rintro (h | h)
      · exact ‹¬period1 = 0#u64› (u64_eq_zero.2 h)
      · exact ‹¬period1 ≥ i3› h
    have h1 := of_decide_eq_false (b1_post.symm.trans (Bool.eq_false_iff.2 ‹¬b1 = true›))
    rw [i_post, i1_post, i2_post, margin1_post, hp, cast64_val hb.2.1, cast64_val hb.2.2.1,
      cast64_val hb.2.2.2.1, cast64_val hb.2.2.2.2] at h1
    rw [ite_eq_right (not_not_intro hb), ite_eq_right h0, ite_eq_left (Nat.not_le.1 h1)]
    rfl
  · -- a converted value beyond 64 bits
    have hb := of_decide_eq_false (b_post.symm.trans (Bool.eq_false_iff.2 ‹¬b = true›))
    rw [ite_eq_left hb]
    rfl

end Krepi.Proofs.BudgetLedger.Refinement.AccountsLemmas
