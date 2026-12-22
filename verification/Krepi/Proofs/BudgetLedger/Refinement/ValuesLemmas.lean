module

public import Krepi.Statements.BudgetLedger.Representation
public import Krepi.Spec.BudgetLedger.Admission
public import Krepi.Proofs.Objects.Refinement.BasicLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Budget ledger: values of the code and the small functions on them

The conversions of `Krepi.Statements.BudgetLedger.Representation` between the
values of the code and those of `Krepi.Spec.BudgetLedger`, read field by
field, and the triples of the functions of the target that compute on values
alone, each as the refinement of its counterpart in the specification:

- words: `word64_of_val`, `word64_wrapping_add`;
- constants: `no_amounts_eq`, `cleared_eq`, `fresh_class_eq`,
  `max_loan_depth_val`;
- fields and updates of records: `recordOf_cls` to `recordOf_pending`,
  `recordOf_budget`, `recordOf_holding`, `recordOf_remaining`,
  `classRemaining_classLedgerOf`, and `recordOf_with_spent`,
  `recordOf_with_holdings`, `recordOf_with_cpu`, `recordOf_with_loan`;
- the ledger: `ledgerOf_E`, `ledgerOf_P`, `ledgerOf_cap`, `ledgerOf_index`;
- arithmetic and classes: `minus_spec`, `smaller_spec`, `amount_spec`,
  `level_spec`, `borrowed_effective_spec`;
- amounts: `interactive_valid_spec`, `background_valid_spec`,
  `amounts_valid_spec`, `amounts_held_spec`, `carve_spec`, `restore_spec`;
- sources: `has_source_spec`, `owner_of_spec`, `context_owner_spec`,
  `depth_of_spec`.

A triple about the holdings or the source of a record speaks of every record
of the specification with those holdings or that source, so it applies to a
record that the ledger reads and to the same record brought up to date.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.BudgetLedger Krepi.Spec.BudgetLedger Krepi.Statements
open Krepi.Statements.BudgetLedger Krepi.Proofs.Objects.Refinement
open Krepi.Statements.BudgetLedger.Objects (refOf)

namespace Krepi.Proofs.BudgetLedger.Refinement.ValuesLemmas

/-! ## Words -/

/-- A word of the value `n` is the word that the specification writes for
`n`. -/
theorem word64_of_val {x : U64} {n : Nat} (h : x.val = n) : word64 x = UInt64.ofNat n :=
  h ▸ rfl

/-- A wrapping sum is the sum that the specification writes back as 64
bits. -/
theorem word64_wrapping_add (x y : U64) :
    word64 (core.num.U64.wrapping_add x y) = UInt64.ofNat (x.val + y.val) := by
  rw [word64_ofNat_iff, core.num.U64.wrapping_add_val_eq]
  rw [show UScalar.size UScalarTy.U64 = 2 ^ 64 by simpa using u64_size]

/-- A word is 0 exactly when its value is. -/
theorem u64_eq_zero {x : U64} : x = 0#u64 ↔ x.val = 0 :=
  ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq (by rw [h]; rfl)⟩

/-- The test of a word against 0. -/
theorem u64_bne_zero (x : U64) : (x != 0#u64) = decide (x.val ≠ 0) := by
  rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_iff, ne_eq, u64_eq_zero]

/-! ## Constants of the code -/

/-- `NO_AMOUNTS` is the amount 0 for each class. -/
@[simp] theorem no_amounts_eq : amountsOf ledger.NO_AMOUNTS = PerClass.const 0 := by
  unfold ledger.NO_AMOUNTS; rfl

/-- `CLEARED` is the cleared record. -/
@[simp] theorem cleared_eq : recordOf ledger.CLEARED = Record.cleared := by
  unfold ledger.CLEARED
  simp only [recordOf, no_amounts_eq]
  rfl

/-- `FRESH_CLASS` is the class ledger with `spent` 0 and `stamp` 0. -/
@[simp] theorem fresh_class_eq : classLedgerOf ledger.FRESH_CLASS = ⟨0, 0⟩ := by
  unfold ledger.FRESH_CLASS; rfl

/-- `MAX_LOAN_DEPTH` is the largest depth of the specification. -/
theorem max_loan_depth_val : ledger.MAX_LOAN_DEPTH.val = MAX_LOAN_DEPTH := by
  unfold ledger.MAX_LOAN_DEPTH MAX_LOAN_DEPTH; simp

/-! ## Amounts and class ledgers -/

section Amounts

variable (a : ledger.Amounts) (c : ledger.ClassLedger)

@[simp] theorem amountsOf_control : (amountsOf a).control = word64 a.control := rfl
@[simp] theorem amountsOf_interactive : (amountsOf a).interactive = word64 a.interactive := rfl
@[simp] theorem amountsOf_background : (amountsOf a).background = word64 a.background := rfl

@[simp] theorem classLedgerOf_spent : (classLedgerOf c).spent = word64 c.spent := rfl
@[simp] theorem classLedgerOf_stamp : (classLedgerOf c).stamp = word64 c.stamp := rfl

end Amounts

/-- Amounts whose words are the values of `f` stand for the value of each
class of `f`. -/
theorem amountsOf_eq_ofFn {c : ledger.Amounts} {f : Class → UInt64}
    (hc : word64 c.control = f .control) (hi : word64 c.interactive = f .interactive)
    (hb : word64 c.background = f .background) : amountsOf c = PerClass.ofFn f := by
  rw [amountsOf, hc, hi, hb]; rfl

/-! ## Records -/

section Records

variable (r : ledger.Record)

@[simp] theorem recordOf_cls : (recordOf r).cls = classOf r.class := rfl
@[simp] theorem recordOf_ceiling : (recordOf r).ceiling = classOf r.ceiling := rfl
@[simp] theorem recordOf_holdings : (recordOf r).holdings = amountsOf r.holdings := rfl
@[simp] theorem recordOf_spent : (recordOf r).spent = word64 r.spent := rfl
@[simp] theorem recordOf_stamp : (recordOf r).stamp = word64 r.stamp := rfl
@[simp] theorem recordOf_cpu : (recordOf r).cpu = word64 r.cpu := rfl
@[simp] theorem recordOf_source : (recordOf r).source = r.source.map sourceOf := rfl
@[simp] theorem recordOf_effective : (recordOf r).effective = classOf r.effective := rfl
@[simp] theorem recordOf_pending : (recordOf r).pending = word64 r.pending := rfl

/-- The budget of a record of the code: its amount of its own class. -/
theorem recordOf_budget :
    (recordOf r).budget = ((amountsOf r.holdings).get (classOf r.class)).toNat := rfl

/-- The holding of a class of a record of the code. -/
theorem recordOf_holding (k : Class) :
    (recordOf r).holding k = ((amountsOf r.holdings).get k).toNat := rfl

/-- The remaining credit of a record, as `remaining` computes it. -/
theorem recordOf_remaining :
    (recordOf r).remaining = remainingOf r.spent.val (recordOf r).budget := by
  rw [Record.remaining, recordOf_spent, word64_toNat]

/-- The remaining credit of a class ledger, as `remaining` computes it. -/
theorem classRemaining_classLedgerOf (L : Ledger) (k : Class) (c : ledger.ClassLedger) :
    L.classRemaining k (classLedgerOf c) = remainingOf c.spent.val (L.cap k) := by
  rw [Ledger.classRemaining, classLedgerOf_spent, word64_toNat]

/-- A write of the `spent` and the `stamp` of a record. -/
theorem recordOf_with_spent (s q : U64) :
    recordOf { r with spent := s, stamp := q } =
      { recordOf r with spent := word64 s, stamp := word64 q } := rfl

/-- A write of the holdings of a record. -/
theorem recordOf_with_holdings (h : ledger.Amounts) :
    recordOf { r with holdings := h } = { recordOf r with holdings := amountsOf h } := rfl

/-- A write of the CPU time of a record. -/
theorem recordOf_with_cpu (n : U64) :
    recordOf { r with cpu := n } = { recordOf r with cpu := word64 n } := rfl

/-- A write of the source and the effective class of a record. -/
theorem recordOf_with_loan (x : Option ledger.Source) (k : ledger.Class) :
    recordOf { r with source := x, effective := k } =
      { recordOf r with source := x.map sourceOf, effective := classOf k } := rfl

end Records

/-! ## The ledger -/

section LedgerValues

variable (l : ledger.Ledger)

/-- The epoch, exact. -/
theorem ledgerOf_E : (ledgerOf l).E = l.epoch.val := word64_toNat _

/-- The period, exact. -/
theorem ledgerOf_P : (ledgerOf l).P = l.period.val := word64_toNat _

/-- The cap of a class, exact. -/
theorem ledgerOf_cap (k : Class) : (ledgerOf l).cap k = ((amountsOf l.caps).get k).toNat := rfl

/-- The period index in the values of the code. -/
theorem ledgerOf_index (t : Nat) :
    (ledgerOf l).index t = (t - l.epoch.val) / l.period.val := by
  rw [Ledger.index, ledgerOf_E, ledgerOf_P, periodIndex]

end LedgerValues

/-! ## Arithmetic and classes -/

/-- `minus(a, b)`: the difference, 0 when `b` is larger. -/
@[step] theorem minus_spec (a b : U64) : ledger.minus a b ⦃ c => c.val = a.val - b.val ⦄ := by
  unfold ledger.minus
  step*
  scalar_tac

/-- `smaller(a, b)`: the smaller of two values. -/
@[step] theorem smaller_spec (a b : U64) :
    ledger.charging.smaller a b ⦃ c => c.val = min a.val b.val ⦄ := by
  unfold ledger.charging.smaller
  step*

/-- `amount(amounts, class)`: the amount of the class. -/
@[step] theorem amount_spec (a : ledger.Amounts) (k : ledger.Class) :
    ledger.amount a k ⦃ x => x.val = ((amountsOf a).get (classOf k)).toNat ⦄ := by
  unfold ledger.amount
  cases k <;> simp [classOf, PerClass.get]

/-- `level(class)`: the place of the class in the order, at most 2. -/
@[step] theorem level_spec (k : ledger.Class) :
    ledger.level k ⦃ n => n.val = (classOf k).level ∧ n.val ≤ 2 ⦄ := by
  unfold ledger.level
  cases k <;> simp [classOf, Class.level]

/-- `borrowed_effective(class, ceiling, lender)`: the effective class of a
borrower of that class and ceiling, `borrowedEffective`. -/
@[step] theorem borrowed_effective_spec (k ceiling lender : ledger.Class) :
    ledger.lending.borrowed_effective k ceiling lender ⦃ e =>
      ∀ b : Record, b.cls = classOf k → b.ceiling = classOf ceiling →
        classOf e = borrowedEffective b (classOf lender) ⦄ := by
  unfold ledger.lending.borrowed_effective
  step as ⟨i, hi, _⟩
  step as ⟨i1, hi1, _⟩
  have hmin : (if i < i1 then ok lender else ok ceiling) ⦃ c =>
      classOf c = (classOf lender).min (classOf ceiling) ⦄ := by
    rw [Class.min, ← hi, ← hi1]
    split <;> rename_i h <;> rw [UScalar.lt_equiv] at h <;> simp [h]
  step with hmin as ⟨clipped, hc⟩
  step as ⟨i2, hi2, _⟩
  step as ⟨i3, hi3, _⟩
  have hmax : (if i2 < i3 then ok clipped else ok k) ⦃ e =>
      classOf e = (classOf k).max (classOf clipped) ⦄ := by
    rw [Class.max, ← hi2, ← hi3]
    split <;> rename_i h <;> rw [UScalar.lt_equiv] at h <;> simp [h]
  refine spec_mono hmax fun e he b hb hb' => ?_
  rw [he, hc, borrowedEffective, hb, hb']

/-! ## Amounts -/

/-- Check 1 of `admit` for the class control, in the values of the code. -/
theorem amountsValid_control (a : ledger.Amounts) :
    amountsValid .control (amountsOf a) = decide (a.control.val ≠ 0) := by
  rw [Bool.eq_iff_iff]
  simp [amountsValid, Class.all, Class.above, Class.level, PerClass.get]

/-- Check 1 of `admit` for the class interactive. -/
theorem amountsValid_interactive (a : ledger.Amounts) :
    amountsValid .interactive (amountsOf a) =
      decide (a.control.val = 0 ∧ a.interactive.val ≠ 0) := by
  rw [Bool.eq_iff_iff]
  simp [amountsValid, Class.all, Class.above, Class.level, PerClass.get, and_comm]

/-- Check 1 of `admit` for the class background. -/
theorem amountsValid_background (a : ledger.Amounts) :
    amountsValid .background (amountsOf a) =
      decide (a.control.val = 0 ∧ a.interactive.val = 0 ∧ a.background.val ≠ 0) := by
  rw [Bool.eq_iff_iff]
  simp [amountsValid, Class.all, Class.above, Class.level, PerClass.get, and_comm, and_assoc]

/-- `interactive_valid(amounts)`: `amountsValid` of the class interactive. -/
@[step] theorem interactive_valid_spec (a : ledger.Amounts) :
    ledger.admission.interactive_valid a ⦃ b =>
      b = amountsValid .interactive (amountsOf a) ⦄ := by
  unfold ledger.admission.interactive_valid
  rw [amountsValid_interactive]
  simp only [u64_bne_zero, decide_eq_true_eq]
  split <;> simp_all

/-- `background_valid(amounts)`: `amountsValid` of the class background. -/
@[step] theorem background_valid_spec (a : ledger.Amounts) :
    ledger.admission.background_valid a ⦃ b =>
      b = amountsValid .background (amountsOf a) ⦄ := by
  unfold ledger.admission.background_valid
  rw [amountsValid_background]
  simp only [u64_bne_zero, decide_eq_true_eq]
  split
  · simp_all
  · split <;> simp_all

/-- `amounts_valid(class, amounts)`: check 1 of `admit`, `amountsValid`. -/
@[step] theorem amounts_valid_spec (k : ledger.Class) (a : ledger.Amounts) :
    ledger.admission.amounts_valid k a ⦃ b => b = amountsValid (classOf k) (amountsOf a) ⦄ := by
  unfold ledger.admission.amounts_valid
  cases k
  · simp only [spec_ok, u64_bne_zero, classOf, amountsValid_control]
  · exact interactive_valid_spec a
  · exact background_valid_spec a

/-- Check 3 of `admit` in the values of the code, for the holdings `h` of the
creator. -/
theorem amountsHeld_iff {r : Record} {h a : ledger.Amounts} (hr : r.holdings = amountsOf h) :
    amountsHeld r (amountsOf a) = true ↔ a.control.val ≤ h.control.val ∧
      a.interactive.val ≤ h.interactive.val ∧ a.background.val ≤ h.background.val := by
  simp [amountsHeld, Class.all, Record.holding, hr, PerClass.get]

/-- Check 3 of `admit` reads the holdings alone, which bringing a record up to
date leaves. -/
theorem amountsHeld_upToDate (L : Ledger) (r : Record) (t : Nat) (a : PerClass UInt64) :
    amountsHeld (L.upToDate r t) a = amountsHeld r a := rfl

/-- `amounts_held(holdings, amounts)`: check 3 of `admit`, `amountsHeld`, of a
record with these holdings. -/
@[step] theorem amounts_held_spec (h a : ledger.Amounts) :
    ledger.admission.amounts_held h a ⦃ b =>
      ∀ r : Record, r.holdings = amountsOf h → b = amountsHeld r (amountsOf a) ⦄ := by
  unfold ledger.admission.amounts_held
  step*
  all_goals
    intro r hr
    rw [Bool.eq_iff_iff, amountsHeld_iff hr]
    simp only [Bool.false_eq_true, false_iff, decide_eq_true_eq]
    scalar_tac

/-- `carve(holdings, amounts)`: the holdings that `admit` leaves the creator,
for a record `r` with these holdings that passes check 3. -/
theorem carve_spec (h a : ledger.Amounts) (r : Record) (hr : r.holdings = amountsOf h)
    (hb : amountsHeld r (amountsOf a) = true) :
    ledger.admission.carve h a ⦃ c =>
      amountsOf c = PerClass.ofFn fun j =>
        UInt64.ofNat (r.holding j - ((amountsOf a).get j).toNat) ⦄ := by
  obtain ⟨h1, h2, h3⟩ := (amountsHeld_iff hr).1 hb
  unfold ledger.admission.carve
  step*
  apply amountsOf_eq_ofFn <;> apply word64_of_val <;>
    simp only [Record.holding, hr, PerClass.get, amountsOf, word64_toNat] <;> assumption

/-- `restore(holdings, returned)`: the holdings that `release` gives the
owner, for a record `r` with the holdings and a record `d` that returns the
others; the sum is modulo $2^{64}$ in both. -/
@[step] theorem restore_spec (h a : ledger.Amounts) :
    ledger.admission.restore h a ⦃ c =>
      ∀ r d : Record, r.holdings = amountsOf h → d.holdings = amountsOf a →
        amountsOf c = PerClass.ofFn fun j => UInt64.ofNat (r.holding j + d.holding j) ⦄ := by
  unfold ledger.admission.restore
  simp only [lift, bind_ok, spec_ok]
  intro r d hr hd
  apply amountsOf_eq_ofFn <;>
    simp only [Record.holding, hr, hd, PerClass.get, amountsOf, word64_toNat,
      word64_wrapping_add]

/-! ## Sources -/

/-- `has_source(source)`: whether the record has a source. -/
@[step] theorem has_source_spec (x : Option ledger.Source) :
    ledger.admission.has_source x ⦃ b => b = (x.map sourceOf).isSome ⦄ := by
  unfold ledger.admission.has_source
  cases x <;> simp

/-- `owner_of(lender, source)`: the owner of the context that a lender with
this source lends, the first part of `lentContext`. -/
@[step] theorem owner_of_spec (t : objects.ObjectRef) (x : Option ledger.Source) :
    ledger.lending.owner_of t x ⦃ o =>
      ∀ r : Record, r.source = x.map sourceOf → refOf o = (lentContext (refOf t) r).1 ⦄ := by
  unfold ledger.lending.owner_of
  cases x <;> simp only [spec_ok] <;> intro r hr <;> simp [lentContext, hr, sourceOf]

/-- `context_owner(thread, source)`: the owner of the context of a thread with
this source, `contextOwner`. -/
@[step] theorem context_owner_spec (t : objects.ObjectRef) (x : Option ledger.Source) :
    ledger.charging.context_owner t x ⦃ o =>
      ∀ r : Record, r.source = x.map sourceOf → refOf o = contextOwner (refOf t) r ⦄ := by
  unfold ledger.charging.context_owner
  cases x <;> simp only [spec_ok] <;> intro r hr <;> simp [contextOwner, hr, sourceOf]

/-- `depth_of(source)`: one less than the depth of the loan that a lender with
this source makes, the second part of `lentContext`. -/
@[step] theorem depth_of_spec (x : Option ledger.Source) :
    ledger.lending.depth_of x ⦃ n =>
      ∀ (t : Krepi.Spec.Objects.ObjectRef) (r : Record), r.source = x.map sourceOf →
        (lentContext t r).2 = n.val + 1 ⦄ := by
  unfold ledger.lending.depth_of
  cases x <;> simp only [spec_ok] <;> intro t r hr <;> simp [lentContext, hr, sourceOf]

end Krepi.Proofs.BudgetLedger.Refinement.ValuesLemmas
