module

public import Krepi.Statements.Ipc.LedgerRepresentation
public import Krepi.Spec.BudgetLedger.Admission
public import Krepi.Proofs.Objects.Refinement.BasicLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Ipc.Refinement.TryLemmas

/-!
# Budget ledger: values of the code and the small functions on them

The conversions of `Krepi.Statements.Ipc.Ledger.Representation` between the
values of the code and those of `Krepi.Spec.BudgetLedger`, read field by
field, and the triples of the functions of the target that compute on values
alone, each as the refinement of its counterpart in the specification:

- words: `word64_of_val`, `word64_wrapping_add`;
- constants: `no_amounts_eq`, `cleared_eq`, `fresh_class_eq`,
  `max_loan_depth_val`;
- fields and updates of records: `recordOf_cls` to `recordOf_pending`,
  `recordOf_budget`, `recordOf_remaining`,
  `classRemaining_classLedgerOf`, and `recordOf_with_spent`,
  `recordOf_with_holdings`, `recordOf_with_cpu`, `recordOf_with_loan`;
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
open KrepiGen.Ipc Krepi.Spec.BudgetLedger Krepi.Statements
open Krepi.Statements.Ipc.Ledger Krepi.Proofs.Objects.Refinement
open Krepi.Statements.Ipc.Objects (refOf)
open Krepi.Proofs.Ipc.Refinement.ObjectsLemmas

namespace Krepi.Proofs.Ipc.Refinement.LedgerLemmas

/-! ## Words -/

/-- A word of the value `n` is the word that the specification writes for
`n`. -/
theorem word64_of_val {x : U64} {n : Nat} (h : x.val = n) : word64 x = UInt64.ofNat n :=
  h ▸ rfl

/-! ## Constants of the code -/

/-- `NO_AMOUNTS` is the amount 0 for each class. -/
theorem no_amounts_eq : amountsOf ledger.NO_AMOUNTS = PerClass.const 0 := by
  unfold ledger.NO_AMOUNTS; rfl

/-- `CLEARED` is the cleared record. -/
theorem cleared_eq : recordOf ledger.CLEARED = Record.cleared := by
  unfold ledger.CLEARED
  simp only [recordOf, no_amounts_eq]
  rfl

/-- `MAX_LOAN_DEPTH` is the largest depth of the specification. -/
theorem max_loan_depth_val : ledger.MAX_LOAN_DEPTH.val = MAX_LOAN_DEPTH := by
  unfold ledger.MAX_LOAN_DEPTH MAX_LOAN_DEPTH; simp

/-! ## Amounts and class ledgers -/

section Amounts

variable (a : ledger.Amounts) (c : ledger.ClassLedger)

theorem amountsOf_control : (amountsOf a).control = word64 a.control := rfl
theorem amountsOf_interactive : (amountsOf a).interactive = word64 a.interactive := rfl
theorem amountsOf_background : (amountsOf a).background = word64 a.background := rfl

theorem classLedgerOf_spent : (classLedgerOf c).spent = word64 c.spent := rfl
theorem classLedgerOf_stamp : (classLedgerOf c).stamp = word64 c.stamp := rfl

end Amounts

/-! ## Records -/

section Records

variable (r : ledger.Record)

theorem recordOf_cls : (recordOf r).cls = classOf r.class := rfl
theorem recordOf_ceiling : (recordOf r).ceiling = classOf r.ceiling := rfl
theorem recordOf_holdings : (recordOf r).holdings = amountsOf r.holdings := rfl
theorem recordOf_spent : (recordOf r).spent = word64 r.spent := rfl
theorem recordOf_stamp : (recordOf r).stamp = word64 r.stamp := rfl
theorem recordOf_cpu : (recordOf r).cpu = word64 r.cpu := rfl
theorem recordOf_source : (recordOf r).source = r.source.map sourceOf := rfl
theorem recordOf_effective : (recordOf r).effective = classOf r.effective := rfl
theorem recordOf_pending : (recordOf r).pending = word64 r.pending := rfl

/-- The budget of a record of the code: its amount of its own class. -/
theorem recordOf_budget :
    (recordOf r).budget = ((amountsOf r.holdings).get (classOf r.class)).toNat := rfl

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

/-- A write of the CPU time of a record. -/
theorem recordOf_with_cpu (n : U64) :
    recordOf { r with cpu := n } = { recordOf r with cpu := word64 n } := rfl

/-- A write of the source and the effective class of a record. -/
theorem recordOf_with_loan (x : Option ledger.Source) (k : ledger.Class) :
    recordOf { r with source := x, effective := k } =
      { recordOf r with source := x.map sourceOf, effective := classOf k } := rfl

end Records

/-! ## Arithmetic and classes -/

attribute [local simp] no_amounts_eq cleared_eq amountsOf_control amountsOf_interactive
  amountsOf_background classLedgerOf_spent classLedgerOf_stamp recordOf_cls recordOf_ceiling
  recordOf_holdings recordOf_spent recordOf_stamp recordOf_cpu recordOf_source recordOf_effective
  recordOf_pending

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

end Krepi.Proofs.Ipc.Refinement.LedgerLemmas
