module

public import Krepi.Statements.BudgetLedger.Representation

/-!
# Budget ledger: refinement of the loan and its withdrawal

The statements of lines 99 and 100 of the entry table of the contract
(`docs/domains/scheduling/budget-ledger/contract.md`): `ledger::lend` and
`ledger::withdraw`, two write entries on the copies of a ledger. On a ledger
and an object table that stand for a state of the specification, each
returns, and it agrees with its function of `Krepi.Spec.BudgetLedger`, the
error with its order included; it leaves the ledger and the buffer as
`Krepi.Statements.BudgetLedger.Admission` describes for its entries.

Both stage the slot of the borrower alone. `lend` writes the record of the
borrower. `withdraw` writes it when it has a source, and gives `None`
without a write when it has none, though its slot is staged then as well: so
the records that it writes depend on its result.

Neither takes a premise but the representation of its arguments. `lend`
compares the depth of the source of the lender with the largest depth before
it adds 1, so that no depth of the code leaves its 8 bits, whether or not
the depths of the state keep `State.LoansShaped`.

The theorems below `Krepi.Proofs.BudgetLedger.Refinement` prove them.
-/

@[expose] public section

open Aeneas
open KrepiGen.BudgetLedger
open Krepi.Spec.BudgetLedger
open Krepi.Spec.Objects (WriteSet)
open Krepi.Statements.BudgetLedger.Objects (refOf WriteSetRepr)

namespace Krepi.Statements.BudgetLedger

/-- `lend(lender, borrower)`: the state of `State.lend`, or its error with the
ledger unchanged.
Feature: `krepi.kernel.scheduling`. -/
def LedgerLend : Prop :=
  Usize64 →
  ∀ (l : ledger.Ledger) (t : objects.ObjectTable) (s : State) (buffer : objects.WriteSet)
    (B : WriteSet) (lender borrower : objects.ObjectRef),
    StateRepr l t s → WriteSetRepr buffer B →
    ledger.lend l t buffer lender borrower ⦃ r l' buffer' =>
      Writes (StateRepr · t ·) (fun _ _ => True) (errorOf · = ·) l r l'
          ((s.lend (refOf lender) (refOf borrower)).map (·, ())) ∧
        WriteSetRepr buffer' (stageEach B s.table [.slot borrower.slot.val]) ∧
        (r = .Ok () → Frame [borrower.slot.val] l l') ⦄

/-- `withdraw(borrower)`: the withdrawal and the state of `State.withdraw`, or
its error with the ledger unchanged; it writes the record of the borrower
only when it gives `Withdrawn`.
Feature: `krepi.kernel.scheduling`. -/
def LedgerWithdraw : Prop :=
  Usize64 →
  ∀ (l : ledger.Ledger) (t : objects.ObjectTable) (s : State) (buffer : objects.WriteSet)
    (B : WriteSet) (borrower : objects.ObjectRef),
    StateRepr l t s → WriteSetRepr buffer B →
    ledger.withdraw l t buffer borrower ⦃ r l' buffer' =>
      Writes (StateRepr · t ·) (withdrawalOf · = ·) (errorOf · = ·) l r l'
          ((s.withdraw (refOf borrower)).map Prod.swap) ∧
        WriteSetRepr buffer' (stageEach B s.table [.slot borrower.slot.val]) ∧
        (r = .Ok .Withdrawn → Frame [borrower.slot.val] l l') ∧
        (r = .Ok .None → Frame [] l l') ⦄

end Krepi.Statements.BudgetLedger
