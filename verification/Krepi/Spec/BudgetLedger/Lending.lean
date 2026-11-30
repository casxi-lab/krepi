module

public import Krepi.Spec.BudgetLedger.State

/-!
# Budget ledger: lending

`ledger::lend` and `ledger::withdraw`, rows 6 and 7 of the contract's entry
table (`docs/domains/scheduling/budget-ledger/contract.md`), with the rules
of `Lending` and `Errors`.

A loan moves no credit and writes no `spent`: it gives the borrower the
context of the lender, the record of the lender at depth 1 when it has no
source and otherwise its source one level deeper, and an effective class
bounded by the borrower's ceiling. `withdraw` gives the borrower its own
context back. When the IPC component lends and withdraws, and its two
rules that `lend` and `release` do not check, belong to the composition
(`Krepi.Spec.BudgetLedger.Composed`).

`withdraw` has no error of its own: a record without a source is its result
`none`. It resolves its reference as every entry that takes a thread does,
so a reference that does not resolve gives the error of the resolution
(`Errors`, the rows of `WrongPool` and `StaleReference`; `Work bounds`).
-/

@[expose] public section

namespace Krepi.Spec.BudgetLedger

open Krepi.Spec.Objects (ObjectRef)

/-! ## `lend` -/

/-- The context that a lender lends: the owner and the depth of the loan,
the lender itself at depth 1 without a source, and the owner of its source
at its depth plus 1 with one. -/
def lentContext (lender : ObjectRef) (rd : Record) : ObjectRef × Nat :=
  match rd.source with
  | none => (lender, 1)
  | some src => (src.owner, src.depth + 1)

/-- The effective class of a borrower with the record `b` on the context of
a lender whose effective class is `lenderEffective`: the higher of its own
class and the lower of the lender's effective class and its ceiling. -/
def borrowedEffective (b : Record) (lenderEffective : Class) : Class :=
  b.cls.max (lenderEffective.min b.ceiling)

/-- `lend(lender, borrower)` (`Lending`): it checks in this order and
returns the first error:

1. `lender`, `borrower` and, when the lender has a source, the owner $O$ of
   its source resolve, in this order (`WrongPool`, `StaleReference`);
2. `borrower` has no source, and is neither `lender` nor $O$
   (`OutstandingLoan`);
3. the new depth does not exceed `MAX_LOAN_DEPTH` (`LoanDepth`).

It then writes the record of `borrower` alone: its source becomes $O$ with
the new depth, and its effective class the higher of its own class and the
lower of the effective class of `lender` and the ceiling of `borrower`. -/
def State.lend (s : State) (lender borrower : ObjectRef) : Except Error State := do
  let li ← s.resolve lender
  let bi ← s.resolve borrower
  let lrec := s.recordAt li
  let (o, d) := lentContext lender lrec
  let oi ← if lrec.source.isSome then s.resolve o else pure li
  let brec := s.recordAt bi
  if brec.source.isSome || bi == li || bi == oi then throw .outstandingLoan
  if MAX_LOAN_DEPTH < d then throw .loanDepth
  pure (s.setRecord bi
    { brec with source := some ⟨o, d⟩, effective := borrowedEffective brec lrec.effective })

/-- The keys that `lend` changes: the thread slot of the borrower. -/
def lendKeys (borrower : ObjectRef) : List Key := [.slot borrower.slot.toNat]

/-! ## `withdraw` -/

/-- The result of `withdraw`: the source was cleared, or there was none. -/
inductive Withdrawal where
  | withdrawn
  | none
  deriving DecidableEq, Repr, Inhabited

/-- `withdraw(borrower)` (`Lending`, Withdrawal): it resolves `borrower`, the
only check. For a record with a source it clears the source, sets the
effective class to the thread's own class and gives `withdrawn`; for a
record without a source it writes nothing and gives `none`. -/
def State.withdraw (s : State) (borrower : ObjectRef) : Except Error (Withdrawal × State) := do
  let bi ← s.resolve borrower
  let brec := s.recordAt bi
  match brec.source with
  | none => pure (.none, s)
  | some _ => pure (.withdrawn, s.setRecord bi { brec with source := none, effective := brec.cls })

/-- The keys that `withdraw` changes: the thread slot of the borrower, when
it has a source. -/
def withdrawKeys (borrower : ObjectRef) : List Key := [.slot borrower.slot.toNat]

end Krepi.Spec.BudgetLedger
