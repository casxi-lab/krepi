module

public import Krepi.SpecProperties.BudgetLedger.Properties
import Mathlib.Util.CountHeartbeats

/-!
# Budget ledger: proofs of the properties

One theorem for each registered statement of
`Krepi.SpecProperties.BudgetLedger.Properties`, whose type is exactly that
statement, in the order of that module: the closed form against the tick
model, the composition of bringing up to date, the errors of each entry,
the writes of each write entry, a loan that moves no credit, a charge to
the owner of the context, the dispatch credit of the context and the tokens
of the executing CPU.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.BudgetLedger.Properties

open Krepi.SpecProperties.BudgetLedger

/-- Proves `ClosedFormIsTickModel`. -/
public theorem closedFormIsTickModel : ClosedFormIsTickModel := by
  sorry

/-- Proves `UpToDateComposes`. -/
public theorem upToDateComposes : UpToDateComposes := by
  sorry

/-- Proves `FailuresAsListed`. -/
public theorem failuresAsListed : FailuresAsListed := by
  sorry

/-- Proves `WritesAsListed`. -/
public theorem writesAsListed : WritesAsListed := by
  sorry

/-- Proves `LoanMovesNoCredit`. -/
public theorem loanMovesNoCredit : LoanMovesNoCredit := by
  sorry

/-- Proves `ChargeToOwner`. -/
public theorem chargeToOwner : ChargeToOwner := by
  sorry

/-- Proves `DispatchCreditBounded`. -/
public theorem dispatchCreditBounded : DispatchCreditBounded := by
  sorry

/-- Proves `ExecutingHoldsEveryToken`. -/
public theorem executingHoldsEveryToken : ExecutingHoldsEveryToken := by
  sorry

end Krepi.Proofs.BudgetLedger.Properties
