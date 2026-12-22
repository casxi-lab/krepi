module

public import Krepi.Statements.BudgetLedger.Lending
import Mathlib.Util.CountHeartbeats

/-!
# Budget ledger: refinement of the loan and its withdrawal

One theorem for each statement of `Krepi.Statements.BudgetLedger.Lending`,
whose type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. Mathlib is imported so that the gate counts the heartbeats of
each theorem.
-/

namespace Krepi.Proofs.BudgetLedger.Refinement.Lending

open Krepi.Statements.BudgetLedger

/-- Proves `LedgerLend`. Feature: `krepi.kernel.scheduling`. -/
public theorem ledgerLend : LedgerLend := by
  sorry

/-- Proves `LedgerWithdraw`. Feature: `krepi.kernel.scheduling`. -/
public theorem ledgerWithdraw : LedgerWithdraw := by
  sorry

end Krepi.Proofs.BudgetLedger.Refinement.Lending
