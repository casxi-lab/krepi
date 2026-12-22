module

public import Krepi.Statements.BudgetLedger.Replenish
import Mathlib.Util.CountHeartbeats

/-!
# Budget ledger: refinement of the replenishment and the dispatch credit

One theorem for each statement of `Krepi.Statements.BudgetLedger.Replenish`,
whose type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. Mathlib is imported so that the gate counts the heartbeats of
each theorem.
-/

namespace Krepi.Proofs.BudgetLedger.Refinement.Replenish

open Krepi.Statements.BudgetLedger

/-- Proves `LedgerReplenish`. Feature: `krepi.kernel.scheduling`. -/
public theorem ledgerReplenish : LedgerReplenish := by
  sorry

/-- Proves `LedgerAvailable`. Feature: `krepi.kernel.scheduling`. -/
public theorem ledgerAvailable : LedgerAvailable := by
  sorry

end Krepi.Proofs.BudgetLedger.Refinement.Replenish
