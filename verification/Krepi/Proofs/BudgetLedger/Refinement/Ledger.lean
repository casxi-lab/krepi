module

public import Krepi.Statements.BudgetLedger.Ledger
import Mathlib.Util.CountHeartbeats

/-!
# Budget ledger: refinement of the building of a ledger

One theorem for each statement of `Krepi.Statements.BudgetLedger.Ledger`,
whose type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. Mathlib is imported so that the gate counts the heartbeats of
each theorem.
-/

namespace Krepi.Proofs.BudgetLedger.Refinement.Ledger

open Krepi.Statements.BudgetLedger

/-- Proves `LedgerNew`. Feature: `krepi.kernel.scheduling`. -/
public theorem ledgerNew : LedgerNew := by
  sorry

end Krepi.Proofs.BudgetLedger.Refinement.Ledger
