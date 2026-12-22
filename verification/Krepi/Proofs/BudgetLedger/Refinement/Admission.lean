module

public import Krepi.Statements.BudgetLedger.Admission
import Mathlib.Util.CountHeartbeats

/-!
# Budget ledger: refinement of the admission and the release

One theorem for each statement of `Krepi.Statements.BudgetLedger.Admission`,
whose type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. Mathlib is imported so that the gate counts the heartbeats of
each theorem.
-/

namespace Krepi.Proofs.BudgetLedger.Refinement.Admission

open Krepi.Statements.BudgetLedger

/-- Proves `LedgerAdmit`. Feature: `krepi.kernel.scheduling`. -/
public theorem ledgerAdmit : LedgerAdmit := by
  sorry

/-- Proves `LedgerRelease`. Feature: `krepi.kernel.scheduling`. -/
public theorem ledgerRelease : LedgerRelease := by
  sorry

end Krepi.Proofs.BudgetLedger.Refinement.Admission
