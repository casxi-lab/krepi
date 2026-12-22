module

public import Krepi.Statements.BudgetLedger.Charge
import Mathlib.Util.CountHeartbeats

/-!
# Budget ledger: refinement of the charge and the CPU time

One theorem for each statement of `Krepi.Statements.BudgetLedger.Charge`,
whose type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. Mathlib is imported so that the gate counts the heartbeats of
each theorem.
-/

namespace Krepi.Proofs.BudgetLedger.Refinement.Charge

open Krepi.Statements.BudgetLedger

/-- Proves `LedgerCharge`. Feature: `krepi.kernel.scheduling`. -/
public theorem ledgerCharge : LedgerCharge := by
  sorry

/-- Proves `LedgerCpuTime`. Feature: `krepi.kernel.scheduling`. -/
public theorem ledgerCpuTime : LedgerCpuTime := by
  sorry

end Krepi.Proofs.BudgetLedger.Refinement.Charge
