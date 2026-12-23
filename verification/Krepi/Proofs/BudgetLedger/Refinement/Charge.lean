module

public import Krepi.Statements.BudgetLedger.Charge
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.BudgetLedger.Refinement.EntryChargingLemmas

/-!
# Budget ledger: refinement of the charge and the CPU time

One theorem for each statement of `Krepi.Statements.BudgetLedger.Charge`,
whose type is exactly that statement.

Every theorem here is proved, each a restatement of a lemma of the helper
module `EntryChargingLemmas` (below `Krepi.Proofs.BudgetLedger.Refinement`),
and `verification/statements.json` registers it as `proved`. Mathlib is
imported so that the gate counts the heartbeats of each theorem.
-/

namespace Krepi.Proofs.BudgetLedger.Refinement.Charge

open Krepi.Statements.BudgetLedger

/-- Proves `LedgerCharge`. Feature: `krepi.kernel.scheduling`. -/
public theorem ledgerCharge : LedgerCharge := EntryChargingLemmas.charge_spec

/-- Proves `LedgerCpuTime`. Feature: `krepi.kernel.scheduling`. -/
public theorem ledgerCpuTime : LedgerCpuTime := EntryChargingLemmas.cpu_time_spec

end Krepi.Proofs.BudgetLedger.Refinement.Charge
