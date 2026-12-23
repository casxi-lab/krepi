module

public import Krepi.Statements.BudgetLedger.Replenish
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.BudgetLedger.Refinement.EntryChargingLemmas

/-!
# Budget ledger: refinement of the replenishment and the dispatch credit

One theorem for each statement of `Krepi.Statements.BudgetLedger.Replenish`,
whose type is exactly that statement.

Every theorem here is proved, each a restatement of a lemma of the helper
module `EntryChargingLemmas` (below `Krepi.Proofs.BudgetLedger.Refinement`),
and `verification/statements.json` registers it as `proved`. Mathlib is
imported so that the gate counts the heartbeats of each theorem.
-/

namespace Krepi.Proofs.BudgetLedger.Refinement.Replenish

open Krepi.Statements.BudgetLedger

/-- Proves `LedgerReplenish`. Feature: `krepi.kernel.scheduling`. -/
public theorem ledgerReplenish : LedgerReplenish := EntryChargingLemmas.replenish_spec

/-- Proves `LedgerAvailable`. Feature: `krepi.kernel.scheduling`. -/
public theorem ledgerAvailable : LedgerAvailable := EntryChargingLemmas.available_spec

end Krepi.Proofs.BudgetLedger.Refinement.Replenish
