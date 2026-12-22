module

public import Krepi.Statements.BudgetLedger.Ledger
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.BudgetLedger.Refinement.EntryChargingLemmas

/-!
# Budget ledger: refinement of the building of a ledger

One theorem for each statement of `Krepi.Statements.BudgetLedger.Ledger`,
whose type is exactly that statement.

Every theorem here is proved, each a restatement of a lemma of the helper
module `EntryChargingLemmas` (below `Krepi.Proofs.BudgetLedger.Refinement`),
and `verification/statements.json` registers it as `proved`. Mathlib is
imported so that the gate counts the heartbeats of each theorem.
-/

namespace Krepi.Proofs.BudgetLedger.Refinement.Ledger

open Krepi.Statements.BudgetLedger

/-- Proves `LedgerNew`. Feature: `krepi.kernel.scheduling`. -/
public theorem ledgerNew : LedgerNew := EntryChargingLemmas.new_spec

end Krepi.Proofs.BudgetLedger.Refinement.Ledger
