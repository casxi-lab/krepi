module

public import Krepi.Statements.BudgetLedger.Lending
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.BudgetLedger.Refinement.EntryLendingLemmas

/-!
# Budget ledger: refinement of the loan and its withdrawal

One theorem for each statement of `Krepi.Statements.BudgetLedger.Lending`,
whose type is exactly that statement.

Every theorem here is proved, each a restatement of a lemma of the helper
module `EntryLendingLemmas` (below
`Krepi.Proofs.BudgetLedger.Refinement`), and `verification/statements.json`
registers it as `proved`. Mathlib is imported so that the gate counts the
heartbeats of each theorem.
-/

namespace Krepi.Proofs.BudgetLedger.Refinement.Lending

open Krepi.Statements.BudgetLedger

/-- Proves `LedgerLend`. Feature: `krepi.kernel.scheduling`. -/
public theorem ledgerLend : LedgerLend := EntryLendingLemmas.lend_spec

/-- Proves `LedgerWithdraw`. Feature: `krepi.kernel.scheduling`. -/
public theorem ledgerWithdraw : LedgerWithdraw := EntryLendingLemmas.withdraw_spec

end Krepi.Proofs.BudgetLedger.Refinement.Lending
