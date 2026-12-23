module

public import Krepi.Statements.BudgetLedger.Admission
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.BudgetLedger.Refinement.EntryAdmissionLemmas

/-!
# Budget ledger: refinement of the admission and the release

One theorem for each statement of `Krepi.Statements.BudgetLedger.Admission`,
whose type is exactly that statement.

Every theorem here is proved, each a restatement of a lemma of the helper
module `EntryAdmissionLemmas` (below
`Krepi.Proofs.BudgetLedger.Refinement`), and `verification/statements.json`
registers it as `proved`. Mathlib is imported so that the gate counts the
heartbeats of each theorem.
-/

namespace Krepi.Proofs.BudgetLedger.Refinement.Admission

open Krepi.Statements.BudgetLedger

/-- Proves `LedgerAdmit`. Feature: `krepi.kernel.scheduling`. -/
public theorem ledgerAdmit : LedgerAdmit := EntryAdmissionLemmas.admit_spec

/-- Proves `LedgerRelease`. Feature: `krepi.kernel.scheduling`. -/
public theorem ledgerRelease : LedgerRelease := EntryAdmissionLemmas.release_spec

end Krepi.Proofs.BudgetLedger.Refinement.Admission
