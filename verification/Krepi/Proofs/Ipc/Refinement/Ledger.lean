module

public import Krepi.Statements.Ipc.Ledger
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Ipc.Refinement.LedgerEntryLemmas

/-!
# IPC: refinement of the two functions of the ledger that the scheduler calls

One theorem for each statement of `Krepi.Statements.Ipc.Ledger`,
whose type is exactly that statement.

Every theorem here is proved, each a restatement of a lemma of the helper
module `LedgerEntryLemmas` (below `Krepi.Proofs.Ipc.Refinement`), and
`verification/statements.json` registers it as `proved`. Mathlib is imported
so that the gate counts the heartbeats of each theorem.
-/

namespace Krepi.Proofs.Ipc.Refinement.Ledger

open Krepi.Statements.Ipc

/-- Proves `LedgerChargeIf`. Feature: `krepi.kernel.ipc`. -/
public theorem ledgerChargeIf : LedgerChargeIf := LedgerLemmas.charge_if_spec

/-- Proves `LedgerAvailable`. Feature: `krepi.kernel.ipc`. -/
public theorem ledgerAvailable : LedgerAvailable := LedgerLemmas.available_spec

end Krepi.Proofs.Ipc.Refinement.Ledger
