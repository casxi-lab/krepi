module

public import Krepi.Statements.Ipc.Ledger
import Mathlib.Util.CountHeartbeats

/-!
# IPC: refinement of the two functions of the ledger that the scheduler calls

One theorem for each statement of `Krepi.Statements.Ipc.Ledger`,
whose type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. Mathlib is imported so that the gate counts the heartbeats of
each theorem.
-/

namespace Krepi.Proofs.Ipc.Refinement.Ledger

open Krepi.Statements.Ipc

/-- Proves `LedgerChargeIf`. Feature: `krepi.kernel.ipc`. -/
public theorem ledgerChargeIf : LedgerChargeIf := by
  sorry

/-- Proves `LedgerAvailable`. Feature: `krepi.kernel.ipc`. -/
public theorem ledgerAvailable : LedgerAvailable := by
  sorry

end Krepi.Proofs.Ipc.Refinement.Ledger
