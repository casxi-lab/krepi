module

public import Krepi.Statements.Capabilities.Transfer
import Mathlib.Util.CountHeartbeats

/-!
# Capabilities: refinement of the table side of a transfer

One theorem for each statement of `Krepi.Statements.Capabilities.Transfer`,
whose type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. Mathlib is imported so that the gate counts the heartbeats of
each theorem.
-/

namespace Krepi.Proofs.Capabilities.Refinement.Transfer

open Krepi.Statements.Capabilities

/-- Proves `TablesReserve`. Feature: `krepi.kernel.capabilities`. -/
public theorem tablesReserve : TablesReserve := by
  sorry

/-- Proves `TablesCommit`. Feature: `krepi.kernel.capabilities`. -/
public theorem tablesCommit : TablesCommit := by
  sorry

/-- Proves `TablesAbort`. Feature: `krepi.kernel.capabilities`. -/
public theorem tablesAbort : TablesAbort := by
  sorry

end Krepi.Proofs.Capabilities.Refinement.Transfer
