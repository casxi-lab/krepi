module

public import Krepi.Statements.Capabilities.Deletion
import Mathlib.Util.CountHeartbeats

/-!
# Capabilities: refinement of the close, the revocation and the teardown

One theorem for each statement of `Krepi.Statements.Capabilities.Deletion`,
whose type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. Mathlib is imported so that the gate counts the heartbeats of
each theorem.
-/

namespace Krepi.Proofs.Capabilities.Refinement.Deletion

open Krepi.Statements.Capabilities

/-- Proves `TablesClose`. Feature: `krepi.kernel.capabilities`. -/
public theorem tablesClose : TablesClose := by
  sorry

/-- Proves `TablesRevoke`. Feature: `krepi.kernel.capabilities`. -/
public theorem tablesRevoke : TablesRevoke := by
  sorry

/-- Proves `TablesTeardownStep`. Feature: `krepi.kernel.capabilities`. -/
public theorem tablesTeardownStep : TablesTeardownStep := by
  sorry

end Krepi.Proofs.Capabilities.Refinement.Deletion
