module

public import Krepi.Statements.Capabilities.Tables
import Mathlib.Util.CountHeartbeats

/-!
# Capabilities: refinement of the building of the tables and of the reads

One theorem for each statement of `Krepi.Statements.Capabilities.Tables`,
whose type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. Mathlib is imported so that the gate counts the heartbeats of
each theorem.
-/

namespace Krepi.Proofs.Capabilities.Refinement.Tables

open Krepi.Statements.Capabilities

/-- Proves `TablesNew`. Feature: `krepi.kernel.capabilities`. -/
public theorem tablesNew : TablesNew := by
  sorry

/-- Proves `TablesLookup`. Feature: `krepi.kernel.capabilities`. -/
public theorem tablesLookup : TablesLookup := by
  sorry

/-- Proves `TablesCount`. Feature: `krepi.kernel.capabilities`. -/
public theorem tablesCount : TablesCount := by
  sorry

end Krepi.Proofs.Capabilities.Refinement.Tables
