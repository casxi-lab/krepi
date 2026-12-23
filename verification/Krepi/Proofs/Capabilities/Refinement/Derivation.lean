module

public import Krepi.Statements.Capabilities.Derivation
import Mathlib.Util.CountHeartbeats

/-!
# Capabilities: refinement of the installation, the derivation and the copy

One theorem for each statement of `Krepi.Statements.Capabilities.Derivation`,
whose type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. Mathlib is imported so that the gate counts the heartbeats of
each theorem.
-/

namespace Krepi.Proofs.Capabilities.Refinement.Derivation

open Krepi.Statements.Capabilities

/-- Proves `TablesInstall`. Feature: `krepi.kernel.capabilities`. -/
public theorem tablesInstall : TablesInstall := by
  sorry

/-- Proves `TablesDerive`. Feature: `krepi.kernel.capabilities`. -/
public theorem tablesDerive : TablesDerive := by
  sorry

/-- Proves `TablesCopy`. Feature: `krepi.kernel.capabilities`. -/
public theorem tablesCopy : TablesCopy := by
  sorry

end Krepi.Proofs.Capabilities.Refinement.Derivation
