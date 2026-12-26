module

public import Krepi.Statements.Waits.Release
import Mathlib.Util.CountHeartbeats

/-!
# Waits: refinement of the drain, the scan, the end of a pause and the kill

One theorem for each statement of `Krepi.Statements.Waits.Release`,
whose type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. Mathlib is imported so that the gate counts the heartbeats of
each theorem.
-/

namespace Krepi.Proofs.Waits.Refinement.Release

open Krepi.Statements.Waits

/-- Proves `Drain`. Feature: `krepi.kernel.waits`. -/
public theorem drain : Drain := by
  sorry

/-- Proves `Revoked`. Feature: `krepi.kernel.waits`. -/
public theorem revoked : Revoked := by
  sorry

/-- Proves `Unpause`. Feature: `krepi.kernel.waits`. -/
public theorem unpause : Unpause := by
  sorry

/-- Proves `Cancel`. Feature: `krepi.kernel.waits`. -/
public theorem cancel : Cancel := by
  sorry

end Krepi.Proofs.Waits.Refinement.Release
