module

public import Krepi.Statements.Waits.Provided
import Mathlib.Util.CountHeartbeats

/-!
# Waits: what the target `ipc` assumes of the waits

One theorem for each statement of `Krepi.Statements.Waits.Provided`,
whose type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. Mathlib is imported so that the gate counts the heartbeats of
each theorem.
-/

namespace Krepi.Proofs.Waits.Refinement.Provided

open Krepi.Statements.Waits

/-- Proves `WaitsBegin`. Feature: `krepi.kernel.waits`. -/
public theorem waitsBegin : WaitsBegin := by
  sorry

/-- Proves `WaitsDeliver`. Feature: `krepi.kernel.waits`. -/
public theorem waitsDeliver : WaitsDeliver := by
  sorry

/-- Proves `WaitsComplete`. Feature: `krepi.kernel.waits`. -/
public theorem waitsComplete : WaitsComplete := by
  sorry

/-- Proves `WaitsSourceReady`. Feature: `krepi.kernel.waits`. -/
public theorem waitsSourceReady : WaitsSourceReady := by
  sorry

/-- Proves `CompletionWriteReturns`. Feature: `krepi.kernel.waits`. -/
public theorem completionWriteReturns : CompletionWriteReturns := by
  sorry

end Krepi.Proofs.Waits.Refinement.Provided
