module

public import Krepi.Statements.Waits.Records
import Mathlib.Util.CountHeartbeats

/-!
# Waits: refinement of the beginning, the delivery and the end of a wait

One theorem for each statement of `Krepi.Statements.Waits.Records`,
whose type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. Mathlib is imported so that the gate counts the heartbeats of
each theorem.
-/

namespace Krepi.Proofs.Waits.Refinement.Records

open Krepi.Statements.Waits

/-- Proves `Begin`. Feature: `krepi.kernel.waits`. -/
public theorem begin : Begin := by
  sorry

/-- Proves `Deliver`. Feature: `krepi.kernel.waits`. -/
public theorem deliver : Deliver := by
  sorry

/-- Proves `Complete`. Feature: `krepi.kernel.waits`. -/
public theorem complete : Complete := by
  sorry

/-- Proves `SourceReady`. Feature: `krepi.kernel.waits`. -/
public theorem sourceReady : SourceReady := by
  sorry

end Krepi.Proofs.Waits.Refinement.Records
