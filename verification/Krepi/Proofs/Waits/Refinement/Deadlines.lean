module

public import Krepi.Statements.Waits.Deadlines
import Mathlib.Util.CountHeartbeats

/-!
# Waits: refinement of the sleep and of the first deadline

One theorem for each statement of `Krepi.Statements.Waits.Deadlines`,
whose type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. Mathlib is imported so that the gate counts the heartbeats of
each theorem.
-/

namespace Krepi.Proofs.Waits.Refinement.Deadlines

open Krepi.Statements.Waits

/-- Proves `Sleep`. Feature: `krepi.kernel.waits`. -/
public theorem sleep : Sleep := by
  sorry

/-- Proves `FirstDeadline`. Feature: `krepi.kernel.waits`. -/
public theorem firstDeadline : FirstDeadline := by
  sorry

end Krepi.Proofs.Waits.Refinement.Deadlines
