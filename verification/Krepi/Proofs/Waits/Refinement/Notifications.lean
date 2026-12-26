module

public import Krepi.Statements.Waits.Notifications
import Mathlib.Util.CountHeartbeats

/-!
# Waits: refinement of the signal and of the wait on a notification

One theorem for each statement of `Krepi.Statements.Waits.Notifications`,
whose type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. Mathlib is imported so that the gate counts the heartbeats of
each theorem.
-/

namespace Krepi.Proofs.Waits.Refinement.Notifications

open Krepi.Statements.Waits

/-- Proves `Signal`. Feature: `krepi.kernel.waits`. -/
public theorem signal : Signal := by
  sorry

/-- Proves `Wait`. Feature: `krepi.kernel.waits`. -/
public theorem wait : Wait := by
  sorry

end Krepi.Proofs.Waits.Refinement.Notifications
