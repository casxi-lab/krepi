module

public import Krepi.Statements.Waits.Settled
import Mathlib.Util.CountHeartbeats

/-!
# Waits: what the representation gives of the raw records

One theorem for each statement of `Krepi.Statements.Waits.Settled`,
whose type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. Mathlib is imported so that the gate counts the heartbeats of
each theorem.
-/

namespace Krepi.Proofs.Waits.Refinement.Settled

open Krepi.Statements.Waits

/-- Proves `WaitersSettled`. Feature: `krepi.kernel.waits`. -/
public theorem waitersSettled : WaitersSettled := by
  sorry

/-- Proves `WaitSetsLinked`. Feature: `krepi.kernel.waits`. -/
public theorem waitSetsLinked : WaitSetsLinked := by
  sorry

end Krepi.Proofs.Waits.Refinement.Settled
