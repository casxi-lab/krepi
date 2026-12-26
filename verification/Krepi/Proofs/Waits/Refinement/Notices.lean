module

public import Krepi.Statements.Waits.Notices
import Mathlib.Util.CountHeartbeats

/-!
# Waits: the notifications that threads wait on

One theorem for each statement of `Krepi.Statements.Waits.Notices`,
whose type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. Mathlib is imported so that the gate counts the heartbeats of
each theorem.
-/

namespace Krepi.Proofs.Waits.Refinement.Notices

open Krepi.Statements.Waits

/-- Proves `BootNoticesCurrent`. Feature: `krepi.kernel.waits`. -/
public theorem bootNoticesCurrent : BootNoticesCurrent := by
  sorry

/-- Proves `StepNoticesCurrent`. Feature: `krepi.kernel.waits`. -/
public theorem stepNoticesCurrent : StepNoticesCurrent := by
  sorry

end Krepi.Proofs.Waits.Refinement.Notices
