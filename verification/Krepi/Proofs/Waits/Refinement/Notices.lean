module

public import Krepi.Statements.Waits.Notices
import Krepi.Proofs.Waits.Refinement.NoticesLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: the notifications that threads wait on

One theorem for each statement of `Krepi.Statements.Waits.Notices`,
whose type is exactly that statement. The proofs are in `NoticesLemmas`.

Mathlib is imported so that the gate counts the heartbeats of each
theorem.
-/

namespace Krepi.Proofs.Waits.Refinement.Notices

open Krepi.Statements.Waits

/-- Proves `BootNoticesCurrent`. Feature: `krepi.kernel.waits`. -/
public theorem bootNoticesCurrent : BootNoticesCurrent :=
  fun _ h => NoticesLemmas.boot_current h

/-- Proves `StepNoticesCurrent`. Feature: `krepi.kernel.waits`. -/
public theorem stepNoticesCurrent : StepNoticesCurrent :=
  fun _ _ _ hw hs hn h => NoticesLemmas.step_current hw hs hn h

end Krepi.Proofs.Waits.Refinement.Notices
