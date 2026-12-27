module

public import Krepi.Statements.Waits.Notifications
import Krepi.Proofs.Waits.Refinement.SignalsLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: refinement of the signal and of the wait on a notification

One theorem for each statement of `Krepi.Statements.Waits.Notifications`,
whose type is exactly that statement. The proofs are those of
`SignalsLemmas`. Mathlib is imported so that the gate counts the heartbeats
of each theorem.
-/

namespace Krepi.Proofs.Waits.Refinement.Notifications

open Krepi.Statements.Waits

/-- Proves `Signal`. Feature: `krepi.kernel.waits`. -/
public theorem signal : Signal := EntryLemmas.signal_refines

/-- Proves `Wait`. Feature: `krepi.kernel.waits`. -/
public theorem wait : Wait := EntryLemmas.wait_refines

end Krepi.Proofs.Waits.Refinement.Notifications
