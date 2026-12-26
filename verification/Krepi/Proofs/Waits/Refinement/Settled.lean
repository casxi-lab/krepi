module

public import Krepi.Statements.Waits.Settled
import Krepi.Proofs.Waits.Refinement.SettledLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: what the representation gives of the raw records

One theorem for each statement of `Krepi.Statements.Waits.Settled`,
whose type is exactly that statement. The proofs are in `SettledLemmas`.

Mathlib is imported so that the gate counts the heartbeats of each
theorem.
-/

namespace Krepi.Proofs.Waits.Refinement.Settled

open Krepi.Statements.Waits

/-- Proves `WaitersSettled`. Feature: `krepi.kernel.waits`. -/
public theorem waitersSettled : WaitersSettled :=
  fun _ _ _ _ _ _ h hs _ hk => SettledLemmas.waiter_settled h hs hk

/-- Proves `WaitSetsLinked`. Feature: `krepi.kernel.waits`. -/
public theorem waitSetsLinked : WaitSetsLinked :=
  fun _ _ _ _ _ _ h hs r => SettledLemmas.wait_set_linked h hs r

end Krepi.Proofs.Waits.Refinement.Settled
