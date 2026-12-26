module

public import Krepi.Statements.Waits.Deadlines
import Krepi.Proofs.Waits.Refinement.BeginsLemmas
import Krepi.Proofs.Waits.Refinement.SmallLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: refinement of the sleep and of the first deadline

One theorem for each statement of `Krepi.Statements.Waits.Deadlines`,
whose type is exactly that statement. The proofs are in `BeginsLemmas`
and `SmallLemmas`.

Mathlib is imported so that the gate counts the heartbeats of each
theorem.
-/

namespace Krepi.Proofs.Waits.Refinement.Deadlines

open Krepi.Statements.Waits

/-- Proves `Sleep`. Feature: `krepi.kernel.waits`. -/
public theorem sleep : Sleep := EntryLemmas.sleep_refines

/-- Proves `FirstDeadline`. Feature: `krepi.kernel.waits`. -/
public theorem firstDeadline : FirstDeadline := EntryLemmas.first_deadline_refines

end Krepi.Proofs.Waits.Refinement.Deadlines
