module

public import Krepi.Statements.Ipc.Ends
import Mathlib.Util.CountHeartbeats

/-!
# IPC: refinement of the entries that end a wait

One theorem for each statement of `Krepi.Statements.Ipc.Ends`,
whose type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. Mathlib is imported so that the gate counts the heartbeats of
each theorem.
-/

namespace Krepi.Proofs.Ipc.Refinement.Ends

open Krepi.Statements.Ipc

/-- Proves `Reply`. Feature: `krepi.kernel.ipc`. -/
public theorem reply : Reply := by
  sorry

/-- Proves `Settle`. Feature: `krepi.kernel.ipc`. -/
public theorem settle : Settle := by
  sorry

/-- Proves `ReplyDeleted`. Feature: `krepi.kernel.ipc`. -/
public theorem replyDeleted : ReplyDeleted := by
  sorry

/-- Proves `DrainStep`. Feature: `krepi.kernel.ipc`. -/
public theorem drainStep : DrainStep := by
  sorry

end Krepi.Proofs.Ipc.Refinement.Ends
