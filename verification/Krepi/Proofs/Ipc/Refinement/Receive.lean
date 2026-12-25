module

public import Krepi.Statements.Ipc.Receive
import Mathlib.Util.CountHeartbeats

/-!
# IPC: refinement of the receive

The theorem of the statement of `Krepi.Statements.Ipc.Receive`, whose type is
exactly that statement.

The theorem is planned: its proof is `sorry` until a proof pull request
proves it, and `verification/statements.json` registers it as `planned`.
Mathlib is imported so that the gate counts the heartbeats of the theorem.
-/

namespace Krepi.Proofs.Ipc.Refinement.Receive

open Krepi.Statements.Ipc

/-- Proves `Receive`. Feature: `krepi.kernel.ipc`. -/
public theorem receive : Receive := by
  sorry

end Krepi.Proofs.Ipc.Refinement.Receive
