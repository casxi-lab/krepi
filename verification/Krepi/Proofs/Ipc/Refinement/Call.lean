module

public import Krepi.Statements.Ipc.Call
import Mathlib.Util.CountHeartbeats

/-!
# IPC: refinement of the call

The theorem of the statement of `Krepi.Statements.Ipc.Call`, whose type is
exactly that statement.

The theorem is planned: its proof is `sorry` until a proof pull request
proves it, and `verification/statements.json` registers it as `planned`.
Mathlib is imported so that the gate counts the heartbeats of the theorem.
-/

namespace Krepi.Proofs.Ipc.Refinement.Call

open Krepi.Statements.Ipc

/-- Proves `Call`. Feature: `krepi.kernel.ipc`. -/
public theorem call : Call := by
  sorry

end Krepi.Proofs.Ipc.Refinement.Call
