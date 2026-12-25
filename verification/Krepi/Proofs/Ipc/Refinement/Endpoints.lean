module

public import Krepi.Statements.Ipc.Endpoints
import Mathlib.Util.CountHeartbeats

/-!
# IPC: refinement of the entries on an endpoint alone

One theorem for each statement of `Krepi.Statements.Ipc.Endpoints`,
whose type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. Mathlib is imported so that the gate counts the heartbeats of
each theorem.
-/

namespace Krepi.Proofs.Ipc.Refinement.Endpoints

open Krepi.Statements.Ipc

/-- Proves `InitEndpoint`. Feature: `krepi.kernel.ipc`. -/
public theorem initEndpoint : InitEndpoint := by
  sorry

/-- Proves `CheckReceiver`. Feature: `krepi.kernel.ipc`. -/
public theorem checkReceiver : CheckReceiver := by
  sorry

/-- Proves `HasCall`. Feature: `krepi.kernel.ipc`. -/
public theorem hasCall : HasCall := by
  sorry

end Krepi.Proofs.Ipc.Refinement.Endpoints
