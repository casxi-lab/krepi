module

public import Krepi.Statements.Ipc.Finish
import Mathlib.Util.CountHeartbeats

/-!
# IPC: the end of a write set

One theorem for the statement of `Krepi.Statements.Ipc.Finish`, whose type is
exactly that statement.

The theorem is planned: its proof is `sorry` until a proof pull request proves
it, and `verification/statements.json` registers it as `planned`. No proof
module imports this one, so that a proved module never imports a planned
theorem. Mathlib is imported so that the gate counts its heartbeats.
-/

namespace Krepi.Proofs.Ipc.Refinement.Finish

open Krepi.Statements.Ipc

/-- Proves `Finish`. Feature: `krepi.kernel.ipc`. -/
public theorem finish : Finish := by
  sorry

end Krepi.Proofs.Ipc.Refinement.Finish
