module

public import Krepi.Statements.Vm.Steps
import Mathlib.Util.CountHeartbeats

/-!
# VM: refinement of the acknowledgement and of the revocation

One theorem for each statement of `Krepi.Statements.Vm.Steps`, whose type is exactly that
statement.

Every theorem here is planned: its proof is `sorry` until a proof pull request proves it,
and `verification/statements.json` registers it as `planned`. Mathlib is imported so that
the gate counts the heartbeats of each theorem.
-/

namespace Krepi.Proofs.Vm.Refinement.Steps

open Krepi.Statements.Vm

/-- Proves `Acknowledge`. Feature: `krepi.kernel.private-memory`. -/
public theorem acknowledge : Acknowledge := by
  sorry

/-- Proves `RevokeStep`. Feature: `krepi.kernel.private-memory`. -/
public theorem revokeStep : RevokeStep := by
  sorry

end Krepi.Proofs.Vm.Refinement.Steps
