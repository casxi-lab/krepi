module

public import Krepi.Statements.Vm.Config
import Mathlib.Util.CountHeartbeats

/-!
# VM: refinement of the check of the capacity record

The theorem for the statement of `Krepi.Statements.Vm.Config`, whose type is exactly that
statement.

It is planned: its proof is `sorry` until a proof pull request proves it, and
`verification/statements.json` registers it as `planned`. Mathlib is imported so that the
gate counts the heartbeats of the theorem.
-/

namespace Krepi.Proofs.Vm.Refinement.Config

open Krepi.Statements.Vm

/-- Proves `CheckConfig`. Feature: `krepi.kernel.kernel-memory`. -/
public theorem checkConfig : CheckConfig := by
  sorry

end Krepi.Proofs.Vm.Refinement.Config
