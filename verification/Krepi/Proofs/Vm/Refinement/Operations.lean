module

public import Krepi.Statements.Vm.Operations
import Mathlib.Util.CountHeartbeats

/-!
# VM: refinement of the operations

One theorem for each statement of `Krepi.Statements.Vm.Operations`, whose type is exactly that
statement.

Every theorem here is planned: its proof is `sorry` until a proof pull request proves it,
and `verification/statements.json` registers it as `planned`. Mathlib is imported so that
the gate counts the heartbeats of each theorem.
-/

namespace Krepi.Proofs.Vm.Refinement.Operations

open Krepi.Statements.Vm

/-- Proves `RegionsNew`. Feature: `krepi.kernel.private-memory`. -/
public theorem regionsNew : RegionsNew := by
  sorry

/-- Proves `Reserve`. Feature: `krepi.kernel.private-memory`. -/
public theorem reserve : Reserve := by
  sorry

/-- Proves `Commit`. Feature: `krepi.kernel.private-memory`. -/
public theorem commit : Commit := by
  sorry

/-- Proves `Decommit`. Feature: `krepi.kernel.private-memory`. -/
public theorem decommit : Decommit := by
  sorry

/-- Proves `Mprotect`. Feature: `krepi.kernel.private-memory`. -/
public theorem mprotect : Mprotect := by
  sorry

/-- Proves `Release`. Feature: `krepi.kernel.private-memory`. -/
public theorem release : Release := by
  sorry

end Krepi.Proofs.Vm.Refinement.Operations
