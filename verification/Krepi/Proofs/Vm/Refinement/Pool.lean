module

public import Krepi.Statements.Vm.Pool
import Mathlib.Util.CountHeartbeats

/-!
# VM: refinement of the page pool

One theorem for each statement of `Krepi.Statements.Vm.Pool`, whose type is exactly that
statement.

Every theorem here is planned: its proof is `sorry` until a proof pull request proves it,
and `verification/statements.json` registers it as `planned`. Mathlib is imported so that
the gate counts the heartbeats of each theorem.
-/

namespace Krepi.Proofs.Vm.Refinement.Pool

open Krepi.Statements.Vm

/-- Proves `PoolNew`. Feature: `krepi.kernel.kernel-memory`. -/
public theorem poolNew : PoolNew := by
  sorry

/-- Proves `PoolFree`. Feature: `krepi.kernel.kernel-memory`. -/
public theorem poolFree : PoolFree := by
  sorry

/-- Proves `PoolTake`. Feature: `krepi.kernel.kernel-memory`. -/
public theorem poolTake : PoolTake := by
  sorry

/-- Proves `PoolNext`. Feature: `krepi.kernel.kernel-memory`. -/
public theorem poolNext : PoolNext := by
  sorry

end Krepi.Proofs.Vm.Refinement.Pool
