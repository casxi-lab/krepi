module

public import Krepi.Statements.Objects.Capacities
import Mathlib.Util.CountHeartbeats

/-!
# Objects: refinement of the capacity record

One theorem for each statement of `Krepi.Statements.Objects.Capacities`,
whose type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. Mathlib is imported so that the gate counts the heartbeats of
each theorem.
-/

namespace Krepi.Proofs.Objects.Refinement.Capacities

open Krepi.Statements.Objects

/-- Proves `ValidateCapacities`. Feature: `krepi.kernel.object-table`. -/
public theorem validateCapacities : ValidateCapacities := by
  sorry

/-- Proves `CapacitiesAllocations`. Feature: `krepi.kernel.object-table`. -/
public theorem capacitiesAllocations : CapacitiesAllocations := by
  sorry

/-- Proves `CapacitiesRootLimits`. Feature: `krepi.kernel.object-table`. -/
public theorem capacitiesRootLimits : CapacitiesRootLimits := by
  sorry

end Krepi.Proofs.Objects.Refinement.Capacities
