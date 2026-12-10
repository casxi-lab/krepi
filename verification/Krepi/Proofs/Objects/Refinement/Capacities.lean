module

public import Krepi.Statements.Objects.Capacities
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.Refinement.CapacitiesLemmas

/-!
# Objects: refinement of the capacity record

One theorem for each statement of `Krepi.Statements.Objects.Capacities`,
whose type is exactly that statement.

Every theorem here is proved, each a restatement of a lemma of the helper
module `CapacitiesLemmas` (below `Krepi.Proofs.Objects.Refinement`), and
`verification/statements.json` registers it as `proved`. Mathlib is
imported so that the gate counts the heartbeats of each theorem.
-/

namespace Krepi.Proofs.Objects.Refinement.Capacities

open Krepi.Statements.Objects Krepi.Proofs.Objects.Refinement

/-- Proves `ValidateCapacities`. Feature: `krepi.kernel.object-table`. -/
public theorem validateCapacities : ValidateCapacities := fun _ => validate_capacities_spec

/-- Proves `CapacitiesAllocations`. Feature: `krepi.kernel.object-table`. -/
public theorem capacitiesAllocations : CapacitiesAllocations := fun _ =>
  ⟨ownerIds_valid, capacities_allocations_spec⟩

/-- Proves `CapacitiesRootLimits`. Feature: `krepi.kernel.object-table`. -/
public theorem capacitiesRootLimits : CapacitiesRootLimits := fun _ =>
  capacities_root_limits_spec

end Krepi.Proofs.Objects.Refinement.Capacities
