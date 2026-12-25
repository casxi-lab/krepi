module

public import Krepi.SpecProperties.Creation.Properties
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Creation.RefusalLemmas

/-!
# Creation: proofs of the properties

One theorem for each property of `Krepi.SpecProperties.Creation.Properties`,
whose type is exactly that property, in the order of that module: the creation
right, the initial capabilities of a child, the charges, the conditions of a
commit, the refusals, the write sets and the plans.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Creation.Properties

open Krepi.SpecProperties.Creation
open Krepi.Proofs.Creation.RefusalLemmas

/-- Proves `CreationNeedsOwnRight`. -/
public theorem creationNeedsOwnRight : CreationNeedsOwnRight := by
  sorry

/-- Proves `ChildStartsWithGiven`. -/
public theorem childStartsWithGiven : ChildStartsWithGiven := by
  sorry

/-- Proves `CreationCharged`. -/
public theorem creationCharged : CreationCharged := by
  sorry

/-- Proves `CommitRechecks`. -/
public theorem commitRechecks : CommitRechecks := by
  sorry

/-- Proves `RefusalChangesNothing`. -/
public theorem refusalChangesNothing : RefusalChangesNothing :=
  refusals_change_nothing

/-- Proves `WritesWithinKeys`. -/
public theorem writesWithinKeys : WritesWithinKeys := by
  sorry

/-- Proves `PlansInOrder`. -/
public theorem plansInOrder : PlansInOrder := by
  sorry

end Krepi.Proofs.Creation.Properties
