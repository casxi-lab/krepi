module

public import Krepi.SpecProperties.Vm.AlignCreation
import Mathlib.Util.CountHeartbeats

/-!
# VM: proofs of the alignment with the creation of a process

One theorem for each statement of `Krepi.SpecProperties.Vm.AlignCreation`,
whose type is exactly that statement, in the order of that module: the takes
of a creation succeed and leave as many free frames as the creation counts;
and the chain of the child gives the frames of its private pages in the order
of its plans.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Vm.AlignCreation

open Krepi.SpecProperties.Vm

/-- Proves `TakesMatchCreation`. -/
public theorem takesMatchCreation : TakesMatchCreation := by
  sorry

/-- Proves `PrivatePagesInOrder`. -/
public theorem privatePagesInOrder : PrivatePagesInOrder := by
  sorry

end Krepi.Proofs.Vm.AlignCreation
