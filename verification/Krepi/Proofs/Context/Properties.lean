module

public import Krepi.SpecProperties.Context.Properties
import Mathlib.Util.CountHeartbeats

/-!
# Context: proofs of the properties

One theorem for each registered statement of
`Krepi.SpecProperties.Context.Properties`, whose type is exactly that
statement, in the order of that module: the layout, the initial context,
the exactness of `Bounds::new` and of `validate`, the restore of validated
contexts alone, the write of the result registers alone, the user state
across an entry and a return, and the invariants of the CPU on every run.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. The component has no feature document, so its theorems name no
feature. Mathlib is imported so that the gate counts the heartbeats of
each theorem.
-/

namespace Krepi.Proofs.Context.Properties

open Krepi.SpecProperties.Context

/-- Proves `LayoutContiguous`. -/
public theorem layoutContiguous : LayoutContiguous := by
  sorry

/-- Proves `InitialContextClear`. -/
public theorem initialContextClear : InitialContextClear := by
  sorry

/-- Proves `BoundsNewExact`. -/
public theorem boundsNewExact : BoundsNewExact := by
  sorry

/-- Proves `ValidateExact`. -/
public theorem validateExact : ValidateExact := by
  sorry

/-- Proves `RestoreOnlyValidated`. -/
public theorem restoreOnlyValidated : RestoreOnlyValidated := by
  sorry

/-- Proves `ResultsWriteOnlyResultRegisters`. -/
public theorem resultsWriteOnlyResultRegisters : ResultsWriteOnlyResultRegisters := by
  sorry

/-- Proves `ReturnRestoresUserState`. -/
public theorem returnRestoresUserState : ReturnRestoresUserState := by
  sorry

/-- Proves `InvariantsOnEveryRun`. -/
public theorem invariantsOnEveryRun : InvariantsOnEveryRun := by
  sorry

end Krepi.Proofs.Context.Properties
