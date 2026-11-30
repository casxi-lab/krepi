module

public import Krepi.SpecProperties.Context.Invariants
import Mathlib.Util.CountHeartbeats

/-!
# Context: proofs of the invariants

One theorem for each registered statement of
`Krepi.SpecProperties.Context.Invariants`, whose type is exactly that
statement: that each check decides its invariant, that the entries and the
cold entry establish the invariants, that the save, the restore and every
step of a run preserve the two invariants of a CPU, and that each operation
that changes a saved context keeps its frame well-formed.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. The component has no feature document, so its theorems name no
feature. Mathlib is imported so that the gate counts the heartbeats of
each theorem.
-/

namespace Krepi.Proofs.Context.Invariants

open Krepi.SpecProperties.Context

/-! ## Checks -/

/-- Proves `CheckBoundsWellFormed`. -/
public theorem checkBoundsWellFormed : CheckBoundsWellFormed := by
  sorry

/-- Proves `CheckContextWellFormed`. -/
public theorem checkContextWellFormed : CheckContextWellFormed := by
  sorry

/-- Proves `CheckFpWindow`. -/
public theorem checkFpWindow : CheckFpWindow := by
  sorry

/-- Proves `CheckTlsRo`. -/
public theorem checkTlsRo : CheckTlsRo := by
  sorry

/-! ## Establishment -/

/-- Proves `BoundsNewWellFormed`. -/
public theorem boundsNewWellFormed : BoundsNewWellFormed := by
  sorry

/-- Proves `NewWellFormed`. -/
public theorem newWellFormed : NewWellFormed := by
  sorry

/-- Proves `ColdEntryFpWindow`. -/
public theorem coldEntryFpWindow : ColdEntryFpWindow := by
  sorry

/-- Proves `ColdEntryTlsRo`. -/
public theorem coldEntryTlsRo : ColdEntryTlsRo := by
  sorry

/-! ## Preservation -/

/-- Proves `SaveFpWindow`. -/
public theorem saveFpWindow : SaveFpWindow := by
  sorry

/-- Proves `RestoreFpWindow`. -/
public theorem restoreFpWindow : RestoreFpWindow := by
  sorry

/-- Proves `SaveTlsRo`. -/
public theorem saveTlsRo : SaveTlsRo := by
  sorry

/-- Proves `RestoreTlsRo`. -/
public theorem restoreTlsRo : RestoreTlsRo := by
  sorry

/-- Proves `StepFpWindow`. -/
public theorem stepFpWindow : StepFpWindow := by
  sorry

/-- Proves `StepTlsRo`. -/
public theorem stepTlsRo : StepTlsRo := by
  sorry

/-! ## Well-formedness -/

/-- Proves `SetReturnValuesWellFormed`. -/
public theorem setReturnValuesWellFormed : SetReturnValuesWellFormed := by
  sorry

/-- Proves `SetReturnRegistersWellFormed`. -/
public theorem setReturnRegistersWellFormed : SetReturnRegistersWellFormed := by
  sorry

/-- Proves `SaveWellFormed`. -/
public theorem saveWellFormed : SaveWellFormed := by
  sorry

/-- Proves `RestoreWellFormed`. -/
public theorem restoreWellFormed : RestoreWellFormed := by
  sorry

end Krepi.Proofs.Context.Invariants
