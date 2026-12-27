module

public import Krepi.SpecTests.Vm.Stp
import Mathlib.Util.CountHeartbeats

/-!
# VM: proofs of the specification tests

One theorem for each specification test of `Krepi.SpecTests.Vm.Stp`, whose
type is exactly that test, in the order of that module: for each requirement,
VM-R01 to VM-R10, the inputs that the specification accepts and those that it
rejects.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Vm.Stp

open Krepi.SpecTests.Vm

/-- Proves `RegionsAccepted`. -/
public theorem regionsAccepted : RegionsAccepted := by
  sorry

/-- Proves `RegionsRejected`. -/
public theorem regionsRejected : RegionsRejected := by
  sorry

/-- Proves `CommitsAccepted`. -/
public theorem commitsAccepted : CommitsAccepted := by
  sorry

/-- Proves `CommitsRejected`. -/
public theorem commitsRejected : CommitsRejected := by
  sorry

/-- Proves `LimitsAccepted`. -/
public theorem limitsAccepted : LimitsAccepted := by
  sorry

/-- Proves `LimitsRejected`. -/
public theorem limitsRejected : LimitsRejected := by
  sorry

/-- Proves `DecommitsAccepted`. -/
public theorem decommitsAccepted : DecommitsAccepted := by
  sorry

/-- Proves `DecommitsRejected`. -/
public theorem decommitsRejected : DecommitsRejected := by
  sorry

/-- Proves `ProtectionsAccepted`. -/
public theorem protectionsAccepted : ProtectionsAccepted := by
  sorry

/-- Proves `ProtectionsRejected`. -/
public theorem protectionsRejected : ProtectionsRejected := by
  sorry

/-- Proves `ReleasesAccepted`. -/
public theorem releasesAccepted : ReleasesAccepted := by
  sorry

/-- Proves `ReleasesRejected`. -/
public theorem releasesRejected : ReleasesRejected := by
  sorry

/-- Proves `RevocationsAccepted`. -/
public theorem revocationsAccepted : RevocationsAccepted := by
  sorry

/-- Proves `RevocationsRejected`. -/
public theorem revocationsRejected : RevocationsRejected := by
  sorry

/-- Proves `ConfigurationsAccepted`. -/
public theorem configurationsAccepted : ConfigurationsAccepted := by
  sorry

/-- Proves `ConfigurationsRejected`. -/
public theorem configurationsRejected : ConfigurationsRejected := by
  sorry

/-- Proves `FramesAccepted`. -/
public theorem framesAccepted : FramesAccepted := by
  sorry

/-- Proves `FramesRejected`. -/
public theorem framesRejected : FramesRejected := by
  sorry

/-- Proves `RefusalsAccepted`. -/
public theorem refusalsAccepted : RefusalsAccepted := by
  sorry

/-- Proves `RefusalsRejected`. -/
public theorem refusalsRejected : RefusalsRejected := by
  sorry

end Krepi.Proofs.Vm.Stp
