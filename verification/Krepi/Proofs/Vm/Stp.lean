module

public import Krepi.SpecTests.Vm.Stp
import Mathlib.Util.CountHeartbeats

/-!
# VM: proofs of the specification tests

One theorem for each specification test of `Krepi.SpecTests.Vm.Stp`, whose
type is exactly that test, in the order of that module: for each requirement,
VM-R01 to VM-R10, the inputs that the specification accepts and those that it
rejects.

Every theorem here is proved: each test is a closed proposition, which one
kernel decision evaluates, with the instance of the witnesses of the
specification that decides the equality of two `Except` values. No proof module
imports this one; lemmas that several proof modules share are in modules of
their own that hold no registered theorem. Mathlib is imported so that the gate
counts the heartbeats of each theorem. No feature document covers the component,
so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Vm.Stp

open Krepi.SpecTests.Vm
open Krepi.Spec.Vm.Witnesses

/-- Proves `RegionsAccepted`. -/
public theorem regionsAccepted : RegionsAccepted := by
  unfold RegionsAccepted; decide +kernel

/-- Proves `RegionsRejected`. -/
public theorem regionsRejected : RegionsRejected := by
  unfold RegionsRejected; decide +kernel

/-- Proves `CommitsAccepted`. -/
public theorem commitsAccepted : CommitsAccepted := by
  unfold CommitsAccepted; decide +kernel

/-- Proves `CommitsRejected`. -/
public theorem commitsRejected : CommitsRejected := by
  unfold CommitsRejected; decide +kernel

/-- Proves `LimitsAccepted`. -/
public theorem limitsAccepted : LimitsAccepted := by
  unfold LimitsAccepted; decide +kernel

/-- Proves `LimitsRejected`. -/
public theorem limitsRejected : LimitsRejected := by
  unfold LimitsRejected; decide +kernel

/-- Proves `DecommitsAccepted`. -/
public theorem decommitsAccepted : DecommitsAccepted := by
  unfold DecommitsAccepted; decide +kernel

/-- Proves `DecommitsRejected`. -/
public theorem decommitsRejected : DecommitsRejected := by
  unfold DecommitsRejected; decide +kernel

/-- Proves `ProtectionsAccepted`. -/
public theorem protectionsAccepted : ProtectionsAccepted := by
  unfold ProtectionsAccepted; decide +kernel

/-- Proves `ProtectionsRejected`. -/
public theorem protectionsRejected : ProtectionsRejected := by
  unfold ProtectionsRejected; decide +kernel

/-- Proves `ReleasesAccepted`. -/
public theorem releasesAccepted : ReleasesAccepted := by
  unfold ReleasesAccepted; decide +kernel

/-- Proves `ReleasesRejected`. -/
public theorem releasesRejected : ReleasesRejected := by
  unfold ReleasesRejected; decide +kernel

/-- Proves `RevocationsAccepted`. -/
public theorem revocationsAccepted : RevocationsAccepted := by
  unfold RevocationsAccepted; decide +kernel

/-- Proves `RevocationsRejected`. -/
public theorem revocationsRejected : RevocationsRejected := by
  unfold RevocationsRejected; decide +kernel

/-- Proves `ConfigurationsAccepted`. -/
public theorem configurationsAccepted : ConfigurationsAccepted := by
  unfold ConfigurationsAccepted; decide +kernel

/-- Proves `ConfigurationsRejected`. -/
public theorem configurationsRejected : ConfigurationsRejected := by
  unfold ConfigurationsRejected; decide +kernel

/-- Proves `FramesAccepted`. -/
public theorem framesAccepted : FramesAccepted := by
  unfold FramesAccepted; decide +kernel

/-- Proves `FramesRejected`. -/
public theorem framesRejected : FramesRejected := by
  unfold FramesRejected; decide +kernel

/-- Proves `RefusalsAccepted`. -/
public theorem refusalsAccepted : RefusalsAccepted := by
  unfold RefusalsAccepted; decide +kernel

/-- Proves `RefusalsRejected`. -/
public theorem refusalsRejected : RefusalsRejected := by
  unfold RefusalsRejected; decide +kernel

end Krepi.Proofs.Vm.Stp
