module

public import Krepi.SpecTests.Creation.Stp
import Mathlib.Util.CountHeartbeats

/-!
# Creation: proofs of the specification tests

One theorem for each specification test of `Krepi.SpecTests.Creation.Stp`,
whose type is exactly that test, in the order of that module: for each
requirement, CREA-R01 to CREA-R10, the inputs that the specification accepts
and those that it rejects.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Creation.Stp

open Krepi.SpecTests.Creation

/-- Proves `CreationRightsAccepted`. -/
public theorem creationRightsAccepted : CreationRightsAccepted := by
  sorry

/-- Proves `CreationRightsRejected`. -/
public theorem creationRightsRejected : CreationRightsRejected := by
  sorry

/-- Proves `EndpointsAccepted`. -/
public theorem endpointsAccepted : EndpointsAccepted := by
  sorry

/-- Proves `EndpointsRejected`. -/
public theorem endpointsRejected : EndpointsRejected := by
  sorry

/-- Proves `NotificationsAccepted`. -/
public theorem notificationsAccepted : NotificationsAccepted := by
  sorry

/-- Proves `NotificationsRejected`. -/
public theorem notificationsRejected : NotificationsRejected := by
  sorry

/-- Proves `StagingsAccepted`. -/
public theorem stagingsAccepted : StagingsAccepted := by
  sorry

/-- Proves `StagingsRejected`. -/
public theorem stagingsRejected : StagingsRejected := by
  sorry

/-- Proves `ImagesAccepted`. -/
public theorem imagesAccepted : ImagesAccepted := by
  sorry

/-- Proves `ImagesRejected`. -/
public theorem imagesRejected : ImagesRejected := by
  sorry

/-- Proves `InitialCapabilitiesAccepted`. -/
public theorem initialCapabilitiesAccepted : InitialCapabilitiesAccepted := by
  sorry

/-- Proves `InitialCapabilitiesRejected`. -/
public theorem initialCapabilitiesRejected : InitialCapabilitiesRejected := by
  sorry

/-- Proves `QuotasAccepted`. -/
public theorem quotasAccepted : QuotasAccepted := by
  sorry

/-- Proves `QuotasRejected`. -/
public theorem quotasRejected : QuotasRejected := by
  sorry

/-- Proves `NoChangeAccepted`. -/
public theorem noChangeAccepted : NoChangeAccepted := by
  sorry

/-- Proves `NoChangeRejected`. -/
public theorem noChangeRejected : NoChangeRejected := by
  sorry

/-- Proves `IdentitiesAccepted`. -/
public theorem identitiesAccepted : IdentitiesAccepted := by
  sorry

/-- Proves `IdentitiesRejected`. -/
public theorem identitiesRejected : IdentitiesRejected := by
  sorry

/-- Proves `RootBootsAccepted`. -/
public theorem rootBootsAccepted : RootBootsAccepted := by
  sorry

/-- Proves `RootBootsRejected`. -/
public theorem rootBootsRejected : RootBootsRejected := by
  sorry

end Krepi.Proofs.Creation.Stp
