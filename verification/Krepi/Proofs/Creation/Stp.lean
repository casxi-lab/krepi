module

public import Krepi.SpecTests.Creation.Stp
import Mathlib.Util.CountHeartbeats

/-!
# Creation: proofs of the specification tests

One theorem for each specification test of `Krepi.SpecTests.Creation.Stp`,
whose type is exactly that test, in the order of that module: for each
requirement, CREA-R01 to CREA-R10, the inputs that the specification accepts
and those that it rejects.

Every theorem here is proved: each test is a closed proposition, which one
kernel decision evaluates; a local instance decides the equality of two
`Except` values, which the tests compare. No proof module imports this one;
lemmas that several proof modules share are in modules of their own that hold
no registered theorem. Mathlib is imported so that the gate counts the
heartbeats of each theorem. No feature document covers the component, so the
theorems name no feature ID.
-/

namespace Krepi.Proofs.Creation.Stp

open Krepi.SpecTests.Creation

/-- Equality of two `Except` values, decided by their constructors and
payloads, so that the kernel decides the tests that compare results; Lean
core has no such instance. -/
local instance instDecidableEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α)
  | .ok a, .ok b => if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.ok.inj e)
  | .error a, .error b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.error.inj e)
  | .ok _, .error _ => isFalse nofun
  | .error _, .ok _ => isFalse nofun

/-- Proves `CreationRightsAccepted`. -/
public theorem creationRightsAccepted : CreationRightsAccepted := by
  unfold CreationRightsAccepted; decide +kernel

/-- Proves `CreationRightsRejected`. -/
public theorem creationRightsRejected : CreationRightsRejected := by
  unfold CreationRightsRejected; decide +kernel

/-- Proves `EndpointsAccepted`. -/
public theorem endpointsAccepted : EndpointsAccepted := by
  unfold EndpointsAccepted; decide +kernel

/-- Proves `EndpointsRejected`. -/
public theorem endpointsRejected : EndpointsRejected := by
  unfold EndpointsRejected; decide +kernel

/-- Proves `NotificationsAccepted`. -/
public theorem notificationsAccepted : NotificationsAccepted := by
  unfold NotificationsAccepted; decide +kernel

/-- Proves `NotificationsRejected`. -/
public theorem notificationsRejected : NotificationsRejected := by
  unfold NotificationsRejected; decide +kernel

/-- Proves `StagingsAccepted`. -/
public theorem stagingsAccepted : StagingsAccepted := by
  unfold StagingsAccepted; decide +kernel

/-- Proves `StagingsRejected`. -/
public theorem stagingsRejected : StagingsRejected := by
  unfold StagingsRejected; decide +kernel

/-- Proves `ImagesAccepted`. -/
public theorem imagesAccepted : ImagesAccepted := by
  unfold ImagesAccepted; decide +kernel

/-- Proves `ImagesRejected`. -/
public theorem imagesRejected : ImagesRejected := by
  unfold ImagesRejected; decide +kernel

/-- Proves `InitialCapabilitiesAccepted`. -/
public theorem initialCapabilitiesAccepted : InitialCapabilitiesAccepted := by
  unfold InitialCapabilitiesAccepted; decide +kernel

/-- Proves `InitialCapabilitiesRejected`. -/
public theorem initialCapabilitiesRejected : InitialCapabilitiesRejected := by
  unfold InitialCapabilitiesRejected; decide +kernel

/-- Proves `QuotasAccepted`. -/
public theorem quotasAccepted : QuotasAccepted := by
  unfold QuotasAccepted; decide +kernel

/-- Proves `QuotasRejected`. -/
public theorem quotasRejected : QuotasRejected := by
  unfold QuotasRejected; decide +kernel

/-- Proves `NoChangeAccepted`. -/
public theorem noChangeAccepted : NoChangeAccepted := by
  unfold NoChangeAccepted; decide +kernel

/-- Proves `NoChangeRejected`. -/
public theorem noChangeRejected : NoChangeRejected := by
  unfold NoChangeRejected; decide +kernel

/-- Proves `IdentitiesAccepted`. -/
public theorem identitiesAccepted : IdentitiesAccepted := by
  unfold IdentitiesAccepted; decide +kernel

/-- Proves `IdentitiesRejected`. -/
public theorem identitiesRejected : IdentitiesRejected := by
  unfold IdentitiesRejected; decide +kernel

/-- Proves `RootBootsAccepted`. -/
public theorem rootBootsAccepted : RootBootsAccepted := by
  unfold RootBootsAccepted; decide +kernel

/-- Proves `RootBootsRejected`. -/
public theorem rootBootsRejected : RootBootsRejected := by
  unfold RootBootsRejected; decide +kernel

end Krepi.Proofs.Creation.Stp
