module

public import Krepi.SpecTests.Capabilities.Stp
import Mathlib.Util.CountHeartbeats

/-!
# Capabilities: proofs of the specification tests

One theorem for each specification test of
`Krepi.SpecTests.Capabilities.Stp`, whose type is exactly that test, in the
order of that module: for each requirement, CAPS-R01 to CAPS-R11, the input
that the specification accepts and the input that it rejects.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Capabilities.Stp

open Krepi.SpecTests.Capabilities

/-- Proves `HandlesAccepted`. -/
public theorem handlesAccepted : HandlesAccepted := by
  sorry

/-- Proves `HandlesRejected`. -/
public theorem handlesRejected : HandlesRejected := by
  sorry

/-- Proves `RightsAccepted`. -/
public theorem rightsAccepted : RightsAccepted := by
  sorry

/-- Proves `RightsRejected`. -/
public theorem rightsRejected : RightsRejected := by
  sorry

/-- Proves `LookupAccepted`. -/
public theorem lookupAccepted : LookupAccepted := by
  sorry

/-- Proves `LookupRejected`. -/
public theorem lookupRejected : LookupRejected := by
  sorry

/-- Proves `AttenuationAccepted`. -/
public theorem attenuationAccepted : AttenuationAccepted := by
  sorry

/-- Proves `AttenuationRejected`. -/
public theorem attenuationRejected : AttenuationRejected := by
  sorry

/-- Proves `DepthAccepted`. -/
public theorem depthAccepted : DepthAccepted := by
  sorry

/-- Proves `DepthRejected`. -/
public theorem depthRejected : DepthRejected := by
  sorry

/-- Proves `CloseAccepted`. -/
public theorem closeAccepted : CloseAccepted := by
  sorry

/-- Proves `CloseRejected`. -/
public theorem closeRejected : CloseRejected := by
  sorry

/-- Proves `RevokeAccepted`. -/
public theorem revokeAccepted : RevokeAccepted := by
  sorry

/-- Proves `RevokeRejected`. -/
public theorem revokeRejected : RevokeRejected := by
  sorry

/-- Proves `TransferAccepted`. -/
public theorem transferAccepted : TransferAccepted := by
  sorry

/-- Proves `TransferRejected`. -/
public theorem transferRejected : TransferRejected := by
  sorry

/-- Proves `TeardownAccepted`. -/
public theorem teardownAccepted : TeardownAccepted := by
  sorry

/-- Proves `TeardownRejected`. -/
public theorem teardownRejected : TeardownRejected := by
  sorry

/-- Proves `CountsAccepted`. -/
public theorem countsAccepted : CountsAccepted := by
  sorry

/-- Proves `CountsRejected`. -/
public theorem countsRejected : CountsRejected := by
  sorry

/-- Proves `NoChangeAccepted`. -/
public theorem noChangeAccepted : NoChangeAccepted := by
  sorry

/-- Proves `NoChangeRejected`. -/
public theorem noChangeRejected : NoChangeRejected := by
  sorry

end Krepi.Proofs.Capabilities.Stp
