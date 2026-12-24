module

public import Krepi.SpecTests.Capabilities.Stp
import Mathlib.Util.CountHeartbeats

/-!
# Capabilities: proofs of the specification tests

One theorem for each specification test of
`Krepi.SpecTests.Capabilities.Stp`, whose type is exactly that test, in the
order of that module: for each requirement, CAPS-R01 to CAPS-R11, the input
that the specification accepts and the input that it rejects.

Every theorem here is proved: each test is a closed proposition, which one
kernel decision evaluates, one decision for each theorem; a local instance
decides the equality of two `Except` values, which the tests compare. No
proof module imports this one; lemmas that several proof modules share go
into modules of their own that hold no registered theorem. Mathlib is
imported so that the gate counts the heartbeats of each theorem.
-/

namespace Krepi.Proofs.Capabilities.Stp

open Krepi.SpecTests.Capabilities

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

/-- Proves `HandlesAccepted`. Feature: `krepi.kernel.capabilities`. -/
public theorem handlesAccepted : HandlesAccepted := by
  unfold HandlesAccepted; decide +kernel

/-- Proves `HandlesRejected`. Feature: `krepi.kernel.capabilities`. -/
public theorem handlesRejected : HandlesRejected := by
  unfold HandlesRejected; decide +kernel

/-- Proves `RightsAccepted`. Feature: `krepi.kernel.capabilities`. -/
public theorem rightsAccepted : RightsAccepted := by
  unfold RightsAccepted; decide +kernel

/-- Proves `RightsRejected`. Feature: `krepi.kernel.capabilities`. -/
public theorem rightsRejected : RightsRejected := by
  unfold RightsRejected; decide +kernel

/-- Proves `LookupAccepted`. Feature: `krepi.kernel.capabilities`. -/
public theorem lookupAccepted : LookupAccepted := by
  unfold LookupAccepted; decide +kernel

/-- Proves `LookupRejected`. Feature: `krepi.kernel.capabilities`. -/
public theorem lookupRejected : LookupRejected := by
  unfold LookupRejected; decide +kernel

/-- Proves `AttenuationAccepted`. Feature: `krepi.kernel.capabilities`. -/
public theorem attenuationAccepted : AttenuationAccepted := by
  unfold AttenuationAccepted; decide +kernel

/-- Proves `AttenuationRejected`. Feature: `krepi.kernel.capabilities`. -/
public theorem attenuationRejected : AttenuationRejected := by
  unfold AttenuationRejected; decide +kernel

/-- Proves `DepthAccepted`. Feature: `krepi.kernel.capabilities`. -/
public theorem depthAccepted : DepthAccepted := by
  unfold DepthAccepted; decide +kernel

/-- Proves `DepthRejected`. Feature: `krepi.kernel.capabilities`. -/
public theorem depthRejected : DepthRejected := by
  unfold DepthRejected; decide +kernel

/-- Proves `CloseAccepted`. Feature: `krepi.kernel.capabilities`. -/
public theorem closeAccepted : CloseAccepted := by
  unfold CloseAccepted; decide +kernel

/-- Proves `CloseRejected`. Feature: `krepi.kernel.capabilities`. -/
public theorem closeRejected : CloseRejected := by
  unfold CloseRejected; decide +kernel

/-- Proves `RevokeAccepted`. Feature: `krepi.kernel.capabilities`. -/
public theorem revokeAccepted : RevokeAccepted := by
  unfold RevokeAccepted; decide +kernel

/-- Proves `RevokeRejected`. Feature: `krepi.kernel.capabilities`. -/
public theorem revokeRejected : RevokeRejected := by
  unfold RevokeRejected; decide +kernel

/-- Proves `TransferAccepted`. Feature: `krepi.kernel.capabilities`. -/
public theorem transferAccepted : TransferAccepted := by
  unfold TransferAccepted; decide +kernel

/-- Proves `TransferRejected`. Feature: `krepi.kernel.capabilities`. -/
public theorem transferRejected : TransferRejected := by
  unfold TransferRejected; decide +kernel

/-- Proves `TeardownAccepted`. Feature: `krepi.kernel.capabilities`. -/
public theorem teardownAccepted : TeardownAccepted := by
  unfold TeardownAccepted; decide +kernel

/-- Proves `TeardownRejected`. Feature: `krepi.kernel.capabilities`. -/
public theorem teardownRejected : TeardownRejected := by
  unfold TeardownRejected; decide +kernel

/-- Proves `CountsAccepted`. Feature: `krepi.kernel.capabilities`. -/
public theorem countsAccepted : CountsAccepted := by
  unfold CountsAccepted; decide +kernel

/-- Proves `CountsRejected`. Feature: `krepi.kernel.capabilities`. -/
public theorem countsRejected : CountsRejected := by
  unfold CountsRejected; decide +kernel

/-- Proves `NoChangeAccepted`. Feature: `krepi.kernel.capabilities`. -/
public theorem noChangeAccepted : NoChangeAccepted := by
  unfold NoChangeAccepted; decide +kernel

/-- Proves `NoChangeRejected`. Feature: `krepi.kernel.capabilities`. -/
public theorem noChangeRejected : NoChangeRejected := by
  unfold NoChangeRejected; decide +kernel

end Krepi.Proofs.Capabilities.Stp
