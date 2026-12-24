module

public import Krepi.SpecTests.Dispatch.Stp
import Mathlib.Util.CountHeartbeats

/-!
# Dispatch: proofs of the specification tests

One theorem for each specification test of `Krepi.SpecTests.Dispatch.Stp`,
whose type is exactly that test, in the order of that module: for each
requirement, DISP-R01 to DISP-R08, the inputs that the specification accepts
and those that it rejects.

Every theorem here is proved: each test is a closed proposition, which one
kernel decision evaluates, one decision for each theorem; a local instance
decides the equality of two `Except` values, which the tests compare. No
proof module imports this one; lemmas that several proof modules share go
into modules of their own that hold no registered theorem. Mathlib is
imported so that the gate counts the heartbeats of each theorem. No feature
document covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Dispatch.Stp

open Krepi.SpecTests.Dispatch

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

/-- Proves `NumbersAccepted`. -/
public theorem numbersAccepted : NumbersAccepted := by
  unfold NumbersAccepted; decide +kernel

/-- Proves `NumbersRejected`. -/
public theorem numbersRejected : NumbersRejected := by
  unfold NumbersRejected; decide +kernel

/-- Proves `RejectionsAccepted`. -/
public theorem rejectionsAccepted : RejectionsAccepted := by
  unfold RejectionsAccepted; decide +kernel

/-- Proves `RejectionsRejected`. -/
public theorem rejectionsRejected : RejectionsRejected := by
  unfold RejectionsRejected; decide +kernel

/-- Proves `RegistersAccepted`. -/
public theorem registersAccepted : RegistersAccepted := by
  unfold RegistersAccepted; decide +kernel

/-- Proves `RegistersRejected`. -/
public theorem registersRejected : RegistersRejected := by
  unfold RegistersRejected; decide +kernel

/-- Proves `ErrorOrderAccepted`. -/
public theorem errorOrderAccepted : ErrorOrderAccepted := by
  unfold ErrorOrderAccepted; decide +kernel

/-- Proves `ErrorOrderRejected`. -/
public theorem errorOrderRejected : ErrorOrderRejected := by
  unfold ErrorOrderRejected; decide +kernel

/-- Proves `RightsAccepted`. -/
public theorem rightsAccepted : RightsAccepted := by
  unfold RightsAccepted; decide +kernel

/-- Proves `RightsRejected`. -/
public theorem rightsRejected : RightsRejected := by
  unfold RightsRejected; decide +kernel

/-- Proves `ResultsAccepted`. -/
public theorem resultsAccepted : ResultsAccepted := by
  unfold ResultsAccepted; decide +kernel

/-- Proves `ResultsRejected`. -/
public theorem resultsRejected : ResultsRejected := by
  unfold ResultsRejected; decide +kernel

/-- Proves `ReturnsAccepted`. -/
public theorem returnsAccepted : ReturnsAccepted := by
  unfold ReturnsAccepted; decide +kernel

/-- Proves `ReturnsRejected`. -/
public theorem returnsRejected : ReturnsRejected := by
  unfold ReturnsRejected; decide +kernel

/-- Proves `AgainAccepted`. -/
public theorem againAccepted : AgainAccepted := by
  unfold AgainAccepted; decide +kernel

/-- Proves `AgainRejected`. -/
public theorem againRejected : AgainRejected := by
  unfold AgainRejected; decide +kernel

end Krepi.Proofs.Dispatch.Stp
