module

public import Krepi.SpecTests.Dispatch.Stp
import Mathlib.Util.CountHeartbeats

/-!
# Dispatch: proofs of the specification tests

One theorem for each specification test of `Krepi.SpecTests.Dispatch.Stp`,
whose type is exactly that test, in the order of that module: for each
requirement, DISP-R01 to DISP-R08, the inputs that the specification accepts
and those that it rejects.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Dispatch.Stp

open Krepi.SpecTests.Dispatch

/-- Proves `NumbersAccepted`. -/
public theorem numbersAccepted : NumbersAccepted := by
  sorry

/-- Proves `NumbersRejected`. -/
public theorem numbersRejected : NumbersRejected := by
  sorry

/-- Proves `RejectionsAccepted`. -/
public theorem rejectionsAccepted : RejectionsAccepted := by
  sorry

/-- Proves `RejectionsRejected`. -/
public theorem rejectionsRejected : RejectionsRejected := by
  sorry

/-- Proves `RegistersAccepted`. -/
public theorem registersAccepted : RegistersAccepted := by
  sorry

/-- Proves `RegistersRejected`. -/
public theorem registersRejected : RegistersRejected := by
  sorry

/-- Proves `ErrorOrderAccepted`. -/
public theorem errorOrderAccepted : ErrorOrderAccepted := by
  sorry

/-- Proves `ErrorOrderRejected`. -/
public theorem errorOrderRejected : ErrorOrderRejected := by
  sorry

/-- Proves `RightsAccepted`. -/
public theorem rightsAccepted : RightsAccepted := by
  sorry

/-- Proves `RightsRejected`. -/
public theorem rightsRejected : RightsRejected := by
  sorry

/-- Proves `ResultsAccepted`. -/
public theorem resultsAccepted : ResultsAccepted := by
  sorry

/-- Proves `ResultsRejected`. -/
public theorem resultsRejected : ResultsRejected := by
  sorry

/-- Proves `ReturnsAccepted`. -/
public theorem returnsAccepted : ReturnsAccepted := by
  sorry

/-- Proves `ReturnsRejected`. -/
public theorem returnsRejected : ReturnsRejected := by
  sorry

/-- Proves `AgainAccepted`. -/
public theorem againAccepted : AgainAccepted := by
  sorry

/-- Proves `AgainRejected`. -/
public theorem againRejected : AgainRejected := by
  sorry

end Krepi.Proofs.Dispatch.Stp
