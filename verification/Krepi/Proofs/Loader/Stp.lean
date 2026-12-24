module

public import Krepi.SpecTests.Loader.Stp
import Mathlib.Util.CountHeartbeats

/-!
# Loader: proofs of the specification tests

One theorem for each specification test of `Krepi.SpecTests.Loader.Stp`,
whose type is exactly that test, in the order of that module: for each
requirement, DISP-R09 to DISP-R12, the inputs that the specification accepts
and those that it rejects.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Loader.Stp

open Krepi.SpecTests.Loader

/-- Proves `SegmentsAccepted`. -/
public theorem segmentsAccepted : SegmentsAccepted := by
  sorry

/-- Proves `SegmentsRejected`. -/
public theorem segmentsRejected : SegmentsRejected := by
  sorry

/-- Proves `CommitsAccepted`. -/
public theorem commitsAccepted : CommitsAccepted := by
  sorry

/-- Proves `CommitsRejected`. -/
public theorem commitsRejected : CommitsRejected := by
  sorry

/-- Proves `WindowsAccepted`. -/
public theorem windowsAccepted : WindowsAccepted := by
  sorry

/-- Proves `WindowsRejected`. -/
public theorem windowsRejected : WindowsRejected := by
  sorry

/-- Proves `LimitsAccepted`. -/
public theorem limitsAccepted : LimitsAccepted := by
  sorry

/-- Proves `LimitsRejected`. -/
public theorem limitsRejected : LimitsRejected := by
  sorry

end Krepi.Proofs.Loader.Stp
