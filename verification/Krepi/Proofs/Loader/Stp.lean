module

public import Krepi.SpecTests.Loader.Stp
import Mathlib.Util.CountHeartbeats

/-!
# Loader: proofs of the specification tests

One theorem for each specification test of `Krepi.SpecTests.Loader.Stp`,
whose type is exactly that test, in the order of that module: for each
requirement, DISP-R09 to DISP-R12, the inputs that the specification accepts
and those that it rejects.

Every theorem here is proved: each test is a closed proposition, which one
kernel decision evaluates; a local instance decides the equality of two
`Except` values, which the tests compare. No proof module imports this one;
lemmas that several proof modules share are in modules of their own that hold
no registered theorem. Mathlib is imported so that the gate counts the
heartbeats of each theorem. No feature document covers the component, so the
theorems name no feature ID.
-/

namespace Krepi.Proofs.Loader.Stp

open Krepi.SpecTests.Loader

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

/-- Proves `SegmentsAccepted`. -/
public theorem segmentsAccepted : SegmentsAccepted := by
  unfold SegmentsAccepted; decide +kernel

/-- Proves `SegmentsRejected`. -/
public theorem segmentsRejected : SegmentsRejected := by
  unfold SegmentsRejected; decide +kernel

/-- Proves `CommitsAccepted`. -/
public theorem commitsAccepted : CommitsAccepted := by
  unfold CommitsAccepted; decide +kernel

/-- Proves `CommitsRejected`. -/
public theorem commitsRejected : CommitsRejected := by
  unfold CommitsRejected; decide +kernel

/-- Proves `WindowsAccepted`. -/
public theorem windowsAccepted : WindowsAccepted := by
  unfold WindowsAccepted; decide +kernel

/-- Proves `WindowsRejected`. -/
public theorem windowsRejected : WindowsRejected := by
  unfold WindowsRejected; decide +kernel

/-- Proves `LimitsAccepted`. -/
public theorem limitsAccepted : LimitsAccepted := by
  unfold LimitsAccepted; decide +kernel

/-- Proves `LimitsRejected`. -/
public theorem limitsRejected : LimitsRejected := by
  unfold LimitsRejected; decide +kernel

end Krepi.Proofs.Loader.Stp
