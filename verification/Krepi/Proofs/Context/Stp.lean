module

public import Krepi.SpecTests.Context.Stp
import Mathlib.Util.CountHeartbeats

/-!
# Context: proofs of the specification tests

One theorem for each specification test of `Krepi.SpecTests.Context`, whose
type is exactly that test: for each requirement of the component, CTX-R01
to CTX-R07, the input that the specification accepts with its result and
the input that it rejects with its error or outcome.

Each test is a closed term, decided by `decide +kernel` with a local
instance that decides the equality of two `Except` values, which Lean core
does not; the instance appears in no statement. Each theorem names the
feature of the component, `krepi.kernel.context`, as its statement does.
Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Krepi.Proofs.Context.Stp

open Krepi.Spec.Context Krepi.SpecTests.Context

/-- Equality of two `Except` values, decided by their constructors and
payloads. -/
local instance decEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α)
  | .ok a, .ok b => if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.ok.inj e)
  | .error a, .error b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.error.inj e)
  | .ok _, .error _ => isFalse nofun
  | .error _, .ok _ => isFalse nofun

/-! ## CTX-R01 -/

/-- Proves `LayoutOfContract`. Feature: `krepi.kernel.context`. -/
public theorem layoutOfContract : LayoutOfContract := by
  unfold LayoutOfContract; decide +kernel

/-- Proves `LayoutHasNoOverlap`. Feature: `krepi.kernel.context`. -/
public theorem layoutHasNoOverlap : LayoutHasNoOverlap := by
  unfold LayoutHasNoOverlap; decide +kernel

/-! ## CTX-R02 -/

/-- Proves `InitialContextOfVectors`. Feature: `krepi.kernel.context`. -/
public theorem initialContextOfVectors : InitialContextOfVectors := by
  unfold InitialContextOfVectors; decide +kernel

/-- Proves `InitialContextInheritsNothing`. Feature: `krepi.kernel.context`. -/
public theorem initialContextInheritsNothing : InitialContextInheritsNothing := by
  unfold InitialContextInheritsNothing; decide +kernel

/-! ## CTX-R03 -/

/-- Proves `RangesAcceptedAtTheirEnds`. Feature: `krepi.kernel.context`. -/
public theorem rangesAcceptedAtTheirEnds : RangesAcceptedAtTheirEnds := by
  unfold RangesAcceptedAtTheirEnds; decide +kernel

/-- Proves `FirstBrokenRuleRefused`. Feature: `krepi.kernel.context`. -/
public theorem firstBrokenRuleRefused : FirstBrokenRuleRefused := by
  unfold FirstBrokenRuleRefused; decide +kernel

/-! ## CTX-R04 -/

/-- Proves `LegalContextReturns`. Feature: `krepi.kernel.context`. -/
public theorem legalContextReturns : LegalContextReturns := by
  unfold LegalContextReturns; decide +kernel

/-- Proves `RefusedContextNotRestored`. Feature: `krepi.kernel.context`. -/
public theorem refusedContextNotRestored : RefusedContextNotRestored := by
  unfold RefusedContextNotRestored; decide +kernel

/-! ## CTX-R05 -/

/-- Proves `ResultsOfVectors`. Feature: `krepi.kernel.context`. -/
public theorem resultsOfVectors : ResultsOfVectors := by
  unfold ResultsOfVectors; decide +kernel

/-- Proves `RefusedResultsWriteNothing`. Feature: `krepi.kernel.context`. -/
public theorem refusedResultsWriteNothing : RefusedResultsWriteNothing := by
  unfold RefusedResultsWriteNothing; decide +kernel

/-! ## CTX-R06 -/

/-- Proves `RegistersAcrossInterleaving`. Feature: `krepi.kernel.context`. -/
public theorem registersAcrossInterleaving : RegistersAcrossInterleaving := by
  unfold RegistersAcrossInterleaving; decide +kernel

/-- Proves `NoRegistersOfOtherThread`. Feature: `krepi.kernel.context`. -/
public theorem noRegistersOfOtherThread : NoRegistersOfOtherThread := by
  unfold NoRegistersOfOtherThread; decide +kernel

/-! ## CTX-R07 -/

/-- Proves `FpAtEl0WithoutTrap`. Feature: `krepi.kernel.context`. -/
public theorem fpAtEl0WithoutTrap : FpAtEl0WithoutTrap := by
  unfold FpAtEl0WithoutTrap; decide +kernel

/-- Proves `FpTrapsAtEl1AfterEntry`. Feature: `krepi.kernel.context`. -/
public theorem fpTrapsAtEl1AfterEntry : FpTrapsAtEl1AfterEntry := by
  unfold FpTrapsAtEl1AfterEntry; decide +kernel

end Krepi.Proofs.Context.Stp
