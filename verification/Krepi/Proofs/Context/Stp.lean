module

public import Krepi.SpecTests.Context.Stp
import Mathlib.Util.CountHeartbeats

/-!
# Context: proofs of the specification tests

One theorem for each specification test of `Krepi.SpecTests.Context`, whose
type is exactly that test: for each requirement of the component, CTX-R01
to CTX-R07, the input that the specification accepts with its result and
the input that it rejects with its error or outcome.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. The component has no feature document, so its theorems name no
feature. Mathlib is imported so that the gate counts the heartbeats of
each theorem.
-/

namespace Krepi.Proofs.Context.Stp

open Krepi.SpecTests.Context

/-! ## CTX-R01 -/

/-- Proves `LayoutOfContract`. -/
public theorem layoutOfContract : LayoutOfContract := by
  sorry

/-- Proves `LayoutHasNoOverlap`. -/
public theorem layoutHasNoOverlap : LayoutHasNoOverlap := by
  sorry

/-! ## CTX-R02 -/

/-- Proves `InitialContextOfVectors`. -/
public theorem initialContextOfVectors : InitialContextOfVectors := by
  sorry

/-- Proves `InitialContextInheritsNothing`. -/
public theorem initialContextInheritsNothing : InitialContextInheritsNothing := by
  sorry

/-! ## CTX-R03 -/

/-- Proves `RangesAcceptedAtTheirEnds`. -/
public theorem rangesAcceptedAtTheirEnds : RangesAcceptedAtTheirEnds := by
  sorry

/-- Proves `FirstBrokenRuleRefused`. -/
public theorem firstBrokenRuleRefused : FirstBrokenRuleRefused := by
  sorry

/-! ## CTX-R04 -/

/-- Proves `LegalContextReturns`. -/
public theorem legalContextReturns : LegalContextReturns := by
  sorry

/-- Proves `RefusedContextNotRestored`. -/
public theorem refusedContextNotRestored : RefusedContextNotRestored := by
  sorry

/-! ## CTX-R05 -/

/-- Proves `ResultsOfVectors`. -/
public theorem resultsOfVectors : ResultsOfVectors := by
  sorry

/-- Proves `RefusedResultsWriteNothing`. -/
public theorem refusedResultsWriteNothing : RefusedResultsWriteNothing := by
  sorry

/-! ## CTX-R06 -/

/-- Proves `RegistersAcrossInterleaving`. -/
public theorem registersAcrossInterleaving : RegistersAcrossInterleaving := by
  sorry

/-- Proves `NoRegistersOfOtherThread`. -/
public theorem noRegistersOfOtherThread : NoRegistersOfOtherThread := by
  sorry

/-! ## CTX-R07 -/

/-- Proves `FpAtEl0WithoutTrap`. -/
public theorem fpAtEl0WithoutTrap : FpAtEl0WithoutTrap := by
  sorry

/-- Proves `FpTrapsAtEl1AfterEntry`. -/
public theorem fpTrapsAtEl1AfterEntry : FpTrapsAtEl1AfterEntry := by
  sorry

end Krepi.Proofs.Context.Stp
