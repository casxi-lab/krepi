module

public import Krepi.SpecTests.Objects.Stp
import Mathlib.Util.CountHeartbeats

/-!
# Objects: proofs of the specification tests

One theorem for each specification test of `Krepi.SpecTests.Objects`,
whose type is exactly that test: for each requirement of the component,
OBJ-R01 to OBJ-R10, the input that the specification accepts with its
result and the input that it rejects with its error or broken rule.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Objects.Stp

open Krepi.SpecTests.Objects

/-! ## OBJ-R01 -/

/-- Proves `NewBuildsPoolsOfRecord`. -/
public theorem newBuildsPoolsOfRecord : NewBuildsPoolsOfRecord := by
  sorry

/-- Proves `FullPoolRefuses`. -/
public theorem fullPoolRefuses : FullPoolRefuses := by
  sorry

/-! ## OBJ-R02 -/

/-- Proves `RoundsTakeIncreasingGenerations`. -/
public theorem roundsTakeIncreasingGenerations : RoundsTakeIncreasingGenerations := by
  sorry

/-- Proves `RetiredSlotsRefused`. -/
public theorem retiredSlotsRefused : RetiredSlotsRefused := by
  sorry

/-! ## OBJ-R03 -/

/-- Proves `OwnerResolves`. -/
public theorem ownerResolves : OwnerResolves := by
  sorry

/-- Proves `OwnerVectorsRefused`. -/
public theorem ownerVectorsRefused : OwnerVectorsRefused := by
  sorry

/-! ## OBJ-R04 -/

/-- Proves `ReservedTailTakesControl`. -/
public theorem reservedTailTakesControl : ReservedTailTakesControl := by
  sorry

/-- Proves `AllReservedRefusesOrdinary`. -/
public theorem allReservedRefusesOrdinary : AllReservedRefusesOrdinary := by
  sorry

/-! ## OBJ-R05 -/

/-- Proves `ChecksAcceptLimits`. -/
public theorem checksAcceptLimits : ChecksAcceptLimits := by
  sorry

/-- Proves `ChecksRefuseBeyond`. -/
public theorem checksRefuseBeyond : ChecksRefuseBeyond := by
  sorry

/-! ## OBJ-R06 -/

/-- Proves `EightAllocations`. -/
public theorem eightAllocations : EightAllocations := by
  sorry

/-- Proves `StorageOfAnotherSize`. -/
public theorem storageOfAnotherSize : StorageOfAnotherSize := by
  sorry

/-! ## OBJ-R07 -/

/-- Proves `RootLimitsAndReturns`. -/
public theorem rootLimitsAndReturns : RootLimitsAndReturns := by
  sorry

/-- Proves `QuotaChecksRefuse`. -/
public theorem quotaChecksRefuse : QuotaChecksRefuse := by
  sorry

/-! ## OBJ-R08 -/

/-- Proves `ConservationOnReachableStates`. -/
public theorem conservationOnReachableStates : ConservationOnReachableStates := by
  sorry

/-- Proves `OccupyAloneBreaksConservation`. -/
public theorem occupyAloneBreaksConservation : OccupyAloneBreaksConservation := by
  sorry

/-! ## OBJ-R09 -/

/-- Proves `FullWriteSetCommits`. -/
public theorem fullWriteSetCommits : FullWriteSetCommits := by
  sorry

/-- Proves `FaultLeavesState`. -/
public theorem faultLeavesState : FaultLeavesState := by
  sorry

/-! ## OBJ-R10 -/

/-- Proves `OnlyCommitsCounted`. -/
public theorem onlyCommitsCounted : OnlyCommitsCounted := by
  sorry

/-- Proves `FailuresLeaveNoTrace`. -/
public theorem failuresLeaveNoTrace : FailuresLeaveNoTrace := by
  sorry

end Krepi.Proofs.Objects.Stp
