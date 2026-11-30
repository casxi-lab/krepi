module

public import Krepi.SpecTests.Objects.Stp
import Mathlib.Util.CountHeartbeats

/-!
# Objects: proofs of the specification tests

One theorem for each specification test of `Krepi.SpecTests.Objects`,
whose type is exactly that test: for each requirement of the component,
OBJ-R01 to OBJ-R10, the input that the specification accepts with its
result and the input that it rejects with its error or broken rule.

Every theorem here is proved: each test is a closed proposition, which one
kernel decision evaluates, one decision for each theorem. No proof module
imports this one, so that a proved module never imports a planned theorem;
lemmas that several proof modules share go into modules of their own that
hold no registered theorem. Mathlib is imported so that the gate counts the
heartbeats of each theorem. No feature document covers the component, so
the theorems name no feature ID.
-/

namespace Krepi.Proofs.Objects.Stp

open Krepi.SpecTests.Objects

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

/-! ## OBJ-R01 -/

/-- Proves `NewBuildsPoolsOfRecord`. -/
public theorem newBuildsPoolsOfRecord : NewBuildsPoolsOfRecord := by
  unfold NewBuildsPoolsOfRecord; decide +kernel

/-- Proves `FullPoolRefuses`. -/
public theorem fullPoolRefuses : FullPoolRefuses := by
  unfold FullPoolRefuses; decide +kernel

/-! ## OBJ-R02 -/

/-- Proves `RoundsTakeIncreasingGenerations`. -/
public theorem roundsTakeIncreasingGenerations : RoundsTakeIncreasingGenerations := by
  unfold RoundsTakeIncreasingGenerations; decide +kernel

/-- Proves `RetiredSlotsRefused`. -/
public theorem retiredSlotsRefused : RetiredSlotsRefused := by
  unfold RetiredSlotsRefused; decide +kernel

/-! ## OBJ-R03 -/

/-- Proves `OwnerResolves`. -/
public theorem ownerResolves : OwnerResolves := by
  unfold OwnerResolves; decide +kernel

/-- Proves `OwnerVectorsRefused`. -/
public theorem ownerVectorsRefused : OwnerVectorsRefused := by
  unfold OwnerVectorsRefused; decide +kernel

/-! ## OBJ-R04 -/

/-- Proves `ReservedTailTakesControl`. -/
public theorem reservedTailTakesControl : ReservedTailTakesControl := by
  unfold ReservedTailTakesControl; decide +kernel

/-- Proves `AllReservedRefusesOrdinary`. -/
public theorem allReservedRefusesOrdinary : AllReservedRefusesOrdinary := by
  unfold AllReservedRefusesOrdinary; decide +kernel

/-! ## OBJ-R05 -/

/-- Proves `ChecksAcceptLimits`. -/
public theorem checksAcceptLimits : ChecksAcceptLimits := by
  unfold ChecksAcceptLimits; decide +kernel

/-- Proves `ChecksRefuseBeyond`. -/
public theorem checksRefuseBeyond : ChecksRefuseBeyond := by
  unfold ChecksRefuseBeyond; decide +kernel

/-! ## OBJ-R06 -/

/-- Proves `EightAllocations`. -/
public theorem eightAllocations : EightAllocations := by
  unfold EightAllocations; decide +kernel

/-- Proves `StorageOfAnotherSize`. -/
public theorem storageOfAnotherSize : StorageOfAnotherSize := by
  unfold StorageOfAnotherSize; decide +kernel

/-! ## OBJ-R07 -/

/-- Proves `RootLimitsAndReturns`. -/
public theorem rootLimitsAndReturns : RootLimitsAndReturns := by
  unfold RootLimitsAndReturns; decide +kernel

/-- Proves `QuotaChecksRefuse`. -/
public theorem quotaChecksRefuse : QuotaChecksRefuse := by
  unfold QuotaChecksRefuse; decide +kernel

/-! ## OBJ-R08 -/

/-- Proves `ConservationOnReachableStates`. -/
public theorem conservationOnReachableStates : ConservationOnReachableStates := by
  unfold ConservationOnReachableStates; decide +kernel

/-- Proves `OccupyAloneBreaksConservation`. -/
public theorem occupyAloneBreaksConservation : OccupyAloneBreaksConservation := by
  unfold OccupyAloneBreaksConservation; decide +kernel

/-! ## OBJ-R09 -/

/-- Proves `FullWriteSetCommits`. -/
public theorem fullWriteSetCommits : FullWriteSetCommits := by
  unfold FullWriteSetCommits; decide +kernel

/-- Proves `FaultLeavesState`. -/
public theorem faultLeavesState : FaultLeavesState := by
  unfold FaultLeavesState; decide +kernel

/-! ## OBJ-R10 -/

/-- Proves `OnlyCommitsCounted`. -/
public theorem onlyCommitsCounted : OnlyCommitsCounted := by
  unfold OnlyCommitsCounted; decide +kernel

/-- Proves `FailuresLeaveNoTrace`. -/
public theorem failuresLeaveNoTrace : FailuresLeaveNoTrace := by
  unfold FailuresLeaveNoTrace; decide +kernel

end Krepi.Proofs.Objects.Stp
