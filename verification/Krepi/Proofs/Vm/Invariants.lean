module

public import Krepi.SpecProperties.Vm.Invariants
import Mathlib.Util.CountHeartbeats

/-!
# VM: proofs of the invariants

One theorem for each registered statement of
`Krepi.SpecProperties.Vm.Invariants`, whose type is exactly that statement,
in the order of that module: the establishment of the eleven invariants by
the states before the boot of the root; that each of the eight entries that
write the state keeps each of them, on a state where all eleven hold; that
the steps of the other components keep them; and that all of them hold of
every reachable state.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Vm.Invariants

open Krepi.SpecProperties.Vm

/-- Proves `InitWellFormed`. -/
public theorem initWellFormed : InitWellFormed := by
  sorry

/-- Proves `InitRegionsDisjoint`. -/
public theorem initRegionsDisjoint : InitRegionsDisjoint := by
  sorry

/-- Proves `InitOneHolder`. -/
public theorem initOneHolder : InitOneHolder := by
  sorry

/-- Proves `InitFreeFramesZero`. -/
public theorem initFreeFramesZero : InitFreeFramesZero := by
  sorry

/-- Proves `InitLeavesHeld`. -/
public theorem initLeavesHeld : InitLeavesHeld := by
  sorry

/-- Proves `InitCommittedMapped`. -/
public theorem initCommittedMapped : InitCommittedMapped := by
  sorry

/-- Proves `InitCountsExact`. -/
public theorem initCountsExact : InitCountsExact := by
  sorry

/-- Proves `InitUsageCounted`. -/
public theorem initUsageCounted : InitUsageCounted := by
  sorry

/-- Proves `InitTablesCounted`. -/
public theorem initTablesCounted : InitTablesCounted := by
  sorry

/-- Proves `InitPendingSwept`. -/
public theorem initPendingSwept : InitPendingSwept := by
  sorry

/-- Proves `InitCursorSettled`. -/
public theorem initCursorSettled : InitCursorSettled := by
  sorry

/-- Proves `TakeWellFormed`. -/
public theorem takeWellFormed : TakeWellFormed := by
  sorry

/-- Proves `TakeRegionsDisjoint`. -/
public theorem takeRegionsDisjoint : TakeRegionsDisjoint := by
  sorry

/-- Proves `TakeOneHolder`. -/
public theorem takeOneHolder : TakeOneHolder := by
  sorry

/-- Proves `TakeFreeFramesZero`. -/
public theorem takeFreeFramesZero : TakeFreeFramesZero := by
  sorry

/-- Proves `TakeLeavesHeld`. -/
public theorem takeLeavesHeld : TakeLeavesHeld := by
  sorry

/-- Proves `TakeCommittedMapped`. -/
public theorem takeCommittedMapped : TakeCommittedMapped := by
  sorry

/-- Proves `TakeCountsExact`. -/
public theorem takeCountsExact : TakeCountsExact := by
  sorry

/-- Proves `TakeUsageCounted`. -/
public theorem takeUsageCounted : TakeUsageCounted := by
  sorry

/-- Proves `TakeTablesCounted`. -/
public theorem takeTablesCounted : TakeTablesCounted := by
  sorry

/-- Proves `TakePendingSwept`. -/
public theorem takePendingSwept : TakePendingSwept := by
  sorry

/-- Proves `TakeCursorSettled`. -/
public theorem takeCursorSettled : TakeCursorSettled := by
  sorry

/-- Proves `ReserveWellFormed`. -/
public theorem reserveWellFormed : ReserveWellFormed := by
  sorry

/-- Proves `ReserveRegionsDisjoint`. -/
public theorem reserveRegionsDisjoint : ReserveRegionsDisjoint := by
  sorry

/-- Proves `ReserveOneHolder`. -/
public theorem reserveOneHolder : ReserveOneHolder := by
  sorry

/-- Proves `ReserveFreeFramesZero`. -/
public theorem reserveFreeFramesZero : ReserveFreeFramesZero := by
  sorry

/-- Proves `ReserveLeavesHeld`. -/
public theorem reserveLeavesHeld : ReserveLeavesHeld := by
  sorry

/-- Proves `ReserveCommittedMapped`. -/
public theorem reserveCommittedMapped : ReserveCommittedMapped := by
  sorry

/-- Proves `ReserveCountsExact`. -/
public theorem reserveCountsExact : ReserveCountsExact := by
  sorry

/-- Proves `ReserveUsageCounted`. -/
public theorem reserveUsageCounted : ReserveUsageCounted := by
  sorry

/-- Proves `ReserveTablesCounted`. -/
public theorem reserveTablesCounted : ReserveTablesCounted := by
  sorry

/-- Proves `ReservePendingSwept`. -/
public theorem reservePendingSwept : ReservePendingSwept := by
  sorry

/-- Proves `ReserveCursorSettled`. -/
public theorem reserveCursorSettled : ReserveCursorSettled := by
  sorry

/-- Proves `CommitWellFormed`. -/
public theorem commitWellFormed : CommitWellFormed := by
  sorry

/-- Proves `CommitRegionsDisjoint`. -/
public theorem commitRegionsDisjoint : CommitRegionsDisjoint := by
  sorry

/-- Proves `CommitOneHolder`. -/
public theorem commitOneHolder : CommitOneHolder := by
  sorry

/-- Proves `CommitFreeFramesZero`. -/
public theorem commitFreeFramesZero : CommitFreeFramesZero := by
  sorry

/-- Proves `CommitLeavesHeld`. -/
public theorem commitLeavesHeld : CommitLeavesHeld := by
  sorry

/-- Proves `CommitCommittedMapped`. -/
public theorem commitCommittedMapped : CommitCommittedMapped := by
  sorry

/-- Proves `CommitCountsExact`. -/
public theorem commitCountsExact : CommitCountsExact := by
  sorry

/-- Proves `CommitUsageCounted`. -/
public theorem commitUsageCounted : CommitUsageCounted := by
  sorry

/-- Proves `CommitTablesCounted`. -/
public theorem commitTablesCounted : CommitTablesCounted := by
  sorry

/-- Proves `CommitPendingSwept`. -/
public theorem commitPendingSwept : CommitPendingSwept := by
  sorry

/-- Proves `CommitCursorSettled`. -/
public theorem commitCursorSettled : CommitCursorSettled := by
  sorry

/-- Proves `DecommitWellFormed`. -/
public theorem decommitWellFormed : DecommitWellFormed := by
  sorry

/-- Proves `DecommitRegionsDisjoint`. -/
public theorem decommitRegionsDisjoint : DecommitRegionsDisjoint := by
  sorry

/-- Proves `DecommitOneHolder`. -/
public theorem decommitOneHolder : DecommitOneHolder := by
  sorry

/-- Proves `DecommitFreeFramesZero`. -/
public theorem decommitFreeFramesZero : DecommitFreeFramesZero := by
  sorry

/-- Proves `DecommitLeavesHeld`. -/
public theorem decommitLeavesHeld : DecommitLeavesHeld := by
  sorry

/-- Proves `DecommitCommittedMapped`. -/
public theorem decommitCommittedMapped : DecommitCommittedMapped := by
  sorry

/-- Proves `DecommitCountsExact`. -/
public theorem decommitCountsExact : DecommitCountsExact := by
  sorry

/-- Proves `DecommitUsageCounted`. -/
public theorem decommitUsageCounted : DecommitUsageCounted := by
  sorry

/-- Proves `DecommitTablesCounted`. -/
public theorem decommitTablesCounted : DecommitTablesCounted := by
  sorry

/-- Proves `DecommitPendingSwept`. -/
public theorem decommitPendingSwept : DecommitPendingSwept := by
  sorry

/-- Proves `DecommitCursorSettled`. -/
public theorem decommitCursorSettled : DecommitCursorSettled := by
  sorry

/-- Proves `MprotectWellFormed`. -/
public theorem mprotectWellFormed : MprotectWellFormed := by
  sorry

/-- Proves `MprotectRegionsDisjoint`. -/
public theorem mprotectRegionsDisjoint : MprotectRegionsDisjoint := by
  sorry

/-- Proves `MprotectOneHolder`. -/
public theorem mprotectOneHolder : MprotectOneHolder := by
  sorry

/-- Proves `MprotectFreeFramesZero`. -/
public theorem mprotectFreeFramesZero : MprotectFreeFramesZero := by
  sorry

/-- Proves `MprotectLeavesHeld`. -/
public theorem mprotectLeavesHeld : MprotectLeavesHeld := by
  sorry

/-- Proves `MprotectCommittedMapped`. -/
public theorem mprotectCommittedMapped : MprotectCommittedMapped := by
  sorry

/-- Proves `MprotectCountsExact`. -/
public theorem mprotectCountsExact : MprotectCountsExact := by
  sorry

/-- Proves `MprotectUsageCounted`. -/
public theorem mprotectUsageCounted : MprotectUsageCounted := by
  sorry

/-- Proves `MprotectTablesCounted`. -/
public theorem mprotectTablesCounted : MprotectTablesCounted := by
  sorry

/-- Proves `MprotectPendingSwept`. -/
public theorem mprotectPendingSwept : MprotectPendingSwept := by
  sorry

/-- Proves `MprotectCursorSettled`. -/
public theorem mprotectCursorSettled : MprotectCursorSettled := by
  sorry

/-- Proves `ReleaseWellFormed`. -/
public theorem releaseWellFormed : ReleaseWellFormed := by
  sorry

/-- Proves `ReleaseRegionsDisjoint`. -/
public theorem releaseRegionsDisjoint : ReleaseRegionsDisjoint := by
  sorry

/-- Proves `ReleaseOneHolder`. -/
public theorem releaseOneHolder : ReleaseOneHolder := by
  sorry

/-- Proves `ReleaseFreeFramesZero`. -/
public theorem releaseFreeFramesZero : ReleaseFreeFramesZero := by
  sorry

/-- Proves `ReleaseLeavesHeld`. -/
public theorem releaseLeavesHeld : ReleaseLeavesHeld := by
  sorry

/-- Proves `ReleaseCommittedMapped`. -/
public theorem releaseCommittedMapped : ReleaseCommittedMapped := by
  sorry

/-- Proves `ReleaseCountsExact`. -/
public theorem releaseCountsExact : ReleaseCountsExact := by
  sorry

/-- Proves `ReleaseUsageCounted`. -/
public theorem releaseUsageCounted : ReleaseUsageCounted := by
  sorry

/-- Proves `ReleaseTablesCounted`. -/
public theorem releaseTablesCounted : ReleaseTablesCounted := by
  sorry

/-- Proves `ReleasePendingSwept`. -/
public theorem releasePendingSwept : ReleasePendingSwept := by
  sorry

/-- Proves `ReleaseCursorSettled`. -/
public theorem releaseCursorSettled : ReleaseCursorSettled := by
  sorry

/-- Proves `AcknowledgeWellFormed`. -/
public theorem acknowledgeWellFormed : AcknowledgeWellFormed := by
  sorry

/-- Proves `AcknowledgeRegionsDisjoint`. -/
public theorem acknowledgeRegionsDisjoint : AcknowledgeRegionsDisjoint := by
  sorry

/-- Proves `AcknowledgeOneHolder`. -/
public theorem acknowledgeOneHolder : AcknowledgeOneHolder := by
  sorry

/-- Proves `AcknowledgeFreeFramesZero`. -/
public theorem acknowledgeFreeFramesZero : AcknowledgeFreeFramesZero := by
  sorry

/-- Proves `AcknowledgeLeavesHeld`. -/
public theorem acknowledgeLeavesHeld : AcknowledgeLeavesHeld := by
  sorry

/-- Proves `AcknowledgeCommittedMapped`. -/
public theorem acknowledgeCommittedMapped : AcknowledgeCommittedMapped := by
  sorry

/-- Proves `AcknowledgeCountsExact`. -/
public theorem acknowledgeCountsExact : AcknowledgeCountsExact := by
  sorry

/-- Proves `AcknowledgeUsageCounted`. -/
public theorem acknowledgeUsageCounted : AcknowledgeUsageCounted := by
  sorry

/-- Proves `AcknowledgeTablesCounted`. -/
public theorem acknowledgeTablesCounted : AcknowledgeTablesCounted := by
  sorry

/-- Proves `AcknowledgePendingSwept`. -/
public theorem acknowledgePendingSwept : AcknowledgePendingSwept := by
  sorry

/-- Proves `AcknowledgeCursorSettled`. -/
public theorem acknowledgeCursorSettled : AcknowledgeCursorSettled := by
  sorry

/-- Proves `RevokeStepWellFormed`. -/
public theorem revokeStepWellFormed : RevokeStepWellFormed := by
  sorry

/-- Proves `RevokeStepRegionsDisjoint`. -/
public theorem revokeStepRegionsDisjoint : RevokeStepRegionsDisjoint := by
  sorry

/-- Proves `RevokeStepOneHolder`. -/
public theorem revokeStepOneHolder : RevokeStepOneHolder := by
  sorry

/-- Proves `RevokeStepFreeFramesZero`. -/
public theorem revokeStepFreeFramesZero : RevokeStepFreeFramesZero := by
  sorry

/-- Proves `RevokeStepLeavesHeld`. -/
public theorem revokeStepLeavesHeld : RevokeStepLeavesHeld := by
  sorry

/-- Proves `RevokeStepCommittedMapped`. -/
public theorem revokeStepCommittedMapped : RevokeStepCommittedMapped := by
  sorry

/-- Proves `RevokeStepCountsExact`. -/
public theorem revokeStepCountsExact : RevokeStepCountsExact := by
  sorry

/-- Proves `RevokeStepUsageCounted`. -/
public theorem revokeStepUsageCounted : RevokeStepUsageCounted := by
  sorry

/-- Proves `RevokeStepTablesCounted`. -/
public theorem revokeStepTablesCounted : RevokeStepTablesCounted := by
  sorry

/-- Proves `RevokeStepPendingSwept`. -/
public theorem revokeStepPendingSwept : RevokeStepPendingSwept := by
  sorry

/-- Proves `RevokeStepCursorSettled`. -/
public theorem revokeStepCursorSettled : RevokeStepCursorSettled := by
  sorry

/-- Proves `OtherWellFormed`. -/
public theorem otherWellFormed : OtherWellFormed := by
  sorry

/-- Proves `OtherRegionsDisjoint`. -/
public theorem otherRegionsDisjoint : OtherRegionsDisjoint := by
  sorry

/-- Proves `OtherOneHolder`. -/
public theorem otherOneHolder : OtherOneHolder := by
  sorry

/-- Proves `OtherFreeFramesZero`. -/
public theorem otherFreeFramesZero : OtherFreeFramesZero := by
  sorry

/-- Proves `OtherLeavesHeld`. -/
public theorem otherLeavesHeld : OtherLeavesHeld := by
  sorry

/-- Proves `OtherCommittedMapped`. -/
public theorem otherCommittedMapped : OtherCommittedMapped := by
  sorry

/-- Proves `OtherCountsExact`. -/
public theorem otherCountsExact : OtherCountsExact := by
  sorry

/-- Proves `OtherUsageCounted`. -/
public theorem otherUsageCounted : OtherUsageCounted := by
  sorry

/-- Proves `OtherTablesCounted`. -/
public theorem otherTablesCounted : OtherTablesCounted := by
  sorry

/-- Proves `OtherPendingSwept`. -/
public theorem otherPendingSwept : OtherPendingSwept := by
  sorry

/-- Proves `OtherCursorSettled`. -/
public theorem otherCursorSettled : OtherCursorSettled := by
  sorry

/-- Proves `ReachableHolds`. -/
public theorem reachableHolds : ReachableHolds := by
  sorry

end Krepi.Proofs.Vm.Invariants
