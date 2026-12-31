module

public import Krepi.SpecProperties.Lifecycle.Invariants
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: proofs of the invariants

One theorem for each registered statement of
`Krepi.SpecProperties.Lifecycle.Invariants`, whose type is exactly that
statement, in the order of that module: the establishment of the twelve
invariants, and of the premise on the IPC and waits components, by the boot
of the root; that each of the eight entries that write the state keeps each
of the twelve; that the steps of the other components keep eleven of them;
and that all of them hold of every reachable state.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Lifecycle.Invariants

open Krepi.SpecProperties.Lifecycle

/-- Proves `BootWellFormed`. -/
public theorem bootWellFormed : BootWellFormed := by
  sorry

/-- Proves `BootReasonMatches`. -/
public theorem bootReasonMatches : BootReasonMatches := by
  sorry

/-- Proves `BootWatchesDistinct`. -/
public theorem bootWatchesDistinct : BootWatchesDistinct := by
  sorry

/-- Proves `BootChildrenLinked`. -/
public theorem bootChildrenLinked : BootChildrenLinked := by
  sorry

/-- Proves `BootOwnersAcyclic`. -/
public theorem bootOwnersAcyclic : BootOwnersAcyclic := by
  sorry

/-- Proves `BootThreadsRemoved`. -/
public theorem bootThreadsRemoved : BootThreadsRemoved := by
  sorry

/-- Proves `BootSwept`. -/
public theorem bootSwept : BootSwept := by
  sorry

/-- Proves `BootRootAlive`. -/
public theorem bootRootAlive : BootRootAlive := by
  sorry

/-- Proves `BootSpacesMatch`. -/
public theorem bootSpacesMatch : BootSpacesMatch := by
  sorry

/-- Proves `BootPlansSettled`. -/
public theorem bootPlansSettled : BootPlansSettled := by
  sorry

/-- Proves `BootThreadsPaired`. -/
public theorem bootThreadsPaired : BootThreadsPaired := by
  sorry

/-- Proves `BootLayersHold`. -/
public theorem bootLayersHold : BootLayersHold := by
  sorry

/-- Proves `BootPartsHold`. -/
public theorem bootPartsHold : BootPartsHold := by
  sorry

/-- Proves `InitWellFormed`. -/
public theorem initWellFormed : InitWellFormed := by
  sorry

/-- Proves `InitReasonMatches`. -/
public theorem initReasonMatches : InitReasonMatches := by
  sorry

/-- Proves `InitWatchesDistinct`. -/
public theorem initWatchesDistinct : InitWatchesDistinct := by
  sorry

/-- Proves `InitChildrenLinked`. -/
public theorem initChildrenLinked : InitChildrenLinked := by
  sorry

/-- Proves `InitOwnersAcyclic`. -/
public theorem initOwnersAcyclic : InitOwnersAcyclic := by
  sorry

/-- Proves `InitThreadsRemoved`. -/
public theorem initThreadsRemoved : InitThreadsRemoved := by
  sorry

/-- Proves `InitSwept`. -/
public theorem initSwept : InitSwept := by
  sorry

/-- Proves `InitRootAlive`. -/
public theorem initRootAlive : InitRootAlive := by
  sorry

/-- Proves `InitSpacesMatch`. -/
public theorem initSpacesMatch : InitSpacesMatch := by
  sorry

/-- Proves `InitPlansSettled`. -/
public theorem initPlansSettled : InitPlansSettled := by
  sorry

/-- Proves `InitThreadsPaired`. -/
public theorem initThreadsPaired : InitThreadsPaired := by
  sorry

/-- Proves `InitLayersHold`. -/
public theorem initLayersHold : InitLayersHold := by
  sorry

/-- Proves `ExitWellFormed`. -/
public theorem exitWellFormed : ExitWellFormed := by
  sorry

/-- Proves `ExitReasonMatches`. -/
public theorem exitReasonMatches : ExitReasonMatches := by
  sorry

/-- Proves `ExitWatchesDistinct`. -/
public theorem exitWatchesDistinct : ExitWatchesDistinct := by
  sorry

/-- Proves `ExitChildrenLinked`. -/
public theorem exitChildrenLinked : ExitChildrenLinked := by
  sorry

/-- Proves `ExitOwnersAcyclic`. -/
public theorem exitOwnersAcyclic : ExitOwnersAcyclic := by
  sorry

/-- Proves `ExitThreadsRemoved`. -/
public theorem exitThreadsRemoved : ExitThreadsRemoved := by
  sorry

/-- Proves `ExitSwept`. -/
public theorem exitSwept : ExitSwept := by
  sorry

/-- Proves `ExitRootAlive`. -/
public theorem exitRootAlive : ExitRootAlive := by
  sorry

/-- Proves `ExitSpacesMatch`. -/
public theorem exitSpacesMatch : ExitSpacesMatch := by
  sorry

/-- Proves `ExitPlansSettled`. -/
public theorem exitPlansSettled : ExitPlansSettled := by
  sorry

/-- Proves `ExitThreadsPaired`. -/
public theorem exitThreadsPaired : ExitThreadsPaired := by
  sorry

/-- Proves `ExitLayersHold`. -/
public theorem exitLayersHold : ExitLayersHold := by
  sorry

/-- Proves `FaultWellFormed`. -/
public theorem faultWellFormed : FaultWellFormed := by
  sorry

/-- Proves `FaultReasonMatches`. -/
public theorem faultReasonMatches : FaultReasonMatches := by
  sorry

/-- Proves `FaultWatchesDistinct`. -/
public theorem faultWatchesDistinct : FaultWatchesDistinct := by
  sorry

/-- Proves `FaultChildrenLinked`. -/
public theorem faultChildrenLinked : FaultChildrenLinked := by
  sorry

/-- Proves `FaultOwnersAcyclic`. -/
public theorem faultOwnersAcyclic : FaultOwnersAcyclic := by
  sorry

/-- Proves `FaultThreadsRemoved`. -/
public theorem faultThreadsRemoved : FaultThreadsRemoved := by
  sorry

/-- Proves `FaultSwept`. -/
public theorem faultSwept : FaultSwept := by
  sorry

/-- Proves `FaultRootAlive`. -/
public theorem faultRootAlive : FaultRootAlive := by
  sorry

/-- Proves `FaultSpacesMatch`. -/
public theorem faultSpacesMatch : FaultSpacesMatch := by
  sorry

/-- Proves `FaultPlansSettled`. -/
public theorem faultPlansSettled : FaultPlansSettled := by
  sorry

/-- Proves `FaultThreadsPaired`. -/
public theorem faultThreadsPaired : FaultThreadsPaired := by
  sorry

/-- Proves `FaultLayersHold`. -/
public theorem faultLayersHold : FaultLayersHold := by
  sorry

/-- Proves `KillWellFormed`. -/
public theorem killWellFormed : KillWellFormed := by
  sorry

/-- Proves `KillReasonMatches`. -/
public theorem killReasonMatches : KillReasonMatches := by
  sorry

/-- Proves `KillWatchesDistinct`. -/
public theorem killWatchesDistinct : KillWatchesDistinct := by
  sorry

/-- Proves `KillChildrenLinked`. -/
public theorem killChildrenLinked : KillChildrenLinked := by
  sorry

/-- Proves `KillOwnersAcyclic`. -/
public theorem killOwnersAcyclic : KillOwnersAcyclic := by
  sorry

/-- Proves `KillThreadsRemoved`. -/
public theorem killThreadsRemoved : KillThreadsRemoved := by
  sorry

/-- Proves `KillSwept`. -/
public theorem killSwept : KillSwept := by
  sorry

/-- Proves `KillRootAlive`. -/
public theorem killRootAlive : KillRootAlive := by
  sorry

/-- Proves `KillSpacesMatch`. -/
public theorem killSpacesMatch : KillSpacesMatch := by
  sorry

/-- Proves `KillPlansSettled`. -/
public theorem killPlansSettled : KillPlansSettled := by
  sorry

/-- Proves `KillThreadsPaired`. -/
public theorem killThreadsPaired : KillThreadsPaired := by
  sorry

/-- Proves `KillLayersHold`. -/
public theorem killLayersHold : KillLayersHold := by
  sorry

/-- Proves `DestroyStepWellFormed`. -/
public theorem destroyStepWellFormed : DestroyStepWellFormed := by
  sorry

/-- Proves `DestroyStepReasonMatches`. -/
public theorem destroyStepReasonMatches : DestroyStepReasonMatches := by
  sorry

/-- Proves `DestroyStepWatchesDistinct`. -/
public theorem destroyStepWatchesDistinct : DestroyStepWatchesDistinct := by
  sorry

/-- Proves `DestroyStepChildrenLinked`. -/
public theorem destroyStepChildrenLinked : DestroyStepChildrenLinked := by
  sorry

/-- Proves `DestroyStepOwnersAcyclic`. -/
public theorem destroyStepOwnersAcyclic : DestroyStepOwnersAcyclic := by
  sorry

/-- Proves `DestroyStepThreadsRemoved`. -/
public theorem destroyStepThreadsRemoved : DestroyStepThreadsRemoved := by
  sorry

/-- Proves `DestroyStepSwept`. -/
public theorem destroyStepSwept : DestroyStepSwept := by
  sorry

/-- Proves `DestroyStepRootAlive`. -/
public theorem destroyStepRootAlive : DestroyStepRootAlive := by
  sorry

/-- Proves `DestroyStepSpacesMatch`. -/
public theorem destroyStepSpacesMatch : DestroyStepSpacesMatch := by
  sorry

/-- Proves `DestroyStepPlansSettled`. -/
public theorem destroyStepPlansSettled : DestroyStepPlansSettled := by
  sorry

/-- Proves `DestroyStepThreadsPaired`. -/
public theorem destroyStepThreadsPaired : DestroyStepThreadsPaired := by
  sorry

/-- Proves `DestroyStepLayersHold`. -/
public theorem destroyStepLayersHold : DestroyStepLayersHold := by
  sorry

/-- Proves `AcknowledgeWellFormed`. -/
public theorem acknowledgeWellFormed : AcknowledgeWellFormed := by
  sorry

/-- Proves `AcknowledgeReasonMatches`. -/
public theorem acknowledgeReasonMatches : AcknowledgeReasonMatches := by
  sorry

/-- Proves `AcknowledgeWatchesDistinct`. -/
public theorem acknowledgeWatchesDistinct : AcknowledgeWatchesDistinct := by
  sorry

/-- Proves `AcknowledgeChildrenLinked`. -/
public theorem acknowledgeChildrenLinked : AcknowledgeChildrenLinked := by
  sorry

/-- Proves `AcknowledgeOwnersAcyclic`. -/
public theorem acknowledgeOwnersAcyclic : AcknowledgeOwnersAcyclic := by
  sorry

/-- Proves `AcknowledgeThreadsRemoved`. -/
public theorem acknowledgeThreadsRemoved : AcknowledgeThreadsRemoved := by
  sorry

/-- Proves `AcknowledgeSwept`. -/
public theorem acknowledgeSwept : AcknowledgeSwept := by
  sorry

/-- Proves `AcknowledgeRootAlive`. -/
public theorem acknowledgeRootAlive : AcknowledgeRootAlive := by
  sorry

/-- Proves `AcknowledgeSpacesMatch`. -/
public theorem acknowledgeSpacesMatch : AcknowledgeSpacesMatch := by
  sorry

/-- Proves `AcknowledgePlansSettled`. -/
public theorem acknowledgePlansSettled : AcknowledgePlansSettled := by
  sorry

/-- Proves `AcknowledgeThreadsPaired`. -/
public theorem acknowledgeThreadsPaired : AcknowledgeThreadsPaired := by
  sorry

/-- Proves `AcknowledgeLayersHold`. -/
public theorem acknowledgeLayersHold : AcknowledgeLayersHold := by
  sorry

/-- Proves `ReapWellFormed`. -/
public theorem reapWellFormed : ReapWellFormed := by
  sorry

/-- Proves `ReapReasonMatches`. -/
public theorem reapReasonMatches : ReapReasonMatches := by
  sorry

/-- Proves `ReapWatchesDistinct`. -/
public theorem reapWatchesDistinct : ReapWatchesDistinct := by
  sorry

/-- Proves `ReapChildrenLinked`. -/
public theorem reapChildrenLinked : ReapChildrenLinked := by
  sorry

/-- Proves `ReapOwnersAcyclic`. -/
public theorem reapOwnersAcyclic : ReapOwnersAcyclic := by
  sorry

/-- Proves `ReapThreadsRemoved`. -/
public theorem reapThreadsRemoved : ReapThreadsRemoved := by
  sorry

/-- Proves `ReapSwept`. -/
public theorem reapSwept : ReapSwept := by
  sorry

/-- Proves `ReapRootAlive`. -/
public theorem reapRootAlive : ReapRootAlive := by
  sorry

/-- Proves `ReapSpacesMatch`. -/
public theorem reapSpacesMatch : ReapSpacesMatch := by
  sorry

/-- Proves `ReapPlansSettled`. -/
public theorem reapPlansSettled : ReapPlansSettled := by
  sorry

/-- Proves `ReapThreadsPaired`. -/
public theorem reapThreadsPaired : ReapThreadsPaired := by
  sorry

/-- Proves `ReapLayersHold`. -/
public theorem reapLayersHold : ReapLayersHold := by
  sorry

/-- Proves `WatchWellFormed`. -/
public theorem watchWellFormed : WatchWellFormed := by
  sorry

/-- Proves `WatchReasonMatches`. -/
public theorem watchReasonMatches : WatchReasonMatches := by
  sorry

/-- Proves `WatchWatchesDistinct`. -/
public theorem watchWatchesDistinct : WatchWatchesDistinct := by
  sorry

/-- Proves `WatchChildrenLinked`. -/
public theorem watchChildrenLinked : WatchChildrenLinked := by
  sorry

/-- Proves `WatchOwnersAcyclic`. -/
public theorem watchOwnersAcyclic : WatchOwnersAcyclic := by
  sorry

/-- Proves `WatchThreadsRemoved`. -/
public theorem watchThreadsRemoved : WatchThreadsRemoved := by
  sorry

/-- Proves `WatchSwept`. -/
public theorem watchSwept : WatchSwept := by
  sorry

/-- Proves `WatchRootAlive`. -/
public theorem watchRootAlive : WatchRootAlive := by
  sorry

/-- Proves `WatchSpacesMatch`. -/
public theorem watchSpacesMatch : WatchSpacesMatch := by
  sorry

/-- Proves `WatchPlansSettled`. -/
public theorem watchPlansSettled : WatchPlansSettled := by
  sorry

/-- Proves `WatchThreadsPaired`. -/
public theorem watchThreadsPaired : WatchThreadsPaired := by
  sorry

/-- Proves `WatchLayersHold`. -/
public theorem watchLayersHold : WatchLayersHold := by
  sorry

/-- Proves `OtherWellFormed`. -/
public theorem otherWellFormed : OtherWellFormed := by
  sorry

/-- Proves `OtherReasonMatches`. -/
public theorem otherReasonMatches : OtherReasonMatches := by
  sorry

/-- Proves `OtherWatchesDistinct`. -/
public theorem otherWatchesDistinct : OtherWatchesDistinct := by
  sorry

/-- Proves `OtherChildrenLinked`. -/
public theorem otherChildrenLinked : OtherChildrenLinked := by
  sorry

/-- Proves `OtherOwnersAcyclic`. -/
public theorem otherOwnersAcyclic : OtherOwnersAcyclic := by
  sorry

/-- Proves `OtherThreadsRemoved`. -/
public theorem otherThreadsRemoved : OtherThreadsRemoved := by
  sorry

/-- Proves `OtherSwept`. -/
public theorem otherSwept : OtherSwept := by
  sorry

/-- Proves `OtherRootAlive`. -/
public theorem otherRootAlive : OtherRootAlive := by
  sorry

/-- Proves `OtherSpacesMatch`. -/
public theorem otherSpacesMatch : OtherSpacesMatch := by
  sorry

/-- Proves `OtherPlansSettled`. -/
public theorem otherPlansSettled : OtherPlansSettled := by
  sorry

/-- Proves `OtherThreadsPaired`. -/
public theorem otherThreadsPaired : OtherThreadsPaired := by
  sorry

/-- Proves `ReachableHolds`. -/
public theorem reachableHolds : ReachableHolds := by
  sorry

end Krepi.Proofs.Lifecycle.Invariants
