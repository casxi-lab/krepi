module

public import Krepi.SpecProperties.Creation.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Creation.InitLemmas
import Krepi.Proofs.Creation.StagingLemmas

/-!
# Creation: proofs of the invariants

One theorem for each registered statement of
`Krepi.SpecProperties.Creation.Invariants`, whose type is exactly that statement,
in the order of that module: the establishment of the eight invariants by the
states before the boot of the root; that each of the nine entries keeps each of
them, where they and the four of the layer of the first capabilities hold; and
that all of them hold of every reachable state.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Creation.Invariants

open Krepi.SpecProperties.Creation
open Krepi.Proofs.Creation.InitLemmas
open Krepi.Proofs.Creation.StagingLemmas

/-- Proves `InitWellFormed`. -/
public theorem initWellFormed : InitWellFormed :=
  fun _ h => (initial_holds h).1

/-- Proves `InitStagingOfLive`. -/
public theorem initStagingOfLive : InitStagingOfLive :=
  fun _ h => (initial_holds h).2.1

/-- Proves `InitGrantSlotsDistinct`. -/
public theorem initGrantSlotsDistinct : InitGrantSlotsDistinct :=
  fun _ h => (initial_holds h).2.2.1

/-- Proves `InitPlanWithin`. -/
public theorem initPlanWithin : InitPlanWithin :=
  fun _ h => (initial_holds h).2.2.2.1

/-- Proves `InitCursorSettled`. -/
public theorem initCursorSettled : InitCursorSettled :=
  fun _ h => (initial_holds h).2.2.2.2.1

/-- Proves `InitChildrenLinked`. -/
public theorem initChildrenLinked : InitChildrenLinked :=
  fun _ h => (initial_holds h).2.2.2.2.2.1

/-- Proves `InitThreadsPaired`. -/
public theorem initThreadsPaired : InitThreadsPaired :=
  fun _ h => (initial_holds h).2.2.2.2.2.2.1

/-- Proves `InitPoolsAgree`. -/
public theorem initPoolsAgree : InitPoolsAgree :=
  fun _ h => (initial_holds h).2.2.2.2.2.2.2

/-- Proves `CreateEndpointWellFormed`. -/
public theorem createEndpointWellFormed : CreateEndpointWellFormed := by
  sorry

/-- Proves `CreateEndpointStagingOfLive`. -/
public theorem createEndpointStagingOfLive : CreateEndpointStagingOfLive := by
  sorry

/-- Proves `CreateEndpointGrantSlotsDistinct`. -/
public theorem createEndpointGrantSlotsDistinct : CreateEndpointGrantSlotsDistinct := by
  sorry

/-- Proves `CreateEndpointPlanWithin`. -/
public theorem createEndpointPlanWithin : CreateEndpointPlanWithin := by
  sorry

/-- Proves `CreateEndpointCursorSettled`. -/
public theorem createEndpointCursorSettled : CreateEndpointCursorSettled := by
  sorry

/-- Proves `CreateEndpointChildrenLinked`. -/
public theorem createEndpointChildrenLinked : CreateEndpointChildrenLinked := by
  sorry

/-- Proves `CreateEndpointThreadsPaired`. -/
public theorem createEndpointThreadsPaired : CreateEndpointThreadsPaired := by
  sorry

/-- Proves `CreateEndpointPoolsAgree`. -/
public theorem createEndpointPoolsAgree : CreateEndpointPoolsAgree := by
  sorry

/-- Proves `CreateNotificationWellFormed`. -/
public theorem createNotificationWellFormed : CreateNotificationWellFormed := by
  sorry

/-- Proves `CreateNotificationStagingOfLive`. -/
public theorem createNotificationStagingOfLive : CreateNotificationStagingOfLive := by
  sorry

/-- Proves `CreateNotificationGrantSlotsDistinct`. -/
public theorem createNotificationGrantSlotsDistinct : CreateNotificationGrantSlotsDistinct := by
  sorry

/-- Proves `CreateNotificationPlanWithin`. -/
public theorem createNotificationPlanWithin : CreateNotificationPlanWithin := by
  sorry

/-- Proves `CreateNotificationCursorSettled`. -/
public theorem createNotificationCursorSettled : CreateNotificationCursorSettled := by
  sorry

/-- Proves `CreateNotificationChildrenLinked`. -/
public theorem createNotificationChildrenLinked : CreateNotificationChildrenLinked := by
  sorry

/-- Proves `CreateNotificationThreadsPaired`. -/
public theorem createNotificationThreadsPaired : CreateNotificationThreadsPaired := by
  sorry

/-- Proves `CreateNotificationPoolsAgree`. -/
public theorem createNotificationPoolsAgree : CreateNotificationPoolsAgree := by
  sorry

/-- Proves `SpawnBeginWellFormed`. -/
public theorem spawnBeginWellFormed : SpawnBeginWellFormed :=
  fun _ _ _ h e => (spawnBegin_holds h e).1

/-- Proves `SpawnBeginStagingOfLive`. -/
public theorem spawnBeginStagingOfLive : SpawnBeginStagingOfLive :=
  fun _ _ _ h e => (spawnBegin_holds h e).2.1

/-- Proves `SpawnBeginGrantSlotsDistinct`. -/
public theorem spawnBeginGrantSlotsDistinct : SpawnBeginGrantSlotsDistinct :=
  fun _ _ _ h e => (spawnBegin_holds h e).2.2.1

/-- Proves `SpawnBeginPlanWithin`. -/
public theorem spawnBeginPlanWithin : SpawnBeginPlanWithin :=
  fun _ _ _ h e => (spawnBegin_holds h e).2.2.2.1

/-- Proves `SpawnBeginCursorSettled`. -/
public theorem spawnBeginCursorSettled : SpawnBeginCursorSettled :=
  fun _ _ _ h e => (spawnBegin_holds h e).2.2.2.2.1

/-- Proves `SpawnBeginChildrenLinked`. -/
public theorem spawnBeginChildrenLinked : SpawnBeginChildrenLinked :=
  fun _ _ _ h e => (spawnBegin_holds h e).2.2.2.2.2.1

/-- Proves `SpawnBeginThreadsPaired`. -/
public theorem spawnBeginThreadsPaired : SpawnBeginThreadsPaired :=
  fun _ _ _ h e => (spawnBegin_holds h e).2.2.2.2.2.2.1

/-- Proves `SpawnBeginPoolsAgree`. -/
public theorem spawnBeginPoolsAgree : SpawnBeginPoolsAgree :=
  fun _ _ _ h e => (spawnBegin_holds h e).2.2.2.2.2.2.2

/-- Proves `SpawnSegmentWellFormed`. -/
public theorem spawnSegmentWellFormed : SpawnSegmentWellFormed :=
  fun _ _ _ h e => (spawnSegment_holds h e).1

/-- Proves `SpawnSegmentStagingOfLive`. -/
public theorem spawnSegmentStagingOfLive : SpawnSegmentStagingOfLive :=
  fun _ _ _ h e => (spawnSegment_holds h e).2.1

/-- Proves `SpawnSegmentGrantSlotsDistinct`. -/
public theorem spawnSegmentGrantSlotsDistinct : SpawnSegmentGrantSlotsDistinct :=
  fun _ _ _ h e => (spawnSegment_holds h e).2.2.1

/-- Proves `SpawnSegmentPlanWithin`. -/
public theorem spawnSegmentPlanWithin : SpawnSegmentPlanWithin :=
  fun _ _ _ h e => (spawnSegment_holds h e).2.2.2.1

/-- Proves `SpawnSegmentCursorSettled`. -/
public theorem spawnSegmentCursorSettled : SpawnSegmentCursorSettled :=
  fun _ _ _ h e => (spawnSegment_holds h e).2.2.2.2.1

/-- Proves `SpawnSegmentChildrenLinked`. -/
public theorem spawnSegmentChildrenLinked : SpawnSegmentChildrenLinked :=
  fun _ _ _ h e => (spawnSegment_holds h e).2.2.2.2.2.1

/-- Proves `SpawnSegmentThreadsPaired`. -/
public theorem spawnSegmentThreadsPaired : SpawnSegmentThreadsPaired :=
  fun _ _ _ h e => (spawnSegment_holds h e).2.2.2.2.2.2.1

/-- Proves `SpawnSegmentPoolsAgree`. -/
public theorem spawnSegmentPoolsAgree : SpawnSegmentPoolsAgree :=
  fun _ _ _ h e => (spawnSegment_holds h e).2.2.2.2.2.2.2

/-- Proves `SpawnGrantWellFormed`. -/
public theorem spawnGrantWellFormed : SpawnGrantWellFormed :=
  fun _ _ _ h e => (spawnGrant_holds h e).1

/-- Proves `SpawnGrantStagingOfLive`. -/
public theorem spawnGrantStagingOfLive : SpawnGrantStagingOfLive :=
  fun _ _ _ h e => (spawnGrant_holds h e).2.1

/-- Proves `SpawnGrantGrantSlotsDistinct`. -/
public theorem spawnGrantGrantSlotsDistinct : SpawnGrantGrantSlotsDistinct :=
  fun _ _ _ h e => (spawnGrant_holds h e).2.2.1

/-- Proves `SpawnGrantPlanWithin`. -/
public theorem spawnGrantPlanWithin : SpawnGrantPlanWithin :=
  fun _ _ _ h e => (spawnGrant_holds h e).2.2.2.1

/-- Proves `SpawnGrantCursorSettled`. -/
public theorem spawnGrantCursorSettled : SpawnGrantCursorSettled :=
  fun _ _ _ h e => (spawnGrant_holds h e).2.2.2.2.1

/-- Proves `SpawnGrantChildrenLinked`. -/
public theorem spawnGrantChildrenLinked : SpawnGrantChildrenLinked :=
  fun _ _ _ h e => (spawnGrant_holds h e).2.2.2.2.2.1

/-- Proves `SpawnGrantThreadsPaired`. -/
public theorem spawnGrantThreadsPaired : SpawnGrantThreadsPaired :=
  fun _ _ _ h e => (spawnGrant_holds h e).2.2.2.2.2.2.1

/-- Proves `SpawnGrantPoolsAgree`. -/
public theorem spawnGrantPoolsAgree : SpawnGrantPoolsAgree :=
  fun _ _ _ h e => (spawnGrant_holds h e).2.2.2.2.2.2.2

/-- Proves `SpawnCommitWellFormed`. -/
public theorem spawnCommitWellFormed : SpawnCommitWellFormed := by
  sorry

/-- Proves `SpawnCommitStagingOfLive`. -/
public theorem spawnCommitStagingOfLive : SpawnCommitStagingOfLive := by
  sorry

/-- Proves `SpawnCommitGrantSlotsDistinct`. -/
public theorem spawnCommitGrantSlotsDistinct : SpawnCommitGrantSlotsDistinct := by
  sorry

/-- Proves `SpawnCommitPlanWithin`. -/
public theorem spawnCommitPlanWithin : SpawnCommitPlanWithin := by
  sorry

/-- Proves `SpawnCommitCursorSettled`. -/
public theorem spawnCommitCursorSettled : SpawnCommitCursorSettled := by
  sorry

/-- Proves `SpawnCommitChildrenLinked`. -/
public theorem spawnCommitChildrenLinked : SpawnCommitChildrenLinked := by
  sorry

/-- Proves `SpawnCommitThreadsPaired`. -/
public theorem spawnCommitThreadsPaired : SpawnCommitThreadsPaired := by
  sorry

/-- Proves `SpawnCommitPoolsAgree`. -/
public theorem spawnCommitPoolsAgree : SpawnCommitPoolsAgree := by
  sorry

/-- Proves `SpawnAbortWellFormed`. -/
public theorem spawnAbortWellFormed : SpawnAbortWellFormed :=
  fun _ _ _ h e => (spawnAbort_holds h e).1

/-- Proves `SpawnAbortStagingOfLive`. -/
public theorem spawnAbortStagingOfLive : SpawnAbortStagingOfLive :=
  fun _ _ _ h e => (spawnAbort_holds h e).2.1

/-- Proves `SpawnAbortGrantSlotsDistinct`. -/
public theorem spawnAbortGrantSlotsDistinct : SpawnAbortGrantSlotsDistinct :=
  fun _ _ _ h e => (spawnAbort_holds h e).2.2.1

/-- Proves `SpawnAbortPlanWithin`. -/
public theorem spawnAbortPlanWithin : SpawnAbortPlanWithin :=
  fun _ _ _ h e => (spawnAbort_holds h e).2.2.2.1

/-- Proves `SpawnAbortCursorSettled`. -/
public theorem spawnAbortCursorSettled : SpawnAbortCursorSettled :=
  fun _ _ _ h e => (spawnAbort_holds h e).2.2.2.2.1

/-- Proves `SpawnAbortChildrenLinked`. -/
public theorem spawnAbortChildrenLinked : SpawnAbortChildrenLinked :=
  fun _ _ _ h e => (spawnAbort_holds h e).2.2.2.2.2.1

/-- Proves `SpawnAbortThreadsPaired`. -/
public theorem spawnAbortThreadsPaired : SpawnAbortThreadsPaired :=
  fun _ _ _ h e => (spawnAbort_holds h e).2.2.2.2.2.2.1

/-- Proves `SpawnAbortPoolsAgree`. -/
public theorem spawnAbortPoolsAgree : SpawnAbortPoolsAgree :=
  fun _ _ _ h e => (spawnAbort_holds h e).2.2.2.2.2.2.2

/-- Proves `AcknowledgeWellFormed`. -/
public theorem acknowledgeWellFormed : AcknowledgeWellFormed :=
  fun _ _ _ h e => (acknowledge_holds h e).1

/-- Proves `AcknowledgeStagingOfLive`. -/
public theorem acknowledgeStagingOfLive : AcknowledgeStagingOfLive :=
  fun _ _ _ h e => (acknowledge_holds h e).2.1

/-- Proves `AcknowledgeGrantSlotsDistinct`. -/
public theorem acknowledgeGrantSlotsDistinct : AcknowledgeGrantSlotsDistinct :=
  fun _ _ _ h e => (acknowledge_holds h e).2.2.1

/-- Proves `AcknowledgePlanWithin`. -/
public theorem acknowledgePlanWithin : AcknowledgePlanWithin :=
  fun _ _ _ h e => (acknowledge_holds h e).2.2.2.1

/-- Proves `AcknowledgeCursorSettled`. -/
public theorem acknowledgeCursorSettled : AcknowledgeCursorSettled :=
  fun _ _ _ h e => (acknowledge_holds h e).2.2.2.2.1

/-- Proves `AcknowledgeChildrenLinked`. -/
public theorem acknowledgeChildrenLinked : AcknowledgeChildrenLinked :=
  fun _ _ _ h e => (acknowledge_holds h e).2.2.2.2.2.1

/-- Proves `AcknowledgeThreadsPaired`. -/
public theorem acknowledgeThreadsPaired : AcknowledgeThreadsPaired :=
  fun _ _ _ h e => (acknowledge_holds h e).2.2.2.2.2.2.1

/-- Proves `AcknowledgePoolsAgree`. -/
public theorem acknowledgePoolsAgree : AcknowledgePoolsAgree :=
  fun _ _ _ h e => (acknowledge_holds h e).2.2.2.2.2.2.2

/-- Proves `BootRootWellFormed`. -/
public theorem bootRootWellFormed : BootRootWellFormed := by
  sorry

/-- Proves `BootRootStagingOfLive`. -/
public theorem bootRootStagingOfLive : BootRootStagingOfLive := by
  sorry

/-- Proves `BootRootGrantSlotsDistinct`. -/
public theorem bootRootGrantSlotsDistinct : BootRootGrantSlotsDistinct := by
  sorry

/-- Proves `BootRootPlanWithin`. -/
public theorem bootRootPlanWithin : BootRootPlanWithin := by
  sorry

/-- Proves `BootRootCursorSettled`. -/
public theorem bootRootCursorSettled : BootRootCursorSettled := by
  sorry

/-- Proves `BootRootChildrenLinked`. -/
public theorem bootRootChildrenLinked : BootRootChildrenLinked := by
  sorry

/-- Proves `BootRootThreadsPaired`. -/
public theorem bootRootThreadsPaired : BootRootThreadsPaired := by
  sorry

/-- Proves `BootRootPoolsAgree`. -/
public theorem bootRootPoolsAgree : BootRootPoolsAgree := by
  sorry

/-- Proves `ReachableHolds`. -/
public theorem reachableHolds : ReachableHolds := by
  sorry

end Krepi.Proofs.Creation.Invariants
