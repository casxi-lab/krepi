module

public import Krepi.SpecProperties.Lifecycle.Invariants
import Krepi.Proofs.Lifecycle.BootLemmas
import Krepi.Proofs.Lifecycle.BootPartsLemmas
import Krepi.Proofs.Lifecycle.DestroyLemmas
import Krepi.Proofs.Lifecycle.InitLemmas
import Krepi.Proofs.Lifecycle.LeaveLemmas
import Krepi.Proofs.Lifecycle.OtherLemmas
import Krepi.Proofs.Lifecycle.ReachableLemmas
import Krepi.Proofs.Lifecycle.ReleaseLemmas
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

Every theorem here is proved, from the `*_holds` lemma of each entry. Those of
`init`, `acknowledge` and `reap` give the twelve at once; those of `exit`,
`fault`, `kill`, `destroy_step` and `watch` give nine of them, and all twelve
from a state that satisfies `State.PartsHold`. `BootLemmas` and
`BootPartsLemmas` are for the boot, `OtherLemmas` for the steps of the other
components and `ReachableLemmas` for the reachable states. No proof module
imports this one; lemmas that several proof modules share are in modules of
their own that hold no registered theorem. Mathlib is imported so that the
gate counts the heartbeats of each theorem. No feature document covers the
component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Lifecycle.Invariants

open Krepi.SpecProperties.Lifecycle

/-- Proves `BootWellFormed`. -/
public theorem bootWellFormed : BootWellFormed := fun _ h =>
  (BootLemmas.boot_holds h).1

/-- Proves `BootReasonMatches`. -/
public theorem bootReasonMatches : BootReasonMatches := fun _ h =>
  (BootLemmas.boot_holds h).2.1

/-- Proves `BootWatchesDistinct`. -/
public theorem bootWatchesDistinct : BootWatchesDistinct := fun _ h =>
  (BootLemmas.boot_holds h).2.2.1

/-- Proves `BootChildrenLinked`. -/
public theorem bootChildrenLinked : BootChildrenLinked := fun _ h =>
  (BootLemmas.boot_holds h).2.2.2.1

/-- Proves `BootOwnersAcyclic`. -/
public theorem bootOwnersAcyclic : BootOwnersAcyclic := fun _ h =>
  (BootLemmas.boot_holds h).2.2.2.2.1

/-- Proves `BootThreadsRemoved`. -/
public theorem bootThreadsRemoved : BootThreadsRemoved := fun _ h =>
  (BootLemmas.boot_holds h).2.2.2.2.2.1

/-- Proves `BootSwept`. -/
public theorem bootSwept : BootSwept := fun _ h =>
  (BootLemmas.boot_holds h).2.2.2.2.2.2.1

/-- Proves `BootRootAlive`. -/
public theorem bootRootAlive : BootRootAlive := fun _ h =>
  (BootLemmas.boot_holds h).2.2.2.2.2.2.2.1

/-- Proves `BootSpacesMatch`. -/
public theorem bootSpacesMatch : BootSpacesMatch := fun _ h =>
  (BootLemmas.boot_holds h).2.2.2.2.2.2.2.2.1

/-- Proves `BootPlansSettled`. -/
public theorem bootPlansSettled : BootPlansSettled := fun _ h =>
  (BootLemmas.boot_holds h).2.2.2.2.2.2.2.2.2.1

/-- Proves `BootThreadsPaired`. -/
public theorem bootThreadsPaired : BootThreadsPaired := fun _ h =>
  (BootLemmas.boot_holds h).2.2.2.2.2.2.2.2.2.2.1

/-- Proves `BootLayersHold`. -/
public theorem bootLayersHold : BootLayersHold := fun _ h =>
  (BootLemmas.boot_holds h).2.2.2.2.2.2.2.2.2.2.2

/-- Proves `BootPartsHold`. -/
public theorem bootPartsHold : BootPartsHold := fun _ h =>
  BootPartsLemmas.boot_partsHold h

/-- Proves `InitWellFormed`. -/
public theorem initWellFormed : InitWellFormed := fun _ _ hs h =>
  (InitLemmas.init_holds hs h).1

/-- Proves `InitReasonMatches`. -/
public theorem initReasonMatches : InitReasonMatches := fun _ _ hs h =>
  (InitLemmas.init_holds hs h).2.1

/-- Proves `InitWatchesDistinct`. -/
public theorem initWatchesDistinct : InitWatchesDistinct := fun _ _ hs h =>
  (InitLemmas.init_holds hs h).2.2.1

/-- Proves `InitChildrenLinked`. -/
public theorem initChildrenLinked : InitChildrenLinked := fun _ _ hs h =>
  (InitLemmas.init_holds hs h).2.2.2.1

/-- Proves `InitOwnersAcyclic`. -/
public theorem initOwnersAcyclic : InitOwnersAcyclic := fun _ _ hs h =>
  (InitLemmas.init_holds hs h).2.2.2.2.1

/-- Proves `InitThreadsRemoved`. -/
public theorem initThreadsRemoved : InitThreadsRemoved := fun _ _ hs h =>
  (InitLemmas.init_holds hs h).2.2.2.2.2.1

/-- Proves `InitSwept`. -/
public theorem initSwept : InitSwept := fun _ _ hs h =>
  (InitLemmas.init_holds hs h).2.2.2.2.2.2.1

/-- Proves `InitRootAlive`. -/
public theorem initRootAlive : InitRootAlive := fun _ _ hs h =>
  (InitLemmas.init_holds hs h).2.2.2.2.2.2.2.1

/-- Proves `InitSpacesMatch`. -/
public theorem initSpacesMatch : InitSpacesMatch := fun _ _ hs h =>
  (InitLemmas.init_holds hs h).2.2.2.2.2.2.2.2.1

/-- Proves `InitPlansSettled`. -/
public theorem initPlansSettled : InitPlansSettled := fun _ _ hs h =>
  (InitLemmas.init_holds hs h).2.2.2.2.2.2.2.2.2.1

/-- Proves `InitThreadsPaired`. -/
public theorem initThreadsPaired : InitThreadsPaired := fun _ _ hs h =>
  (InitLemmas.init_holds hs h).2.2.2.2.2.2.2.2.2.2.1

/-- Proves `InitLayersHold`. -/
public theorem initLayersHold : InitLayersHold := fun _ _ hs h =>
  (InitLemmas.init_holds hs h).2.2.2.2.2.2.2.2.2.2.2

/-- Proves `ExitWellFormed`. -/
public theorem exitWellFormed : ExitWellFormed := fun _ _ hs hp h =>
  ((LeaveLemmas.self_holds hs (.inl h)).2 hp).1

/-- Proves `ExitReasonMatches`. -/
public theorem exitReasonMatches : ExitReasonMatches := fun _ _ hs h =>
  (LeaveLemmas.self_holds hs (.inl h)).1.1

/-- Proves `ExitWatchesDistinct`. -/
public theorem exitWatchesDistinct : ExitWatchesDistinct := fun _ _ hs h =>
  (LeaveLemmas.self_holds hs (.inl h)).1.2.1

/-- Proves `ExitChildrenLinked`. -/
public theorem exitChildrenLinked : ExitChildrenLinked := fun _ _ hs h =>
  (LeaveLemmas.self_holds hs (.inl h)).1.2.2.1

/-- Proves `ExitOwnersAcyclic`. -/
public theorem exitOwnersAcyclic : ExitOwnersAcyclic := fun _ _ hs h =>
  (LeaveLemmas.self_holds hs (.inl h)).1.2.2.2.1

/-- Proves `ExitThreadsRemoved`. -/
public theorem exitThreadsRemoved : ExitThreadsRemoved := fun _ _ hs hp h =>
  ((LeaveLemmas.self_holds hs (.inl h)).2 hp).2.2.2.2.2.1

/-- Proves `ExitSwept`. -/
public theorem exitSwept : ExitSwept := fun _ _ hs hp h =>
  ((LeaveLemmas.self_holds hs (.inl h)).2 hp).2.2.2.2.2.2.1

/-- Proves `ExitRootAlive`. -/
public theorem exitRootAlive : ExitRootAlive := fun _ _ hs h =>
  (LeaveLemmas.self_holds hs (.inl h)).1.2.2.2.2.1

/-- Proves `ExitSpacesMatch`. -/
public theorem exitSpacesMatch : ExitSpacesMatch := fun _ _ hs h =>
  (LeaveLemmas.self_holds hs (.inl h)).1.2.2.2.2.2.1

/-- Proves `ExitPlansSettled`. -/
public theorem exitPlansSettled : ExitPlansSettled := fun _ _ hs h =>
  (LeaveLemmas.self_holds hs (.inl h)).1.2.2.2.2.2.2.1

/-- Proves `ExitThreadsPaired`. -/
public theorem exitThreadsPaired : ExitThreadsPaired := fun _ _ hs h =>
  (LeaveLemmas.self_holds hs (.inl h)).1.2.2.2.2.2.2.2.1

/-- Proves `ExitLayersHold`. -/
public theorem exitLayersHold : ExitLayersHold := fun _ _ hs h =>
  (LeaveLemmas.self_holds hs (.inl h)).1.2.2.2.2.2.2.2.2

/-- Proves `FaultWellFormed`. -/
public theorem faultWellFormed : FaultWellFormed := fun _ _ hs hp h =>
  ((LeaveLemmas.self_holds hs (.inr h)).2 hp).1

/-- Proves `FaultReasonMatches`. -/
public theorem faultReasonMatches : FaultReasonMatches := fun _ _ hs h =>
  (LeaveLemmas.self_holds hs (.inr h)).1.1

/-- Proves `FaultWatchesDistinct`. -/
public theorem faultWatchesDistinct : FaultWatchesDistinct := fun _ _ hs h =>
  (LeaveLemmas.self_holds hs (.inr h)).1.2.1

/-- Proves `FaultChildrenLinked`. -/
public theorem faultChildrenLinked : FaultChildrenLinked := fun _ _ hs h =>
  (LeaveLemmas.self_holds hs (.inr h)).1.2.2.1

/-- Proves `FaultOwnersAcyclic`. -/
public theorem faultOwnersAcyclic : FaultOwnersAcyclic := fun _ _ hs h =>
  (LeaveLemmas.self_holds hs (.inr h)).1.2.2.2.1

/-- Proves `FaultThreadsRemoved`. -/
public theorem faultThreadsRemoved : FaultThreadsRemoved := fun _ _ hs hp h =>
  ((LeaveLemmas.self_holds hs (.inr h)).2 hp).2.2.2.2.2.1

/-- Proves `FaultSwept`. -/
public theorem faultSwept : FaultSwept := fun _ _ hs hp h =>
  ((LeaveLemmas.self_holds hs (.inr h)).2 hp).2.2.2.2.2.2.1

/-- Proves `FaultRootAlive`. -/
public theorem faultRootAlive : FaultRootAlive := fun _ _ hs h =>
  (LeaveLemmas.self_holds hs (.inr h)).1.2.2.2.2.1

/-- Proves `FaultSpacesMatch`. -/
public theorem faultSpacesMatch : FaultSpacesMatch := fun _ _ hs h =>
  (LeaveLemmas.self_holds hs (.inr h)).1.2.2.2.2.2.1

/-- Proves `FaultPlansSettled`. -/
public theorem faultPlansSettled : FaultPlansSettled := fun _ _ hs h =>
  (LeaveLemmas.self_holds hs (.inr h)).1.2.2.2.2.2.2.1

/-- Proves `FaultThreadsPaired`. -/
public theorem faultThreadsPaired : FaultThreadsPaired := fun _ _ hs h =>
  (LeaveLemmas.self_holds hs (.inr h)).1.2.2.2.2.2.2.2.1

/-- Proves `FaultLayersHold`. -/
public theorem faultLayersHold : FaultLayersHold := fun _ _ hs h =>
  (LeaveLemmas.self_holds hs (.inr h)).1.2.2.2.2.2.2.2.2

/-- Proves `KillWellFormed`. -/
public theorem killWellFormed : KillWellFormed := fun _ _ hs hp h =>
  ((DestroyLemmas.kill_holds hs h).2 hp).1

/-- Proves `KillReasonMatches`. -/
public theorem killReasonMatches : KillReasonMatches := fun _ _ hs h =>
  (DestroyLemmas.kill_holds hs h).1.1

/-- Proves `KillWatchesDistinct`. -/
public theorem killWatchesDistinct : KillWatchesDistinct := fun _ _ hs h =>
  (DestroyLemmas.kill_holds hs h).1.2.1

/-- Proves `KillChildrenLinked`. -/
public theorem killChildrenLinked : KillChildrenLinked := fun _ _ hs h =>
  (DestroyLemmas.kill_holds hs h).1.2.2.1

/-- Proves `KillOwnersAcyclic`. -/
public theorem killOwnersAcyclic : KillOwnersAcyclic := fun _ _ hs h =>
  (DestroyLemmas.kill_holds hs h).1.2.2.2.1

/-- Proves `KillThreadsRemoved`. -/
public theorem killThreadsRemoved : KillThreadsRemoved := fun _ _ hs hp h =>
  ((DestroyLemmas.kill_holds hs h).2 hp).2.2.2.2.2.1

/-- Proves `KillSwept`. -/
public theorem killSwept : KillSwept := fun _ _ hs hp h =>
  ((DestroyLemmas.kill_holds hs h).2 hp).2.2.2.2.2.2.1

/-- Proves `KillRootAlive`. -/
public theorem killRootAlive : KillRootAlive := fun _ _ hs h =>
  (DestroyLemmas.kill_holds hs h).1.2.2.2.2.1

/-- Proves `KillSpacesMatch`. -/
public theorem killSpacesMatch : KillSpacesMatch := fun _ _ hs h =>
  (DestroyLemmas.kill_holds hs h).1.2.2.2.2.2.1

/-- Proves `KillPlansSettled`. -/
public theorem killPlansSettled : KillPlansSettled := fun _ _ hs h =>
  (DestroyLemmas.kill_holds hs h).1.2.2.2.2.2.2.1

/-- Proves `KillThreadsPaired`. -/
public theorem killThreadsPaired : KillThreadsPaired := fun _ _ hs h =>
  (DestroyLemmas.kill_holds hs h).1.2.2.2.2.2.2.2.1

/-- Proves `KillLayersHold`. -/
public theorem killLayersHold : KillLayersHold := fun _ _ hs h =>
  (DestroyLemmas.kill_holds hs h).1.2.2.2.2.2.2.2.2

/-- Proves `DestroyStepWellFormed`. -/
public theorem destroyStepWellFormed : DestroyStepWellFormed := fun _ _ hs hp h =>
  ((DestroyLemmas.destroyStep_holds hs h).2 hp).1

/-- Proves `DestroyStepReasonMatches`. -/
public theorem destroyStepReasonMatches : DestroyStepReasonMatches := fun _ _ hs h =>
  (DestroyLemmas.destroyStep_holds hs h).1.1

/-- Proves `DestroyStepWatchesDistinct`. -/
public theorem destroyStepWatchesDistinct : DestroyStepWatchesDistinct := fun _ _ hs h =>
  (DestroyLemmas.destroyStep_holds hs h).1.2.1

/-- Proves `DestroyStepChildrenLinked`. -/
public theorem destroyStepChildrenLinked : DestroyStepChildrenLinked := fun _ _ hs h =>
  (DestroyLemmas.destroyStep_holds hs h).1.2.2.1

/-- Proves `DestroyStepOwnersAcyclic`. -/
public theorem destroyStepOwnersAcyclic : DestroyStepOwnersAcyclic := fun _ _ hs h =>
  (DestroyLemmas.destroyStep_holds hs h).1.2.2.2.1

/-- Proves `DestroyStepThreadsRemoved`. -/
public theorem destroyStepThreadsRemoved : DestroyStepThreadsRemoved := fun _ _ hs hp h =>
  ((DestroyLemmas.destroyStep_holds hs h).2 hp).2.2.2.2.2.1

/-- Proves `DestroyStepSwept`. -/
public theorem destroyStepSwept : DestroyStepSwept := fun _ _ hs hp h =>
  ((DestroyLemmas.destroyStep_holds hs h).2 hp).2.2.2.2.2.2.1

/-- Proves `DestroyStepRootAlive`. -/
public theorem destroyStepRootAlive : DestroyStepRootAlive := fun _ _ hs h =>
  (DestroyLemmas.destroyStep_holds hs h).1.2.2.2.2.1

/-- Proves `DestroyStepSpacesMatch`. -/
public theorem destroyStepSpacesMatch : DestroyStepSpacesMatch := fun _ _ hs h =>
  (DestroyLemmas.destroyStep_holds hs h).1.2.2.2.2.2.1

/-- Proves `DestroyStepPlansSettled`. -/
public theorem destroyStepPlansSettled : DestroyStepPlansSettled := fun _ _ hs h =>
  (DestroyLemmas.destroyStep_holds hs h).1.2.2.2.2.2.2.1

/-- Proves `DestroyStepThreadsPaired`. -/
public theorem destroyStepThreadsPaired : DestroyStepThreadsPaired := fun _ _ hs h =>
  (DestroyLemmas.destroyStep_holds hs h).1.2.2.2.2.2.2.2.1

/-- Proves `DestroyStepLayersHold`. -/
public theorem destroyStepLayersHold : DestroyStepLayersHold := fun _ _ hs h =>
  (DestroyLemmas.destroyStep_holds hs h).1.2.2.2.2.2.2.2.2

/-- Proves `AcknowledgeWellFormed`. -/
public theorem acknowledgeWellFormed : AcknowledgeWellFormed := fun _ _ hs h =>
  (AcknowledgeLemmas.acknowledge_holds hs h).1

/-- Proves `AcknowledgeReasonMatches`. -/
public theorem acknowledgeReasonMatches : AcknowledgeReasonMatches := fun _ _ hs h =>
  (AcknowledgeLemmas.acknowledge_holds hs h).2.1

/-- Proves `AcknowledgeWatchesDistinct`. -/
public theorem acknowledgeWatchesDistinct : AcknowledgeWatchesDistinct := fun _ _ hs h =>
  (AcknowledgeLemmas.acknowledge_holds hs h).2.2.1

/-- Proves `AcknowledgeChildrenLinked`. -/
public theorem acknowledgeChildrenLinked : AcknowledgeChildrenLinked := fun _ _ hs h =>
  (AcknowledgeLemmas.acknowledge_holds hs h).2.2.2.1

/-- Proves `AcknowledgeOwnersAcyclic`. -/
public theorem acknowledgeOwnersAcyclic : AcknowledgeOwnersAcyclic := fun _ _ hs h =>
  (AcknowledgeLemmas.acknowledge_holds hs h).2.2.2.2.1

/-- Proves `AcknowledgeThreadsRemoved`. -/
public theorem acknowledgeThreadsRemoved : AcknowledgeThreadsRemoved := fun _ _ hs h =>
  (AcknowledgeLemmas.acknowledge_holds hs h).2.2.2.2.2.1

/-- Proves `AcknowledgeSwept`. -/
public theorem acknowledgeSwept : AcknowledgeSwept := fun _ _ hs h =>
  (AcknowledgeLemmas.acknowledge_holds hs h).2.2.2.2.2.2.1

/-- Proves `AcknowledgeRootAlive`. -/
public theorem acknowledgeRootAlive : AcknowledgeRootAlive := fun _ _ hs h =>
  (AcknowledgeLemmas.acknowledge_holds hs h).2.2.2.2.2.2.2.1

/-- Proves `AcknowledgeSpacesMatch`. -/
public theorem acknowledgeSpacesMatch : AcknowledgeSpacesMatch := fun _ _ hs h =>
  (AcknowledgeLemmas.acknowledge_holds hs h).2.2.2.2.2.2.2.2.1

/-- Proves `AcknowledgePlansSettled`. -/
public theorem acknowledgePlansSettled : AcknowledgePlansSettled := fun _ _ hs h =>
  (AcknowledgeLemmas.acknowledge_holds hs h).2.2.2.2.2.2.2.2.2.1

/-- Proves `AcknowledgeThreadsPaired`. -/
public theorem acknowledgeThreadsPaired : AcknowledgeThreadsPaired := fun _ _ hs h =>
  (AcknowledgeLemmas.acknowledge_holds hs h).2.2.2.2.2.2.2.2.2.2.1

/-- Proves `AcknowledgeLayersHold`. -/
public theorem acknowledgeLayersHold : AcknowledgeLayersHold := fun _ _ hs h =>
  (AcknowledgeLemmas.acknowledge_holds hs h).2.2.2.2.2.2.2.2.2.2.2

/-- Proves `ReapWellFormed`. -/
public theorem reapWellFormed : ReapWellFormed := fun _ _ hs h =>
  (ReleaseLemmas.reap_holds hs h).1

/-- Proves `ReapReasonMatches`. -/
public theorem reapReasonMatches : ReapReasonMatches := fun _ _ hs h =>
  (ReleaseLemmas.reap_holds hs h).2.1

/-- Proves `ReapWatchesDistinct`. -/
public theorem reapWatchesDistinct : ReapWatchesDistinct := fun _ _ hs h =>
  (ReleaseLemmas.reap_holds hs h).2.2.1

/-- Proves `ReapChildrenLinked`. -/
public theorem reapChildrenLinked : ReapChildrenLinked := fun _ _ hs h =>
  (ReleaseLemmas.reap_holds hs h).2.2.2.1

/-- Proves `ReapOwnersAcyclic`. -/
public theorem reapOwnersAcyclic : ReapOwnersAcyclic := fun _ _ hs h =>
  (ReleaseLemmas.reap_holds hs h).2.2.2.2.1

/-- Proves `ReapThreadsRemoved`. -/
public theorem reapThreadsRemoved : ReapThreadsRemoved := fun _ _ hs h =>
  (ReleaseLemmas.reap_holds hs h).2.2.2.2.2.1

/-- Proves `ReapSwept`. -/
public theorem reapSwept : ReapSwept := fun _ _ hs h =>
  (ReleaseLemmas.reap_holds hs h).2.2.2.2.2.2.1

/-- Proves `ReapRootAlive`. -/
public theorem reapRootAlive : ReapRootAlive := fun _ _ hs h =>
  (ReleaseLemmas.reap_holds hs h).2.2.2.2.2.2.2.1

/-- Proves `ReapSpacesMatch`. -/
public theorem reapSpacesMatch : ReapSpacesMatch := fun _ _ hs h =>
  (ReleaseLemmas.reap_holds hs h).2.2.2.2.2.2.2.2.1

/-- Proves `ReapPlansSettled`. -/
public theorem reapPlansSettled : ReapPlansSettled := fun _ _ hs h =>
  (ReleaseLemmas.reap_holds hs h).2.2.2.2.2.2.2.2.2.1

/-- Proves `ReapThreadsPaired`. -/
public theorem reapThreadsPaired : ReapThreadsPaired := fun _ _ hs h =>
  (ReleaseLemmas.reap_holds hs h).2.2.2.2.2.2.2.2.2.2.1

/-- Proves `ReapLayersHold`. -/
public theorem reapLayersHold : ReapLayersHold := fun _ _ hs h =>
  (ReleaseLemmas.reap_holds hs h).2.2.2.2.2.2.2.2.2.2.2

/-- Proves `WatchWellFormed`. -/
public theorem watchWellFormed : WatchWellFormed := fun _ _ hs hp h =>
  ((LeaveLemmas.watch_holds hs h).2 hp).1

/-- Proves `WatchReasonMatches`. -/
public theorem watchReasonMatches : WatchReasonMatches := fun _ _ hs h =>
  (LeaveLemmas.watch_holds hs h).1.1

/-- Proves `WatchWatchesDistinct`. -/
public theorem watchWatchesDistinct : WatchWatchesDistinct := fun _ _ hs h =>
  (LeaveLemmas.watch_holds hs h).1.2.1

/-- Proves `WatchChildrenLinked`. -/
public theorem watchChildrenLinked : WatchChildrenLinked := fun _ _ hs h =>
  (LeaveLemmas.watch_holds hs h).1.2.2.1

/-- Proves `WatchOwnersAcyclic`. -/
public theorem watchOwnersAcyclic : WatchOwnersAcyclic := fun _ _ hs h =>
  (LeaveLemmas.watch_holds hs h).1.2.2.2.1

/-- Proves `WatchThreadsRemoved`. -/
public theorem watchThreadsRemoved : WatchThreadsRemoved := fun _ _ hs hp h =>
  ((LeaveLemmas.watch_holds hs h).2 hp).2.2.2.2.2.1

/-- Proves `WatchSwept`. -/
public theorem watchSwept : WatchSwept := fun _ _ hs hp h =>
  ((LeaveLemmas.watch_holds hs h).2 hp).2.2.2.2.2.2.1

/-- Proves `WatchRootAlive`. -/
public theorem watchRootAlive : WatchRootAlive := fun _ _ hs h =>
  (LeaveLemmas.watch_holds hs h).1.2.2.2.2.1

/-- Proves `WatchSpacesMatch`. -/
public theorem watchSpacesMatch : WatchSpacesMatch := fun _ _ hs h =>
  (LeaveLemmas.watch_holds hs h).1.2.2.2.2.2.1

/-- Proves `WatchPlansSettled`. -/
public theorem watchPlansSettled : WatchPlansSettled := fun _ _ hs h =>
  (LeaveLemmas.watch_holds hs h).1.2.2.2.2.2.2.1

/-- Proves `WatchThreadsPaired`. -/
public theorem watchThreadsPaired : WatchThreadsPaired := fun _ _ hs h =>
  (LeaveLemmas.watch_holds hs h).1.2.2.2.2.2.2.2.1

/-- Proves `WatchLayersHold`. -/
public theorem watchLayersHold : WatchLayersHold := fun _ _ hs h =>
  (LeaveLemmas.watch_holds hs h).1.2.2.2.2.2.2.2.2

/-- Proves `OtherWellFormed`. -/
public theorem otherWellFormed : OtherWellFormed := fun _ _ hs h =>
  (OtherLemmas.other_holds hs h).1

/-- Proves `OtherReasonMatches`. -/
public theorem otherReasonMatches : OtherReasonMatches := fun _ _ hs h =>
  (OtherLemmas.other_holds hs h).2.1

/-- Proves `OtherWatchesDistinct`. -/
public theorem otherWatchesDistinct : OtherWatchesDistinct := fun _ _ hs h =>
  (OtherLemmas.other_holds hs h).2.2.1

/-- Proves `OtherChildrenLinked`. -/
public theorem otherChildrenLinked : OtherChildrenLinked := fun _ _ hs h =>
  (OtherLemmas.other_holds hs h).2.2.2.1

/-- Proves `OtherOwnersAcyclic`. -/
public theorem otherOwnersAcyclic : OtherOwnersAcyclic := fun _ _ hs h =>
  (OtherLemmas.other_holds hs h).2.2.2.2.1

/-- Proves `OtherThreadsRemoved`. -/
public theorem otherThreadsRemoved : OtherThreadsRemoved := fun _ _ hs h =>
  (OtherLemmas.other_holds hs h).2.2.2.2.2.1

/-- Proves `OtherSwept`. -/
public theorem otherSwept : OtherSwept := fun _ _ hs h =>
  (OtherLemmas.other_holds hs h).2.2.2.2.2.2.1

/-- Proves `OtherRootAlive`. -/
public theorem otherRootAlive : OtherRootAlive := fun _ _ hs h =>
  (OtherLemmas.other_holds hs h).2.2.2.2.2.2.2.1

/-- Proves `OtherSpacesMatch`. -/
public theorem otherSpacesMatch : OtherSpacesMatch := fun _ _ hs h =>
  (OtherLemmas.other_holds hs h).2.2.2.2.2.2.2.2.1

/-- Proves `OtherPlansSettled`. -/
public theorem otherPlansSettled : OtherPlansSettled := fun _ _ hs h =>
  (OtherLemmas.other_holds hs h).2.2.2.2.2.2.2.2.2.1

/-- Proves `OtherThreadsPaired`. -/
public theorem otherThreadsPaired : OtherThreadsPaired := fun _ _ hs h =>
  (OtherLemmas.other_holds hs h).2.2.2.2.2.2.2.2.2.2.1

/-- Proves `ReachableHolds`. -/
public theorem reachableHolds : ReachableHolds :=
  ReachableLemmas.reachable_holds

end Krepi.Proofs.Lifecycle.Invariants
