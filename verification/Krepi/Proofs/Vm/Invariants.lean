module

public import Krepi.SpecProperties.Vm.Invariants
import Krepi.Proofs.Vm.InitLemmas
import Krepi.Proofs.Vm.OtherLemmas
import Krepi.Proofs.Vm.ProjectLemmas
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

Every theorem here is proved. The invariants before the boot are in
`InitLemmas`; that the entries keep them in `OperationLemmas`, `CommitLemmas`
and `AcknowledgeLemmas`, and the steps of the other components in
`OtherLemmas`, each for the eleven together, of which every theorem but the last
takes one. The last, on the reachable states, takes them all, with what the
entries do to the state of the objects component from `ProjectLemmas`.
No proof module imports this one; lemmas that several proof modules share are
in modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem.
-/

namespace Krepi.Proofs.Vm.Invariants

open Krepi.Spec.Vm
open Krepi.SpecProperties.Vm
open Krepi.Proofs.Vm.AcknowledgeLemmas Krepi.Proofs.Vm.CommitLemmas Krepi.Proofs.Vm.InitLemmas
open Krepi.Proofs.Vm.OperationLemmas Krepi.Proofs.Vm.OtherLemmas Krepi.Proofs.Vm.ProjectLemmas

/-- Proves `InitWellFormed`. Feature: `krepi.kernel.private-memory`. -/
public theorem initWellFormed : InitWellFormed :=
  fun _ h => (initial_holds h).1

/-- Proves `InitRegionsDisjoint`. Feature: `krepi.kernel.private-memory`. -/
public theorem initRegionsDisjoint : InitRegionsDisjoint :=
  fun _ h => (initial_holds h).2.1

/-- Proves `InitOneHolder`. Feature: `krepi.kernel.private-memory`. -/
public theorem initOneHolder : InitOneHolder :=
  fun _ h => (initial_holds h).2.2.1

/-- Proves `InitFreeFramesZero`. Feature: `krepi.kernel.private-memory`. -/
public theorem initFreeFramesZero : InitFreeFramesZero :=
  fun _ h => (initial_holds h).2.2.2.1

/-- Proves `InitLeavesHeld`. Feature: `krepi.kernel.private-memory`. -/
public theorem initLeavesHeld : InitLeavesHeld :=
  fun _ h => (initial_holds h).2.2.2.2.1

/-- Proves `InitCommittedMapped`. Feature: `krepi.kernel.private-memory`. -/
public theorem initCommittedMapped : InitCommittedMapped :=
  fun _ h => (initial_holds h).2.2.2.2.2.1

/-- Proves `InitCountsExact`. Feature: `krepi.kernel.private-memory`. -/
public theorem initCountsExact : InitCountsExact :=
  fun _ h => (initial_holds h).2.2.2.2.2.2.1

/-- Proves `InitUsageCounted`. Feature: `krepi.kernel.private-memory`. -/
public theorem initUsageCounted : InitUsageCounted :=
  fun _ h => (initial_holds h).2.2.2.2.2.2.2.1

/-- Proves `InitTablesCounted`. Feature: `krepi.kernel.private-memory`. -/
public theorem initTablesCounted : InitTablesCounted :=
  fun _ h => (initial_holds h).2.2.2.2.2.2.2.2.1

/-- Proves `InitPendingSwept`. Feature: `krepi.kernel.private-memory`. -/
public theorem initPendingSwept : InitPendingSwept :=
  fun _ h => (initial_holds h).2.2.2.2.2.2.2.2.2.1

/-- Proves `InitCursorSettled`. Feature: `krepi.kernel.private-memory`. -/
public theorem initCursorSettled : InitCursorSettled :=
  fun _ h => (initial_holds h).2.2.2.2.2.2.2.2.2.2

/-- Proves `TakeWellFormed`. Feature: `krepi.kernel.kernel-memory`. -/
public theorem takeWellFormed : TakeWellFormed :=
  fun _ _ h e => (take_step h e).1

/-- Proves `TakeRegionsDisjoint`. Feature: `krepi.kernel.kernel-memory`. -/
public theorem takeRegionsDisjoint : TakeRegionsDisjoint :=
  fun _ _ h e => (take_step h e).2.1

/-- Proves `TakeOneHolder`. Feature: `krepi.kernel.kernel-memory`. -/
public theorem takeOneHolder : TakeOneHolder :=
  fun _ _ h e => (take_step h e).2.2.1

/-- Proves `TakeFreeFramesZero`. Feature: `krepi.kernel.kernel-memory`. -/
public theorem takeFreeFramesZero : TakeFreeFramesZero :=
  fun _ _ h e => (take_step h e).2.2.2.1

/-- Proves `TakeLeavesHeld`. Feature: `krepi.kernel.kernel-memory`. -/
public theorem takeLeavesHeld : TakeLeavesHeld :=
  fun _ _ h e => (take_step h e).2.2.2.2.1

/-- Proves `TakeCommittedMapped`. Feature: `krepi.kernel.kernel-memory`. -/
public theorem takeCommittedMapped : TakeCommittedMapped :=
  fun _ _ h e => (take_step h e).2.2.2.2.2.1

/-- Proves `TakeCountsExact`. Feature: `krepi.kernel.kernel-memory`. -/
public theorem takeCountsExact : TakeCountsExact :=
  fun _ _ h e => (take_step h e).2.2.2.2.2.2.1

/-- Proves `TakeUsageCounted`. Feature: `krepi.kernel.kernel-memory`. -/
public theorem takeUsageCounted : TakeUsageCounted :=
  fun _ _ h e => (take_step h e).2.2.2.2.2.2.2.1

/-- Proves `TakeTablesCounted`. Feature: `krepi.kernel.kernel-memory`. -/
public theorem takeTablesCounted : TakeTablesCounted :=
  fun _ _ h e => (take_step h e).2.2.2.2.2.2.2.2.1

/-- Proves `TakePendingSwept`. Feature: `krepi.kernel.kernel-memory`. -/
public theorem takePendingSwept : TakePendingSwept :=
  fun _ _ h e => (take_step h e).2.2.2.2.2.2.2.2.2.1

/-- Proves `TakeCursorSettled`. Feature: `krepi.kernel.kernel-memory`. -/
public theorem takeCursorSettled : TakeCursorSettled :=
  fun _ _ h e => (take_step h e).2.2.2.2.2.2.2.2.2.2

/-- Proves `ReserveWellFormed`. Feature: `krepi.kernel.private-memory`. -/
public theorem reserveWellFormed : ReserveWellFormed :=
  fun _ _ h e => (reserve_step h e).1

/-- Proves `ReserveRegionsDisjoint`. Feature: `krepi.kernel.private-memory`. -/
public theorem reserveRegionsDisjoint : ReserveRegionsDisjoint :=
  fun _ _ h e => (reserve_step h e).2.1

/-- Proves `ReserveOneHolder`. Feature: `krepi.kernel.private-memory`. -/
public theorem reserveOneHolder : ReserveOneHolder :=
  fun _ _ h e => (reserve_step h e).2.2.1

/-- Proves `ReserveFreeFramesZero`. Feature: `krepi.kernel.private-memory`. -/
public theorem reserveFreeFramesZero : ReserveFreeFramesZero :=
  fun _ _ h e => (reserve_step h e).2.2.2.1

/-- Proves `ReserveLeavesHeld`. Feature: `krepi.kernel.private-memory`. -/
public theorem reserveLeavesHeld : ReserveLeavesHeld :=
  fun _ _ h e => (reserve_step h e).2.2.2.2.1

/-- Proves `ReserveCommittedMapped`. Feature: `krepi.kernel.private-memory`. -/
public theorem reserveCommittedMapped : ReserveCommittedMapped :=
  fun _ _ h e => (reserve_step h e).2.2.2.2.2.1

/-- Proves `ReserveCountsExact`. Feature: `krepi.kernel.private-memory`. -/
public theorem reserveCountsExact : ReserveCountsExact :=
  fun _ _ h e => (reserve_step h e).2.2.2.2.2.2.1

/-- Proves `ReserveUsageCounted`. Feature: `krepi.kernel.private-memory`. -/
public theorem reserveUsageCounted : ReserveUsageCounted :=
  fun _ _ h e => (reserve_step h e).2.2.2.2.2.2.2.1

/-- Proves `ReserveTablesCounted`. Feature: `krepi.kernel.private-memory`. -/
public theorem reserveTablesCounted : ReserveTablesCounted :=
  fun _ _ h e => (reserve_step h e).2.2.2.2.2.2.2.2.1

/-- Proves `ReservePendingSwept`. Feature: `krepi.kernel.private-memory`. -/
public theorem reservePendingSwept : ReservePendingSwept :=
  fun _ _ h e => (reserve_step h e).2.2.2.2.2.2.2.2.2.1

/-- Proves `ReserveCursorSettled`. Feature: `krepi.kernel.private-memory`. -/
public theorem reserveCursorSettled : ReserveCursorSettled :=
  fun _ _ h e => (reserve_step h e).2.2.2.2.2.2.2.2.2.2

/-- Proves `CommitWellFormed`. Feature: `krepi.kernel.private-memory`. -/
public theorem commitWellFormed : CommitWellFormed :=
  fun _ _ h e => (commit_step h e).1

/-- Proves `CommitRegionsDisjoint`. Feature: `krepi.kernel.private-memory`. -/
public theorem commitRegionsDisjoint : CommitRegionsDisjoint :=
  fun _ _ h e => (commit_step h e).2.1

/-- Proves `CommitOneHolder`. Feature: `krepi.kernel.private-memory`. -/
public theorem commitOneHolder : CommitOneHolder :=
  fun _ _ h e => (commit_step h e).2.2.1

/-- Proves `CommitFreeFramesZero`. Feature: `krepi.kernel.private-memory`. -/
public theorem commitFreeFramesZero : CommitFreeFramesZero :=
  fun _ _ h e => (commit_step h e).2.2.2.1

/-- Proves `CommitLeavesHeld`. Feature: `krepi.kernel.private-memory`. -/
public theorem commitLeavesHeld : CommitLeavesHeld :=
  fun _ _ h e => (commit_step h e).2.2.2.2.1

/-- Proves `CommitCommittedMapped`. Feature: `krepi.kernel.private-memory`. -/
public theorem commitCommittedMapped : CommitCommittedMapped :=
  fun _ _ h e => (commit_step h e).2.2.2.2.2.1

/-- Proves `CommitCountsExact`. Feature: `krepi.kernel.private-memory`. -/
public theorem commitCountsExact : CommitCountsExact :=
  fun _ _ h e => (commit_step h e).2.2.2.2.2.2.1

/-- Proves `CommitUsageCounted`. Feature: `krepi.kernel.private-memory`. -/
public theorem commitUsageCounted : CommitUsageCounted :=
  fun _ _ h e => (commit_step h e).2.2.2.2.2.2.2.1

/-- Proves `CommitTablesCounted`. Feature: `krepi.kernel.private-memory`. -/
public theorem commitTablesCounted : CommitTablesCounted :=
  fun _ _ h e => (commit_step h e).2.2.2.2.2.2.2.2.1

/-- Proves `CommitPendingSwept`. Feature: `krepi.kernel.private-memory`. -/
public theorem commitPendingSwept : CommitPendingSwept :=
  fun _ _ h e => (commit_step h e).2.2.2.2.2.2.2.2.2.1

/-- Proves `CommitCursorSettled`. Feature: `krepi.kernel.private-memory`. -/
public theorem commitCursorSettled : CommitCursorSettled :=
  fun _ _ h e => (commit_step h e).2.2.2.2.2.2.2.2.2.2

/-- Proves `DecommitWellFormed`. Feature: `krepi.kernel.private-memory`. -/
public theorem decommitWellFormed : DecommitWellFormed :=
  fun _ _ h e => (decommit_step h e).1

/-- Proves `DecommitRegionsDisjoint`. Feature: `krepi.kernel.private-memory`. -/
public theorem decommitRegionsDisjoint : DecommitRegionsDisjoint :=
  fun _ _ h e => (decommit_step h e).2.1

/-- Proves `DecommitOneHolder`. Feature: `krepi.kernel.private-memory`. -/
public theorem decommitOneHolder : DecommitOneHolder :=
  fun _ _ h e => (decommit_step h e).2.2.1

/-- Proves `DecommitFreeFramesZero`. Feature: `krepi.kernel.private-memory`. -/
public theorem decommitFreeFramesZero : DecommitFreeFramesZero :=
  fun _ _ h e => (decommit_step h e).2.2.2.1

/-- Proves `DecommitLeavesHeld`. Feature: `krepi.kernel.private-memory`. -/
public theorem decommitLeavesHeld : DecommitLeavesHeld :=
  fun _ _ h e => (decommit_step h e).2.2.2.2.1

/-- Proves `DecommitCommittedMapped`. Feature: `krepi.kernel.private-memory`. -/
public theorem decommitCommittedMapped : DecommitCommittedMapped :=
  fun _ _ h e => (decommit_step h e).2.2.2.2.2.1

/-- Proves `DecommitCountsExact`. Feature: `krepi.kernel.private-memory`. -/
public theorem decommitCountsExact : DecommitCountsExact :=
  fun _ _ h e => (decommit_step h e).2.2.2.2.2.2.1

/-- Proves `DecommitUsageCounted`. Feature: `krepi.kernel.private-memory`. -/
public theorem decommitUsageCounted : DecommitUsageCounted :=
  fun _ _ h e => (decommit_step h e).2.2.2.2.2.2.2.1

/-- Proves `DecommitTablesCounted`. Feature: `krepi.kernel.private-memory`. -/
public theorem decommitTablesCounted : DecommitTablesCounted :=
  fun _ _ h e => (decommit_step h e).2.2.2.2.2.2.2.2.1

/-- Proves `DecommitPendingSwept`. Feature: `krepi.kernel.private-memory`. -/
public theorem decommitPendingSwept : DecommitPendingSwept :=
  fun _ _ h e => (decommit_step h e).2.2.2.2.2.2.2.2.2.1

/-- Proves `DecommitCursorSettled`. Feature: `krepi.kernel.private-memory`. -/
public theorem decommitCursorSettled : DecommitCursorSettled :=
  fun _ _ h e => (decommit_step h e).2.2.2.2.2.2.2.2.2.2

/-- Proves `MprotectWellFormed`. Feature: `krepi.kernel.private-memory`. -/
public theorem mprotectWellFormed : MprotectWellFormed :=
  fun _ _ h e => (mprotect_step h e).1

/-- Proves `MprotectRegionsDisjoint`. Feature: `krepi.kernel.private-memory`. -/
public theorem mprotectRegionsDisjoint : MprotectRegionsDisjoint :=
  fun _ _ h e => (mprotect_step h e).2.1

/-- Proves `MprotectOneHolder`. Feature: `krepi.kernel.private-memory`. -/
public theorem mprotectOneHolder : MprotectOneHolder :=
  fun _ _ h e => (mprotect_step h e).2.2.1

/-- Proves `MprotectFreeFramesZero`. Feature: `krepi.kernel.private-memory`. -/
public theorem mprotectFreeFramesZero : MprotectFreeFramesZero :=
  fun _ _ h e => (mprotect_step h e).2.2.2.1

/-- Proves `MprotectLeavesHeld`. Feature: `krepi.kernel.private-memory`. -/
public theorem mprotectLeavesHeld : MprotectLeavesHeld :=
  fun _ _ h e => (mprotect_step h e).2.2.2.2.1

/-- Proves `MprotectCommittedMapped`. Feature: `krepi.kernel.private-memory`. -/
public theorem mprotectCommittedMapped : MprotectCommittedMapped :=
  fun _ _ h e => (mprotect_step h e).2.2.2.2.2.1

/-- Proves `MprotectCountsExact`. Feature: `krepi.kernel.private-memory`. -/
public theorem mprotectCountsExact : MprotectCountsExact :=
  fun _ _ h e => (mprotect_step h e).2.2.2.2.2.2.1

/-- Proves `MprotectUsageCounted`. Feature: `krepi.kernel.private-memory`. -/
public theorem mprotectUsageCounted : MprotectUsageCounted :=
  fun _ _ h e => (mprotect_step h e).2.2.2.2.2.2.2.1

/-- Proves `MprotectTablesCounted`. Feature: `krepi.kernel.private-memory`. -/
public theorem mprotectTablesCounted : MprotectTablesCounted :=
  fun _ _ h e => (mprotect_step h e).2.2.2.2.2.2.2.2.1

/-- Proves `MprotectPendingSwept`. Feature: `krepi.kernel.private-memory`. -/
public theorem mprotectPendingSwept : MprotectPendingSwept :=
  fun _ _ h e => (mprotect_step h e).2.2.2.2.2.2.2.2.2.1

/-- Proves `MprotectCursorSettled`. Feature: `krepi.kernel.private-memory`. -/
public theorem mprotectCursorSettled : MprotectCursorSettled :=
  fun _ _ h e => (mprotect_step h e).2.2.2.2.2.2.2.2.2.2

/-- Proves `ReleaseWellFormed`. Feature: `krepi.kernel.private-memory`. -/
public theorem releaseWellFormed : ReleaseWellFormed :=
  fun _ _ h e => (release_step h e).1

/-- Proves `ReleaseRegionsDisjoint`. Feature: `krepi.kernel.private-memory`. -/
public theorem releaseRegionsDisjoint : ReleaseRegionsDisjoint :=
  fun _ _ h e => (release_step h e).2.1

/-- Proves `ReleaseOneHolder`. Feature: `krepi.kernel.private-memory`. -/
public theorem releaseOneHolder : ReleaseOneHolder :=
  fun _ _ h e => (release_step h e).2.2.1

/-- Proves `ReleaseFreeFramesZero`. Feature: `krepi.kernel.private-memory`. -/
public theorem releaseFreeFramesZero : ReleaseFreeFramesZero :=
  fun _ _ h e => (release_step h e).2.2.2.1

/-- Proves `ReleaseLeavesHeld`. Feature: `krepi.kernel.private-memory`. -/
public theorem releaseLeavesHeld : ReleaseLeavesHeld :=
  fun _ _ h e => (release_step h e).2.2.2.2.1

/-- Proves `ReleaseCommittedMapped`. Feature: `krepi.kernel.private-memory`. -/
public theorem releaseCommittedMapped : ReleaseCommittedMapped :=
  fun _ _ h e => (release_step h e).2.2.2.2.2.1

/-- Proves `ReleaseCountsExact`. Feature: `krepi.kernel.private-memory`. -/
public theorem releaseCountsExact : ReleaseCountsExact :=
  fun _ _ h e => (release_step h e).2.2.2.2.2.2.1

/-- Proves `ReleaseUsageCounted`. Feature: `krepi.kernel.private-memory`. -/
public theorem releaseUsageCounted : ReleaseUsageCounted :=
  fun _ _ h e => (release_step h e).2.2.2.2.2.2.2.1

/-- Proves `ReleaseTablesCounted`. Feature: `krepi.kernel.private-memory`. -/
public theorem releaseTablesCounted : ReleaseTablesCounted :=
  fun _ _ h e => (release_step h e).2.2.2.2.2.2.2.2.1

/-- Proves `ReleasePendingSwept`. Feature: `krepi.kernel.private-memory`. -/
public theorem releasePendingSwept : ReleasePendingSwept :=
  fun _ _ h e => (release_step h e).2.2.2.2.2.2.2.2.2.1

/-- Proves `ReleaseCursorSettled`. Feature: `krepi.kernel.private-memory`. -/
public theorem releaseCursorSettled : ReleaseCursorSettled :=
  fun _ _ h e => (release_step h e).2.2.2.2.2.2.2.2.2.2

/-- Proves `AcknowledgeWellFormed`. Feature: `krepi.kernel.private-memory`. -/
public theorem acknowledgeWellFormed : AcknowledgeWellFormed :=
  fun _ _ h e => (acknowledge_step h e).1

/-- Proves `AcknowledgeRegionsDisjoint`. Feature: `krepi.kernel.private-memory`. -/
public theorem acknowledgeRegionsDisjoint : AcknowledgeRegionsDisjoint :=
  fun _ _ h e => (acknowledge_step h e).2.1

/-- Proves `AcknowledgeOneHolder`. Feature: `krepi.kernel.private-memory`. -/
public theorem acknowledgeOneHolder : AcknowledgeOneHolder :=
  fun _ _ h e => (acknowledge_step h e).2.2.1

/-- Proves `AcknowledgeFreeFramesZero`. Feature: `krepi.kernel.private-memory`. -/
public theorem acknowledgeFreeFramesZero : AcknowledgeFreeFramesZero :=
  fun _ _ h e => (acknowledge_step h e).2.2.2.1

/-- Proves `AcknowledgeLeavesHeld`. Feature: `krepi.kernel.private-memory`. -/
public theorem acknowledgeLeavesHeld : AcknowledgeLeavesHeld :=
  fun _ _ h e => (acknowledge_step h e).2.2.2.2.1

/-- Proves `AcknowledgeCommittedMapped`. Feature: `krepi.kernel.private-memory`. -/
public theorem acknowledgeCommittedMapped : AcknowledgeCommittedMapped :=
  fun _ _ h e => (acknowledge_step h e).2.2.2.2.2.1

/-- Proves `AcknowledgeCountsExact`. Feature: `krepi.kernel.private-memory`. -/
public theorem acknowledgeCountsExact : AcknowledgeCountsExact :=
  fun _ _ h e => (acknowledge_step h e).2.2.2.2.2.2.1

/-- Proves `AcknowledgeUsageCounted`. Feature: `krepi.kernel.private-memory`. -/
public theorem acknowledgeUsageCounted : AcknowledgeUsageCounted :=
  fun _ _ h e => (acknowledge_step h e).2.2.2.2.2.2.2.1

/-- Proves `AcknowledgeTablesCounted`. Feature: `krepi.kernel.private-memory`. -/
public theorem acknowledgeTablesCounted : AcknowledgeTablesCounted :=
  fun _ _ h e => (acknowledge_step h e).2.2.2.2.2.2.2.2.1

/-- Proves `AcknowledgePendingSwept`. Feature: `krepi.kernel.private-memory`. -/
public theorem acknowledgePendingSwept : AcknowledgePendingSwept :=
  fun _ _ h e => (acknowledge_step h e).2.2.2.2.2.2.2.2.2.1

/-- Proves `AcknowledgeCursorSettled`. Feature: `krepi.kernel.private-memory`. -/
public theorem acknowledgeCursorSettled : AcknowledgeCursorSettled :=
  fun _ _ h e => (acknowledge_step h e).2.2.2.2.2.2.2.2.2.2

/-- Proves `RevokeStepWellFormed`. Feature: `krepi.kernel.private-memory`. -/
public theorem revokeStepWellFormed : RevokeStepWellFormed :=
  fun _ _ h e => (revokeStep_step h e).1

/-- Proves `RevokeStepRegionsDisjoint`. Feature: `krepi.kernel.private-memory`. -/
public theorem revokeStepRegionsDisjoint : RevokeStepRegionsDisjoint :=
  fun _ _ h e => (revokeStep_step h e).2.1

/-- Proves `RevokeStepOneHolder`. Feature: `krepi.kernel.private-memory`. -/
public theorem revokeStepOneHolder : RevokeStepOneHolder :=
  fun _ _ h e => (revokeStep_step h e).2.2.1

/-- Proves `RevokeStepFreeFramesZero`. Feature: `krepi.kernel.private-memory`. -/
public theorem revokeStepFreeFramesZero : RevokeStepFreeFramesZero :=
  fun _ _ h e => (revokeStep_step h e).2.2.2.1

/-- Proves `RevokeStepLeavesHeld`. Feature: `krepi.kernel.private-memory`. -/
public theorem revokeStepLeavesHeld : RevokeStepLeavesHeld :=
  fun _ _ h e => (revokeStep_step h e).2.2.2.2.1

/-- Proves `RevokeStepCommittedMapped`. Feature: `krepi.kernel.private-memory`. -/
public theorem revokeStepCommittedMapped : RevokeStepCommittedMapped :=
  fun _ _ h e => (revokeStep_step h e).2.2.2.2.2.1

/-- Proves `RevokeStepCountsExact`. Feature: `krepi.kernel.private-memory`. -/
public theorem revokeStepCountsExact : RevokeStepCountsExact :=
  fun _ _ h e => (revokeStep_step h e).2.2.2.2.2.2.1

/-- Proves `RevokeStepUsageCounted`. Feature: `krepi.kernel.private-memory`. -/
public theorem revokeStepUsageCounted : RevokeStepUsageCounted :=
  fun _ _ h e => (revokeStep_step h e).2.2.2.2.2.2.2.1

/-- Proves `RevokeStepTablesCounted`. Feature: `krepi.kernel.private-memory`. -/
public theorem revokeStepTablesCounted : RevokeStepTablesCounted :=
  fun _ _ h e => (revokeStep_step h e).2.2.2.2.2.2.2.2.1

/-- Proves `RevokeStepPendingSwept`. Feature: `krepi.kernel.private-memory`. -/
public theorem revokeStepPendingSwept : RevokeStepPendingSwept :=
  fun _ _ h e => (revokeStep_step h e).2.2.2.2.2.2.2.2.2.1

/-- Proves `RevokeStepCursorSettled`. Feature: `krepi.kernel.private-memory`. -/
public theorem revokeStepCursorSettled : RevokeStepCursorSettled :=
  fun _ _ h e => (revokeStep_step h e).2.2.2.2.2.2.2.2.2.2

/-- Proves `OtherWellFormed`. Feature: `krepi.kernel.private-memory`. -/
public theorem otherWellFormed : OtherWellFormed :=
  fun _ _ h e => (other_holds h e).1

/-- Proves `OtherRegionsDisjoint`. Feature: `krepi.kernel.private-memory`. -/
public theorem otherRegionsDisjoint : OtherRegionsDisjoint :=
  fun _ _ h e => (other_holds h e).2.1

/-- Proves `OtherOneHolder`. Feature: `krepi.kernel.private-memory`. -/
public theorem otherOneHolder : OtherOneHolder :=
  fun _ _ h e => (other_holds h e).2.2.1

/-- Proves `OtherFreeFramesZero`. Feature: `krepi.kernel.private-memory`. -/
public theorem otherFreeFramesZero : OtherFreeFramesZero :=
  fun _ _ h e => (other_holds h e).2.2.2.1

/-- Proves `OtherLeavesHeld`. Feature: `krepi.kernel.private-memory`. -/
public theorem otherLeavesHeld : OtherLeavesHeld :=
  fun _ _ h e => (other_holds h e).2.2.2.2.1

/-- Proves `OtherCommittedMapped`. Feature: `krepi.kernel.private-memory`. -/
public theorem otherCommittedMapped : OtherCommittedMapped :=
  fun _ _ h e => (other_holds h e).2.2.2.2.2.1

/-- Proves `OtherCountsExact`. Feature: `krepi.kernel.private-memory`. -/
public theorem otherCountsExact : OtherCountsExact :=
  fun _ _ h e => (other_holds h e).2.2.2.2.2.2.1

/-- Proves `OtherUsageCounted`. Feature: `krepi.kernel.private-memory`. -/
public theorem otherUsageCounted : OtherUsageCounted :=
  fun _ _ h e => (other_holds h e).2.2.2.2.2.2.2.1

/-- Proves `OtherTablesCounted`. Feature: `krepi.kernel.private-memory`. -/
public theorem otherTablesCounted : OtherTablesCounted :=
  fun _ _ h e => (other_holds h e).2.2.2.2.2.2.2.2.1

/-- Proves `OtherPendingSwept`. Feature: `krepi.kernel.private-memory`. -/
public theorem otherPendingSwept : OtherPendingSwept :=
  fun _ _ h e => (other_holds h e).2.2.2.2.2.2.2.2.2.1

/-- Proves `OtherCursorSettled`. Feature: `krepi.kernel.private-memory`. -/
public theorem otherCursorSettled : OtherCursorSettled :=
  fun _ _ h e => (other_holds h e).2.2.2.2.2.2.2.2.2.2

/-- Every entry keeps the eleven invariants. -/
private theorem entry_holds {s s' : State} (h : s.Holds) :
    ∀ {e : EntryPoint}, State.StepBy e s s' → s'.Holds
  | .take, q => take_step h q
  | .reserve, q => reserve_step h q
  | .commit, q => commit_step h q
  | .decommit, q => decommit_step h q
  | .mprotect, q => mprotect_step h q
  | .release, q => release_step h q
  | .acknowledge, q => acknowledge_step h q
  | .revokeStep, q => revokeStep_step h q

/-- Proves `ReachableHolds`. Feature: `krepi.kernel.private-memory`. -/
public theorem reachableHolds : ReachableHolds := by
  intro s hr
  induction hr with
  | init h => exact ⟨by cases h with | new ht => exact .init ht, initial_holds h⟩
  | entry _ q ih =>
    refine ⟨?_, entry_holds ih.2 q⟩
    obtain ⟨c, -, -, q⟩ := q
    obtain hk | ⟨a, ha⟩ := entry_kernel ih.2 q
    · exact hk ▸ ih.1
    · exact .step ih.1 ⟨a, ha⟩
  | other _ q ih =>
    refine ⟨?_, other_holds ih.2 q⟩
    obtain ⟨o, q⟩ := q
    have hk := (others_write_within _ _ o ih.2 q).2.1
    cases o with
    | kernel a => exact .step ih.1 ⟨a, hk⟩
    | _ => exact Except.ok.inj (Option.some.inj hk) ▸ ih.1

end Krepi.Proofs.Vm.Invariants
