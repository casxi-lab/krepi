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
that the gate counts the heartbeats of each theorem. No feature document covers
the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Vm.Invariants

open Krepi.Spec.Vm
open Krepi.SpecProperties.Vm
open Krepi.Proofs.Vm.AcknowledgeLemmas Krepi.Proofs.Vm.CommitLemmas Krepi.Proofs.Vm.InitLemmas
open Krepi.Proofs.Vm.OperationLemmas Krepi.Proofs.Vm.OtherLemmas Krepi.Proofs.Vm.ProjectLemmas

/-- Proves `InitWellFormed`. -/
public theorem initWellFormed : InitWellFormed :=
  fun _ h => (initial_holds h).1

/-- Proves `InitRegionsDisjoint`. -/
public theorem initRegionsDisjoint : InitRegionsDisjoint :=
  fun _ h => (initial_holds h).2.1

/-- Proves `InitOneHolder`. -/
public theorem initOneHolder : InitOneHolder :=
  fun _ h => (initial_holds h).2.2.1

/-- Proves `InitFreeFramesZero`. -/
public theorem initFreeFramesZero : InitFreeFramesZero :=
  fun _ h => (initial_holds h).2.2.2.1

/-- Proves `InitLeavesHeld`. -/
public theorem initLeavesHeld : InitLeavesHeld :=
  fun _ h => (initial_holds h).2.2.2.2.1

/-- Proves `InitCommittedMapped`. -/
public theorem initCommittedMapped : InitCommittedMapped :=
  fun _ h => (initial_holds h).2.2.2.2.2.1

/-- Proves `InitCountsExact`. -/
public theorem initCountsExact : InitCountsExact :=
  fun _ h => (initial_holds h).2.2.2.2.2.2.1

/-- Proves `InitUsageCounted`. -/
public theorem initUsageCounted : InitUsageCounted :=
  fun _ h => (initial_holds h).2.2.2.2.2.2.2.1

/-- Proves `InitTablesCounted`. -/
public theorem initTablesCounted : InitTablesCounted :=
  fun _ h => (initial_holds h).2.2.2.2.2.2.2.2.1

/-- Proves `InitPendingSwept`. -/
public theorem initPendingSwept : InitPendingSwept :=
  fun _ h => (initial_holds h).2.2.2.2.2.2.2.2.2.1

/-- Proves `InitCursorSettled`. -/
public theorem initCursorSettled : InitCursorSettled :=
  fun _ h => (initial_holds h).2.2.2.2.2.2.2.2.2.2

/-- Proves `TakeWellFormed`. -/
public theorem takeWellFormed : TakeWellFormed :=
  fun _ _ h e => (take_step h e).1

/-- Proves `TakeRegionsDisjoint`. -/
public theorem takeRegionsDisjoint : TakeRegionsDisjoint :=
  fun _ _ h e => (take_step h e).2.1

/-- Proves `TakeOneHolder`. -/
public theorem takeOneHolder : TakeOneHolder :=
  fun _ _ h e => (take_step h e).2.2.1

/-- Proves `TakeFreeFramesZero`. -/
public theorem takeFreeFramesZero : TakeFreeFramesZero :=
  fun _ _ h e => (take_step h e).2.2.2.1

/-- Proves `TakeLeavesHeld`. -/
public theorem takeLeavesHeld : TakeLeavesHeld :=
  fun _ _ h e => (take_step h e).2.2.2.2.1

/-- Proves `TakeCommittedMapped`. -/
public theorem takeCommittedMapped : TakeCommittedMapped :=
  fun _ _ h e => (take_step h e).2.2.2.2.2.1

/-- Proves `TakeCountsExact`. -/
public theorem takeCountsExact : TakeCountsExact :=
  fun _ _ h e => (take_step h e).2.2.2.2.2.2.1

/-- Proves `TakeUsageCounted`. -/
public theorem takeUsageCounted : TakeUsageCounted :=
  fun _ _ h e => (take_step h e).2.2.2.2.2.2.2.1

/-- Proves `TakeTablesCounted`. -/
public theorem takeTablesCounted : TakeTablesCounted :=
  fun _ _ h e => (take_step h e).2.2.2.2.2.2.2.2.1

/-- Proves `TakePendingSwept`. -/
public theorem takePendingSwept : TakePendingSwept :=
  fun _ _ h e => (take_step h e).2.2.2.2.2.2.2.2.2.1

/-- Proves `TakeCursorSettled`. -/
public theorem takeCursorSettled : TakeCursorSettled :=
  fun _ _ h e => (take_step h e).2.2.2.2.2.2.2.2.2.2

/-- Proves `ReserveWellFormed`. -/
public theorem reserveWellFormed : ReserveWellFormed :=
  fun _ _ h e => (reserve_step h e).1

/-- Proves `ReserveRegionsDisjoint`. -/
public theorem reserveRegionsDisjoint : ReserveRegionsDisjoint :=
  fun _ _ h e => (reserve_step h e).2.1

/-- Proves `ReserveOneHolder`. -/
public theorem reserveOneHolder : ReserveOneHolder :=
  fun _ _ h e => (reserve_step h e).2.2.1

/-- Proves `ReserveFreeFramesZero`. -/
public theorem reserveFreeFramesZero : ReserveFreeFramesZero :=
  fun _ _ h e => (reserve_step h e).2.2.2.1

/-- Proves `ReserveLeavesHeld`. -/
public theorem reserveLeavesHeld : ReserveLeavesHeld :=
  fun _ _ h e => (reserve_step h e).2.2.2.2.1

/-- Proves `ReserveCommittedMapped`. -/
public theorem reserveCommittedMapped : ReserveCommittedMapped :=
  fun _ _ h e => (reserve_step h e).2.2.2.2.2.1

/-- Proves `ReserveCountsExact`. -/
public theorem reserveCountsExact : ReserveCountsExact :=
  fun _ _ h e => (reserve_step h e).2.2.2.2.2.2.1

/-- Proves `ReserveUsageCounted`. -/
public theorem reserveUsageCounted : ReserveUsageCounted :=
  fun _ _ h e => (reserve_step h e).2.2.2.2.2.2.2.1

/-- Proves `ReserveTablesCounted`. -/
public theorem reserveTablesCounted : ReserveTablesCounted :=
  fun _ _ h e => (reserve_step h e).2.2.2.2.2.2.2.2.1

/-- Proves `ReservePendingSwept`. -/
public theorem reservePendingSwept : ReservePendingSwept :=
  fun _ _ h e => (reserve_step h e).2.2.2.2.2.2.2.2.2.1

/-- Proves `ReserveCursorSettled`. -/
public theorem reserveCursorSettled : ReserveCursorSettled :=
  fun _ _ h e => (reserve_step h e).2.2.2.2.2.2.2.2.2.2

/-- Proves `CommitWellFormed`. -/
public theorem commitWellFormed : CommitWellFormed :=
  fun _ _ h e => (commit_step h e).1

/-- Proves `CommitRegionsDisjoint`. -/
public theorem commitRegionsDisjoint : CommitRegionsDisjoint :=
  fun _ _ h e => (commit_step h e).2.1

/-- Proves `CommitOneHolder`. -/
public theorem commitOneHolder : CommitOneHolder :=
  fun _ _ h e => (commit_step h e).2.2.1

/-- Proves `CommitFreeFramesZero`. -/
public theorem commitFreeFramesZero : CommitFreeFramesZero :=
  fun _ _ h e => (commit_step h e).2.2.2.1

/-- Proves `CommitLeavesHeld`. -/
public theorem commitLeavesHeld : CommitLeavesHeld :=
  fun _ _ h e => (commit_step h e).2.2.2.2.1

/-- Proves `CommitCommittedMapped`. -/
public theorem commitCommittedMapped : CommitCommittedMapped :=
  fun _ _ h e => (commit_step h e).2.2.2.2.2.1

/-- Proves `CommitCountsExact`. -/
public theorem commitCountsExact : CommitCountsExact :=
  fun _ _ h e => (commit_step h e).2.2.2.2.2.2.1

/-- Proves `CommitUsageCounted`. -/
public theorem commitUsageCounted : CommitUsageCounted :=
  fun _ _ h e => (commit_step h e).2.2.2.2.2.2.2.1

/-- Proves `CommitTablesCounted`. -/
public theorem commitTablesCounted : CommitTablesCounted :=
  fun _ _ h e => (commit_step h e).2.2.2.2.2.2.2.2.1

/-- Proves `CommitPendingSwept`. -/
public theorem commitPendingSwept : CommitPendingSwept :=
  fun _ _ h e => (commit_step h e).2.2.2.2.2.2.2.2.2.1

/-- Proves `CommitCursorSettled`. -/
public theorem commitCursorSettled : CommitCursorSettled :=
  fun _ _ h e => (commit_step h e).2.2.2.2.2.2.2.2.2.2

/-- Proves `DecommitWellFormed`. -/
public theorem decommitWellFormed : DecommitWellFormed :=
  fun _ _ h e => (decommit_step h e).1

/-- Proves `DecommitRegionsDisjoint`. -/
public theorem decommitRegionsDisjoint : DecommitRegionsDisjoint :=
  fun _ _ h e => (decommit_step h e).2.1

/-- Proves `DecommitOneHolder`. -/
public theorem decommitOneHolder : DecommitOneHolder :=
  fun _ _ h e => (decommit_step h e).2.2.1

/-- Proves `DecommitFreeFramesZero`. -/
public theorem decommitFreeFramesZero : DecommitFreeFramesZero :=
  fun _ _ h e => (decommit_step h e).2.2.2.1

/-- Proves `DecommitLeavesHeld`. -/
public theorem decommitLeavesHeld : DecommitLeavesHeld :=
  fun _ _ h e => (decommit_step h e).2.2.2.2.1

/-- Proves `DecommitCommittedMapped`. -/
public theorem decommitCommittedMapped : DecommitCommittedMapped :=
  fun _ _ h e => (decommit_step h e).2.2.2.2.2.1

/-- Proves `DecommitCountsExact`. -/
public theorem decommitCountsExact : DecommitCountsExact :=
  fun _ _ h e => (decommit_step h e).2.2.2.2.2.2.1

/-- Proves `DecommitUsageCounted`. -/
public theorem decommitUsageCounted : DecommitUsageCounted :=
  fun _ _ h e => (decommit_step h e).2.2.2.2.2.2.2.1

/-- Proves `DecommitTablesCounted`. -/
public theorem decommitTablesCounted : DecommitTablesCounted :=
  fun _ _ h e => (decommit_step h e).2.2.2.2.2.2.2.2.1

/-- Proves `DecommitPendingSwept`. -/
public theorem decommitPendingSwept : DecommitPendingSwept :=
  fun _ _ h e => (decommit_step h e).2.2.2.2.2.2.2.2.2.1

/-- Proves `DecommitCursorSettled`. -/
public theorem decommitCursorSettled : DecommitCursorSettled :=
  fun _ _ h e => (decommit_step h e).2.2.2.2.2.2.2.2.2.2

/-- Proves `MprotectWellFormed`. -/
public theorem mprotectWellFormed : MprotectWellFormed :=
  fun _ _ h e => (mprotect_step h e).1

/-- Proves `MprotectRegionsDisjoint`. -/
public theorem mprotectRegionsDisjoint : MprotectRegionsDisjoint :=
  fun _ _ h e => (mprotect_step h e).2.1

/-- Proves `MprotectOneHolder`. -/
public theorem mprotectOneHolder : MprotectOneHolder :=
  fun _ _ h e => (mprotect_step h e).2.2.1

/-- Proves `MprotectFreeFramesZero`. -/
public theorem mprotectFreeFramesZero : MprotectFreeFramesZero :=
  fun _ _ h e => (mprotect_step h e).2.2.2.1

/-- Proves `MprotectLeavesHeld`. -/
public theorem mprotectLeavesHeld : MprotectLeavesHeld :=
  fun _ _ h e => (mprotect_step h e).2.2.2.2.1

/-- Proves `MprotectCommittedMapped`. -/
public theorem mprotectCommittedMapped : MprotectCommittedMapped :=
  fun _ _ h e => (mprotect_step h e).2.2.2.2.2.1

/-- Proves `MprotectCountsExact`. -/
public theorem mprotectCountsExact : MprotectCountsExact :=
  fun _ _ h e => (mprotect_step h e).2.2.2.2.2.2.1

/-- Proves `MprotectUsageCounted`. -/
public theorem mprotectUsageCounted : MprotectUsageCounted :=
  fun _ _ h e => (mprotect_step h e).2.2.2.2.2.2.2.1

/-- Proves `MprotectTablesCounted`. -/
public theorem mprotectTablesCounted : MprotectTablesCounted :=
  fun _ _ h e => (mprotect_step h e).2.2.2.2.2.2.2.2.1

/-- Proves `MprotectPendingSwept`. -/
public theorem mprotectPendingSwept : MprotectPendingSwept :=
  fun _ _ h e => (mprotect_step h e).2.2.2.2.2.2.2.2.2.1

/-- Proves `MprotectCursorSettled`. -/
public theorem mprotectCursorSettled : MprotectCursorSettled :=
  fun _ _ h e => (mprotect_step h e).2.2.2.2.2.2.2.2.2.2

/-- Proves `ReleaseWellFormed`. -/
public theorem releaseWellFormed : ReleaseWellFormed :=
  fun _ _ h e => (release_step h e).1

/-- Proves `ReleaseRegionsDisjoint`. -/
public theorem releaseRegionsDisjoint : ReleaseRegionsDisjoint :=
  fun _ _ h e => (release_step h e).2.1

/-- Proves `ReleaseOneHolder`. -/
public theorem releaseOneHolder : ReleaseOneHolder :=
  fun _ _ h e => (release_step h e).2.2.1

/-- Proves `ReleaseFreeFramesZero`. -/
public theorem releaseFreeFramesZero : ReleaseFreeFramesZero :=
  fun _ _ h e => (release_step h e).2.2.2.1

/-- Proves `ReleaseLeavesHeld`. -/
public theorem releaseLeavesHeld : ReleaseLeavesHeld :=
  fun _ _ h e => (release_step h e).2.2.2.2.1

/-- Proves `ReleaseCommittedMapped`. -/
public theorem releaseCommittedMapped : ReleaseCommittedMapped :=
  fun _ _ h e => (release_step h e).2.2.2.2.2.1

/-- Proves `ReleaseCountsExact`. -/
public theorem releaseCountsExact : ReleaseCountsExact :=
  fun _ _ h e => (release_step h e).2.2.2.2.2.2.1

/-- Proves `ReleaseUsageCounted`. -/
public theorem releaseUsageCounted : ReleaseUsageCounted :=
  fun _ _ h e => (release_step h e).2.2.2.2.2.2.2.1

/-- Proves `ReleaseTablesCounted`. -/
public theorem releaseTablesCounted : ReleaseTablesCounted :=
  fun _ _ h e => (release_step h e).2.2.2.2.2.2.2.2.1

/-- Proves `ReleasePendingSwept`. -/
public theorem releasePendingSwept : ReleasePendingSwept :=
  fun _ _ h e => (release_step h e).2.2.2.2.2.2.2.2.2.1

/-- Proves `ReleaseCursorSettled`. -/
public theorem releaseCursorSettled : ReleaseCursorSettled :=
  fun _ _ h e => (release_step h e).2.2.2.2.2.2.2.2.2.2

/-- Proves `AcknowledgeWellFormed`. -/
public theorem acknowledgeWellFormed : AcknowledgeWellFormed :=
  fun _ _ h e => (acknowledge_step h e).1

/-- Proves `AcknowledgeRegionsDisjoint`. -/
public theorem acknowledgeRegionsDisjoint : AcknowledgeRegionsDisjoint :=
  fun _ _ h e => (acknowledge_step h e).2.1

/-- Proves `AcknowledgeOneHolder`. -/
public theorem acknowledgeOneHolder : AcknowledgeOneHolder :=
  fun _ _ h e => (acknowledge_step h e).2.2.1

/-- Proves `AcknowledgeFreeFramesZero`. -/
public theorem acknowledgeFreeFramesZero : AcknowledgeFreeFramesZero :=
  fun _ _ h e => (acknowledge_step h e).2.2.2.1

/-- Proves `AcknowledgeLeavesHeld`. -/
public theorem acknowledgeLeavesHeld : AcknowledgeLeavesHeld :=
  fun _ _ h e => (acknowledge_step h e).2.2.2.2.1

/-- Proves `AcknowledgeCommittedMapped`. -/
public theorem acknowledgeCommittedMapped : AcknowledgeCommittedMapped :=
  fun _ _ h e => (acknowledge_step h e).2.2.2.2.2.1

/-- Proves `AcknowledgeCountsExact`. -/
public theorem acknowledgeCountsExact : AcknowledgeCountsExact :=
  fun _ _ h e => (acknowledge_step h e).2.2.2.2.2.2.1

/-- Proves `AcknowledgeUsageCounted`. -/
public theorem acknowledgeUsageCounted : AcknowledgeUsageCounted :=
  fun _ _ h e => (acknowledge_step h e).2.2.2.2.2.2.2.1

/-- Proves `AcknowledgeTablesCounted`. -/
public theorem acknowledgeTablesCounted : AcknowledgeTablesCounted :=
  fun _ _ h e => (acknowledge_step h e).2.2.2.2.2.2.2.2.1

/-- Proves `AcknowledgePendingSwept`. -/
public theorem acknowledgePendingSwept : AcknowledgePendingSwept :=
  fun _ _ h e => (acknowledge_step h e).2.2.2.2.2.2.2.2.2.1

/-- Proves `AcknowledgeCursorSettled`. -/
public theorem acknowledgeCursorSettled : AcknowledgeCursorSettled :=
  fun _ _ h e => (acknowledge_step h e).2.2.2.2.2.2.2.2.2.2

/-- Proves `RevokeStepWellFormed`. -/
public theorem revokeStepWellFormed : RevokeStepWellFormed :=
  fun _ _ h e => (revokeStep_step h e).1

/-- Proves `RevokeStepRegionsDisjoint`. -/
public theorem revokeStepRegionsDisjoint : RevokeStepRegionsDisjoint :=
  fun _ _ h e => (revokeStep_step h e).2.1

/-- Proves `RevokeStepOneHolder`. -/
public theorem revokeStepOneHolder : RevokeStepOneHolder :=
  fun _ _ h e => (revokeStep_step h e).2.2.1

/-- Proves `RevokeStepFreeFramesZero`. -/
public theorem revokeStepFreeFramesZero : RevokeStepFreeFramesZero :=
  fun _ _ h e => (revokeStep_step h e).2.2.2.1

/-- Proves `RevokeStepLeavesHeld`. -/
public theorem revokeStepLeavesHeld : RevokeStepLeavesHeld :=
  fun _ _ h e => (revokeStep_step h e).2.2.2.2.1

/-- Proves `RevokeStepCommittedMapped`. -/
public theorem revokeStepCommittedMapped : RevokeStepCommittedMapped :=
  fun _ _ h e => (revokeStep_step h e).2.2.2.2.2.1

/-- Proves `RevokeStepCountsExact`. -/
public theorem revokeStepCountsExact : RevokeStepCountsExact :=
  fun _ _ h e => (revokeStep_step h e).2.2.2.2.2.2.1

/-- Proves `RevokeStepUsageCounted`. -/
public theorem revokeStepUsageCounted : RevokeStepUsageCounted :=
  fun _ _ h e => (revokeStep_step h e).2.2.2.2.2.2.2.1

/-- Proves `RevokeStepTablesCounted`. -/
public theorem revokeStepTablesCounted : RevokeStepTablesCounted :=
  fun _ _ h e => (revokeStep_step h e).2.2.2.2.2.2.2.2.1

/-- Proves `RevokeStepPendingSwept`. -/
public theorem revokeStepPendingSwept : RevokeStepPendingSwept :=
  fun _ _ h e => (revokeStep_step h e).2.2.2.2.2.2.2.2.2.1

/-- Proves `RevokeStepCursorSettled`. -/
public theorem revokeStepCursorSettled : RevokeStepCursorSettled :=
  fun _ _ h e => (revokeStep_step h e).2.2.2.2.2.2.2.2.2.2

/-- Proves `OtherWellFormed`. -/
public theorem otherWellFormed : OtherWellFormed :=
  fun _ _ h e => (other_holds h e).1

/-- Proves `OtherRegionsDisjoint`. -/
public theorem otherRegionsDisjoint : OtherRegionsDisjoint :=
  fun _ _ h e => (other_holds h e).2.1

/-- Proves `OtherOneHolder`. -/
public theorem otherOneHolder : OtherOneHolder :=
  fun _ _ h e => (other_holds h e).2.2.1

/-- Proves `OtherFreeFramesZero`. -/
public theorem otherFreeFramesZero : OtherFreeFramesZero :=
  fun _ _ h e => (other_holds h e).2.2.2.1

/-- Proves `OtherLeavesHeld`. -/
public theorem otherLeavesHeld : OtherLeavesHeld :=
  fun _ _ h e => (other_holds h e).2.2.2.2.1

/-- Proves `OtherCommittedMapped`. -/
public theorem otherCommittedMapped : OtherCommittedMapped :=
  fun _ _ h e => (other_holds h e).2.2.2.2.2.1

/-- Proves `OtherCountsExact`. -/
public theorem otherCountsExact : OtherCountsExact :=
  fun _ _ h e => (other_holds h e).2.2.2.2.2.2.1

/-- Proves `OtherUsageCounted`. -/
public theorem otherUsageCounted : OtherUsageCounted :=
  fun _ _ h e => (other_holds h e).2.2.2.2.2.2.2.1

/-- Proves `OtherTablesCounted`. -/
public theorem otherTablesCounted : OtherTablesCounted :=
  fun _ _ h e => (other_holds h e).2.2.2.2.2.2.2.2.1

/-- Proves `OtherPendingSwept`. -/
public theorem otherPendingSwept : OtherPendingSwept :=
  fun _ _ h e => (other_holds h e).2.2.2.2.2.2.2.2.2.1

/-- Proves `OtherCursorSettled`. -/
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

/-- Proves `ReachableHolds`. -/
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
