module

public import Krepi.SpecProperties.Ipc.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Ipc.IpcBootLemmas
import Krepi.Proofs.Ipc.InitEndpointLemmas

/-!
# IPC: proofs of the invariants of the entries

One theorem for each registered statement of
`Krepi.SpecProperties.Ipc.Invariants` about the invariants of the state of
the component, whose type is exactly that statement, in the order of that
module: the establishment of each invariant by the boot; and for each of the
seven write entries, that it keeps the state well-formed and each functional
invariant, on a well-formed state where all of them hold, from a call with
the premises that its composer checks.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Ipc.Invariants

open Krepi.SpecProperties.Ipc

/-- Proves `BootWellFormed`. -/
public theorem bootWellFormed : BootWellFormed := fun _ h => IpcBootLemmas.boot_wellFormed h

/-- Proves `BootRootBooted`. -/
public theorem bootRootBooted : BootRootBooted := fun _ h => (IpcBootLemmas.boot_holds h).1

/-- Proves `BootOwnersDistinct`. -/
public theorem bootOwnersDistinct : BootOwnersDistinct :=
  fun _ h => (IpcBootLemmas.boot_holds h).2.1

/-- Proves `BootQueuesLinked`. -/
public theorem bootQueuesLinked : BootQueuesLinked := fun _ h => (IpcBootLemmas.boot_holds h).2.2.1

/-- Proves `BootReceiversWait`. -/
public theorem bootReceiversWait : BootReceiversWait :=
  fun _ h => (IpcBootLemmas.boot_holds h).2.2.2.1

/-- Proves `BootCallsWait`. -/
public theorem bootCallsWait : BootCallsWait := fun _ h => (IpcBootLemmas.boot_holds h).2.2.2.2.1

/-- Proves `BootWaitsBlock`. -/
public theorem bootWaitsBlock : BootWaitsBlock :=
  fun _ h => (IpcBootLemmas.boot_holds h).2.2.2.2.2.1

/-- Proves `BootServingMatches`. -/
public theorem bootServingMatches : BootServingMatches :=
  fun _ h => (IpcBootLemmas.boot_holds h).2.2.2.2.2.2.1

/-- Proves `BootLoansFollowCalls`. -/
public theorem bootLoansFollowCalls : BootLoansFollowCalls :=
  fun _ h => (IpcBootLemmas.boot_holds h).2.2.2.2.2.2.2.1

/-- Proves `BootAcyclic`. -/
public theorem bootAcyclic : BootAcyclic :=
  fun _ h => (IpcBootLemmas.boot_holds h).2.2.2.2.2.2.2.2.1

/-- Proves `BootRepliesHeld`. -/
public theorem bootRepliesHeld : BootRepliesHeld :=
  fun _ h => (IpcBootLemmas.boot_holds h).2.2.2.2.2.2.2.2.2

/-- Proves `BootTransfersCommitted`. -/
public theorem bootTransfersCommitted : BootTransfersCommitted :=
  fun _ h => IpcBootLemmas.boot_transfersCommitted h

/-- Proves `InitEndpointWellFormed`. -/
public theorem initEndpointWellFormed : InitEndpointWellFormed :=
  fun _ _ hw _ h => InitEndpointLemmas.initEndpoint_wellFormed hw h

/-- Proves `InitEndpointRootBooted`. -/
public theorem initEndpointRootBooted : InitEndpointRootBooted :=
  fun _ _ hw hh h => (InitEndpointLemmas.initEndpoint_holds hw hh h).1

/-- Proves `InitEndpointOwnersDistinct`. -/
public theorem initEndpointOwnersDistinct : InitEndpointOwnersDistinct :=
  fun _ _ hw hh h => (InitEndpointLemmas.initEndpoint_holds hw hh h).2.1

/-- Proves `InitEndpointQueuesLinked`. -/
public theorem initEndpointQueuesLinked : InitEndpointQueuesLinked :=
  fun _ _ hw hh h => (InitEndpointLemmas.initEndpoint_holds hw hh h).2.2.1

/-- Proves `InitEndpointReceiversWait`. -/
public theorem initEndpointReceiversWait : InitEndpointReceiversWait :=
  fun _ _ hw hh h => (InitEndpointLemmas.initEndpoint_holds hw hh h).2.2.2.1

/-- Proves `InitEndpointCallsWait`. -/
public theorem initEndpointCallsWait : InitEndpointCallsWait :=
  fun _ _ hw hh h => (InitEndpointLemmas.initEndpoint_holds hw hh h).2.2.2.2.1

/-- Proves `InitEndpointWaitsBlock`. -/
public theorem initEndpointWaitsBlock : InitEndpointWaitsBlock :=
  fun _ _ hw hh h => (InitEndpointLemmas.initEndpoint_holds hw hh h).2.2.2.2.2.1

/-- Proves `InitEndpointServingMatches`. -/
public theorem initEndpointServingMatches : InitEndpointServingMatches :=
  fun _ _ hw hh h => (InitEndpointLemmas.initEndpoint_holds hw hh h).2.2.2.2.2.2.1

/-- Proves `InitEndpointLoansFollowCalls`. -/
public theorem initEndpointLoansFollowCalls : InitEndpointLoansFollowCalls :=
  fun _ _ hw hh h => (InitEndpointLemmas.initEndpoint_holds hw hh h).2.2.2.2.2.2.2.1

/-- Proves `InitEndpointAcyclic`. -/
public theorem initEndpointAcyclic : InitEndpointAcyclic :=
  fun _ _ hw hh h => (InitEndpointLemmas.initEndpoint_holds hw hh h).2.2.2.2.2.2.2.2.1

/-- Proves `InitEndpointRepliesHeld`. -/
public theorem initEndpointRepliesHeld : InitEndpointRepliesHeld :=
  fun _ _ hw hh h => (InitEndpointLemmas.initEndpoint_holds hw hh h).2.2.2.2.2.2.2.2.2

/-- Proves `InitEndpointTransfersCommitted`. -/
public theorem initEndpointTransfersCommitted : InitEndpointTransfersCommitted :=
  fun _ _ _ _ ht h => InitEndpointLemmas.initEndpoint_transfersCommitted ht h

/-- Proves `CallWellFormed`. -/
public theorem callWellFormed : CallWellFormed := by
  sorry

/-- Proves `CallRootBooted`. -/
public theorem callRootBooted : CallRootBooted := by
  sorry

/-- Proves `CallOwnersDistinct`. -/
public theorem callOwnersDistinct : CallOwnersDistinct := by
  sorry

/-- Proves `CallQueuesLinked`. -/
public theorem callQueuesLinked : CallQueuesLinked := by
  sorry

/-- Proves `CallReceiversWait`. -/
public theorem callReceiversWait : CallReceiversWait := by
  sorry

/-- Proves `CallCallsWait`. -/
public theorem callCallsWait : CallCallsWait := by
  sorry

/-- Proves `CallWaitsBlock`. -/
public theorem callWaitsBlock : CallWaitsBlock := by
  sorry

/-- Proves `CallServingMatches`. -/
public theorem callServingMatches : CallServingMatches := by
  sorry

/-- Proves `CallLoansFollowCalls`. -/
public theorem callLoansFollowCalls : CallLoansFollowCalls := by
  sorry

/-- Proves `CallAcyclic`. -/
public theorem callAcyclic : CallAcyclic := by
  sorry

/-- Proves `CallRepliesHeld`. -/
public theorem callRepliesHeld : CallRepliesHeld := by
  sorry

/-- Proves `CallTransfersCommitted`. -/
public theorem callTransfersCommitted : CallTransfersCommitted := by
  sorry

/-- Proves `ReceiveWellFormed`. -/
public theorem receiveWellFormed : ReceiveWellFormed := by
  sorry

/-- Proves `ReceiveRootBooted`. -/
public theorem receiveRootBooted : ReceiveRootBooted := by
  sorry

/-- Proves `ReceiveOwnersDistinct`. -/
public theorem receiveOwnersDistinct : ReceiveOwnersDistinct := by
  sorry

/-- Proves `ReceiveQueuesLinked`. -/
public theorem receiveQueuesLinked : ReceiveQueuesLinked := by
  sorry

/-- Proves `ReceiveReceiversWait`. -/
public theorem receiveReceiversWait : ReceiveReceiversWait := by
  sorry

/-- Proves `ReceiveCallsWait`. -/
public theorem receiveCallsWait : ReceiveCallsWait := by
  sorry

/-- Proves `ReceiveWaitsBlock`. -/
public theorem receiveWaitsBlock : ReceiveWaitsBlock := by
  sorry

/-- Proves `ReceiveServingMatches`. -/
public theorem receiveServingMatches : ReceiveServingMatches := by
  sorry

/-- Proves `ReceiveLoansFollowCalls`. -/
public theorem receiveLoansFollowCalls : ReceiveLoansFollowCalls := by
  sorry

/-- Proves `ReceiveAcyclic`. -/
public theorem receiveAcyclic : ReceiveAcyclic := by
  sorry

/-- Proves `ReceiveRepliesHeld`. -/
public theorem receiveRepliesHeld : ReceiveRepliesHeld := by
  sorry

/-- Proves `ReceiveTransfersCommitted`. -/
public theorem receiveTransfersCommitted : ReceiveTransfersCommitted := by
  sorry

/-- Proves `ReplyWellFormed`. -/
public theorem replyWellFormed : ReplyWellFormed := by
  sorry

/-- Proves `ReplyRootBooted`. -/
public theorem replyRootBooted : ReplyRootBooted := by
  sorry

/-- Proves `ReplyOwnersDistinct`. -/
public theorem replyOwnersDistinct : ReplyOwnersDistinct := by
  sorry

/-- Proves `ReplyQueuesLinked`. -/
public theorem replyQueuesLinked : ReplyQueuesLinked := by
  sorry

/-- Proves `ReplyReceiversWait`. -/
public theorem replyReceiversWait : ReplyReceiversWait := by
  sorry

/-- Proves `ReplyCallsWait`. -/
public theorem replyCallsWait : ReplyCallsWait := by
  sorry

/-- Proves `ReplyWaitsBlock`. -/
public theorem replyWaitsBlock : ReplyWaitsBlock := by
  sorry

/-- Proves `ReplyServingMatches`. -/
public theorem replyServingMatches : ReplyServingMatches := by
  sorry

/-- Proves `ReplyLoansFollowCalls`. -/
public theorem replyLoansFollowCalls : ReplyLoansFollowCalls := by
  sorry

/-- Proves `ReplyAcyclic`. -/
public theorem replyAcyclic : ReplyAcyclic := by
  sorry

/-- Proves `ReplyRepliesHeld`. -/
public theorem replyRepliesHeld : ReplyRepliesHeld := by
  sorry

/-- Proves `ReplyTransfersCommitted`. -/
public theorem replyTransfersCommitted : ReplyTransfersCommitted := by
  sorry

/-- Proves `SettleWellFormed`. -/
public theorem settleWellFormed : SettleWellFormed := by
  sorry

/-- Proves `SettleRootBooted`. -/
public theorem settleRootBooted : SettleRootBooted := by
  sorry

/-- Proves `SettleOwnersDistinct`. -/
public theorem settleOwnersDistinct : SettleOwnersDistinct := by
  sorry

/-- Proves `SettleQueuesLinked`. -/
public theorem settleQueuesLinked : SettleQueuesLinked := by
  sorry

/-- Proves `SettleReceiversWait`. -/
public theorem settleReceiversWait : SettleReceiversWait := by
  sorry

/-- Proves `SettleCallsWait`. -/
public theorem settleCallsWait : SettleCallsWait := by
  sorry

/-- Proves `SettleWaitsBlock`. -/
public theorem settleWaitsBlock : SettleWaitsBlock := by
  sorry

/-- Proves `SettleServingMatches`. -/
public theorem settleServingMatches : SettleServingMatches := by
  sorry

/-- Proves `SettleLoansFollowCalls`. -/
public theorem settleLoansFollowCalls : SettleLoansFollowCalls := by
  sorry

/-- Proves `SettleAcyclic`. -/
public theorem settleAcyclic : SettleAcyclic := by
  sorry

/-- Proves `SettleRepliesHeld`. -/
public theorem settleRepliesHeld : SettleRepliesHeld := by
  sorry

/-- Proves `SettleTransfersCommitted`. -/
public theorem settleTransfersCommitted : SettleTransfersCommitted := by
  sorry

/-- Proves `ReplyDeletedWellFormed`. -/
public theorem replyDeletedWellFormed : ReplyDeletedWellFormed := by
  sorry

/-- Proves `ReplyDeletedRootBooted`. -/
public theorem replyDeletedRootBooted : ReplyDeletedRootBooted := by
  sorry

/-- Proves `ReplyDeletedOwnersDistinct`. -/
public theorem replyDeletedOwnersDistinct : ReplyDeletedOwnersDistinct := by
  sorry

/-- Proves `ReplyDeletedQueuesLinked`. -/
public theorem replyDeletedQueuesLinked : ReplyDeletedQueuesLinked := by
  sorry

/-- Proves `ReplyDeletedReceiversWait`. -/
public theorem replyDeletedReceiversWait : ReplyDeletedReceiversWait := by
  sorry

/-- Proves `ReplyDeletedCallsWait`. -/
public theorem replyDeletedCallsWait : ReplyDeletedCallsWait := by
  sorry

/-- Proves `ReplyDeletedWaitsBlock`. -/
public theorem replyDeletedWaitsBlock : ReplyDeletedWaitsBlock := by
  sorry

/-- Proves `ReplyDeletedServingMatches`. -/
public theorem replyDeletedServingMatches : ReplyDeletedServingMatches := by
  sorry

/-- Proves `ReplyDeletedLoansFollowCalls`. -/
public theorem replyDeletedLoansFollowCalls : ReplyDeletedLoansFollowCalls := by
  sorry

/-- Proves `ReplyDeletedAcyclic`. -/
public theorem replyDeletedAcyclic : ReplyDeletedAcyclic := by
  sorry

/-- Proves `ReplyDeletedRepliesHeld`. -/
public theorem replyDeletedRepliesHeld : ReplyDeletedRepliesHeld := by
  sorry

/-- Proves `ReplyDeletedTransfersCommitted`. -/
public theorem replyDeletedTransfersCommitted : ReplyDeletedTransfersCommitted := by
  sorry

/-- Proves `DrainStepWellFormed`. -/
public theorem drainStepWellFormed : DrainStepWellFormed := by
  sorry

/-- Proves `DrainStepRootBooted`. -/
public theorem drainStepRootBooted : DrainStepRootBooted := by
  sorry

/-- Proves `DrainStepOwnersDistinct`. -/
public theorem drainStepOwnersDistinct : DrainStepOwnersDistinct := by
  sorry

/-- Proves `DrainStepQueuesLinked`. -/
public theorem drainStepQueuesLinked : DrainStepQueuesLinked := by
  sorry

/-- Proves `DrainStepReceiversWait`. -/
public theorem drainStepReceiversWait : DrainStepReceiversWait := by
  sorry

/-- Proves `DrainStepCallsWait`. -/
public theorem drainStepCallsWait : DrainStepCallsWait := by
  sorry

/-- Proves `DrainStepWaitsBlock`. -/
public theorem drainStepWaitsBlock : DrainStepWaitsBlock := by
  sorry

/-- Proves `DrainStepServingMatches`. -/
public theorem drainStepServingMatches : DrainStepServingMatches := by
  sorry

/-- Proves `DrainStepLoansFollowCalls`. -/
public theorem drainStepLoansFollowCalls : DrainStepLoansFollowCalls := by
  sorry

/-- Proves `DrainStepAcyclic`. -/
public theorem drainStepAcyclic : DrainStepAcyclic := by
  sorry

/-- Proves `DrainStepRepliesHeld`. -/
public theorem drainStepRepliesHeld : DrainStepRepliesHeld := by
  sorry

/-- Proves `DrainStepTransfersCommitted`. -/
public theorem drainStepTransfersCommitted : DrainStepTransfersCommitted := by
  sorry

end Krepi.Proofs.Ipc.Invariants
