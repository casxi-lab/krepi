module

public import Krepi.SpecProperties.Ipc.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Ipc.IpcBootLemmas
import Krepi.Proofs.Ipc.InitEndpointLemmas
import Krepi.Proofs.Ipc.SettleLemmas
import Krepi.Proofs.Ipc.ComposedLemmas
import Krepi.Proofs.Ipc.CallLemmas
import Krepi.Proofs.Ipc.ReplyEntryLemmas
import Krepi.Proofs.Ipc.ReceiveLemmas

/-!
# IPC: proofs of the invariants of the entries

One theorem for each registered statement of
`Krepi.SpecProperties.Ipc.Invariants` about the invariants of the state of
the component, whose type is exactly that statement, in the order of that
module: the establishment of each invariant by the boot; and for each of the
seven write entries, that it keeps the state well-formed and each functional
invariant, on a well-formed state where all of them hold, from a call with
the premises that its composer checks.

Every theorem here is proved, from the lemmas of
`Krepi.Proofs.Ipc.IpcBootLemmas` (the boot) and of one helper module for
each write entry: `Krepi.Proofs.Ipc.InitEndpointLemmas`,
`Krepi.Proofs.Ipc.CallLemmas`, `Krepi.Proofs.Ipc.ReceiveLemmas`,
`Krepi.Proofs.Ipc.ReplyEntryLemmas` and `Krepi.Proofs.Ipc.SettleLemmas`
(`settle`, `reply_deleted` and `drain_step`); the lemmas of
`Krepi.Proofs.Ipc.ComposedLemmas` give the booted root after `receive`,
`reply`, `settle`, `reply_deleted` and `drain_step`. No proof module imports
this one; lemmas that several proof modules share go into modules of their
own that hold no registered theorem. Mathlib is imported so that the gate
counts the heartbeats of each theorem. No feature document covers the
component, so the theorems name no feature ID.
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
public theorem callWellFormed : CallWellFormed :=
  fun _ _ hw hh h => (CallLemmas.call_all hw hh h).1

/-- Proves `CallRootBooted`. -/
public theorem callRootBooted : CallRootBooted :=
  fun _ _ hw hh h => (CallLemmas.call_all hw hh h).2.1.1

/-- Proves `CallOwnersDistinct`. -/
public theorem callOwnersDistinct : CallOwnersDistinct :=
  fun _ _ hw hh h => (CallLemmas.call_all hw hh h).2.1.2.1

/-- Proves `CallQueuesLinked`. -/
public theorem callQueuesLinked : CallQueuesLinked :=
  fun _ _ hw hh h => (CallLemmas.call_all hw hh h).2.1.2.2.1

/-- Proves `CallReceiversWait`. -/
public theorem callReceiversWait : CallReceiversWait :=
  fun _ _ hw hh h => (CallLemmas.call_all hw hh h).2.1.2.2.2.1

/-- Proves `CallCallsWait`. -/
public theorem callCallsWait : CallCallsWait :=
  fun _ _ hw hh h => (CallLemmas.call_all hw hh h).2.1.2.2.2.2.1

/-- Proves `CallWaitsBlock`. -/
public theorem callWaitsBlock : CallWaitsBlock :=
  fun _ _ hw hh h => (CallLemmas.call_all hw hh h).2.1.2.2.2.2.2.1

/-- Proves `CallServingMatches`. -/
public theorem callServingMatches : CallServingMatches :=
  fun _ _ hw hh h => (CallLemmas.call_all hw hh h).2.1.2.2.2.2.2.2.1

/-- Proves `CallLoansFollowCalls`. -/
public theorem callLoansFollowCalls : CallLoansFollowCalls :=
  fun _ _ hw hh h => (CallLemmas.call_all hw hh h).2.1.2.2.2.2.2.2.2.1

/-- Proves `CallAcyclic`. -/
public theorem callAcyclic : CallAcyclic :=
  fun _ _ hw hh h => (CallLemmas.call_all hw hh h).2.1.2.2.2.2.2.2.2.2.1

/-- Proves `CallRepliesHeld`. -/
public theorem callRepliesHeld : CallRepliesHeld :=
  fun _ _ hw hh h => (CallLemmas.call_all hw hh h).2.1.2.2.2.2.2.2.2.2.2

/-- Proves `CallTransfersCommitted`. -/
public theorem callTransfersCommitted : CallTransfersCommitted :=
  fun _ _ hw hh ht h => (CallLemmas.call_all hw hh h).2.2 ht

/-- Proves `ReceiveWellFormed`. -/
public theorem receiveWellFormed : ReceiveWellFormed :=
  fun _ _ hw hh h => (ReceiveLemmas.receive_all hw hh h).1

/-- Proves `ReceiveRootBooted`. -/
public theorem receiveRootBooted : ReceiveRootBooted :=
  fun _ _ _ hh h => ((ComposedLemmas.step_moves h).projects hh.1).2

/-- Proves `ReceiveOwnersDistinct`. -/
public theorem receiveOwnersDistinct : ReceiveOwnersDistinct :=
  fun _ _ hw hh h => (ReceiveLemmas.receive_all hw hh h).2.1.2.1

/-- Proves `ReceiveQueuesLinked`. -/
public theorem receiveQueuesLinked : ReceiveQueuesLinked :=
  fun _ _ hw hh h => (ReceiveLemmas.receive_all hw hh h).2.1.2.2.1

/-- Proves `ReceiveReceiversWait`. -/
public theorem receiveReceiversWait : ReceiveReceiversWait :=
  fun _ _ hw hh h => (ReceiveLemmas.receive_all hw hh h).2.1.2.2.2.1

/-- Proves `ReceiveCallsWait`. -/
public theorem receiveCallsWait : ReceiveCallsWait :=
  fun _ _ hw hh h => (ReceiveLemmas.receive_all hw hh h).2.1.2.2.2.2.1

/-- Proves `ReceiveWaitsBlock`. -/
public theorem receiveWaitsBlock : ReceiveWaitsBlock :=
  fun _ _ hw hh h => (ReceiveLemmas.receive_all hw hh h).2.1.2.2.2.2.2.1

/-- Proves `ReceiveServingMatches`. -/
public theorem receiveServingMatches : ReceiveServingMatches :=
  fun _ _ hw hh h => (ReceiveLemmas.receive_all hw hh h).2.1.2.2.2.2.2.2.1

/-- Proves `ReceiveLoansFollowCalls`. -/
public theorem receiveLoansFollowCalls : ReceiveLoansFollowCalls :=
  fun _ _ hw hh h => (ReceiveLemmas.receive_all hw hh h).2.1.2.2.2.2.2.2.2.1

/-- Proves `ReceiveAcyclic`. -/
public theorem receiveAcyclic : ReceiveAcyclic :=
  fun _ _ hw hh h => (ReceiveLemmas.receive_all hw hh h).2.1.2.2.2.2.2.2.2.2.1

/-- Proves `ReceiveRepliesHeld`. -/
public theorem receiveRepliesHeld : ReceiveRepliesHeld :=
  fun _ _ hw hh h => (ReceiveLemmas.receive_all hw hh h).2.1.2.2.2.2.2.2.2.2.2

/-- Proves `ReceiveTransfersCommitted`. -/
public theorem receiveTransfersCommitted : ReceiveTransfersCommitted :=
  fun _ _ hw hh ht h => (ReceiveLemmas.receive_all hw hh h).2.2 ht

/-- Proves `ReplyWellFormed`. -/
public theorem replyWellFormed : ReplyWellFormed :=
  fun _ _ hw hh h => ReplyEntryLemmas.reply_wellFormed hw hh h

/-- Proves `ReplyRootBooted`. -/
public theorem replyRootBooted : ReplyRootBooted :=
  fun _ _ _ hh h => ((ComposedLemmas.step_moves h).projects hh.1).2

/-- Proves `ReplyOwnersDistinct`. -/
public theorem replyOwnersDistinct : ReplyOwnersDistinct :=
  fun _ _ hw hh h => (ReplyEntryLemmas.reply_holds hw hh h).2.1

/-- Proves `ReplyQueuesLinked`. -/
public theorem replyQueuesLinked : ReplyQueuesLinked :=
  fun _ _ hw hh h => (ReplyEntryLemmas.reply_holds hw hh h).2.2.1

/-- Proves `ReplyReceiversWait`. -/
public theorem replyReceiversWait : ReplyReceiversWait :=
  fun _ _ hw hh h => (ReplyEntryLemmas.reply_holds hw hh h).2.2.2.1

/-- Proves `ReplyCallsWait`. -/
public theorem replyCallsWait : ReplyCallsWait :=
  fun _ _ hw hh h => (ReplyEntryLemmas.reply_holds hw hh h).2.2.2.2.1

/-- Proves `ReplyWaitsBlock`. -/
public theorem replyWaitsBlock : ReplyWaitsBlock :=
  fun _ _ hw hh h => (ReplyEntryLemmas.reply_holds hw hh h).2.2.2.2.2.1

/-- Proves `ReplyServingMatches`. -/
public theorem replyServingMatches : ReplyServingMatches :=
  fun _ _ hw hh h => (ReplyEntryLemmas.reply_holds hw hh h).2.2.2.2.2.2.1

/-- Proves `ReplyLoansFollowCalls`. -/
public theorem replyLoansFollowCalls : ReplyLoansFollowCalls :=
  fun _ _ hw hh h => (ReplyEntryLemmas.reply_holds hw hh h).2.2.2.2.2.2.2.1

/-- Proves `ReplyAcyclic`. -/
public theorem replyAcyclic : ReplyAcyclic :=
  fun _ _ hw hh h => (ReplyEntryLemmas.reply_holds hw hh h).2.2.2.2.2.2.2.2.1

/-- Proves `ReplyRepliesHeld`. -/
public theorem replyRepliesHeld : ReplyRepliesHeld :=
  fun _ _ hw hh h => (ReplyEntryLemmas.reply_holds hw hh h).2.2.2.2.2.2.2.2.2

/-- Proves `ReplyTransfersCommitted`. -/
public theorem replyTransfersCommitted : ReplyTransfersCommitted :=
  fun _ _ hw hh ht h => ReplyEntryLemmas.reply_transfersCommitted hw hh ht h

/-- Proves `SettleWellFormed`. -/
public theorem settleWellFormed : SettleWellFormed :=
  fun _ _ hw hh h => SettleLemmas.settle_wellFormed hw hh h

/-- Proves `SettleRootBooted`. -/
public theorem settleRootBooted : SettleRootBooted :=
  fun _ _ _ hh h => ((ComposedLemmas.step_moves h).projects hh.1).2

/-- Proves `SettleOwnersDistinct`. -/
public theorem settleOwnersDistinct : SettleOwnersDistinct :=
  fun _ _ hw hh h => (SettleLemmas.settle_holds hw hh h).2.1

/-- Proves `SettleQueuesLinked`. -/
public theorem settleQueuesLinked : SettleQueuesLinked :=
  fun _ _ hw hh h => (SettleLemmas.settle_holds hw hh h).2.2.1

/-- Proves `SettleReceiversWait`. -/
public theorem settleReceiversWait : SettleReceiversWait :=
  fun _ _ hw hh h => (SettleLemmas.settle_holds hw hh h).2.2.2.1

/-- Proves `SettleCallsWait`. -/
public theorem settleCallsWait : SettleCallsWait :=
  fun _ _ hw hh h => (SettleLemmas.settle_holds hw hh h).2.2.2.2.1

/-- Proves `SettleWaitsBlock`. -/
public theorem settleWaitsBlock : SettleWaitsBlock :=
  fun _ _ hw hh h => (SettleLemmas.settle_holds hw hh h).2.2.2.2.2.1

/-- Proves `SettleServingMatches`. -/
public theorem settleServingMatches : SettleServingMatches :=
  fun _ _ hw hh h => (SettleLemmas.settle_holds hw hh h).2.2.2.2.2.2.1

/-- Proves `SettleLoansFollowCalls`. -/
public theorem settleLoansFollowCalls : SettleLoansFollowCalls :=
  fun _ _ hw hh h => (SettleLemmas.settle_holds hw hh h).2.2.2.2.2.2.2.1

/-- Proves `SettleAcyclic`. -/
public theorem settleAcyclic : SettleAcyclic :=
  fun _ _ hw hh h => (SettleLemmas.settle_holds hw hh h).2.2.2.2.2.2.2.2.1

/-- Proves `SettleRepliesHeld`. -/
public theorem settleRepliesHeld : SettleRepliesHeld :=
  fun _ _ hw hh h => (SettleLemmas.settle_holds hw hh h).2.2.2.2.2.2.2.2.2

/-- Proves `SettleTransfersCommitted`. -/
public theorem settleTransfersCommitted : SettleTransfersCommitted :=
  fun _ _ hw hh ht h => SettleLemmas.settle_transfersCommitted hw hh ht h

/-- Proves `ReplyDeletedWellFormed`. -/
public theorem replyDeletedWellFormed : ReplyDeletedWellFormed :=
  fun _ _ hw hh h => SettleLemmas.replyDeleted_wellFormed hw hh h

/-- Proves `ReplyDeletedRootBooted`. -/
public theorem replyDeletedRootBooted : ReplyDeletedRootBooted :=
  fun _ _ _ hh h => ((ComposedLemmas.step_moves h).projects hh.1).2

/-- Proves `ReplyDeletedOwnersDistinct`. -/
public theorem replyDeletedOwnersDistinct : ReplyDeletedOwnersDistinct :=
  fun _ _ hw hh h => (SettleLemmas.replyDeleted_holds hw hh h).2.1

/-- Proves `ReplyDeletedQueuesLinked`. -/
public theorem replyDeletedQueuesLinked : ReplyDeletedQueuesLinked :=
  fun _ _ hw hh h => (SettleLemmas.replyDeleted_holds hw hh h).2.2.1

/-- Proves `ReplyDeletedReceiversWait`. -/
public theorem replyDeletedReceiversWait : ReplyDeletedReceiversWait :=
  fun _ _ hw hh h => (SettleLemmas.replyDeleted_holds hw hh h).2.2.2.1

/-- Proves `ReplyDeletedCallsWait`. -/
public theorem replyDeletedCallsWait : ReplyDeletedCallsWait :=
  fun _ _ hw hh h => (SettleLemmas.replyDeleted_holds hw hh h).2.2.2.2.1

/-- Proves `ReplyDeletedWaitsBlock`. -/
public theorem replyDeletedWaitsBlock : ReplyDeletedWaitsBlock :=
  fun _ _ hw hh h => (SettleLemmas.replyDeleted_holds hw hh h).2.2.2.2.2.1

/-- Proves `ReplyDeletedServingMatches`. -/
public theorem replyDeletedServingMatches : ReplyDeletedServingMatches :=
  fun _ _ hw hh h => (SettleLemmas.replyDeleted_holds hw hh h).2.2.2.2.2.2.1

/-- Proves `ReplyDeletedLoansFollowCalls`. -/
public theorem replyDeletedLoansFollowCalls : ReplyDeletedLoansFollowCalls :=
  fun _ _ hw hh h => (SettleLemmas.replyDeleted_holds hw hh h).2.2.2.2.2.2.2.1

/-- Proves `ReplyDeletedAcyclic`. -/
public theorem replyDeletedAcyclic : ReplyDeletedAcyclic :=
  fun _ _ hw hh h => (SettleLemmas.replyDeleted_holds hw hh h).2.2.2.2.2.2.2.2.1

/-- Proves `ReplyDeletedRepliesHeld`. -/
public theorem replyDeletedRepliesHeld : ReplyDeletedRepliesHeld :=
  fun _ _ hw hh h => (SettleLemmas.replyDeleted_holds hw hh h).2.2.2.2.2.2.2.2.2

/-- Proves `ReplyDeletedTransfersCommitted`. -/
public theorem replyDeletedTransfersCommitted : ReplyDeletedTransfersCommitted :=
  fun _ _ hw hh ht h => SettleLemmas.replyDeleted_transfersCommitted hw hh ht h

/-- Proves `DrainStepWellFormed`. -/
public theorem drainStepWellFormed : DrainStepWellFormed :=
  fun _ _ hw hh h => SettleLemmas.drainStep_wellFormed hw hh h

/-- Proves `DrainStepRootBooted`. -/
public theorem drainStepRootBooted : DrainStepRootBooted :=
  fun _ _ _ hh h => ((ComposedLemmas.step_moves h).projects hh.1).2

/-- Proves `DrainStepOwnersDistinct`. -/
public theorem drainStepOwnersDistinct : DrainStepOwnersDistinct :=
  fun _ _ hw hh h => (SettleLemmas.drainStep_holds hw hh h).2.1

/-- Proves `DrainStepQueuesLinked`. -/
public theorem drainStepQueuesLinked : DrainStepQueuesLinked :=
  fun _ _ hw hh h => (SettleLemmas.drainStep_holds hw hh h).2.2.1

/-- Proves `DrainStepReceiversWait`. -/
public theorem drainStepReceiversWait : DrainStepReceiversWait :=
  fun _ _ hw hh h => (SettleLemmas.drainStep_holds hw hh h).2.2.2.1

/-- Proves `DrainStepCallsWait`. -/
public theorem drainStepCallsWait : DrainStepCallsWait :=
  fun _ _ hw hh h => (SettleLemmas.drainStep_holds hw hh h).2.2.2.2.1

/-- Proves `DrainStepWaitsBlock`. -/
public theorem drainStepWaitsBlock : DrainStepWaitsBlock :=
  fun _ _ hw hh h => (SettleLemmas.drainStep_holds hw hh h).2.2.2.2.2.1

/-- Proves `DrainStepServingMatches`. -/
public theorem drainStepServingMatches : DrainStepServingMatches :=
  fun _ _ hw hh h => (SettleLemmas.drainStep_holds hw hh h).2.2.2.2.2.2.1

/-- Proves `DrainStepLoansFollowCalls`. -/
public theorem drainStepLoansFollowCalls : DrainStepLoansFollowCalls :=
  fun _ _ hw hh h => (SettleLemmas.drainStep_holds hw hh h).2.2.2.2.2.2.2.1

/-- Proves `DrainStepAcyclic`. -/
public theorem drainStepAcyclic : DrainStepAcyclic :=
  fun _ _ hw hh h => (SettleLemmas.drainStep_holds hw hh h).2.2.2.2.2.2.2.2.1

/-- Proves `DrainStepRepliesHeld`. -/
public theorem drainStepRepliesHeld : DrainStepRepliesHeld :=
  fun _ _ hw hh h => (SettleLemmas.drainStep_holds hw hh h).2.2.2.2.2.2.2.2.2

/-- Proves `DrainStepTransfersCommitted`. -/
public theorem drainStepTransfersCommitted : DrainStepTransfersCommitted :=
  fun _ _ hw hh ht h => SettleLemmas.drainStep_transfersCommitted hw hh ht h

end Krepi.Proofs.Ipc.Invariants
