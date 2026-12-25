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
counts the heartbeats of each theorem.
-/

namespace Krepi.Proofs.Ipc.Invariants

open Krepi.SpecProperties.Ipc

/-- Proves `BootWellFormed`. Feature: `krepi.kernel.ipc`. -/
public theorem bootWellFormed : BootWellFormed := fun _ h => IpcBootLemmas.boot_wellFormed h

/-- Proves `BootRootBooted`. Feature: `krepi.kernel.ipc`. -/
public theorem bootRootBooted : BootRootBooted := fun _ h => (IpcBootLemmas.boot_holds h).1

/-- Proves `BootOwnersDistinct`. Feature: `krepi.kernel.ipc`. -/
public theorem bootOwnersDistinct : BootOwnersDistinct :=
  fun _ h => (IpcBootLemmas.boot_holds h).2.1

/-- Proves `BootQueuesLinked`. Feature: `krepi.kernel.ipc`. -/
public theorem bootQueuesLinked : BootQueuesLinked := fun _ h => (IpcBootLemmas.boot_holds h).2.2.1

/-- Proves `BootReceiversWait`. Feature: `krepi.kernel.ipc`. -/
public theorem bootReceiversWait : BootReceiversWait :=
  fun _ h => (IpcBootLemmas.boot_holds h).2.2.2.1

/-- Proves `BootCallsWait`. Feature: `krepi.kernel.ipc`. -/
public theorem bootCallsWait : BootCallsWait := fun _ h => (IpcBootLemmas.boot_holds h).2.2.2.2.1

/-- Proves `BootWaitsBlock`. Feature: `krepi.kernel.ipc`. -/
public theorem bootWaitsBlock : BootWaitsBlock :=
  fun _ h => (IpcBootLemmas.boot_holds h).2.2.2.2.2.1

/-- Proves `BootServingMatches`. Feature: `krepi.kernel.ipc`. -/
public theorem bootServingMatches : BootServingMatches :=
  fun _ h => (IpcBootLemmas.boot_holds h).2.2.2.2.2.2.1

/-- Proves `BootLoansFollowCalls`. Feature: `krepi.kernel.ipc`. -/
public theorem bootLoansFollowCalls : BootLoansFollowCalls :=
  fun _ h => (IpcBootLemmas.boot_holds h).2.2.2.2.2.2.2.1

/-- Proves `BootAcyclic`. Feature: `krepi.kernel.ipc`. -/
public theorem bootAcyclic : BootAcyclic :=
  fun _ h => (IpcBootLemmas.boot_holds h).2.2.2.2.2.2.2.2.1

/-- Proves `BootRepliesHeld`. Feature: `krepi.kernel.ipc`. -/
public theorem bootRepliesHeld : BootRepliesHeld :=
  fun _ h => (IpcBootLemmas.boot_holds h).2.2.2.2.2.2.2.2.2

/-- Proves `BootTransfersCommitted`. Feature: `krepi.kernel.ipc`. -/
public theorem bootTransfersCommitted : BootTransfersCommitted :=
  fun _ h => IpcBootLemmas.boot_transfersCommitted h

/-- Proves `InitEndpointWellFormed`. Feature: `krepi.kernel.ipc`. -/
public theorem initEndpointWellFormed : InitEndpointWellFormed :=
  fun _ _ hw _ h => InitEndpointLemmas.initEndpoint_wellFormed hw h

/-- Proves `InitEndpointRootBooted`. Feature: `krepi.kernel.ipc`. -/
public theorem initEndpointRootBooted : InitEndpointRootBooted :=
  fun _ _ hw hh h => (InitEndpointLemmas.initEndpoint_holds hw hh h).1

/-- Proves `InitEndpointOwnersDistinct`. Feature: `krepi.kernel.ipc`. -/
public theorem initEndpointOwnersDistinct : InitEndpointOwnersDistinct :=
  fun _ _ hw hh h => (InitEndpointLemmas.initEndpoint_holds hw hh h).2.1

/-- Proves `InitEndpointQueuesLinked`. Feature: `krepi.kernel.ipc`. -/
public theorem initEndpointQueuesLinked : InitEndpointQueuesLinked :=
  fun _ _ hw hh h => (InitEndpointLemmas.initEndpoint_holds hw hh h).2.2.1

/-- Proves `InitEndpointReceiversWait`. Feature: `krepi.kernel.ipc`. -/
public theorem initEndpointReceiversWait : InitEndpointReceiversWait :=
  fun _ _ hw hh h => (InitEndpointLemmas.initEndpoint_holds hw hh h).2.2.2.1

/-- Proves `InitEndpointCallsWait`. Feature: `krepi.kernel.ipc`. -/
public theorem initEndpointCallsWait : InitEndpointCallsWait :=
  fun _ _ hw hh h => (InitEndpointLemmas.initEndpoint_holds hw hh h).2.2.2.2.1

/-- Proves `InitEndpointWaitsBlock`. Feature: `krepi.kernel.ipc`. -/
public theorem initEndpointWaitsBlock : InitEndpointWaitsBlock :=
  fun _ _ hw hh h => (InitEndpointLemmas.initEndpoint_holds hw hh h).2.2.2.2.2.1

/-- Proves `InitEndpointServingMatches`. Feature: `krepi.kernel.ipc`. -/
public theorem initEndpointServingMatches : InitEndpointServingMatches :=
  fun _ _ hw hh h => (InitEndpointLemmas.initEndpoint_holds hw hh h).2.2.2.2.2.2.1

/-- Proves `InitEndpointLoansFollowCalls`. Feature: `krepi.kernel.ipc`. -/
public theorem initEndpointLoansFollowCalls : InitEndpointLoansFollowCalls :=
  fun _ _ hw hh h => (InitEndpointLemmas.initEndpoint_holds hw hh h).2.2.2.2.2.2.2.1

/-- Proves `InitEndpointAcyclic`. Feature: `krepi.kernel.ipc`. -/
public theorem initEndpointAcyclic : InitEndpointAcyclic :=
  fun _ _ hw hh h => (InitEndpointLemmas.initEndpoint_holds hw hh h).2.2.2.2.2.2.2.2.1

/-- Proves `InitEndpointRepliesHeld`. Feature: `krepi.kernel.ipc`. -/
public theorem initEndpointRepliesHeld : InitEndpointRepliesHeld :=
  fun _ _ hw hh h => (InitEndpointLemmas.initEndpoint_holds hw hh h).2.2.2.2.2.2.2.2.2

/-- Proves `InitEndpointTransfersCommitted`. Feature: `krepi.kernel.ipc`. -/
public theorem initEndpointTransfersCommitted : InitEndpointTransfersCommitted :=
  fun _ _ _ _ ht h => InitEndpointLemmas.initEndpoint_transfersCommitted ht h

/-- Proves `CallWellFormed`. Feature: `krepi.kernel.ipc`. -/
public theorem callWellFormed : CallWellFormed :=
  fun _ _ hw hh h => (CallLemmas.call_all hw hh h).1

/-- Proves `CallRootBooted`. Feature: `krepi.kernel.ipc`. -/
public theorem callRootBooted : CallRootBooted :=
  fun _ _ hw hh h => (CallLemmas.call_all hw hh h).2.1.1

/-- Proves `CallOwnersDistinct`. Feature: `krepi.kernel.ipc`. -/
public theorem callOwnersDistinct : CallOwnersDistinct :=
  fun _ _ hw hh h => (CallLemmas.call_all hw hh h).2.1.2.1

/-- Proves `CallQueuesLinked`. Feature: `krepi.kernel.ipc`. -/
public theorem callQueuesLinked : CallQueuesLinked :=
  fun _ _ hw hh h => (CallLemmas.call_all hw hh h).2.1.2.2.1

/-- Proves `CallReceiversWait`. Feature: `krepi.kernel.ipc`. -/
public theorem callReceiversWait : CallReceiversWait :=
  fun _ _ hw hh h => (CallLemmas.call_all hw hh h).2.1.2.2.2.1

/-- Proves `CallCallsWait`. Feature: `krepi.kernel.ipc`. -/
public theorem callCallsWait : CallCallsWait :=
  fun _ _ hw hh h => (CallLemmas.call_all hw hh h).2.1.2.2.2.2.1

/-- Proves `CallWaitsBlock`. Feature: `krepi.kernel.ipc`. -/
public theorem callWaitsBlock : CallWaitsBlock :=
  fun _ _ hw hh h => (CallLemmas.call_all hw hh h).2.1.2.2.2.2.2.1

/-- Proves `CallServingMatches`. Feature: `krepi.kernel.ipc`. -/
public theorem callServingMatches : CallServingMatches :=
  fun _ _ hw hh h => (CallLemmas.call_all hw hh h).2.1.2.2.2.2.2.2.1

/-- Proves `CallLoansFollowCalls`. Feature: `krepi.kernel.ipc`. -/
public theorem callLoansFollowCalls : CallLoansFollowCalls :=
  fun _ _ hw hh h => (CallLemmas.call_all hw hh h).2.1.2.2.2.2.2.2.2.1

/-- Proves `CallAcyclic`. Feature: `krepi.kernel.ipc`. -/
public theorem callAcyclic : CallAcyclic :=
  fun _ _ hw hh h => (CallLemmas.call_all hw hh h).2.1.2.2.2.2.2.2.2.2.1

/-- Proves `CallRepliesHeld`. Feature: `krepi.kernel.ipc`. -/
public theorem callRepliesHeld : CallRepliesHeld :=
  fun _ _ hw hh h => (CallLemmas.call_all hw hh h).2.1.2.2.2.2.2.2.2.2.2

/-- Proves `CallTransfersCommitted`. Feature: `krepi.kernel.ipc`. -/
public theorem callTransfersCommitted : CallTransfersCommitted :=
  fun _ _ hw hh ht h => (CallLemmas.call_all hw hh h).2.2 ht

/-- Proves `ReceiveWellFormed`. Feature: `krepi.kernel.ipc`. -/
public theorem receiveWellFormed : ReceiveWellFormed :=
  fun _ _ hw hh h => (ReceiveLemmas.receive_all hw hh h).1

/-- Proves `ReceiveRootBooted`. Feature: `krepi.kernel.ipc`. -/
public theorem receiveRootBooted : ReceiveRootBooted :=
  fun _ _ _ hh h => ((ComposedLemmas.step_moves h).projects hh.1).2

/-- Proves `ReceiveOwnersDistinct`. Feature: `krepi.kernel.ipc`. -/
public theorem receiveOwnersDistinct : ReceiveOwnersDistinct :=
  fun _ _ hw hh h => (ReceiveLemmas.receive_all hw hh h).2.1.2.1

/-- Proves `ReceiveQueuesLinked`. Feature: `krepi.kernel.ipc`. -/
public theorem receiveQueuesLinked : ReceiveQueuesLinked :=
  fun _ _ hw hh h => (ReceiveLemmas.receive_all hw hh h).2.1.2.2.1

/-- Proves `ReceiveReceiversWait`. Feature: `krepi.kernel.ipc`. -/
public theorem receiveReceiversWait : ReceiveReceiversWait :=
  fun _ _ hw hh h => (ReceiveLemmas.receive_all hw hh h).2.1.2.2.2.1

/-- Proves `ReceiveCallsWait`. Feature: `krepi.kernel.ipc`. -/
public theorem receiveCallsWait : ReceiveCallsWait :=
  fun _ _ hw hh h => (ReceiveLemmas.receive_all hw hh h).2.1.2.2.2.2.1

/-- Proves `ReceiveWaitsBlock`. Feature: `krepi.kernel.ipc`. -/
public theorem receiveWaitsBlock : ReceiveWaitsBlock :=
  fun _ _ hw hh h => (ReceiveLemmas.receive_all hw hh h).2.1.2.2.2.2.2.1

/-- Proves `ReceiveServingMatches`. Feature: `krepi.kernel.ipc`. -/
public theorem receiveServingMatches : ReceiveServingMatches :=
  fun _ _ hw hh h => (ReceiveLemmas.receive_all hw hh h).2.1.2.2.2.2.2.2.1

/-- Proves `ReceiveLoansFollowCalls`. Feature: `krepi.kernel.ipc`. -/
public theorem receiveLoansFollowCalls : ReceiveLoansFollowCalls :=
  fun _ _ hw hh h => (ReceiveLemmas.receive_all hw hh h).2.1.2.2.2.2.2.2.2.1

/-- Proves `ReceiveAcyclic`. Feature: `krepi.kernel.ipc`. -/
public theorem receiveAcyclic : ReceiveAcyclic :=
  fun _ _ hw hh h => (ReceiveLemmas.receive_all hw hh h).2.1.2.2.2.2.2.2.2.2.1

/-- Proves `ReceiveRepliesHeld`. Feature: `krepi.kernel.ipc`. -/
public theorem receiveRepliesHeld : ReceiveRepliesHeld :=
  fun _ _ hw hh h => (ReceiveLemmas.receive_all hw hh h).2.1.2.2.2.2.2.2.2.2.2

/-- Proves `ReceiveTransfersCommitted`. Feature: `krepi.kernel.ipc`. -/
public theorem receiveTransfersCommitted : ReceiveTransfersCommitted :=
  fun _ _ hw hh ht h => (ReceiveLemmas.receive_all hw hh h).2.2 ht

/-- Proves `ReplyWellFormed`. Feature: `krepi.kernel.ipc`. -/
public theorem replyWellFormed : ReplyWellFormed :=
  fun _ _ hw hh h => ReplyEntryLemmas.reply_wellFormed hw hh h

/-- Proves `ReplyRootBooted`. Feature: `krepi.kernel.ipc`. -/
public theorem replyRootBooted : ReplyRootBooted :=
  fun _ _ _ hh h => ((ComposedLemmas.step_moves h).projects hh.1).2

/-- Proves `ReplyOwnersDistinct`. Feature: `krepi.kernel.ipc`. -/
public theorem replyOwnersDistinct : ReplyOwnersDistinct :=
  fun _ _ hw hh h => (ReplyEntryLemmas.reply_holds hw hh h).2.1

/-- Proves `ReplyQueuesLinked`. Feature: `krepi.kernel.ipc`. -/
public theorem replyQueuesLinked : ReplyQueuesLinked :=
  fun _ _ hw hh h => (ReplyEntryLemmas.reply_holds hw hh h).2.2.1

/-- Proves `ReplyReceiversWait`. Feature: `krepi.kernel.ipc`. -/
public theorem replyReceiversWait : ReplyReceiversWait :=
  fun _ _ hw hh h => (ReplyEntryLemmas.reply_holds hw hh h).2.2.2.1

/-- Proves `ReplyCallsWait`. Feature: `krepi.kernel.ipc`. -/
public theorem replyCallsWait : ReplyCallsWait :=
  fun _ _ hw hh h => (ReplyEntryLemmas.reply_holds hw hh h).2.2.2.2.1

/-- Proves `ReplyWaitsBlock`. Feature: `krepi.kernel.ipc`. -/
public theorem replyWaitsBlock : ReplyWaitsBlock :=
  fun _ _ hw hh h => (ReplyEntryLemmas.reply_holds hw hh h).2.2.2.2.2.1

/-- Proves `ReplyServingMatches`. Feature: `krepi.kernel.ipc`. -/
public theorem replyServingMatches : ReplyServingMatches :=
  fun _ _ hw hh h => (ReplyEntryLemmas.reply_holds hw hh h).2.2.2.2.2.2.1

/-- Proves `ReplyLoansFollowCalls`. Feature: `krepi.kernel.ipc`. -/
public theorem replyLoansFollowCalls : ReplyLoansFollowCalls :=
  fun _ _ hw hh h => (ReplyEntryLemmas.reply_holds hw hh h).2.2.2.2.2.2.2.1

/-- Proves `ReplyAcyclic`. Feature: `krepi.kernel.ipc`. -/
public theorem replyAcyclic : ReplyAcyclic :=
  fun _ _ hw hh h => (ReplyEntryLemmas.reply_holds hw hh h).2.2.2.2.2.2.2.2.1

/-- Proves `ReplyRepliesHeld`. Feature: `krepi.kernel.ipc`. -/
public theorem replyRepliesHeld : ReplyRepliesHeld :=
  fun _ _ hw hh h => (ReplyEntryLemmas.reply_holds hw hh h).2.2.2.2.2.2.2.2.2

/-- Proves `ReplyTransfersCommitted`. Feature: `krepi.kernel.ipc`. -/
public theorem replyTransfersCommitted : ReplyTransfersCommitted :=
  fun _ _ hw hh ht h => ReplyEntryLemmas.reply_transfersCommitted hw hh ht h

/-- Proves `SettleWellFormed`. Feature: `krepi.kernel.ipc`. -/
public theorem settleWellFormed : SettleWellFormed :=
  fun _ _ hw hh h => SettleLemmas.settle_wellFormed hw hh h

/-- Proves `SettleRootBooted`. Feature: `krepi.kernel.ipc`. -/
public theorem settleRootBooted : SettleRootBooted :=
  fun _ _ _ hh h => ((ComposedLemmas.step_moves h).projects hh.1).2

/-- Proves `SettleOwnersDistinct`. Feature: `krepi.kernel.ipc`. -/
public theorem settleOwnersDistinct : SettleOwnersDistinct :=
  fun _ _ hw hh h => (SettleLemmas.settle_holds hw hh h).2.1

/-- Proves `SettleQueuesLinked`. Feature: `krepi.kernel.ipc`. -/
public theorem settleQueuesLinked : SettleQueuesLinked :=
  fun _ _ hw hh h => (SettleLemmas.settle_holds hw hh h).2.2.1

/-- Proves `SettleReceiversWait`. Feature: `krepi.kernel.ipc`. -/
public theorem settleReceiversWait : SettleReceiversWait :=
  fun _ _ hw hh h => (SettleLemmas.settle_holds hw hh h).2.2.2.1

/-- Proves `SettleCallsWait`. Feature: `krepi.kernel.ipc`. -/
public theorem settleCallsWait : SettleCallsWait :=
  fun _ _ hw hh h => (SettleLemmas.settle_holds hw hh h).2.2.2.2.1

/-- Proves `SettleWaitsBlock`. Feature: `krepi.kernel.ipc`. -/
public theorem settleWaitsBlock : SettleWaitsBlock :=
  fun _ _ hw hh h => (SettleLemmas.settle_holds hw hh h).2.2.2.2.2.1

/-- Proves `SettleServingMatches`. Feature: `krepi.kernel.ipc`. -/
public theorem settleServingMatches : SettleServingMatches :=
  fun _ _ hw hh h => (SettleLemmas.settle_holds hw hh h).2.2.2.2.2.2.1

/-- Proves `SettleLoansFollowCalls`. Feature: `krepi.kernel.ipc`. -/
public theorem settleLoansFollowCalls : SettleLoansFollowCalls :=
  fun _ _ hw hh h => (SettleLemmas.settle_holds hw hh h).2.2.2.2.2.2.2.1

/-- Proves `SettleAcyclic`. Feature: `krepi.kernel.ipc`. -/
public theorem settleAcyclic : SettleAcyclic :=
  fun _ _ hw hh h => (SettleLemmas.settle_holds hw hh h).2.2.2.2.2.2.2.2.1

/-- Proves `SettleRepliesHeld`. Feature: `krepi.kernel.ipc`. -/
public theorem settleRepliesHeld : SettleRepliesHeld :=
  fun _ _ hw hh h => (SettleLemmas.settle_holds hw hh h).2.2.2.2.2.2.2.2.2

/-- Proves `SettleTransfersCommitted`. Feature: `krepi.kernel.ipc`. -/
public theorem settleTransfersCommitted : SettleTransfersCommitted :=
  fun _ _ hw hh ht h => SettleLemmas.settle_transfersCommitted hw hh ht h

/-- Proves `ReplyDeletedWellFormed`. Feature: `krepi.kernel.ipc`. -/
public theorem replyDeletedWellFormed : ReplyDeletedWellFormed :=
  fun _ _ hw hh h => SettleLemmas.replyDeleted_wellFormed hw hh h

/-- Proves `ReplyDeletedRootBooted`. Feature: `krepi.kernel.ipc`. -/
public theorem replyDeletedRootBooted : ReplyDeletedRootBooted :=
  fun _ _ _ hh h => ((ComposedLemmas.step_moves h).projects hh.1).2

/-- Proves `ReplyDeletedOwnersDistinct`. Feature: `krepi.kernel.ipc`. -/
public theorem replyDeletedOwnersDistinct : ReplyDeletedOwnersDistinct :=
  fun _ _ hw hh h => (SettleLemmas.replyDeleted_holds hw hh h).2.1

/-- Proves `ReplyDeletedQueuesLinked`. Feature: `krepi.kernel.ipc`. -/
public theorem replyDeletedQueuesLinked : ReplyDeletedQueuesLinked :=
  fun _ _ hw hh h => (SettleLemmas.replyDeleted_holds hw hh h).2.2.1

/-- Proves `ReplyDeletedReceiversWait`. Feature: `krepi.kernel.ipc`. -/
public theorem replyDeletedReceiversWait : ReplyDeletedReceiversWait :=
  fun _ _ hw hh h => (SettleLemmas.replyDeleted_holds hw hh h).2.2.2.1

/-- Proves `ReplyDeletedCallsWait`. Feature: `krepi.kernel.ipc`. -/
public theorem replyDeletedCallsWait : ReplyDeletedCallsWait :=
  fun _ _ hw hh h => (SettleLemmas.replyDeleted_holds hw hh h).2.2.2.2.1

/-- Proves `ReplyDeletedWaitsBlock`. Feature: `krepi.kernel.ipc`. -/
public theorem replyDeletedWaitsBlock : ReplyDeletedWaitsBlock :=
  fun _ _ hw hh h => (SettleLemmas.replyDeleted_holds hw hh h).2.2.2.2.2.1

/-- Proves `ReplyDeletedServingMatches`. Feature: `krepi.kernel.ipc`. -/
public theorem replyDeletedServingMatches : ReplyDeletedServingMatches :=
  fun _ _ hw hh h => (SettleLemmas.replyDeleted_holds hw hh h).2.2.2.2.2.2.1

/-- Proves `ReplyDeletedLoansFollowCalls`. Feature: `krepi.kernel.ipc`. -/
public theorem replyDeletedLoansFollowCalls : ReplyDeletedLoansFollowCalls :=
  fun _ _ hw hh h => (SettleLemmas.replyDeleted_holds hw hh h).2.2.2.2.2.2.2.1

/-- Proves `ReplyDeletedAcyclic`. Feature: `krepi.kernel.ipc`. -/
public theorem replyDeletedAcyclic : ReplyDeletedAcyclic :=
  fun _ _ hw hh h => (SettleLemmas.replyDeleted_holds hw hh h).2.2.2.2.2.2.2.2.1

/-- Proves `ReplyDeletedRepliesHeld`. Feature: `krepi.kernel.ipc`. -/
public theorem replyDeletedRepliesHeld : ReplyDeletedRepliesHeld :=
  fun _ _ hw hh h => (SettleLemmas.replyDeleted_holds hw hh h).2.2.2.2.2.2.2.2.2

/-- Proves `ReplyDeletedTransfersCommitted`. Feature: `krepi.kernel.ipc`. -/
public theorem replyDeletedTransfersCommitted : ReplyDeletedTransfersCommitted :=
  fun _ _ hw hh ht h => SettleLemmas.replyDeleted_transfersCommitted hw hh ht h

/-- Proves `DrainStepWellFormed`. Feature: `krepi.kernel.ipc`. -/
public theorem drainStepWellFormed : DrainStepWellFormed :=
  fun _ _ hw hh h => SettleLemmas.drainStep_wellFormed hw hh h

/-- Proves `DrainStepRootBooted`. Feature: `krepi.kernel.ipc`. -/
public theorem drainStepRootBooted : DrainStepRootBooted :=
  fun _ _ _ hh h => ((ComposedLemmas.step_moves h).projects hh.1).2

/-- Proves `DrainStepOwnersDistinct`. Feature: `krepi.kernel.ipc`. -/
public theorem drainStepOwnersDistinct : DrainStepOwnersDistinct :=
  fun _ _ hw hh h => (SettleLemmas.drainStep_holds hw hh h).2.1

/-- Proves `DrainStepQueuesLinked`. Feature: `krepi.kernel.ipc`. -/
public theorem drainStepQueuesLinked : DrainStepQueuesLinked :=
  fun _ _ hw hh h => (SettleLemmas.drainStep_holds hw hh h).2.2.1

/-- Proves `DrainStepReceiversWait`. Feature: `krepi.kernel.ipc`. -/
public theorem drainStepReceiversWait : DrainStepReceiversWait :=
  fun _ _ hw hh h => (SettleLemmas.drainStep_holds hw hh h).2.2.2.1

/-- Proves `DrainStepCallsWait`. Feature: `krepi.kernel.ipc`. -/
public theorem drainStepCallsWait : DrainStepCallsWait :=
  fun _ _ hw hh h => (SettleLemmas.drainStep_holds hw hh h).2.2.2.2.1

/-- Proves `DrainStepWaitsBlock`. Feature: `krepi.kernel.ipc`. -/
public theorem drainStepWaitsBlock : DrainStepWaitsBlock :=
  fun _ _ hw hh h => (SettleLemmas.drainStep_holds hw hh h).2.2.2.2.2.1

/-- Proves `DrainStepServingMatches`. Feature: `krepi.kernel.ipc`. -/
public theorem drainStepServingMatches : DrainStepServingMatches :=
  fun _ _ hw hh h => (SettleLemmas.drainStep_holds hw hh h).2.2.2.2.2.2.1

/-- Proves `DrainStepLoansFollowCalls`. Feature: `krepi.kernel.ipc`. -/
public theorem drainStepLoansFollowCalls : DrainStepLoansFollowCalls :=
  fun _ _ hw hh h => (SettleLemmas.drainStep_holds hw hh h).2.2.2.2.2.2.2.1

/-- Proves `DrainStepAcyclic`. Feature: `krepi.kernel.ipc`. -/
public theorem drainStepAcyclic : DrainStepAcyclic :=
  fun _ _ hw hh h => (SettleLemmas.drainStep_holds hw hh h).2.2.2.2.2.2.2.2.1

/-- Proves `DrainStepRepliesHeld`. Feature: `krepi.kernel.ipc`. -/
public theorem drainStepRepliesHeld : DrainStepRepliesHeld :=
  fun _ _ hw hh h => (SettleLemmas.drainStep_holds hw hh h).2.2.2.2.2.2.2.2.2

/-- Proves `DrainStepTransfersCommitted`. Feature: `krepi.kernel.ipc`. -/
public theorem drainStepTransfersCommitted : DrainStepTransfersCommitted :=
  fun _ _ hw hh ht h => SettleLemmas.drainStep_transfersCommitted hw hh ht h

end Krepi.Proofs.Ipc.Invariants
