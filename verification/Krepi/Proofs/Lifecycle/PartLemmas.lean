module

public import Krepi.Proofs.Lifecycle.ResetLemmas
public import Krepi.SpecProperties.Lifecycle.AlignParts
import Krepi.Proofs.Ipc.EndDeliveredLemmas
import Krepi.Proofs.Ipc.EndReceiveLemmas
import Krepi.Proofs.Ipc.IpcEntryLemmas
import Krepi.Proofs.Ipc.IpcLedgerLemmas
import Krepi.Proofs.Ipc.PropStepLemmas
import Krepi.Proofs.Waits.WaitEndLemmas
import Krepi.Proofs.Waits.WaitEntryLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: the parts keep the capabilities

`parts_keep` is the statement `Krepi.SpecProperties.Lifecycle.PartsKeepCaps`: the functions of the
IPC and waits components that the entries call leave the capabilities, and those of the waits
component the bounds of a saved context, on any state. The clauses of the VM component are
`ResetLemmas.vm_keeps`.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.PartLemmas

open Krepi.Spec
open Krepi.Spec.Capabilities (EntryRef)
open Krepi.Proofs.Ipc.IpcEntryLemmas Krepi.Proofs.Ipc.IpcLedgerLemmas
open Krepi.Proofs.Waits.WaitEntryLemmas

/-! ## The ends of calls, receives and waits -/

private theorem receive_keeps (i : Ipc.State) (c : Nat) (r : Option Ipc.Results)
    (p : Option EntryRef) (wake : Bool) : (i.endReceive c r p wake).caps = i.caps := by
  rw [Ipc.EndReceiveLemmas.endReceive_eq]
  simp only [Ipc.EndQueuedLemmas.wakeTail_frame, Ipc.EndQueuedLemmas.modifyReply_frame]
  rfl

private theorem delivered_keeps {i j : Ipc.State} {c : Nat} {r : Option Ipc.Results}
    {p : Option EntryRef} {wake : Bool} {now : UInt64}
    (h : i.endDelivered c r p wake now = .ok j) : j.caps = i.caps := by
  obtain ⟨u, hu, rfl⟩ := endDelivered_ok h
  rw [Ipc.EndDeliveredLemmas.endTail_eq]
  simp only [Ipc.EndQueuedLemmas.wakeTail_frame, Ipc.EndQueuedLemmas.modifyReply_frame,
    (withdrawChain_frame hu).1]

private theorem wait_keeps (w : Waits.State) (t : Nat) (r : Option Waits.Results)
    (p : Option EntryRef) (gone : List Nat) :
    (w.endWait t r p gone).caps = w.caps ∧ (w.endWait t r p gone).bounds = w.bounds :=
  have h := (Waits.WaitEndLemmas.endWait_reads (s := w) (t := t) (r := r) (p := p) (gone := gone)
    rfl rfl).1
  have g := Waits.WaitCoreLemmas.sameCore_leaveQueues w t
  ⟨h.1.trans g.caps, h.2.1.trans g.bounds⟩

/-! ## The statement -/

/-- **`PartsKeepCaps`.** -/
theorem parts_keep : SpecProperties.Lifecycle.PartsKeepCaps := by
  refine ⟨fun i i' => ⟨fun t o now r h => ?_, fun ep now r h => ?_, fun c g now r h => ?_,
    fun t now h => ?_, fun t now h => (requeue_frame h).1, fun t => rfl⟩,
    fun w w' => ⟨fun t g o r h => ?_, fun t h => ?_, fun target bits r h => ?_,
      fun target r h => ?_, fun t e r h => ?_⟩, ResetLemmas.vm_keeps⟩
  · obtain ⟨c, -, ⟨-, rfl, -⟩ | ⟨-, h, -⟩ | ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩⟩ := settle_ok h
    · exact (Ipc.PropStepLemmas.endQueued_frame ..).1
    · exact delivered_keeps h
    · exact receive_keeps ..
    · rfl
  · obtain ⟨k, -, ⟨_, -, rfl, -⟩ | ⟨_, -, -, rfl, -⟩ | ⟨_, -, -, -, h, -⟩ | ⟨-, -, -, rfl, -⟩⟩ :=
      drainStep_ok h
    · exact receive_keeps ..
    · exact (Ipc.PropStepLemmas.endQueued_frame ..).1
    · exact delivered_keeps h
    · rfl
  · obtain ⟨rfl, -⟩ | ⟨_, -, -, -, h, -⟩ := replyDeleted_ok h
    · rfl
    · exact delivered_keeps h
  · obtain ⟨u, ⟨-, rfl⟩ | ⟨_, _, -, -, -, rfl⟩, rfl⟩ := block_ok h <;> rfl
  · obtain ⟨-, ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩⟩ := complete_ok h
    · exact wait_keeps ..
    · exact ⟨rfl, rfl⟩
  · obtain ⟨-, ⟨-, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, rfl⟩⟩ := cancel_ok h
    · exact wait_keeps ..
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  · obtain ⟨i, -, -, -, ⟨u, -, rfl, -⟩ | ⟨u, -, -, rfl, -⟩ | ⟨-, -, rfl, -⟩⟩ := signal_ok h
    · exact wait_keeps (w.addBits i bits) u
        (some ⟨.success, .bits ((w.addBits i bits).notificationAt i).word⟩) none []
    · exact wait_keeps (w.addBits i bits) u _ _ _
    · exact ⟨rfl, rfl⟩
  · obtain ⟨u, j, -, rfl, -⟩ | ⟨u, -, rfl, -⟩ | ⟨-, rfl, -⟩ := drain_ok h
    · exact wait_keeps ..
    · exact wait_keeps ..
    · exact ⟨rfl, rfl⟩
  · obtain ⟨-, ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩⟩ := unpause_ok h <;> exact ⟨rfl, rfl⟩

end Krepi.Proofs.Lifecycle.PartLemmas
