module

public import Krepi.Proofs.Ipc.HomesLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Ipc.StepFrameLemmas
import Krepi.Proofs.Ipc.InitEndpointLemmas
import Krepi.Proofs.Ipc.CallLemmas
import Krepi.Proofs.Ipc.ReceiveLemmas
import Krepi.Proofs.Ipc.ReplyEntryLemmas
import Krepi.Proofs.Ipc.SettleLemmas

/-!
# IPC: the invariants of `ipc` after a write entry in a sound state

The lemmas of the seven entries together: a write entry from a sound state keeps the
state of `ipc` well-formed, the root booted and the nine invariants of `ipc` in
`State.Sound` (`stepIn_sound_ipc`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Ipc.StepHomesLemmas

open Krepi.Spec.Ipc
open Krepi.Proofs.Ipc.HomesLemmas

variable {own : Homes} {e : WriteEntry} {s s' : State}

/-- Each write entry keeps the well-formed state and the invariants over `own`. -/
theorem stepIn_keeps (hw : s.WellFormed) (hh : HoldsFor own s) (h : State.StepIn own e s s') :
    s'.WellFormed ∧ HoldsFor own s' := by
  cases e with
  | initEndpoint => exact ⟨InitEndpointLemmas.initEndpoint_wellFormed hw h,
      InitEndpointLemmas.initEndpoint_keepsFor hw hh h⟩
  | call => exact (CallLemmas.call_keeps hw hh h).imp_right And.left
  | receive => exact (ReceiveLemmas.receive_keeps hw hh h).imp_right And.left
  | reply => exact (ReplyEntryLemmas.reply_keeps hw hh h).imp_right And.left
  | settle => exact (SettleLemmas.settle_keeps hw hh h).imp_right And.left
  | replyDeleted => exact (SettleLemmas.replyDeleted_keeps hw hh h).imp_right And.left
  | drainStep => exact (SettleLemmas.drainStep_keeps hw hh h).imp_right And.left

/-- The conjuncts of `State.Sound` on the state of `ipc` alone, after a write entry. -/
theorem stepIn_sound_ipc (hs : s.Sound own) (h : State.StepIn own e s s') :
    s'.WellFormed ∧ s'.RootBooted ∧
      (s'.HomesDistinct own ∧ s'.QueuesLinked ∧ s'.ReceiversWaitIn own ∧ s'.CallsWait ∧
        s'.WaitsBlock ∧ s'.ServingMatches ∧ s'.LoansFollowCalls ∧ s'.Acyclic ∧
        s'.RepliesHeldIn own) := by
  obtain ⟨a, r, o, q, w, t⟩ := stepIn_keeps hs.1.1 (holdsFor_of_sound hs) h
  exact ⟨a, r, o, q, receiversWaitIn_iff.2
    ⟨w, StepFrameLemmas.stepIn_receiversLive (receiversLive_of_sound hs) h⟩, t⟩

end Krepi.Proofs.Ipc.StepHomesLemmas
