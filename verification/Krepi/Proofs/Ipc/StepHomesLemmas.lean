module

public import Krepi.Proofs.Ipc.HomesLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Ipc.InitEndpointLemmas
import Krepi.Proofs.Ipc.CallLemmas
import Krepi.Proofs.Ipc.ReceiveLemmas
import Krepi.Proofs.Ipc.ReplyEntryLemmas
import Krepi.Proofs.Ipc.SettleLemmas

/-!
# IPC: the invariants of `ipc` after any write entry

The lemmas of the seven entries together: a write entry keeps the state of `ipc`
well-formed and its invariants over the processes of the threads (`stepIn_keeps`).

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

end Krepi.Proofs.Ipc.StepHomesLemmas
