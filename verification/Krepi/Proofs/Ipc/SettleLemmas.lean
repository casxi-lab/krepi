module

public import Krepi.SpecProperties.Ipc.Invariants
import Mathlib.Util.CountHeartbeats
public import Krepi.Proofs.Ipc.EndReceiveLemmas
public import Krepi.Proofs.Ipc.EndDeliveredLemmas
import Krepi.Proofs.Ipc.StepFrameLemmas

/-!
# IPC: `settle`, `reply_deleted` and `drain_step`

Each of the three entries ends at most one wait: a queued call, a delivered
call or a receive (`IpcEntryLemmas.settle_ok`, `replyDeleted_ok`,
`drainStep_ok`), so each keeps the well-formed state, the invariants over any
processes of the threads and the committed transfers by the lemmas of the
three ends (`settle_keeps`, `replyDeleted_keeps`, `drainStep_keeps`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Ipc.SettleLemmas

open Krepi.Spec.Ipc
open Krepi.Proofs.Ipc.IpcStateLemmas Krepi.Proofs.Ipc.HomesLemmas
open Krepi.Proofs.Ipc.QueueLemmas
open Krepi.Proofs.Ipc.IpcEntryLemmas (settle_ok replyDeleted_ok drainStep_ok)
open Krepi.Proofs.Ipc.EndQueuedLemmas (endQueued_keepsFor)
open Krepi.Proofs.Ipc.EndReceiveLemmas (endReceive_keeps)
open Krepi.Proofs.Ipc.EndDeliveredLemmas (endDelivered_keeps)
open Krepi.Proofs.Ipc.StepFrameLemmas (holds_of_keeps)

variable {own : Homes}

/-- `settle` keeps the well-formed state, the invariants and the committed
transfers. -/
theorem settle_keeps {s s' : State} (hw : s.WellFormed) (hh : HoldsFor own s)
    (h : State.Step .settle s s') :
    s'.WellFormed ∧ HoldsFor own s' ∧ (s.TransfersCommitted → s'.TransfersCommitted) := by
  obtain ⟨t, o, now, r, h⟩ := h
  obtain ⟨i, -, h⟩ := settle_ok h
  rcases h with ⟨hq, rfl, -⟩ | ⟨hd, h, -⟩ | ⟨-, hk, rfl, -⟩ | ⟨-, -, rfl, -⟩
  · exact endQueued_keepsFor hw hh hq _ _ _
  · exact endDelivered_keeps hw hh hd h
  · exact endReceive_keeps hw hh hk _ _ _
  · exact ⟨hw, hh, id⟩

/-- `reply_deleted` keeps the well-formed state, the invariants and the
committed transfers. -/
theorem replyDeleted_keeps {s s' : State} (hw : s.WellFormed) (hh : HoldsFor own s)
    (h : State.Step .replyDeleted s s') :
    s'.WellFormed ∧ HoldsFor own s' ∧ (s.TransfersCommitted → s'.TransfersCommitted) := by
  obtain ⟨c, g, now, r, h⟩ := h
  rcases replyDeleted_ok h with ⟨rfl, -⟩ | ⟨i, -, hd, -, h, -⟩
  · exact ⟨hw, hh, id⟩
  · exact endDelivered_keeps hw hh hd h

/-- `drain_step` keeps the well-formed state, the invariants and the committed
transfers. -/
theorem drainStep_keeps {s s' : State} (hw : s.WellFormed) (hh : HoldsFor own s)
    (h : State.Step .drainStep s s') :
    s'.WellFormed ∧ HoldsFor own s' ∧ (s.TransfersCommitted → s'.TransfersCommitted) := by
  obtain ⟨ep, now, r, h⟩ := h
  obtain ⟨i, -, h⟩ := drainStep_ok h
  have hi : ∀ x, (s.endpointAt i).receiver = some x ∨ (s.endpointAt i).first = some x →
      i < s.table.capacity .endpoint := fun x hx => by
    rw [← hw.2.1]
    refine Nat.lt_of_not_le fun hle => ?_
    rw [endpointAt_of_le hle] at hx
    simp [Endpoint.cleared] at hx
  rcases h with ⟨rv, hrv, rfl, -⟩ | ⟨c, -, hf, rfl, -⟩ | ⟨c, -, -, hsc, h, -⟩ | ⟨-, -, -, rfl, -⟩
  · have := hh.2.2.2.1.1 i (hi rv (Or.inl hrv))
    simp only [receiverWaitsFor, hrv, Option.all_some, Bool.and_eq_true, beq_iff_eq] at this
    exact endReceive_keeps hw hh this.1.1.1.1.1.2 _ _ _
  · have hq := queueOk_of_linked (hh.2.2.1.1 i (hi c (Or.inr hf)))
    rw [hq.first] at hf
    exact endQueued_keepsFor hw hh (hq.queued c (List.mem_of_mem_head? hf)).1 _ _ _
  · refine endDelivered_keeps hw hh ?_ h
    simp only [State.servedCall?] at hsc
    split at hsc
    · split at hsc
      · rename_i hc; cases hsc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1.2
      · cases hsc
    · cases hsc
  · exact ⟨hw, hh, id⟩

theorem settle_wellFormed {s s' : State} (hw : s.WellFormed) (hh : s.Holds)
    (h : State.Step .settle s s') : s'.WellFormed := (settle_keeps hw hh h).1
theorem settle_holds {s s' : State} (hw : s.WellFormed) (hh : s.Holds)
    (h : State.Step .settle s s') : s'.Holds := (holds_of_keeps h (settle_keeps hw hh h)).2.1
theorem settle_transfersCommitted {s s' : State} (hw : s.WellFormed) (hh : s.Holds)
    (ht : s.TransfersCommitted) (h : State.Step .settle s s') : s'.TransfersCommitted :=
  (settle_keeps hw hh h).2.2 ht
theorem replyDeleted_wellFormed {s s' : State} (hw : s.WellFormed) (hh : s.Holds)
    (h : State.Step .replyDeleted s s') : s'.WellFormed := (replyDeleted_keeps hw hh h).1
theorem replyDeleted_holds {s s' : State} (hw : s.WellFormed) (hh : s.Holds)
    (h : State.Step .replyDeleted s s') : s'.Holds :=
  (holds_of_keeps h (replyDeleted_keeps hw hh h)).2.1
theorem replyDeleted_transfersCommitted {s s' : State} (hw : s.WellFormed) (hh : s.Holds)
    (ht : s.TransfersCommitted) (h : State.Step .replyDeleted s s') : s'.TransfersCommitted :=
  (replyDeleted_keeps hw hh h).2.2 ht
theorem drainStep_wellFormed {s s' : State} (hw : s.WellFormed) (hh : s.Holds)
    (h : State.Step .drainStep s s') : s'.WellFormed := (drainStep_keeps hw hh h).1
theorem drainStep_holds {s s' : State} (hw : s.WellFormed) (hh : s.Holds)
    (h : State.Step .drainStep s s') : s'.Holds :=
  (holds_of_keeps h (drainStep_keeps hw hh h)).2.1
theorem drainStep_transfersCommitted {s s' : State} (hw : s.WellFormed) (hh : s.Holds)
    (ht : s.TransfersCommitted) (h : State.Step .drainStep s s') : s'.TransfersCommitted :=
  (drainStep_keeps hw hh h).2.2 ht

end Krepi.Proofs.Ipc.SettleLemmas
