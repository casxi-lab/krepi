module

public import Krepi.Proofs.Ipc.HomesLemmas
import Mathlib.Util.CountHeartbeats
public import Krepi.Proofs.Ipc.IpcDeliverLemmas
import Krepi.Proofs.Ipc.IpcStateLemmas
import Krepi.Proofs.Ipc.IpcLedgerLemmas
import Krepi.Proofs.Ipc.IpcEntryLemmas
import Krepi.Proofs.Ipc.CallFrameLemmas
import Krepi.Proofs.Ipc.CallQueueLemmas
import Krepi.Proofs.Ipc.ReceiveFrameLemmas
import Krepi.Proofs.Ipc.InitEndpointLemmas
import Krepi.Proofs.Capabilities.CloseLemmas

/-!
# IPC: the threads and the endpoints that a write entry keeps

What a successful write entry keeps on any state, without an invariant: the
thread pool of the object table (`stepIn_threadsKept`); the bound thread of every
endpoint on which a thread has a call or a receive (`stepIn_boundKept`); and, where
the bound thread of every endpoint with a receiver is live, that it is still so
(`stepIn_receiversLive`). Every entry but `init_endpoint` keeps the bound threads of
all endpoints, and only a receive gives an endpoint a receiver (`Framed`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Ipc.StepFrameLemmas

open Krepi.Spec.Ipc
open Krepi.Spec.Capabilities (EntryRef Found)
open Krepi.Proofs.Ipc.HomesLemmas
open Krepi.Proofs.Ipc.IpcStateLemmas
open Krepi.Proofs.Ipc.IpcDeliverLemmas (ThreadsKept threadsKept_refl reads_of_threadsKept
  deliver_frame remove_entries)

/-- The thread pool and the bound thread of every endpoint kept, and every endpoint
with a receiver had one or has a live bound thread. -/
def Framed (s s' : State) : Prop :=
  ThreadsKept s.table s'.table ∧ ∀ j, (s'.endpointAt j).bound = (s.endpointAt j).bound ∧
    ((s'.endpointAt j).receiver ≠ none →
      (s.endpointAt j).receiver ≠ none ∨ s.liveThread (s.endpointAt j).bound = true)

theorem Framed.trans {a b c : State} (h : Framed a b) (h' : Framed b c) : Framed a c := by
  have hl := (reads_of_threadsKept h.1).2.2.2.1
  refine ⟨h.1.trans h'.1, fun j => ⟨(h'.2 j).1.trans (h.2 j).1, fun hr => ?_⟩⟩
  rcases (h'.2 j).2 hr with h1 | h1
  · exact (h.2 j).2 h1
  · rw [hl, (h.2 j).1] at h1; exact Or.inr h1

theorem Framed.receiversLive {s s' : State} (h : Framed s s') (hl : ReceiversLive s) :
    ReceiversLive s' := by
  obtain ⟨-, -, -, hlive, hcape, -⟩ := reads_of_threadsKept h.1
  intro j hj hr
  rw [hcape] at hj
  rw [hlive, (h.2 j).1]
  exact ((h.2 j).2 hr).elim (hl j hj) id

/-- A state with the capabilities of another has its thread pool. -/
theorem kept_of_caps {s s' : State} (h : s'.caps = s.caps) : ThreadsKept s.table s'.table := by
  unfold State.table; rw [h]; exact threadsKept_refl _

theorem framed_of {s s' : State} (h : ThreadsKept s.table s'.table)
    (he : s'.endpoints = s.endpoints) : Framed s s' :=
  ⟨h, fun j => by simp only [State.endpointAt, he]; exact ⟨trivial, Or.inl⟩⟩

theorem framed_modify (s : State) (i : Nat) (f : Endpoint → Endpoint)
    (hb : ∀ e, (f e).bound = e.bound)
    (hr : ∀ e, (f e).receiver ≠ none →
      e.receiver ≠ none ∨ s.liveThread (s.endpointAt i).bound = true) :
    Framed s (s.modifyEndpoint i f) := by
  refine ⟨threadsKept_refl _, fun j => ?_⟩
  rw [State.modifyEndpoint, endpointAt_setEndpoint]
  split
  · rename_i h; rw [h.1]; exact ⟨hb _, hr _⟩
  · exact ⟨rfl, Or.inl⟩

/-! ## The ends of a wait -/

theorem unlink_framed (s : State) (i c : Nat) : Framed s (s.unlinkQueue i c) := by
  unfold State.unlinkQueue
  dsimp only
  cases (s.waitAt c).prev <;> cases (s.waitAt c).next <;>
    refine ⟨threadsKept_refl _, fun j => ?_⟩ <;> by_cases hj : j = i ∧ i < s.endpoints.length <;>
    simp [State.modifyWait, State.modifyEndpoint, endpointAt_setEndpoint, hj] <;> exact Or.inl

theorem endQueued_framed (s : State) (c : Nat) (r p wake) : Framed s (s.endQueued c r p wake) :=
  (unlink_framed s (s.waitAt c).source.slot.toNat c).trans
    (framed_of (kept_of_caps (by cases wake <;> rfl)) (by cases wake <;> rfl))

theorem endReceive_framed (s : State) (r : Nat) (res p wake) :
    Framed s (s.endReceive r res p wake) :=
  (framed_modify s (s.waitAt r).source.slot.toNat
    (fun e => if e.receiver == some r then { e with receiver := none } else e)
    (fun e => by split <;> rfl) fun e => by split <;> simp; exact Or.inl).trans
    (framed_of (kept_of_caps (by cases wake <;> rfl)) (by cases wake <;> rfl))

theorem endDelivered_framed {s s' : State} {c : Nat} {r p wake now}
    (h : s.endDelivered c r p wake now = .ok s') : Framed s s' := by
  obtain ⟨s1, h1, rfl⟩ := IpcEntryLemmas.endDelivered_ok h
  obtain ⟨f1, f2, -⟩ := IpcLedgerLemmas.withdrawChain_frame h1
  exact framed_of (kept_of_caps (by cases wake <;> exact f1)) (by cases wake <;> exact f2)

/-! ## The entries of a party -/

theorem pushQueue_framed (s : State) (i c : Nat) : Framed s (s.pushQueue i c) := by
  refine (framed_modify s i (fun e => { e with
    first := if e.last.isNone then some c else e.first, last := some c }) (fun _ => rfl)
      fun _ => Or.inl).trans (framed_of (kept_of_caps (CallQueueLemmas.pushQueue_frame s i c).1) ?_)
  rw [CallQueueLemmas.pushQueue_eq, State.modifyEndpoint]
  cases (s.endpointAt i).last <;> rfl

theorem call_framed {s s' : State} {p : Party} {hd w d x sv now r}
    (h : s.call p hd w d x sv now = .ok (s', r)) : Framed s s' := by
  obtain ⟨f, src, t, -, -, -, -, -, ⟨-, rfl⟩ | ⟨-, -, -, ⟨rv, -, -, h⟩ | ⟨-, h⟩⟩⟩ :=
    IpcEntryLemmas.call_ok h
  · exact framed_of (threadsKept_refl _) rfl
  · obtain ⟨s1, res, h1, h2, -⟩ := IpcEntryLemmas.deliverAtOnce_ok h
    obtain ⟨e, -, -, k⟩ := deliver_frame h1
    obtain ⟨-, -, -, -, be, bc, -⟩ := CallFrameLemmas.block_view h2
    exact (framed_of k e).trans ((framed_modify s1 f.object.slot.toNat
      (fun e => { e with receiver := none }) (fun _ => rfl) fun _ h => absurd rfl h).trans
        (framed_of (kept_of_caps bc) be))
  · obtain ⟨-, -, -, -, be, bc, -⟩ :=
      CallFrameLemmas.block_view (IpcEntryLemmas.queueCall_ok h).1
    rw [(CallFrameLemmas.sourceReady_frame _ _ _).1] at bc
    rw [(CallFrameLemmas.sourceReady_frame _ _ _).2.2.1] at be
    refine (Framed.trans ?_ (pushQueue_framed _ _ _)).trans (framed_of (kept_of_caps bc) be)
    exact framed_of (threadsKept_refl _) rfl

theorem takeCall_framed {p : Party} {f : Found} {d now : UInt64} {sl : UInt64 × UInt64} (n : Nat) :
    ∀ {s s' : State} {r : ReceiveReturn},
      s.liveThread (s.endpointAt f.object.slot.toNat).bound = true →
      s.takeCall p f d sl now n = .ok (s', r) → Framed s s' := by
  induction n with
  | zero | succ n ih =>
    intro s s' r hl h
    rcases IpcEntryLemmas.takeCall_ok h with ⟨-, h⟩ | ⟨m, c, hm, -, ⟨-, h⟩ | ⟨e, -, h⟩⟩
    · obtain ⟨-, -, -, -, be, bc, -⟩ :=
        CallFrameLemmas.block_view (IpcEntryLemmas.blockReceive_ok h).1
      exact (framed_modify s f.object.slot.toNat
        (fun e => { e with receiver := some p.thread.slot.toNat }) (fun _ => rfl)
          fun _ _ => Or.inr hl).trans (framed_of (kept_of_caps bc) be)
    · obtain ⟨s1, res, h1, h2, -⟩ := IpcEntryLemmas.deliverQueued_ok h
      obtain ⟨e, -, -, k⟩ := deliver_frame h1
      obtain ⟨qc, qe, -⟩ := IpcLedgerLemmas.requeue_frame h2
      exact (unlink_framed s _ c).trans ((framed_of k e).trans (framed_of (kept_of_caps qc) qe))
    · first
      | exact absurd hm (by omega)
      | obtain rfl : n = m := by omega
        have hq := endQueued_framed s c (some (.status (.refused e))) none true
        refine hq.trans (ih ?_ h)
        rw [(reads_of_threadsKept hq.1).2.2.2.1, (hq.2 _).1]; exact hl

theorem receive_framed {s s' : State} {p : Party} {hd d rs ts sv now r}
    (hp : s.liveThread p.thread = true) (h : s.receive p hd d rs ts sv now = .ok (s', r)) :
    Framed s s' := by
  obtain ⟨f, hf, ⟨-, rfl⟩ | ⟨-, -, -, h⟩⟩ := IpcEntryLemmas.receive_ok h
  · exact framed_of (threadsKept_refl _) rfl
  · exact takeCall_framed _ (by rw [(ReceiveFrameLemmas.receiveChecks_ok hf).2.1]; exact hp) h

theorem reply_framed {s s' : State} {p : Party} {hd w now r}
    (h : s.reply p hd w now = .ok (s', r)) : Framed s s' := by
  obtain ⟨f, s1, caps', -, -, -, h1, h2, rfl, -⟩ := IpcEntryLemmas.reply_ok h
  obtain ⟨f1, f2, -⟩ := IpcLedgerLemmas.withdrawChain_frame h1
  obtain ⟨_, _, -, hrm⟩ := Krepi.Proofs.Capabilities.CloseLemmas.close_ok h2
  exact framed_of ((kept_of_caps f1).trans (remove_entries hrm).1) f2

/-! ## The write entries -/

theorem stepIn_framed {own : Homes} {e : WriteEntry} {s s' : State}
    (h : State.StepIn own e s s') (he : e ≠ .initEndpoint) : Framed s s' := by
  have hr := framed_of (threadsKept_refl s.table) (s' := s) rfl
  cases e with
  | initEndpoint => exact absurd rfl he
  | call => obtain ⟨_, _, _, _, _, _, _, _, -, h⟩ := h; exact call_framed h
  | receive => obtain ⟨_, _, _, _, _, _, _, _, hp, h⟩ := h; exact receive_framed hp.1 h
  | reply => obtain ⟨_, _, _, _, _, -, h⟩ := h; exact reply_framed h
  | settle =>
    obtain ⟨_, _, _, _, h⟩ := h
    obtain ⟨i, -, ⟨-, rfl, -⟩ | ⟨-, h, -⟩ | ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩⟩ :=
      IpcEntryLemmas.settle_ok h
    · exact endQueued_framed ..
    · exact endDelivered_framed h
    · exact endReceive_framed ..
    · exact hr
  | replyDeleted =>
    obtain ⟨_, _, _, _, h⟩ := h
    obtain ⟨rfl, -⟩ | ⟨i, -, -, -, h, -⟩ := IpcEntryLemmas.replyDeleted_ok h
    · exact hr
    · exact endDelivered_framed h
  | drainStep =>
    obtain ⟨_, _, _, h⟩ := h
    obtain ⟨i, -, ⟨rv, -, rfl, -⟩ | ⟨c, -, -, rfl, -⟩ | ⟨c, -, -, -, h, -⟩ | ⟨-, -, -, rfl, -⟩⟩ :=
      IpcEntryLemmas.drainStep_ok h
    · exact endReceive_framed ..
    · exact endQueued_framed ..
    · exact endDelivered_framed h
    · exact hr

/-- Each write entry keeps the thread pool of the object table. -/
theorem stepIn_threadsKept {own : Homes} {e : WriteEntry} {s s' : State}
    (h : State.StepIn own e s s') : ThreadsKept s.table s'.table := by
  by_cases he : e = .initEndpoint
  · subst he
    obtain ⟨_, _, -, h⟩ := h
    rw [(InitEndpointLemmas.initEndpoint_ok h).2]; exact threadsKept_refl _
  · exact (stepIn_framed h he).1

/-- What an entry keeps over the owners of the thread slots, over `State.Holds`. -/
theorem holds_of_keeps {e : WriteEntry} {s s' : State} {P : Prop} (h : State.Step e s s')
    (hk : s'.WellFormed ∧ HoldsFor s.ownerOf s' ∧ P) : s'.WellFormed ∧ s'.Holds ∧ P := by
  have h' : State.StepIn s.ownerOf e s s' := by cases e <;> exact h
  exact ⟨hk.1, holds_of_for (reads_of_threadsKept (stepIn_threadsKept h')).2.2.1 hk.2.1, hk.2.2⟩

/-- Each write entry keeps the bound thread of the endpoint of every call and receive. -/
theorem stepIn_boundKept {own : Homes} {e : WriteEntry} {s s' : State}
    (h : State.StepIn own e s s') {c : Nat} (hc : c < s.threadCapacity)
    (hk : (s.replyAt c).call ≠ .none ∨ (s.waitAt c).kind = .receive) :
    (s'.endpointAt (s.waitAt c).source.slot.toNat).bound =
      (s.endpointAt (s.waitAt c).source.slot.toNat).bound := by
  by_cases he : e = .initEndpoint
  · subst he
    obtain ⟨ep, _, hu, h⟩ := h
    rw [(InitEndpointLemmas.initEndpoint_ok h).2, endpointAt_setEndpoint_ne]
    intro hj
    have := hu c hc (by simpa [State.waitsOn] using hj)
    exact hk.elim (· this.1) this.2
  · exact ((stepIn_framed h he).2 _).1

/-- Each write entry keeps the bound threads of the endpoints with a receiver live. -/
theorem stepIn_receiversLive {own : Homes} {e : WriteEntry} {s s' : State} (hl : ReceiversLive s)
    (h : State.StepIn own e s s') : ReceiversLive s' := by
  by_cases he : e = .initEndpoint
  · subst he
    obtain ⟨_, _, -, h⟩ := h
    rw [(InitEndpointLemmas.initEndpoint_ok h).2]
    intro j hj hr
    rw [endpointAt_setEndpoint] at hr ⊢
    split at hr
    · exact absurd rfl hr
    · rename_i hn; rw [ite_eq_right hn]; exact hl j hj hr
  · exact (stepIn_framed h he).receiversLive hl

end Krepi.Proofs.Ipc.StepFrameLemmas
