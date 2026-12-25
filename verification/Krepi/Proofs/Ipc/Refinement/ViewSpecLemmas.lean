module

public import Krepi.Statements.Ipc.WriteSets
public import Krepi.Proofs.Ipc.EndQueuedLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Ipc.CallFrameLemmas
import Krepi.Proofs.Ipc.CallQueueLemmas
import Krepi.Proofs.Ipc.EndReceiveLemmas
import Krepi.Proofs.Ipc.IpcDeliverLemmas
import Krepi.Proofs.Ipc.IpcEntryLemmas
import Krepi.Proofs.Ipc.IpcLedgerLemmas

/-!
# IPC: the state after each operation, slot by slot

What an operation leaves: every thread slot whole, with its results, every
endpoint and the dispatch. The end of a queued call is in `QueueSpecLemmas`; the
two other ends of a wait are terms (`endReceive_view`, `tail_threadAt`), and the
operations of `call` and `receive` that charge the dispatch are taken by their
success (`queueCall_view` and so on). The premises are bounds and that the
thread is the current one.
-/

@[expose] public section

open Krepi.Spec.Ipc
open Krepi.Spec.Capabilities (Found)
open Krepi.Statements.Ipc (wokenBySet)
open Krepi.Proofs.Ipc.IpcStateLemmas
open Krepi.Proofs.Ipc.EndQueuedLemmas (wakeTail wakeTail_threadAt unlink_frame)

namespace Krepi.Proofs.Ipc.Refinement.SpecLemmas

attribute [local simp] State.begin State.complete State.enqueue State.modifyEndpoint
  State.modifyReply State.modifyWait State.replyAt State.waitAt threadAt_modifyThread

/-! ## The ends of a wait -/

/-- The end of the receive of `r`, the receiver of its endpoint: the endpoint
without a receiver, and `r` without its two slots and without a wait. -/
theorem endReceive_view {s : State} {r i : Nat} (hi : (s.waitAt r).source.slot.toNat = i)
    (hv : (s.endpointAt i).receiver = some r) (hr : r < s.threads.length) (res p wake) :
    (∀ j, (s.endReceive r res p wake).endpointAt j =
      if j = i then { s.endpointAt i with receiver := none } else s.endpointAt j) ∧
    ∀ x, (s.endReceive r res p wake).threadAt x = if x = r then
        ⟨{ s.replyAt r with slots := none },
          { s.waitAt r with kind := .none, pause := p, prev := none, next := none },
          if wake then .ready else (s.threadAt r).run, res.orElse fun _ => (s.threadAt r).results⟩
      else s.threadAt x := by
  have hl : i < s.endpoints.length := Nat.lt_of_not_le fun h => by
    simp [endpointAt_of_le h, Endpoint.cleared] at hv
  refine ⟨fun j => ?_, fun x => ?_⟩
  · cases wake <;> exact (endpointAt_setEndpoint s _ _ j).trans (by simp only [hi]; simp [hl, hv])
  · rw [EndReceiveLemmas.endReceive_eq, wakeTail_threadAt (by simpa using hr)]
    by_cases hx : x = r <;> simp [hx, hr]

/-- The end of the delivered call of `c` after the withdrawal, for each write `g`
on the reply record of its server `v`, with the test of `serving` (`endTail`) or
without it: `c` at the next generation, without a call and without a wait. -/
theorem tail_threadAt {s : State} {c : Nat} (hc : c < s.threads.length) (v : Nat)
    (g : ReplyRecord → ReplyRecord) (r p wake) (x : Nat) :
    (wakeTail ((s.modifyReply c fun x => { x with generation := x.generation + 1, call := .none })
      |>.modifyReply v g) c r p wake).threadAt x = if x = c then
        ⟨(if v = c then g else id)
            { s.replyAt c with generation := (s.replyAt c).generation + 1, call := .none },
          { s.waitAt c with kind := .none, pause := p, prev := none, next := none },
          if wake then .ready else (s.threadAt c).run, r.orElse fun _ => (s.threadAt c).results⟩
      else if x = v ∧ v < s.threads.length then
        { s.threadAt v with reply := g (s.replyAt v) } else s.threadAt x := by
  rw [wakeTail_threadAt (by simpa using hc)]
  by_cases hx : x = c
  · by_cases hv : v = c
    · simp [hx, hv, hc]
    · simp [hx, hv, hc, Ne.symm hv]
  · by_cases hv : x = v
    · subst hv; simp [hx]
    · simp [hx, hv]

/-! ## The block of the current thread -/

/-- `scheduler::block` of the current thread that succeeds: its dispatch stopped
and the thread blocked. -/
theorem block_slots {s s' : State} {c : Nat} {now : UInt64} (h : s.block c now = .ok s')
    (hd : s.dispatch.map (·.thread) = some c) :
    s'.caps = s.caps ∧ s'.endpoints = s.endpoints ∧ s'.dispatch = none ∧
      ∀ x, s'.threadAt x = if x = c ∧ c < s.threads.length then
        { s.threadAt c with run := .blocked } else s.threadAt x := by
  obtain ⟨s1, ⟨hn, -⟩ | ⟨d, l, -, -, -, rfl⟩, rfl⟩ := IpcLedgerLemmas.block_ok h
  · obtain ⟨d, hd, hc⟩ := Option.map_eq_some_iff.1 hd
    exact absurd hc (hn d hd)
  · exact ⟨rfl, rfl, rfl, threadAt_modifyThread _ _ _⟩

/-! ## `receive` -/

/-- The block of the receive of `r` on endpoint slot `i`. -/
theorem blockReceive_view {s s' : State} {p : Party} {f : Found} {d now : UInt64}
    {sl : UInt64 × UInt64} {ret : ReceiveReturn} {r i : Nat}
    (h : s.blockReceive p f d sl now = .ok (s', ret)) (hp : p.thread.slot.toNat = r)
    (ho : f.object.slot.toNat = i) (hr : r < s.threads.length) (hi : i < s.endpoints.length)
    (hd : s.dispatch.map (·.thread) = some r) :
    s'.caps = s.caps ∧ s'.dispatch = none ∧
      (∀ j, s'.endpointAt j =
        if j = i then { s.endpointAt i with receiver := some r } else s.endpointAt j) ∧
      ∀ x, s'.threadAt x = if x = r then
        ⟨{ s.replyAt r with slots := some sl },
          ⟨.receive, f.object, [f.entry], (s.waitAt r).generation + 1, d, none, none, none⟩,
          .blocked, (s.threadAt r).results⟩ else s.threadAt x := by
  subst hp ho
  obtain ⟨h1, h2, h3, h4⟩ := block_slots (IpcEntryLemmas.blockReceive_ok h).1 hd
  refine ⟨h1, h3, fun j => ?_, fun x => ?_⟩
  · rw [State.endpointAt, h2]
    exact (endpointAt_setEndpoint s _ _ j).trans (by simp only [hi, and_true])
  · rw [h4]
    by_cases hx : x = p.thread.slot.toNat <;> simp [hx, hr]

/-- The delivery of the queued call of `c` to the running receiver `r`, from the
state `u` after the unlink of `c`: the delivery, the wait of `c` without the
source of the transfer, and a dispatch of `r` from `now` on its new context. -/
theorem deliverQueued_view {s s' u : State} {p : Party} {f : Found} {c r : Nat}
    {sl : UInt64 × UInt64} {now : UInt64} {ret : ReceiveReturn}
    (h : s.deliverQueued p f c sl now = .ok (s', ret)) (hp : p.thread.slot.toNat = r)
    (hu : s.unlinkQueue f.object.slot.toNat c = u) (hc : c < s.threads.length)
    (hr : r < s.threads.length) (hrc : r ≠ c) (hd : s.dispatch.map (·.thread) = some r)
    (hrun : (s.threadAt r).run = .running) :
    ∃ s1 res, u.deliver c (s.threadRef c) r p.process sl (s.replyAt c).badge (s.replyAt c).words
        (s.replyAt c).transfer = .ok (s1, res) ∧ ret = .results res ∧ s'.caps = s1.caps ∧
      s'.dispatch = some ⟨r, now, s'.contextOwner r⟩ ∧ s'.endpoints = u.endpoints ∧
      ∀ x, s'.threadAt x = if x = c then { u.threadAt c with
            reply := { u.replyAt c with
              call := .delivered, badge := 0, words := ⟨0, 0⟩, transfer := none }
            wait := { u.waitAt c with entries := (u.waitAt c).entries.take 1 } }
        else if x = r then
          { u.threadAt r with reply := { u.replyAt r with serving := some c, slots := none } }
        else u.threadAt x := by
  obtain ⟨s1, res, h1, h2, rfl⟩ := IpcEntryLemmas.deliverQueued_ok h
  obtain ⟨-, -, u3, u4, -, u6⟩ := unlink_frame s f.object.slot.toNat c
  subst hp
  rw [hu] at h1 u3 u4 u6
  have hT := IpcDeliverLemmas.deliver_threadAt h1 (u4 ▸ hc) (u4 ▸ hr) hrc
  obtain ⟨hE, hD, hL, -⟩ := IpcDeliverLemmas.deliver_frame h1
  obtain ⟨q1, q2, q3, -⟩ := IpcLedgerLemmas.requeue_frame h2
  refine ⟨s1, res, h1, rfl, q1, ?_, q2.trans hE, fun x => ?_⟩
  · obtain ⟨d, hd, hdr⟩ := Option.map_eq_some_iff.1 hd
    have hs : (s1.deliverWait c).dispatch = some d := hD.trans (u3.trans hd)
    have hq : ((s1.deliverWait c).threadAt p.thread.slot.toNat).run = .running := by
      simp [State.deliverWait, hT, hrc, u6, hrun]
    rw [State.requeue, hs] at h2
    simp only [hdr, hq, beq_self_eq_true, Bool.and_self, ↓reduceIte] at h2
    obtain ⟨s2, -, rfl⟩ := ipc_map_ok.1 h2
    rfl
  · rw [State.threadAt, q3, ← State.threadAt]
    by_cases hx : x = c <;> simp [State.deliverWait, hT, hx, hL, u4, hc]

/-! ## `call` -/

/-- The delivery of the call of `c` at once to the receiver `v` of endpoint slot
`i`: the delivery, the receive of `v` ended with its results, and `c` blocked. -/
theorem deliverAtOnce_view {s s' : State} {p : Party} {f : Found} {c v i : Nat} {w : Words}
    {t : Option QueuedTransfer} {d now : UInt64} {ret : CallReturn}
    (h : s.deliverAtOnce p f v w t d now = .ok (s', ret)) (hp : p.thread.slot.toNat = c)
    (ho : f.object.slot.toNat = i) (hc : c < s.threads.length) (hv : v < s.threads.length)
    (hvc : v ≠ c) (hi : i < s.endpoints.length) (hd : s.dispatch.map (·.thread) = some c) :
    ∃ s1 res, s.deliver c p.thread v (((s.waitAt v).entries.head?.map s.processOf).getD default)
        ((s.replyAt v).slots.getD (0, 0)) f.badge w t = .ok (s1, res) ∧
      s'.caps = s1.caps ∧ s'.dispatch = none ∧
      (∀ j, s'.endpointAt j =
        if j = i then { s.endpointAt i with receiver := none } else s.endpointAt j) ∧
      ∀ x, s'.threadAt x = if x = c then
          ⟨{ s.replyAt c with call := .delivered, badge := 0, words := ⟨0, 0⟩, transfer := none },
            ⟨.call, f.object, [f.entry], (s.waitAt c).generation + 1, d, none, none, none⟩,
            .blocked, (s.threadAt c).results⟩
        else if x = v then ⟨{ s.replyAt v with serving := some c, slots := none },
            { s.waitAt v with kind := .none, pause := none, prev := none, next := none },
            .ready, some res⟩
        else s.threadAt x := by
  obtain ⟨s1, res, h1, h2, -⟩ := IpcEntryLemmas.deliverAtOnce_ok h
  subst hp ho
  have hT := IpcDeliverLemmas.deliver_threadAt h1 hc hv hvc
  obtain ⟨hE, hD, hL, -⟩ := IpcDeliverLemmas.deliver_frame h1
  obtain ⟨b1, b2, b3, b4⟩ := block_slots h2 (by rw [← hd, ← hD]; rfl)
  refine ⟨s1, res, h1, b1, b3, fun j => ?_, fun x => ?_⟩
  · rw [State.endpointAt, b2]
    exact (endpointAt_setEndpoint s1 _ _ j).trans
      (by simp only [State.endpointAt, hE, hi, and_true])
  · rw [b4]
    by_cases hx : x = p.thread.slot.toNat
    · simp [hx, hT, hL, hc, Ne.symm hvc]
    · by_cases hxv : x = v <;> simp [hx, hxv, hT, hL, hv, hvc]

/-- The call of `c` that joins the queue of endpoint slot `i`: `c` blocked and the
last, linked with the former last, and the bound thread ready when it waits on
its wait set with the endpoint registered. -/
theorem queueCall_view {s s' : State} {p : Party} {f : Found} {c i : Nat} {w : Words}
    {t : Option QueuedTransfer} {d now : UInt64} {ret : CallReturn}
    (h : s.queueCall p f w t d now = .ok (s', ret)) (hp : p.thread.slot.toNat = c)
    (ho : f.object.slot.toNat = i) (hc : c < s.threads.length) (hi : i < s.endpoints.length)
    (hl : ∀ l, (s.endpointAt i).last = some l → l < s.threads.length)
    (hd : s.dispatch.map (·.thread) = some c) :
    s'.caps = s.caps ∧ s'.dispatch = none ∧
      (∀ j, s'.endpointAt j = if j = i then { s.endpointAt i with
          first := if (s.endpointAt i).last.isNone then some c else (s.endpointAt i).first,
          last := some c } else s.endpointAt j) ∧
      ∀ x, s'.threadAt x = if x = c then
          ⟨{ s.replyAt c with call := .queued, badge := f.badge, words := w, transfer := t },
            ⟨.call, f.object, f.entry :: (t.map (·.source)).toList, (s.waitAt c).generation + 1, d,
              none, (s.endpointAt i).last, none⟩, .blocked, (s.threadAt c).results⟩
        else if x = (s.endpointAt i).bound.slot.toNat ∧
            wokenBySet s f.object (s.endpointAt i).bound = true then
          { s.threadAt x with
            wait := { s.waitAt x with kind := .none, prev := none, next := none }, run := .ready }
        else if (s.endpointAt i).last = some x then
          { s.threadAt x with wait := { s.waitAt x with next := some c } }
        else s.threadAt x := by
  have h := (IpcEntryLemmas.queueCall_ok h).1
  rw [hp, ho] at h
  generalize hv : ((s.modifyReply c _).begin c _ _ _ _).pushQueue i c = v at h
  obtain ⟨v1, v2, v3⟩ : v.caps = s.caps ∧ v.dispatch = s.dispatch ∧
      v.threads.length = s.threads.length := by
    subst hv
    obtain ⟨h1, -, h3, h4, -⟩ := CallQueueLemmas.pushQueue_frame _ i c
    exact ⟨h1, h3, h4.trans (by simp)⟩
  have vT : ∀ x, v.threadAt x = if x = c then
        ⟨{ s.replyAt c with call := .queued, badge := f.badge, words := w, transfer := t },
          ⟨.call, f.object, f.entry :: (t.map (·.source)).toList, (s.waitAt c).generation + 1, d,
            none, (s.endpointAt i).last, none⟩, (s.threadAt c).run, (s.threadAt c).results⟩
      else if (s.endpointAt i).last = some x then
        { s.threadAt x with wait := { s.waitAt x with next := some c } }
      else s.threadAt x := fun x => by
    subst hv
    rcases hq : (s.endpointAt i).last with _ | l
    · by_cases hx : x = c <;> simp [CallQueueLemmas.pushQueue_eq, hq, hx, hc]
    · have hl := hl l hq
      have he : l = x ↔ x = l := eq_comm
      by_cases hx : x = c <;> by_cases hxl : x = l <;>
        simp_all [CallQueueLemmas.pushQueue_eq]
  obtain ⟨q1, -, q3, q4, q5⟩ :=
    CallFrameLemmas.sourceReady_frame v f.object (s.endpointAt i).bound.slot.toNat
  have qT := CallFrameLemmas.sourceReady_threadAt v f.object (s.endpointAt i).bound.slot.toNat
  obtain ⟨b1, b2, b3, b4⟩ := block_slots h (by rw [q4, v2]; exact hd)
  refine ⟨b1.trans (q1.trans v1), b3, fun j => ?_, fun x => ?_⟩
  · rw [State.endpointAt, b2, q3]
    subst hv
    exact Eq.trans (CallQueueLemmas.pushQueue_endpointAt (by exact hi) j) rfl
  · rw [b4, qT c, qT x, q5, v3]
    generalize (s.endpointAt i).bound = b
    by_cases hx : x = c
    · subst hx
      have ha : ¬(x = b.slot.toNat ∧ CallFrameLemmas.acts v b.slot.toNat f.object = true) := by
        rintro ⟨rfl, ha⟩
        obtain ⟨eps, he⟩ := CallFrameLemmas.acts_kind ha
        simp [vT] at he
      simp [ha, hc, vT]
    · have hk : (v.waitAt x).kind = (s.waitAt x).kind := by
        simp only [State.waitAt, vT, hx, ↓reduceIte]; split <;> rfl
      have ha : (x = b.slot.toNat ∧ CallFrameLemmas.acts v b.slot.toNat f.object = true) ↔
          x = b.slot.toNat ∧ wokenBySet s f.object b = true := and_congr_right fun hb => by
        simp only [CallFrameLemmas.acts, wokenBySet, ← hb, hk]
        cases (s.waitAt x).kind <;> rfl
      simp only [hx, false_and, ↓reduceIte, ha, vT, State.waitAt]
      split
      · rename_i hw
        simp only [← hw.1, hx, ↓reduceIte]
        split <;> rfl
      · rfl

end Krepi.Proofs.Ipc.Refinement.SpecLemmas
