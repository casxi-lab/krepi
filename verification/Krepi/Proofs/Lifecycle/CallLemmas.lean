module

public import Krepi.Proofs.Lifecycle.LedgerLemmas
public import Krepi.Proofs.Lifecycle.LinkLemmas
import Krepi.Proofs.Ipc.CallFrameLemmas
import Krepi.Proofs.Ipc.ComposedLemmas
import Krepi.Proofs.Ipc.EndDeliveredLemmas
import Krepi.Proofs.Ipc.EndQueuedLemmas
import Krepi.Proofs.Ipc.EndReceiveLemmas
import Krepi.Proofs.Ipc.IpcEntryLemmas
import Krepi.Proofs.Ipc.IpcLedgerLemmas
import Krepi.Proofs.Ipc.IpcStateLemmas
import Krepi.Proofs.Ipc.PropStepLemmas
import Krepi.Proofs.Ipc.QueueLemmas
import Krepi.Proofs.Ipc.StepFrameLemmas
import Krepi.Proofs.Waits.WaitAlignLemmas
import Krepi.Proofs.Waits.WaitEndLemmas
import Krepi.Proofs.Waits.WaitStateLemmas
import Krepi.Proofs.Waits.WaitStepLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: the ends of calls and receives, and the removal of a thread

- From any state with the invariants of the ledger, `settle_run`, `drainStep_run` and
  `replyDeleted_run` say what a success does to the ledger and to the dispatch, as a `LedgerRun`
  with the steps that the statements list.
- From a state that is `Synced`, `settle_synced`, `drainStep_synced` and `replyDeleted_synced` say
  that the function succeeds and either changes nothing or ends one wait (`Ends`), which one, and
  that the state after it is `Synced`. `remove_synced` says so of the removal of a thread.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.CallLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Objects (ObjectRef)
open Krepi.SpecProperties.Lifecycle
open Krepi.Proofs.Ipc.IpcStateLemmas (ipc_map_ok)
open Krepi.Proofs.Ipc.IpcEntryLemmas
open Krepi.Proofs.Ipc.PropStepLemmas
open Krepi.Proofs.Ipc.HomesLemmas (HoldsFor ReceiversLive)
open Krepi.Proofs.Lifecycle.RelationLemmas Krepi.Proofs.Lifecycle.FrameLemmas
open Krepi.Proofs.Lifecycle.LedgerLemmas Krepi.Proofs.Lifecycle.LinkLemmas

variable {s s' : State} {now : UInt64} {c t : Nat} {j : Ipc.State} {w : Waits.State}

/-! ## The ledger and the dispatch, from any state -/

/-- The delivered calls that a step ends read the reply records of the two states alone. -/
theorem endedCalls_congr {u u' : State} (hc : u.table.capacity .thread = s.table.capacity .thread)
    (h : ∀ x, (u.ipc.replyAt x).call = (s.ipc.replyAt x).call)
    (h' : ∀ x, (u'.ipc.replyAt x).call = (s'.ipc.replyAt x).call) :
    endedCalls u u' = endedCalls s s' := by
  simp only [endedCalls, hc, h, h']

private theorem quiet_run (hb : Booked s) (hl : j.ledger = s.ledger)
    (hd : j.dispatch = s.dispatch) : LedgerRun s ((s.putIpc j).putWaits w) [] now :=
  (LedgerRun.refl hb).congr hl hd rfl

/-- A step that ends no delivered call and keeps the ledger and the dispatch. -/
private theorem none_run (hb : Booked s) (hl : j.ledger = s.ledger)
    (hd : j.dispatch = s.dispatch)
    (h : ∀ x, (s.ipc.replyAt x).call = .delivered → (j.replyAt x).call ≠ .none) :
    let l := (endedCalls s ((s.putIpc j).putWaits w)).flatMap (endSteps s · now)
    LedgerRun s ((s.putIpc j).putWaits w) l now ∧ (l.length = 2 ↔ charges l = true) := by
  have e : endedCalls s ((s.putIpc j).putWaits w) = [] := List.filter_eq_nil_iff.2 fun x _ hx => by
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    exact h x hx.1 hx.2
  rw [e]
  exact ⟨quiet_run hb hl hd, by simp [charges]⟩

private theorem delivered_run (hb : Booked s)
    (hl : s.threads.length = s.table.capacity .thread) {r p wake}
    (hc : (s.ipc.replyAt c).call = .delivered)
    (h : s.ipc.endDelivered c r p wake now = .ok j) :
    let l := (endedCalls s ((s.putIpc j).putWaits w)).flatMap (endSteps s · now)
    LedgerRun s ((s.putIpc j).putWaits w) l now ∧ (l.length = 2 ↔ charges l = true) := by
  have hn : (s.ipc.replyAt c).call ≠ .none := by simp [hc]
  obtain ⟨-, hk, hz, -⟩ := endDelivered_facts h hn
  have e : endedCalls s ((s.putIpc j).putWaits w) = [c] := by
    have hp : ((s.ipc.replyAt c).call == .delivered &&
        (((s.putIpc j).putWaits w).ipc.replyAt c).call == .none) = true := by
      have hz : (((s.putIpc j).putWaits w).ipc.replyAt c).call = .none := hz
      simp only [hc, hz, beq_self_eq_true, Bool.and_self]
    unfold endedCalls
    rw [filter_range_one (c := c) fun x hx => ?_, ite_eq_left ⟨hl ▸ lt_length (Or.inl hn), hp⟩]
    rw [show (((s.putIpc j).putWaits w).ipc.replyAt x).call = _ from (hk x hx).2.2]
    cases (s.ipc.replyAt x).call <;> rfl
  rw [e, List.flatMap_singleton]
  refine ⟨?_, endSteps_length s c now⟩
  obtain ⟨i, hi, rfl⟩ := endDelivered_ok h
  exact (withdrawChain_run hb hi).congr (by cases wake <;> rfl) (by cases wake <;> rfl) rfl

private theorem endReceive_call (i : Ipc.State) (c : Nat) r p wake x :
    ((i.endReceive c r p wake).replyAt x).call = (i.replyAt x).call := by
  unfold Ipc.State.endReceive
  split <;> simp only [replyAt_enqueue, Ipc.IpcDeliverLemmas.complete_replyAt] <;>
    exact (call_modifyReply _ _ _ _ (by exact fun _ => rfl)).trans
      (congrArg (·.call) (Ipc.IpcStateLemmas.setEndpoint_replyAt ..))

/-- The steps and the dispatch of a settlement with `Cancelled` that succeeds; the steps are two
exactly when they charge. -/
theorem settle_run (hb : Booked s) (hl : s.threads.length = s.table.capacity .thread)
    (h : s.settle t now = .ok s') :
    let l := (endedCalls s s').flatMap (endSteps s · now)
    LedgerRun s s' l now ∧ (l.length = 2 ↔ charges l = true) := by
  obtain ⟨⟨_, a⟩, h1, rfl⟩ := ipc_map_ok.1 h
  obtain ⟨j, w, h2, rfl⟩ := afterIpc_frame h1
  obtain ⟨c, -, ⟨hq, rfl, -⟩ | ⟨hc, h, -⟩ | ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩⟩ := settle_ok h2
  · obtain ⟨-, e1, e2, -, -, e3⟩ := endQueued_frame s.ipc c (Ipc.SettleOutcome.cancelled).results
      (Ipc.SettleOutcome.cancelled).pause (Ipc.SettleOutcome.cancelled).wakes
    refine none_run hb e1 e2 fun x hx => ?_
    rw [e3 x (by rintro rfl; rw [hq] at hx; cases hx), hx]
    simp
  · exact delivered_run hb hl hc h
  · exact none_run hb (Ipc.ComposedLemmas.endReceive_ledger ..) rfl fun x hx => by
      rw [endReceive_call, hx]
      simp
  · exact none_run hb rfl rfl fun x hx => by simp [hx]

/-- The steps and the dispatch of the deletion of a live reply capability that succeeds. -/
theorem replyDeleted_run (hb : Booked s) (hl : s.threads.length = s.table.capacity .thread)
    {caller : ObjectRef} {g : UInt64} (h : s.replyDeleted caller g now = .ok s') :
    LedgerRun s s' ((endedCalls s s').flatMap (endSteps s · now)) now := by
  obtain ⟨⟨_, a⟩, h1, rfl⟩ := ipc_map_ok.1 h
  obtain ⟨j, w, h2, rfl⟩ := afterIpc_frame h1
  obtain ⟨rfl, -⟩ | ⟨c, -, hc, -, h, -⟩ := replyDeleted_ok h2
  · exact (none_run hb rfl rfl fun x hx => by simp [hx]).1
  · exact (delivered_run hb hl hc h).1

/-- The steps and the dispatch of one step of the drain of an endpoint that succeeds: those for the
end of a delivered call, unless a call is in the queue. -/
theorem drainStep_run (hb : Booked s) (hl : s.threads.length = s.table.capacity .thread)
    {ep : ObjectRef} {r : Ipc.DrainResult} (h : s.drainStep ep now = .ok (s', r)) :
    LedgerRun s s' ((if (s.ipc.endpointAt ep.slot.toNat).first = none then endedCalls s s'
      else []).flatMap (endSteps s · now)) now := by
  obtain ⟨j, w, h2, rfl⟩ := afterIpc_frame h
  obtain ⟨k, hk, h⟩ := drainStep_ok h2
  obtain rfl := resolveEndpoint_slot hk
  obtain ⟨rv, -, rfl, -⟩ | ⟨c, -, hf, rfl, -⟩ | ⟨c, -, hf, hs, h, -⟩ | ⟨-, hf, -, rfl, -⟩ := h
  · split
    · exact (none_run hb (Ipc.ComposedLemmas.endReceive_ledger ..) rfl fun x hx => by
        rw [endReceive_call, hx]
        simp).1
    · exact quiet_run hb (Ipc.ComposedLemmas.endReceive_ledger ..) rfl
  · rw [ite_eq_right (by simp [hf])]
    obtain ⟨-, e1, e2, -⟩ := endQueued_frame s.ipc c (some (.status .peerClosed)) none true
    exact quiet_run hb e1 e2
  · rw [ite_eq_left hf]
    exact (delivered_run hb hl (servedCall_some hs) h).1
  · rw [ite_eq_left hf]
    exact (none_run hb rfl rfl fun x hx => by simp [hx]).1

/-! ## One end of a call or of a receive -/

/-- `j` is `i` after the end of the call or of the receive in which thread slot `c` waits. -/
private inductive IpcEnd (i j : Ipc.State) (c : Nat) (r : Option Ipc.Results) (wake : Bool)
    (now : UInt64) : Prop
  | queued : (i.replyAt c).call = .queued → j = i.endQueued c r none wake → IpcEnd i j c r wake now
  | delivered : (i.replyAt c).call = .delivered → i.endDelivered c r none wake now = .ok j →
      IpcEnd i j c r wake now
  | receive : (i.waitAt c).kind = .receive → j = i.endReceive c r none wake →
      IpcEnd i j c r wake now

/-- What such an end does to the threads, to the endpoints and to the queues. -/
private structure Ended (i j : Ipc.State) (c : Nat) (wake : Bool) : Prop where
  caps : j.caps = i.caps
  sizes : j.threads.length = i.threads.length ∧ j.endpoints.length = i.endpoints.length
  own : j.waitAt c = { i.waitAt c with kind := .none, pause := none, prev := none, next := none }
  wait : ∀ x, x ≠ c → j.waitAt x = { i.waitAt x with
    prev := (j.waitAt x).prev, next := (j.waitAt x).next }
  kept : ∀ x, x ≠ c → (i.waitAt x).kind ≠ .call → j.waitAt x = i.waitAt x
  run : ∀ x, (j.threadAt x).run = if x = c ∧ wake = true then .ready else (i.threadAt x).run
  reply : ∀ x, x ≠ c → { j.replyAt x with serving := (i.replyAt x).serving } = i.replyAt x
  call : (j.replyAt c).call = .none ∧ (j.replyAt c).generation =
    if (i.replyAt c).call = .delivered then (i.replyAt c).generation + 1
    else (i.replyAt c).generation
  framed : Ipc.StepFrameLemmas.Framed i j
  queue : ∀ k < i.table.capacity .endpoint,
    j.queue k = (i.queue k).filter fun x => ![c].contains x

section Ends

open Krepi.Proofs.Ipc.EndQueuedLemmas Krepi.Proofs.Ipc.QueueLemmas

variable {own : Ipc.Homes} {i k : Ipc.State} {r : Option Ipc.Results} {wake : Bool}

private theorem tail_run (hc : c < k.threads.length) (x : Nat) :
    ((wakeTail k c r none wake).threadAt x).run =
      if x = c ∧ wake = true then .ready else (k.threadAt x).run := by
  rw [wakeTail_threadAt hc]
  by_cases hx : x = c
  · subst hx
    cases wake <;> simp
  · simp [hx]

private theorem contains_one (c : Nat) : (fun x => ![c].contains x) = (· != c) := by
  funext x
  simp only [List.contains_cons, List.contains_nil, Bool.or_false]
  rfl

/-- A queue that does not hold `c` and whose threads keep their links. -/
private theorem queue_kept (hw : j.WellFormed) {n : Nat} (hq : QueueOk i n (i.queue n))
    (hcap : j.threadCapacity = i.threadCapacity) (hc : c ∉ i.queue n)
    (he : (j.endpointAt n).first = (i.endpointAt n).first ∧
      (j.endpointAt n).last = (i.endpointAt n).last)
    (hx : ∀ x ∈ i.queue n, j.waitAt x = i.waitAt x)
    (hs : ∀ x, x ≠ c → (j.waitAt x).source = (i.waitAt x).source ∧
      (j.replyAt x).call = (i.replyAt x).call) (h0 : (j.replyAt c).call = .none) :
    j.queue n = (i.queue n).filter fun x => ![c].contains x := by
  rw [contains_one, List.filter_eq_self.2 fun x h => bne_iff_ne.2 fun e : x = c => hc (e ▸ h)]
  refine queue_eq_of_ok hw (queueOk_congr hq hcap he.1 he.2
    (fun x h => ⟨hx x h, (hs x fun e => hc (e ▸ h)).2⟩) fun x _ h1 h2 => ?_)
  have e : x ≠ c := by
    rintro rfl
    rw [h0] at h1
    cases h1
  rw [(hs x e).2] at h1
  rw [Ipc.State.waitsOn, (hs x e).1] at h2
  exact ⟨h1, h2⟩

private theorem ended_queued (hw : i.WellFormed) (hh : HoldsFor own i)
    (hc : (i.replyAt c).call = .queued) (hw' : (i.endQueued c r none wake).WellFormed) :
    Ended i (i.endQueued c r none wake) c wake := by
  have hlt := Ipc.IpcStateLemmas.lt_of_call hw (c := c) (by simp [hc])
  have hl : c < i.threads.length := hw.2.2.1 ▸ hlt
  have hsrc := hh.2.2.1.2 c hlt hc
  have hu := unlink_waitAt hw (i.waitAt c).source.slot.toNat hlt
  have hue := unlink_endpointAt (hw.2.1 ▸ hsrc) c
  obtain ⟨-, -, -, u4, u5, u6⟩ := unlink_frame i (i.waitAt c).source.slot.toNat c
  obtain ⟨e1, -, -, e4, e5, e6, e7, -⟩ := endQueued_views hw hlt r none wake
  have hqi := queueOk_of_linked (hh.2.2.1.1 _ hsrc)
  have hcq := hqi.covers c hlt hc (by simp [Ipc.State.waitsOn])
  have hW : ∀ x, x ≠ c → (i.endQueued c r none wake).waitAt x = { i.waitAt x with
      next := if (i.waitAt c).prev = some x then (i.waitAt c).next else (i.waitAt x).next,
      prev := if (i.waitAt c).next = some x then (i.waitAt c).prev else (i.waitAt x).prev } :=
    fun x hx => by rw [e7, hu, ite_eq_right hx, ite_eq_right hx]
  have hkept : ∀ x, x ≠ c → x ∉ i.queue (i.waitAt c).source.slot.toNat →
      (i.endQueued c r none wake).waitAt x = i.waitAt x := fun x hx hn => by
    rw [hW x hx, ite_eq_right fun e => hn (unlink_neighbours hqi hcq (Or.inl e)),
      ite_eq_right fun e => hn (unlink_neighbours hqi hcq (Or.inr e))]
  have hR : ∀ x, x ≠ c → (i.endQueued c r none wake).replyAt x = i.replyAt x := fun x hx => by
    rw [e6, ite_eq_right hx]
  have hz : ((i.endQueued c r none wake).replyAt c).call = .none := by simp [e6]
  have hE : ∀ n, (i.endQueued c r none wake).endpointAt n =
      (i.unlinkQueue (i.waitAt c).source.slot.toNat c).endpointAt n := fun n => by
    simp only [Ipc.State.endpointAt, e5]
  have hcap : (i.endQueued c r none wake).threadCapacity = i.threadCapacity := by
    simp only [Ipc.State.threadCapacity, Ipc.State.table, e1]
  refine ⟨e1, ⟨e4, by rw [e5, u5]⟩, by rw [e7, ite_eq_left rfl], fun x hx => by rw [hW x hx],
    fun x hx hn => hkept x hx fun h => hn (hqi.queued x h).2.1, fun x => ?_,
    fun x hx => by rw [hR x hx], ⟨hz, by simp [e6, hc]⟩,
    Ipc.StepFrameLemmas.endQueued_framed .., fun n hn => ?_⟩
  · rw [endQueued_eq, tail_run (by rw [(modifyReply_frame ..).2.2.2.2, u4]; exact hl),
      (modifyReply_reads ..).2, (u6 x).2]
  · by_cases e : n = (i.waitAt c).source.slot.toNat
    · subst e
      rw [contains_one, ← hqi.nodup.erase_eq_filter]
      exact queue_eq_of_ok hw' (unlink_queueOk hqi hcq hcap (by rw [hE, hue]; simp)
        (by rw [hE, hue]; simp) hW (fun x hx => by rw [hR x hx]) (by rw [hz]; simp))
    · have hqn := queueOk_of_linked (hh.2.2.1.1 n hn)
      have hon : ∀ x ∈ i.queue n, x ∉ i.queue (i.waitAt c).source.slot.toNat := fun x h1 h2 => by
        have h1 := (hqn.queued x h1).2.2
        have h2 := (hqi.queued x h2).2.2
        simp only [Ipc.State.waitsOn, beq_iff_eq] at h1 h2
        exact e (h1.symm.trans h2)
      have hcn : c ∉ i.queue n := fun h => hon c h hcq
      exact queue_kept hw' hqn hcap hcn (by rw [hE, hue, ite_eq_right e]; exact ⟨rfl, rfl⟩)
        (fun x h => hkept x (fun e => hcn (e ▸ h)) (hon x h))
        (fun x hx => ⟨by rw [hW x hx], by rw [hR x hx]⟩) hz

/-- The ends that leave every queue as it is. -/
private theorem ended_unqueued (hh : HoldsFor own i)
    (hj : j = wakeTail k c r none wake) (hw' : j.WellFormed) (hcaps : k.caps = i.caps)
    (hs : k.threads.length = i.threads.length ∧ k.endpoints.length = i.endpoints.length)
    (hc : c < i.threads.length) (hn : (i.replyAt c).call ≠ .queued)
    (ht : ∀ x, k.waitAt x = i.waitAt x ∧ (k.threadAt x).run = (i.threadAt x).run)
    (hr : ∀ x, x ≠ c → { k.replyAt x with serving := (i.replyAt x).serving } = i.replyAt x)
    (h0 : (k.replyAt c).call = .none ∧ (k.replyAt c).generation =
      if (i.replyAt c).call = .delivered then (i.replyAt c).generation + 1
      else (i.replyAt c).generation) (hf : Ipc.StepFrameLemmas.Framed i j)
    (he : ∀ n, (k.endpointAt n).first = (i.endpointAt n).first ∧
      (k.endpointAt n).last = (i.endpointAt n).last) : Ended i j c wake := by
  subst hj
  have hck : c < k.threads.length := hs.1 ▸ hc
  have hrd := wakeTail_reads hck r none wake
  obtain ⟨w1, -, -, w4, w5⟩ := wakeTail_frame k c r none wake
  have hW : ∀ x, x ≠ c → (wakeTail k c r none wake).waitAt x = i.waitAt x := fun x hx => by
    rw [(hrd x).2.1, ite_eq_right hx, (ht x).1]
  have hz : ((wakeTail k c r none wake).replyAt c).call = .none := by rw [(hrd c).1]; exact h0.1
  refine ⟨w1.trans hcaps, ⟨w5.trans hs.1, by rw [w4]; exact hs.2⟩,
    by rw [(hrd c).2.1, ite_eq_left rfl, (ht c).1], fun x hx => by rw [hW x hx],
    fun x hx _ => hW x hx, fun x => by rw [tail_run hck, (ht x).2],
    fun x hx => by rw [(hrd x).1]; exact hr x hx, by rw [(hrd c).1]; exact h0, hf, fun n hn' => ?_⟩
  have hq := queueOk_of_linked (hh.2.2.1.1 n hn')
  have hcn : c ∉ i.queue n := fun h => hn (hq.queued c h).1
  refine queue_kept hw' hq ?_ hcn ?_ (fun x h => hW x fun e => hcn (e ▸ h))
    (fun x hx => ⟨by rw [hW x hx], ?_⟩) hz
  · simp only [Ipc.State.threadCapacity, Ipc.State.table, w1, hcaps]
  · simp only [Ipc.State.endpointAt, w4]
    exact he n
  · rw [(hrd x).1, ← congrArg (·.call) (hr x hx)]

/-- An end keeps the invariants of the IPC component. -/
private theorem ended (hw : i.WellFormed) (hh : HoldsFor own i) (he : IpcEnd i j c r wake now) :
    j.WellFormed ∧ HoldsFor own j ∧ Ended i j c wake := by
  cases he with
  | queued hc hj =>
    subst hj
    obtain ⟨h1, h2, -⟩ := endQueued_keepsFor hw hh hc r none wake
    exact ⟨h1, h2, ended_queued hw hh hc h1⟩
  | delivered hc hj =>
    obtain ⟨h1, h2, -⟩ := Ipc.EndDeliveredLemmas.endDelivered_keeps hw hh hc hj
    have hf := Ipc.StepFrameLemmas.endDelivered_framed hj
    obtain ⟨u, hu, e⟩ := endDelivered_ok hj
    have hn : (i.replyAt c).call ≠ .none := by simp [hc]
    have hl := lt_length (Or.inl hn)
    obtain ⟨f1, f2, f3, -⟩ := Ipc.IpcLedgerLemmas.withdrawChain_frame hu
    have ht : ∀ x, u.threadAt x = i.threadAt x := fun x => by simp only [Ipc.State.threadAt, f3]
    have hrd := endDelivered_facts hj hn
    rw [e, Ipc.EndDeliveredLemmas.endTail_eq] at hrd
    rw [Ipc.EndDeliveredLemmas.endTail_eq] at e
    have hck : c < ((u.modifyReply c fun x => { x with
        generation := x.generation + 1, call := .none }).modifyReply (i.serverOf c) fun x =>
          if x.serving == some c then { x with serving := none } else x).threads.length := by
      simp only [modifyReply_frame, f3]
      exact hl
    refine ⟨h1, h2, ended_unqueued hh e h1 (by simp only [modifyReply_frame, f1])
      ⟨by simp only [modifyReply_frame, f3], by simp only [modifyReply_frame, f2]⟩ hl (by simp [hc])
      (fun x => ⟨(modifyReply_reads ..).1.trans ((modifyReply_reads ..).1.trans
        (congrArg (·.wait) (ht x))), (modifyReply_reads ..).2.trans ((modifyReply_reads ..).2.trans
          (congrArg (·.run) (ht x)))⟩)
      (fun x hx => ?_) ?_ hf fun n => by
         simp only [Ipc.State.endpointAt, modifyReply_frame, f2, and_self]⟩
    · have hx' : (u.modifyReply c fun x => { x with
          generation := x.generation + 1, call := .none }).replyAt x = i.replyAt x := by
        rw [replyAt_modifyReply, ite_eq_right fun h => hx h.1, Ipc.State.replyAt, ht]
        rfl
      rw [replyAt_modifyReply]
      split
      · rename_i e
        rw [← e.1, hx']
        split <;> rfl
      · rw [hx']
    · obtain ⟨-, -, a, -, b⟩ := hrd
      rw [(wakeTail_reads hck r none wake c).1] at a b
      exact ⟨a, by rw [ite_eq_left hc]; exact b⟩
  | receive hk hj =>
    subst hj
    obtain ⟨h1, h2, -⟩ := Ipc.EndReceiveLemmas.endReceive_keeps hw hh hk r none wake
    have hlt := Ipc.IpcStateLemmas.lt_of_kind hw (c := c) (by simp [hk])
    have hl : c < i.threads.length := hw.2.2.1 ▸ hlt
    have hz : (i.replyAt c).call = .none := Decidable.byContradiction fun h => by
      have := (hh.2.2.2.2.1 c hlt).1.1 h
      rw [hk] at this
      cases this
    refine ⟨h1, h2, ended_unqueued hh (Ipc.EndReceiveLemmas.endReceive_eq i c r none wake) h1
      (by simp only [modifyReply_frame]; rfl) ⟨by simp only [modifyReply_frame]; rfl,
        by simp only [modifyReply_frame]; exact List.length_set⟩ hl (by simp [hz])
      (fun x => by simp only [modifyReply_reads]; exact ⟨rfl, rfl⟩) (fun x hx => ?_) ?_
      (Ipc.StepFrameLemmas.endReceive_framed ..) fun n => ?_⟩
    · rw [replyAt_modifyReply, ite_eq_right fun h => hx h.1]
      rfl
    · rw [replyAt_modifyReply]
      split <;> simp [hz, Ipc.State.modifyEndpoint]
    · rw [show ((Ipc.State.modifyReply _ c _).endpointAt n) =
        (i.modifyEndpoint (i.waitAt c).source.slot.toNat fun e =>
          if e.receiver == some c then { e with receiver := none } else e).endpointAt n by rfl,
        Ipc.State.modifyEndpoint, Ipc.IpcStateLemmas.endpointAt_setEndpoint]
      split
      · rename_i e
        rw [e.1]
        split <;> exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩

private theorem receiver_iff (hw : i.WellFormed) (hh : HoldsFor own i) {n e : Nat}
    (hn : n < i.table.capacity .endpoint) : (i.endpointAt n).receiver = some e ↔
      (i.waitAt e).kind = .receive ∧ (i.waitAt e).source.slot.toNat = n := by
  refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · have := hh.2.2.2.1.1 n hn
    simp only [Ipc.HomesLemmas.receiverWaitsFor, h, Option.all_some, Bool.and_eq_true, beq_iff_eq,
      Ipc.State.waitsOn] at this
    exact ⟨this.1.1.1.1.1.2, this.1.1.1.1.2⟩
  · rw [← h2]
    exact (hh.2.2.2.1.2 e (Ipc.IpcStateLemmas.lt_of_kind hw (by simp [h1])) h1).2

private theorem serving_iff (hw : i.WellFormed) (hh : HoldsFor own i) {x d : Nat} :
    (i.replyAt x).serving = some d ↔
      (i.replyAt d).call = .delivered ∧ i.serverOf d = x := by
  have hS := hh.2.2.2.2.2.2.1
  refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · have hx : x < i.threadCapacity := hw.2.2.1 ▸ Nat.lt_of_not_le fun hl => by
      simp [Ipc.State.replyAt, Ipc.IpcStateLemmas.threadAt_of_le hl, Ipc.ThreadSlot.fresh,
        Ipc.ReplyRecord.fresh] at h
    simpa [h] using (hS x hx).1
  · rw [← h2]
    exact (hS d (Ipc.IpcStateLemmas.lt_of_call hw (by simp [h1]))).2 h1

private theorem Ended.source (E : Ended i j c wake) (x : Nat) :
    (j.waitAt x).source = (i.waitAt x).source := by
  by_cases e : x = c
  · rw [e, E.own]
  · rw [E.wait x e]

private theorem Ended.calls (E : Ended i j c wake) {x : Nat} (e : x ≠ c) :
    (j.replyAt x).call = (i.replyAt x).call := by
  rw [← congrArg (·.call) (E.reply x e)]

private theorem Ended.serving (E : Ended i j c wake) (hw : i.WellFormed) (hh : HoldsFor own i)
    (hw' : j.WellFormed) (hh' : HoldsFor own j) (x : Nat) : (j.replyAt x).serving =
      (i.replyAt x).serving.filter fun d => (j.replyAt d).call == .delivered := by
  refine Option.ext fun d => ?_
  rw [serving_iff hw' hh', Option.filter_eq_some_iff, serving_iff hw hh,
    serverOf_eq E.source fun n => (E.framed.2 n).1, beq_iff_eq]
  by_cases e : d = c
  · simp [e, E.call.1]
  · rw [E.calls e]
    exact ⟨fun h => ⟨h, h.1⟩, fun h => h.1⟩

private theorem Ended.receivers (E : Ended i j c wake) (hw : i.WellFormed) (hh : HoldsFor own i)
    (hw' : j.WellFormed) (hh' : HoldsFor own j) (n : Nat) : (j.endpointAt n).receiver =
      (i.endpointAt n).receiver.filter fun x => ![c].contains x := by
  by_cases hn : n < i.table.capacity .endpoint
  · have hn' : n < j.table.capacity .endpoint := by rw [Ipc.State.table, E.caps]; exact hn
    refine Option.ext fun e => ?_
    rw [receiver_iff hw' hh' hn', Option.filter_eq_some_iff, receiver_iff hw hh hn, E.source]
    by_cases he : e = c
    · simp [he, E.own]
    · rw [E.wait e he]
      exact ⟨fun h => ⟨h, (congrFun (contains_one c) e).trans (bne_iff_ne.2 he)⟩, fun h => h.1⟩
  · have hl : i.endpoints.length ≤ n := hw.2.1 ▸ Nat.le_of_not_lt hn
    rw [Ipc.IpcStateLemmas.endpointAt_of_le hl,
      Ipc.IpcStateLemmas.endpointAt_of_le (E.sizes.2 ▸ hl)]
    rfl

private theorem Ended.queues (E : Ended i j c wake) (hw : i.WellFormed) (n : Nat) :
    j.queue n = (i.queue n).filter fun x => ![c].contains x := by
  by_cases hn : n < i.table.capacity .endpoint
  · exact E.queue n hn
  · have hl : i.endpoints.length ≤ n := hw.2.1 ▸ Nat.le_of_not_lt hn
    simp only [Ipc.State.queue, Ipc.IpcStateLemmas.endpointAt_of_le hl,
      Ipc.IpcStateLemmas.endpointAt_of_le (E.sizes.2 ▸ hl), Ipc.Endpoint.cleared,
      Ipc.IpcStateLemmas.queueFrom_none, List.filter_nil]

end Ends

/-! ## The state after an entry that ends one wait -/

open Krepi.Proofs.Waits.WaitCoreLemmas Krepi.Proofs.Waits.WaitQueueLemmas
open Krepi.Proofs.Waits.WaitEndLemmas (EndStep endWait_step)

/-- An entry of the IPC component that has ended the call or the receive of `c`. -/
private theorem afterIpc_end (h : Synced s) {o : Waits.Outcome} {r : Option Ipc.Results}
    (ho : o = .cancelled ∨ o = .peerClosed) (he : IpcEnd s.ipc j c r o.wakes now) {α : Type}
    (a : α) : ∃ s', s.afterIpc (.ok (j, a)) o = .ok (s', a) ∧ Synced s' ∧
      Ends s s' [⟨c, s.waits.resultsOf c o, [], o.wakes⟩] := by
  have hp : o.pause = none := by rcases ho with rfl | rfl <;> rfl
  have hg : ∀ w : Waits.State, w.removedOf c o = [] := fun w => by
    rcases ho with rfl | rfl <;> rfl
  have hres : ∀ w : Waits.State, w.resultsOf c o = s.waits.resultsOf c o := fun w => by
    rcases ho with rfl | rfl <;> rfl
  obtain ⟨hw, hh⟩ := h.calls
  obtain ⟨hw', hh', E⟩ := ended hw hh he
  have hcap : j.threadCapacity = s.waits.threadCapacity := by
    rw [Ipc.State.threadCapacity, Ipc.State.table, E.caps]
    rfl
  have hkc : (s.ipc.waitAt c).kind = .call ∨ (s.ipc.waitAt c).kind = .receive := by
    have hC : (s.ipc.replyAt c).call ≠ .none → (s.ipc.waitAt c).kind = .call := fun e =>
      (hh.2.2.2.2.1 c (Ipc.IpcStateLemmas.lt_of_call hw e)).1.1 e
    rcases he with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
    · exact Or.inl (hC (by simp [e]))
    · exact Or.inl (hC (by simp [e]))
    · exact Or.inr e
  obtain ⟨hlen, hal⟩ := h.aligned
  have hcl : c < s.waits.threads.length :=
    hlen ▸ lt_length (Or.inr (by rcases hkc with e | e <;> simp [e]))
  have hkind : ∀ x < s.waits.threads.length,
      (s.ipc.waitAt x).kind = .call → (s.waits.waitAt x).kind = .call := fun x hx => by
    rw [hal x hx]
    simp only [Waits.State.ipcWait, Waits.State.ipcKind]
    cases (s.waits.waitAt x).kind <;> simp
  have hkw : (s.waits.waitAt c).kind ≠ .none := fun e => by
    rw [hal c hcl] at hkc
    simp [Waits.State.ipcWait, Waits.State.ipcKind, e] at hkc
  have hended : s.endedBy j = [c] := by
    rw [endedBy_eq (c := c) (fun x hx => by rw [E.wait x hx]) (by rw [E.own]; rfl),
      ite_eq_left ⟨Nat.lt_of_lt_of_eq hcl hlen.symm, by rcases hkc with e | e <;> rw [e] <;> rfl⟩]
  have g := linkCalls_core s.waits j
  obtain ⟨hlw, hlh, hlq⟩ := linkCalls_keeps (i := j) h.waits.1 h.waits.2 fun x => by
    rw [← hcap]
    exact (Ipc.EndQueuedLemmas.shaped_reads hw' x).2.2
  have hls := (holds_iff.1 hlh).1
  have hk1 : ((linkCalls s.waits j).waitAt c).kind ≠ .none := by rw [g.kind]; exact hkw
  have S := endWait_step hlw hls hk1 (s.waits.resultsOf c o) none []
  obtain ⟨hv1, hv2⟩ := Waits.WaitStepLemmas.endStep_holds hlw hlh S
  have hcomp : (linkCalls s.waits j).complete ((linkCalls s.waits j).threadRef c)
      ((linkCalls s.waits j).waitAt c).generation o =
        .ok ((linkCalls s.waits j).endWait c (s.waits.resultsOf c o) none [],
          if o.wakes then some ((linkCalls s.waits j).threadRef c) else none) := by
    simp only [Waits.State.complete, (resolve_of_pending hlw hls hk1).1, bind, Except.bind,
      Waits.State.pending, bne_iff_ne.2 hk1, beq_self_eq_true, Bool.and_self, ↓reduceIte, hres, hp,
      hg]
    rfl
  generalize (linkCalls s.waits j).endWait c (s.waits.resultsOf c o) none [] = w at S hv1 hv2 hcomp
  have hok : s.afterIpc (.ok (j, a)) o = .ok ((s.putIpc j).putWaits w, a) := by
    simp only [State.afterIpc, Except.mapError, bind, Except.bind, hended, List.all_cons,
      h.alive c hkw, List.all_nil, Bool.and_self, Bool.not_true, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, List.foldlM_cons, hcomp, Except.map, List.foldlM_nil, pure,
      Except.pure]
  have hi : ((s.putIpc j).putWaits w).ipc = j := ipc_putIpc (s := s) E.caps
  have hv : ((s.putIpc j).putWaits w).waits = w :=
    waits_putWaits (s := s.putIpc j) (S.caps.trans g.caps) (S.bounds.trans g.bounds)
  have hwl := S.threads.trans g.threads
  have hA : w.Aligned j := by
    refine ⟨E.sizes.1.trans (hlen.trans hwl.symm), fun x hx => ?_⟩
    rw [hwl] at hx
    by_cases e : x = c
    · subst e
      rw [Waits.WaitAlignLemmas.endStep_ipcWait hls S (Nat.lt_of_lt_of_eq hx h.waits.1.2.2.1)
        fun hk => ?_, linkCalls_ipcWait, ← hal x hx, E.own]
      · split <;> rfl
      · rw [g.kind] at hk
        refine (congrArg (·.wait.queue) (linkCalls_threadAt s.waits j x)).trans ?_
        rw [ite_eq_left hk, E.own]
        rfl
    · rw [Waits.WaitAlignLemmas.endStep_ipcWait_ne S e, linkCalls_ipcWait, ← hal x hx]
      split
      · exact E.wait x e
      · rename_i hk
        exact E.kept x e fun h => hk (hkind x hx h)
  obtain ⟨l, hr⟩ : ∃ l, LedgerRun s ((s.putIpc j).putWaits w) l now := by
    have hb := booked_of_synced h
    rcases he with ⟨-, rfl⟩ | ⟨hc, hj⟩ | ⟨-, rfl⟩
    · obtain ⟨-, e1, e2, -⟩ := endQueued_frame s.ipc c r none o.wakes
      exact ⟨[], quiet_run hb e1 e2⟩
    · exact ⟨_, (delivered_run hb h.sizes.1 hc hj).1⟩
    · exact ⟨[], quiet_run hb (Ipc.ComposedLemmas.endReceive_ledger ..)
        (by unfold Ipc.State.endReceive; split <;> rfl)⟩
  have hpools : ((s.putIpc j).putWaits w).PoolsAgree := by
    unfold State.PoolsAgree
    rw [hr.table]
    exact h.pools
  refine ⟨_, hok, ?_, ?_⟩
  · refine
      { table := h.table
        sizes := ⟨E.sizes.1.trans h.sizes.1, hwl.trans h.sizes.2.1, E.sizes.2.trans h.sizes.2.2.1,
          (S.notifications.trans g.notifications).trans h.sizes.2.2.2⟩
        calls := by rw [hi]; exact ⟨hw', hh'⟩
        live := by
          rw [hi]
          refine ⟨E.framed.receiversLive h.live.1, fun d hd hc => ?_⟩
          have e : d ≠ c := by
            rintro rfl
            rw [E.call.1] at hc
            cases hc
          have hT : j.table = s.ipc.table := congrArg (·.objects) E.caps
          rw [Ipc.IpcStateLemmas.liveThread_of_table hT, (E.framed.2 _).1, E.source]
          exact h.live.2 d (by rw [Ipc.State.threadCapacity, hT] at hd; exact hd)
            (by rw [← E.calls e]; exact hc)
        waits := by unfold State.WaitsHold; rw [hv]; exact ⟨hv1, hv2⟩
        aligned := by unfold State.RecordsAligned; rw [hi, hv]; exact hA
        owned := hr.owned h.owned hpools rfl
        pools := hpools
        ledger := ⟨hr.booked.wellFormed, hr.booked.holds⟩
        alive := fun x hx => ?_ }
    rw [hv] at hx
    by_cases e : x = c
    · rw [e] at hx
      exact absurd S.kind_self hx
    · rw [S.kind e, g.kind] at hx
      exact h.alive x hx
  · refine
      { frame := rfl
        bound := fun k => by rw [hi]; exact (E.framed.2 k).1
        once := by simp
        kept := fun x hx => ?_
        ended := fun e he => ?_
        serving := fun x => by rw [hi]; exact E.serving hw hh hw' hh' x
        queues := fun q => by
          rw [hv, S.queue, hlq, ((chained_of_settled h.waits.1 (holds_iff.1 h.waits.2).1).chain
            q).nodup.erase_eq_filter, ← contains_one]
          rfl
        calls := fun k => by rw [hi]; exact E.queues hw k
        receivers := fun k => by rw [hi]; exact E.receivers hw hh hw' hh' k }
    · have e : x ≠ c := by simpa using hx
      refine ⟨(S.record x e).trans (g.record x), (S.context x).trans (g.context x),
        (S.results x e).trans (g.results x), fun k => (S.sources x e k).trans (g.sources x k),
        ?_, E.reply x e⟩
      exact (E.run x).trans (ite_eq_right fun h => e h.1)
    · obtain rfl := List.mem_singleton.1 he
      have hz : (s.waits.waitAt c).pause = none := Decidable.byContradiction fun e =>
        hkw (h.waits.2.2.2.2.2.2.2.2 c (Nat.lt_of_lt_of_eq hcl h.waits.1.2.2.1) e)
      have hf : ((linkCalls s.waits j).threadAt c).wait.form = (s.waits.threadAt c).wait.form :=
        g.form c
      refine ⟨⟨hkw, hz⟩, ?_, (S.context c).trans (g.context c), S.written.trans ?_,
        fun k => (S.kept k).trans (by rw [g.sources]), fun h => absurd rfl h,
        (E.run c).trans (by simp), E.call⟩
      · refine S.ended.trans ?_
        rw [g.record c]
        exact congrArg (fun p => ({ bare (s.waits.waitAt c) with
          kind := .none, pause := p } : Waits.WaitRecord)) hz.symm
      · simp only [Waits.State.writeResults, g.context, g.results, g.bounds, hf]

/-! ## The functions from a state that is `Synced` -/

private theorem afterIpc_same (h : Synced s) {α : Type} (a : α) (o : Waits.Outcome) :
    s.afterIpc (.ok (s.ipc, a)) o = .ok (s, a) := by
  simp only [State.afterIpc, Except.mapError, bind, Except.bind, endedBy_self, List.all_nil,
    Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.foldlM_nil,
    linkCalls_self h.aligned]
  rfl

private theorem endDelivered_succeeds (h : Synced s) (c : Nat) (r : Option Ipc.Results)
    (wake : Bool) (now : UInt64) : ∃ j, s.ipc.endDelivered c r none wake now = .ok j := by
  obtain ⟨i, hi⟩ := withdrawChain_succeeds h (s.ipc.serverOf c) now
  simp only [Ipc.State.endDelivered, hi]
  exact ⟨_, rfl⟩

private theorem resolve_ref (h : Synced s) {q : Objects.Pool} {k : Objects.Kind} {n : Nat}
    (hk : k.pool? = some q) (ho : s.occupied q n = true) :
    ∃ x, s.table.resolve (s.refAt q n) k = .ok x := by
  have hl := (named_eq hk _).symm.trans (named_refAt h.table ho)
  cases hx : s.table.resolve (s.refAt q n) k with
  | error e => rw [hx] at hl; cases hl
  | ok x => exact ⟨x, rfl⟩

/-- The settlement with `Cancelled` of a thread succeeds. Either the thread waits in no call and in
no receive, and nothing changes, or that wait ends without results and the thread stays blocked. -/
theorem settle_synced (h : Synced s) (ht : s.occupied .thread t = true) (now : UInt64) :
    ∃ s', s.settle t now = .ok s' ∧ (inCall (s.ipc.waitAt t).kind = false ∧ s' = s ∨
      Synced s' ∧ Ends s s' [⟨t, none, [], false⟩]) := by
  have hlt := occupied_lt ht
  have hres : s.ipc.resolveThread (s.threadRef t) = .ok t := by
    obtain ⟨x, hx⟩ := resolve_ref h (k := .thread) rfl ht
    have hx : s.ipc.table.resolve (s.threadRef t) .thread = .ok x := hx
    simp only [Ipc.State.resolveThread, hx]
    exact congrArg Except.ok (refAt_slot (q := .thread) hlt)
  have key : ∀ j a, s.ipc.settle (s.threadRef t) .cancelled now = .ok (j, a) →
      IpcEnd s.ipc j t none false now → ∃ s', s.settle t now = .ok s' ∧
        (inCall (s.ipc.waitAt t).kind = false ∧ s' = s ∨
          Synced s' ∧ Ends s s' [⟨t, none, [], false⟩]) := fun j a e he => by
    obtain ⟨s', h1, h2⟩ := afterIpc_end h (o := .cancelled) (Or.inl rfl) he a
    exact ⟨s', by rw [State.settle, e, h1]; rfl, Or.inr h2⟩
  cases hc : (s.ipc.replyAt t).call with
  | queued =>
    refine key _ .settled ?_ (.queued hc rfl)
    simp only [Ipc.State.settle, hres, bind, Except.bind, hc]
    rfl
  | delivered =>
    obtain ⟨j, hj⟩ := endDelivered_succeeds h t none false now
    refine key j .settled ?_ (.delivered hc hj)
    have hj : s.ipc.endDelivered t (Ipc.SettleOutcome.cancelled).results
      (Ipc.SettleOutcome.cancelled).pause (Ipc.SettleOutcome.cancelled).wakes now = .ok j := hj
    simp only [Ipc.State.settle, hres, bind, Except.bind, hc, hj]
    rfl
  | none =>
    by_cases hk : (s.ipc.waitAt t).kind = .receive
    · refine key _ .settled ?_ (.receive hk rfl)
      simp only [Ipc.State.settle, hres, bind, Except.bind, hc, hk, beq_self_eq_true, ↓reduceIte]
      rfl
    · have e : s.ipc.settle (s.threadRef t) .cancelled now = .ok (s.ipc, .none) := by
        simp only [Ipc.State.settle, hres, bind, Except.bind, hc, beq_eq_false_iff_ne.2 hk,
          Bool.false_eq_true, ↓reduceIte]
        rfl
      refine ⟨s, by rw [State.settle, e, afterIpc_same h]; rfl, Or.inl ⟨?_, rfl⟩⟩
      cases hk' : (s.ipc.waitAt t).kind with
      | receive => exact absurd hk' hk
      | call => exact absurd hc ((h.calls.2.2.2.2.2.1 t hlt).1.2 hk')
      | _ => rfl

/-- One step of the drain of an endpoint succeeds. Either it ends with `PeerClosed` the wait of its
receiver, else of its first call, else of the call that its bound thread serves, and the thread is
ready; or there is none of them, and nothing changes. -/
theorem drainStep_synced (h : Synced s) {k : Nat} (hk : s.occupied .endpoint k = true)
    (now : UInt64) : ∃ s' r, s.drainStep (s.refAt .endpoint k) now = .ok (s', r) ∧
      ((∃ c, r = .more ∧ ((s.ipc.endpointAt k).receiver = some c ∨
          (s.ipc.endpointAt k).receiver = none ∧ (s.ipc.endpointAt k).first = some c ∨
          (s.ipc.endpointAt k).receiver = none ∧ (s.ipc.endpointAt k).first = none ∧
            s.ipc.servedCall? (s.refAt .endpoint k) k = some c) ∧
          (s.ipc.waitAt c).source.slot.toNat = k ∧ Synced s' ∧
            Ends s s' [⟨c, some (.only .peerClosed), [], true⟩]) ∨
        r = .drained (s.ipc.endpointAt k).bound ∧ s' = s ∧ (s.ipc.endpointAt k).receiver = none ∧
          (s.ipc.endpointAt k).first = none ∧
            s.ipc.servedCall? (s.refAt .endpoint k) k = none) := by
  have hlt := occupied_lt hk
  obtain ⟨hw, hh⟩ := h.calls
  have hres : s.ipc.resolveEndpoint (s.refAt .endpoint k) = .ok k := by
    obtain ⟨x, hx⟩ := resolve_ref h (k := .endpoint) rfl hk
    have hx : s.ipc.table.resolve (s.refAt .endpoint k) .endpoint = .ok x := hx
    simp only [Ipc.State.resolveEndpoint, hx]
    exact congrArg Except.ok (refAt_slot hlt)
  have key : ∀ j c, s.ipc.drainStep (s.refAt .endpoint k) now = .ok (j, .more) →
      IpcEnd s.ipc j c (some (.status .peerClosed)) true now →
        ∃ s', s.drainStep (s.refAt .endpoint k) now = .ok (s', .more) ∧ Synced s' ∧
          Ends s s' [⟨c, some (.only .peerClosed), [], true⟩] := fun j c e he => by
    rw [State.drainStep, e]
    exact afterIpc_end h (o := .peerClosed) (Or.inr rfl) he _
  cases hr : (s.ipc.endpointAt k).receiver with
  | some c =>
    obtain ⟨h1, h2⟩ := (receiver_iff hw hh hlt).1 hr
    obtain ⟨s', e, h3⟩ := key _ c (by
      simp only [Ipc.State.drainStep, hres, bind, Except.bind, hr]; rfl) (.receive h1 rfl)
    exact ⟨s', _, e, Or.inl ⟨c, rfl, Or.inl rfl, h2, h3⟩⟩
  | none =>
    cases hf : (s.ipc.endpointAt k).first with
    | some c =>
      have hq := Ipc.QueueLemmas.queueOk_of_linked (hh.2.2.1.1 k hlt)
      obtain ⟨h1, -, h2⟩ := hq.queued c (List.mem_of_head? (hq.first.symm.trans hf))
      obtain ⟨s', e, h3⟩ := key _ c (by
        simp only [Ipc.State.drainStep, hres, bind, Except.bind, hr, hf]; rfl) (.queued h1 rfl)
      exact ⟨s', _, e, Or.inl ⟨c, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩), beq_iff_eq.1 h2, h3⟩⟩
    | none =>
      cases hs : s.ipc.servedCall? (s.refAt .endpoint k) k with
      | some c =>
        have h2 : (s.ipc.waitAt c).source.slot.toNat = k := by
          have hs := hs
          unfold Ipc.State.servedCall? at hs
          simp only at hs
          split at hs
          · split at hs
            · rename_i e
              obtain rfl := Option.some.inj hs
              simp only [Bool.and_eq_true, beq_iff_eq] at e
              rw [e.2]
              exact refAt_slot hlt
            · cases hs
          · cases hs
        obtain ⟨j, hj⟩ := endDelivered_succeeds h c (some (.status .peerClosed)) true now
        obtain ⟨s', e, h3⟩ := key j c (by
          simp only [Ipc.State.drainStep, hres, bind, Except.bind, hr, hf, hs, hj]; rfl)
          (.delivered (servedCall_some hs) hj)
        exact ⟨s', _, e, Or.inl ⟨c, rfl, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩), h2, h3⟩⟩
      | none =>
        have e : s.ipc.drainStep (s.refAt .endpoint k) now =
            .ok (s.ipc, .drained (s.ipc.endpointAt k).bound) := by
          simp only [Ipc.State.drainStep, hres, bind, Except.bind, hr, hf, hs]
          rfl
        exact ⟨s, _, by rw [State.drainStep, e, afterIpc_same h], Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The deletion of a reply capability succeeds. Either its caller is not live in a call delivered
at its generation, and nothing changes, or that call ends with `PeerClosed` and the caller is
ready. -/
theorem replyDeleted_synced (h : Synced s) (caller : ObjectRef) (g now : UInt64) :
    ∃ s', s.replyDeleted caller g now = .ok s' ∧
      (s' = s ∧ (∀ c, s.ipc.resolveThread caller = .ok c → (s.ipc.replyAt c).call = .delivered →
          (s.ipc.replyAt c).generation ≠ g) ∨
        ∃ c, s.ipc.resolveThread caller = .ok c ∧ c = caller.slot.toNat ∧
          (s.ipc.replyAt c).call = .delivered ∧ (s.ipc.replyAt c).generation = g ∧ Synced s' ∧
            Ends s s' [⟨c, some (.only .peerClosed), [], true⟩]) := by
  have same : s.ipc.replyDeleted caller g now = .ok (s.ipc, .none) →
      s.replyDeleted caller g now = .ok s := fun e => by
    rw [State.replyDeleted, e, afterIpc_same h]
    rfl
  cases hr : s.ipc.resolveThread caller with
  | error e =>
    exact ⟨s, same (by simp only [Ipc.State.replyDeleted, hr]),
      Or.inl ⟨rfl, fun c hc => by cases hc⟩⟩
  | ok c =>
    by_cases hc : (s.ipc.replyAt c).call = .delivered ∧ (s.ipc.replyAt c).generation = g
    · obtain ⟨j, hj⟩ := endDelivered_succeeds h c (some (.status .peerClosed)) true now
      have e : s.ipc.replyDeleted caller g now = .ok (j, .settled) := by
        simp only [Ipc.State.replyDeleted, hr, hc, beq_self_eq_true, Bool.and_self, ↓reduceIte, hj]
        rfl
      obtain ⟨s', h1, h2⟩ := afterIpc_end h (o := .peerClosed) (Or.inr rfl) (.delivered hc.1 hj)
        Ipc.SettleResult.settled
      exact ⟨s', by rw [State.replyDeleted, e, h1]; rfl, Or.inr ⟨c, rfl,
        (Ipc.IpcStateLemmas.resolveThread_ok hr).1, hc.1, hc.2, h2⟩⟩
    · refine ⟨s, same ?_, Or.inl ⟨rfl, fun d hd h1 h2 => hc ?_⟩⟩
      · have : ((s.ipc.replyAt c).call == .delivered && (s.ipc.replyAt c).generation == g) =
            false := by simpa using hc
        simp only [Ipc.State.replyDeleted, hr, this, Bool.false_eq_true, ↓reduceIte]
      · obtain rfl := Except.ok.inj hd
        exact ⟨h1, h2⟩

/-- The removal of a thread succeeds and keeps the state `Synced`. -/
theorem remove_synced (h : Synced s) (ht : s.occupied .thread t = true) (now : UInt64) :
    ∃ s', s.remove t now = .ok s' ∧ Synced s' ∧ Removed s s' t now := by
  obtain ⟨s', e⟩ := remove_succeeds h ht now
  have hr := removed_of_ok (booked_of_synced h) e
  refine ⟨s', e, ?_, hr⟩
  obtain ⟨hw, hR, hO, hQ, hRW, hC, hWB, hS, hL, hA, hRH⟩ := h.calls
  have h1 : s'.ipc.replyAt = s.ipc.replyAt := funext fun x => by
    rw [Ipc.State.replyAt, hr.thread]
    split
    · rename_i e; rw [e.1]; rfl
    · rfl
  have h2 : s'.ipc.waitAt = s.ipc.waitAt := funext fun x => by
    rw [Ipc.State.waitAt, hr.thread]
    split
    · rename_i e; rw [e.1]; rfl
    · rfl
  have hrun : ∀ x, (s.ipc.threadAt x).run = .blocked → (s'.ipc.threadAt x).run = .blocked :=
    fun x hx => by
      rw [hr.thread]
      split
      · rfl
      · exact hx
  have hown : ∀ p : Ipc.Dispatch → Bool, s.dispatch.all p = true → s'.dispatch.all p = true :=
    fun p hp => by
      rw [hr.dispatch]
      split
      · rfl
      · exact hp
  have hp := h.pools
  unfold State.PoolsAgree at hp
  rw [← hr.table] at hp
  obtain ⟨hf, hlen, -, -, -, ⟨b1, b2, b3⟩, -, hcr, hlent, -⟩ := hr
  have es : s' = { s with ledger := s'.ledger, threads := s'.threads, dispatch := s'.dispatch } :=
    congrArg (fun u : State => { u with
      ledger := s'.ledger, threads := s'.threads, dispatch := s'.dispatch }) hf
  generalize s'.ledger = L, s'.threads = T, s'.dispatch = D at *
  subst es
  have hwf : Ipc.State.WellFormed ⟨s.caps.state, L, s.endpoints, T, D⟩ :=
    Ipc.EndQueuedLemmas.wf_of hw rfl rfl hlen ⟨b1.1.2.trans (hp.2.1.trans hw.2.2.2.1.symm),
      congrArg _ hcr, congrArg _ hlent⟩ (hown _ hw.2.2.2.2.2.2.2.2)
      (Ipc.IpcStateLemmas.shaped_endpointAt hw) fun x => by
        have := Ipc.EndQueuedLemmas.shaped_reads hw x
        rw [← h1, ← h2] at this
        exact this
  obtain ⟨k1, k2, k3⟩ := Ipc.EndQueuedLemmas.calls_keep (s := s.ipc)
    (s' := ⟨s.caps.state, L, s.endpoints, T, D⟩) rfl
    (Ipc.EndQueuedLemmas.serverOf_eq (fun x => congrArg (·.source) (congrFun h2 x)) fun _ => rfl)
    (fun x => ⟨congrArg (·.serving) (congrFun h1 x), congrArg (·.generation) (congrFun h1 x),
      Or.inl (congrArg (·.call) (congrFun h1 x))⟩)
    (fun x => Or.inr (congrArg (fun l : List (Option Nat) => l.getD x none) hlent)) hS hL hRH
  exact
    { table := h.table
      sizes := ⟨hlen.trans h.sizes.1, h.sizes.2⟩
      calls := ⟨hwf, b3, hO, ⟨fun k hk => Ipc.QueueLemmas.queueLinked_of_ok hwf
          (Ipc.EndQueuedLemmas.queueOk_congr (Ipc.QueueLemmas.queueOk_of_linked (hQ.1 k hk)) rfl rfl
            rfl (fun x _ => ⟨congrFun h2 x, congrArg (·.call) (congrFun h1 x)⟩) fun x _ e1 e2 => by
              rw [Ipc.State.waitsOn] at e2
              rw [h1] at e1
              rw [h2] at e2
              exact ⟨e1, e2⟩), by rw [h1, h2]; exact hQ.2⟩,
        ⟨fun k hk => by
          have := hRW.1 k hk
          simp only [Ipc.HomesLemmas.receiverWaitsFor, Ipc.State.waitsOn] at this ⊢
          rw [h1, h2]
          exact this, by rw [h2]; exact hRW.2⟩,
        by rw [Ipc.State.CallsWait, h1, h2]; exact hC,
        fun x hx hk => hrun x (hWB x hx (by rw [h2] at hk; exact hk)), k1, k2,
        Ipc.EndQueuedLemmas.acyclic_of_calls (s := s.ipc) rfl
          (fun x => congrArg (·.source) (congrFun h2 x)) (fun _ => rfl)
          (fun x => Or.inr (congrArg (·.call) (congrFun h1 x))) hA, k3⟩
      live := ⟨h.live.1, by rw [Ipc.State.ServersLive, h1, h2]; exact h.live.2⟩
      waits := h.waits
      aligned := ⟨hlen.trans h.aligned.1, fun x hx => (congrFun h2 x).trans (h.aligned.2 x hx)⟩
      owned := hown _ h.owned
      pools := hp
      ledger := ⟨b1, b2⟩
      alive := h.alive }

end Krepi.Proofs.Lifecycle.CallLemmas
