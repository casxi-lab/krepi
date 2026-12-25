module

public import Krepi.Proofs.Ipc.QueueLemmas
public import Krepi.Proofs.Ipc.Refinement.SizedSpecLemmas
public import Krepi.Statements.Ipc.Receive
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Ipc.EndQueuedLemmas
import Krepi.Proofs.Ipc.IpcStateLemmas
import Krepi.Proofs.Ipc.PropStepLemmas

/-!
# IPC: the queue of an endpoint, and the calls that a receive refuses

What the unlink of a thread and the end of a queued call write in each slot,
the first without a premise on the queue; the head and the tail of a linked
queue; and `CallsHold`, the invariants on the calls that the end of a queued
call keeps. `Rest` is the invariant of the loop of `receive`: the state after
some calls at the head of the queue have been refused. `refusals` and
`State.takeCall` are taken apart along it.
-/

@[expose] public section

namespace Krepi.Proofs.Ipc.Refinement.SpecLemmas

open Krepi.Spec.Ipc
open Krepi.Statements.Ipc (refusals TransfersKept)
open Krepi.Proofs.Ipc.IpcStateLemmas
open Krepi.Proofs.Ipc.QueueLemmas
open Krepi.Proofs.Ipc.EndQueuedLemmas
open Krepi.Proofs.Ipc.PropStepLemmas (lt_length)

/-! ## The unlink of a thread -/

/-- Every thread slot after a write of a wait. -/
theorem modifyWait_at (s : State) (j : Nat) (f : WaitRecord → WaitRecord) (x : Nat) :
    (s.modifyWait j f).threadAt x = { s.threadAt x with
      wait := if x = j ∧ x < s.threads.length then f (s.threadAt x).wait
        else (s.threadAt x).wait } := by
  rw [State.modifyWait, threadAt_modifyThread]
  by_cases h : x = j
  · subst h; split <;> rfl
  · simp only [h, false_and, ↓reduceIte]

/-- Every thread slot after the unlink of `c`, whatever the links of `c` are: `c` without
links, and the two slots that it names, when they exist, linked to each other. -/
theorem unlinkQueue_threadAt (s : State) (i c x : Nat) : (s.unlinkQueue i c).threadAt x =
    { s.threadAt x with wait := { s.waitAt x with
        next := if x = c then none
          else if (s.waitAt c).prev = some x ∧ x < s.threads.length then (s.waitAt c).next
          else (s.waitAt x).next
        prev := if x = c then none
          else if (s.waitAt c).next = some x ∧ x < s.threads.length then (s.waitAt c).prev
          else (s.waitAt x).prev } } := by
  by_cases hx : x < s.threads.length
  · unfold State.unlinkQueue
    dsimp only
    cases (s.waitAt c).prev <;> cases (s.waitAt c).next <;>
      simp only [State.modifyEndpoint, modifyWait_at, modifyWait_frame, setEndpoint_threads,
        setEndpoint_threadAt, hx, and_true, State.waitAt, Option.some.injEq, reduceCtorEq,
        ↓reduceIte] <;>
      (repeat' split) <;> first | rfl | (exfalso; omega)
  · have hl := (unlink_frame s i c).2.2.2.1
    rw [threadAt_of_le (by omega), State.waitAt, threadAt_of_le (by omega)]
    simp [hx, ThreadSlot.fresh, WaitRecord.fresh]

/-- The waits after the unlink of a thread of a linked queue: its neighbours exist. -/
theorem unlinkQueue_waitAt {s : State} {i c : Nat} {q : List Nat} (hq : QueueOk s i q)
    (hc : c ∈ q) (x : Nat) : (s.unlinkQueue i c).waitAt x =
      if x = c then { s.waitAt c with prev := none, next := none }
      else { s.waitAt x with
        next := if (s.waitAt c).prev = some x then (s.waitAt c).next else (s.waitAt x).next,
        prev := if (s.waitAt c).next = some x then (s.waitAt c).prev else (s.waitAt x).prev } := by
  have hl : (s.waitAt c).prev = some x ∨ (s.waitAt c).next = some x → x < s.threads.length :=
    fun h => lt_length (Or.inl (by rw [(hq.queued x (unlink_neighbours hq hc h)).1]; simp))
  rw [State.waitAt, unlinkQueue_threadAt]
  by_cases hx : x = c
  · subst hx; simp
  · simp only [hx, ↓reduceIte, and_iff_left_of_imp fun h => hl (Or.inl h),
      and_iff_left_of_imp fun h => hl (Or.inr h)]

/-- The unlink of a thread of a linked queue keeps the slot of every thread outside it. -/
theorem unlinkQueue_other {s : State} {i c x : Nat} {q : List Nat} (hq : QueueOk s i q)
    (hc : c ∈ q) (hx : x ∉ q) : (s.unlinkQueue i c).threadAt x = s.threadAt x := by
  have h1 : x ≠ c := fun h => hx (h ▸ hc)
  have h2 : (s.waitAt c).prev ≠ some x := fun h => hx (unlink_neighbours hq hc (Or.inl h))
  have h3 : (s.waitAt c).next ≠ some x := fun h => hx (unlink_neighbours hq hc (Or.inr h))
  simp only [unlinkQueue_threadAt, h1, h2, h3, false_and, ↓reduceIte]
  rfl

/-! ## The end of a queued call -/

/-- Every thread slot after the end of the queued call of `c`. -/
theorem endQueued_threadAt {s : State} {c : Nat} (hc : c < s.threads.length) r p wake
    (x : Nat) : (s.endQueued c r p wake).threadAt x = if x = c then
      { reply := { s.replyAt c with call := .none, badge := 0, words := ⟨0, 0⟩, transfer := none }
        wait := { s.waitAt c with kind := .none, pause := p, prev := none, next := none }
        run := if wake then .ready else (s.threadAt c).run
        results := r.orElse fun _ => (s.threadAt c).results }
      else (s.unlinkQueue (s.waitAt c).source.slot.toNat c).threadAt x := by
  have hl := (unlink_frame s (s.waitAt c).source.slot.toNat c).2.2.2.1
  have hT := unlinkQueue_threadAt s (s.waitAt c).source.slot.toNat c c
  rw [endQueued_eq, wakeTail_threadAt (by simp [hl, hc])]
  generalize s.unlinkQueue (s.waitAt c).source.slot.toNat c = u at hl hT ⊢
  by_cases hx : x = c
  · simp only [hx, ↓reduceIte, State.modifyReply, State.waitAt, State.replyAt,
      threadAt_modifyThread, hl, hc, and_self, hT]
  · simp only [hx, ↓reduceIte, State.modifyReply, threadAt_modifyThread, false_and]

/-- The endpoints after the end of a queued call are those after its unlink. -/
theorem endQueued_endpointAt (s : State) (c : Nat) r p wake (j : Nat) :
    (s.endQueued c r p wake).endpointAt j =
      (s.unlinkQueue (s.waitAt c).source.slot.toNat c).endpointAt j := by
  rw [endQueued_eq, State.endpointAt, (wakeTail_frame _ c r p wake).2.2.2.1]; rfl

/-- The end of a queued call keeps the bound threads. -/
theorem endQueued_bound (s : State) (c : Nat) r p wake (j : Nat) :
    ((s.endQueued c r p wake).endpointAt j).bound = (s.endpointAt j).bound := by
  rw [endQueued_endpointAt]
  unfold State.unlinkQueue
  dsimp only
  split <;> split <;> simp only [State.modifyWait, State.modifyEndpoint, modifyThread_endpointAt,
    endpointAt_setEndpoint] <;> (repeat' split) <;> simp_all

/-! ## A linked queue -/

theorem queueFrom_length (s : State) : ∀ n x, (s.queueFrom n x).length ≤ n
  | 0, _ => Nat.le_refl 0
  | _ + 1, none => Nat.zero_le _
  | n + 1, some _ => Nat.succ_le_succ (queueFrom_length s n _)

/-- A queue is at most as long as the thread pool. -/
theorem queue_length (s : State) (i : Nat) : (s.queue i).length ≤ s.threadCapacity :=
  queueFrom_length s _ _

/-- A list with the properties of the queue is the queue, which is linked. -/
theorem queue_of_ok {s : State} {i : Nat} {q : List Nat} (hz : Sized s) (h : QueueOk s i q) :
    s.queue i = q ∧ s.queueLinked i = true := by
  have hlen : q.length ≤ s.threadCapacity := by
    have hsub : q ⊆ List.range s.threadCapacity := fun c hc => List.mem_range.2
      (hz.threads ▸ lt_length (Or.inl (by rw [(h.queued c hc).1]; simp)))
    simpa using List.Nodup.length_le_of_subset h.nodup hsub
  have hq : s.queue i = q := by
    simp only [State.queue, h.first]; exact queueFrom_of_linked h.linked hlen
  refine ⟨hq, ?_⟩
  simp only [State.queueLinked, hq, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨decide_eq_true h.nodup, by simp [h.first]⟩, by simp [h.last]⟩, ?_⟩, ?_⟩, ?_⟩
  · cases hl : q.getLast? with
    | none => rfl
    | some l => simp [linked_last h.linked l hl]
  · exact (all_zip_prev (A := fun c => (s.replyAt c).call == .queued &&
      (s.waitAt c).kind == .call && s.waitsOn c i) (fun _ _ => rfl) q none).2
      ⟨fun c hc => by simp [h.queued c hc], h.prev⟩
  · refine List.all_eq_true.2 fun c hc => ?_
    have := h.covers c (List.mem_range.1 hc)
    cases h2 : s.waitsOn c i <;> by_cases h1 : (s.replyAt c).call = .queued <;> simp_all

/-- A thread of the queue waits on the endpoint, in the thread pool. -/
theorem queue_mem {s : State} {i c : Nat} {q : List Nat} (h : QueueOk s i q) (hc : c ∈ q) :
    (s.waitAt c).source.slot.toNat = i ∧ c < s.threads.length :=
  ⟨by simpa [State.waitsOn] using (h.queued c hc).2.2,
    lt_length (Or.inl (by rw [(h.queued c hc).1]; simp))⟩

/-- The first call is the head of the queue, and names the next. -/
theorem queue_head {s : State} {i c : Nat} {q : List Nat} (h : QueueOk s i q)
    (hf : (s.endpointAt i).first = some c) :
    ∃ l, q = c :: l ∧ (s.waitAt c).prev = none ∧ (s.waitAt c).next = l.head? := by
  obtain ⟨-, h1, -, hn, hp, -⟩ := h
  rw [hf] at h1
  match q with
  | [] => cases h1
  | [d] => cases h1; exact ⟨[], rfl, hp.1, hn⟩
  | d :: e :: l => cases h1; exact ⟨e :: l, rfl, hp.1, hn.1⟩

/-- An endpoint has a last call exactly when it has a first, and that call is queued. -/
theorem queue_last {s : State} {i : Nat} {q : List Nat} (h : QueueOk s i q) :
    ((s.endpointAt i).first = none ↔ (s.endpointAt i).last = none) ∧
      ∀ c, (s.endpointAt i).last = some c → c ∈ q := by
  rw [h.first, h.last]; exact ⟨by simp, fun _ hc => List.mem_of_getLast? hc⟩

/-! ## The invariants on the calls -/

/-- The lengths of the state and the invariants that `receive` takes on its calls. -/
structure CallsHold (s : State) : Prop where
  sized : Sized s
  queues : s.QueuesLinked
  calls : s.CallsWait
  serves : s.ServingMatches
  loans : s.LoansFollowCalls

/-- The end of a queued call, at any place of its queue, keeps `CallsHold`, and takes the
call out of the queue. -/
theorem endQueued_premises {s : State} {c : Nat} (h : CallsHold s)
    (hq : (s.replyAt c).call = .queued) r p wake : CallsHold (s.endQueued c r p wake) ∧
      (s.endQueued c r p wake).queue (s.waitAt c).source.slot.toNat =
        (s.queue (s.waitAt c).source.slot.toNat).erase c := by
  obtain ⟨hz, hQ, hC, hS, hL⟩ := h
  have hcl : c < s.threads.length := lt_length (Or.inl (by rw [hq]; simp))
  have hc : c < s.threadCapacity := hz.threads ▸ hcl
  have hi := hQ.2 c hc hq
  have hqi := queueOk_of_linked (hQ.1 _ hi)
  have hcq := hqi.covers c hc hq (by simp [State.waitsOn])
  have hT := endQueued_threadAt hcl r p wake
  have hE := endQueued_endpointAt s c r p wake
  have hbd := endQueued_bound s c r p wake
  have hue := unlink_endpointAt (hz.endpoints ▸ hi) c
  have hu := unlinkQueue_waitAt hqi hcq
  have huo := fun x => unlinkQueue_other (x := x) hqi hcq
  obtain ⟨e1, e2, -, e4, e5, hR⟩ := PropStepLemmas.endQueued_frame s c r p wake
  generalize hi' : (s.waitAt c).source.slot.toNat = i at *
  generalize s.endQueued c r p wake = s' at *
  have htab : s'.table = s.table := by rw [State.table, e1]; rfl
  have hcap : s'.threadCapacity = s.threadCapacity := by simp only [State.threadCapacity, htab]
  have hW x (hx : x ≠ c) : s'.waitAt x = _ := (congrArg ThreadSlot.wait
    ((hT x).trans (ite_eq_right hx))).trans ((hu x).trans (ite_eq_right hx))
  have hrc : s'.replyAt c = _ := congrArg ThreadSlot.reply ((hT c).trans (ite_eq_left rfl))
  have hwc : s'.waitAt c = _ := congrArg ThreadSlot.wait ((hT c).trans (ite_eq_left rfl))
  have hk : ∀ x, (s'.waitAt x).source = (s.waitAt x).source ∧
      (s'.replyAt x).serving = (s.replyAt x).serving ∧
      ((s'.replyAt x).call == .delivered) = ((s.replyAt x).call == .delivered) := fun x => by
    by_cases hx : x = c
    · subst hx; rw [hrc, hwc, hq]; exact ⟨rfl, rfl, rfl⟩
    · rw [hR x hx, hW x hx]; exact ⟨rfl, rfl, rfl⟩
  have hsrv := serverOf_eq (fun x => (hk x).1) hbd
  have hnc : ∀ x, (s'.replyAt x).call = .queued → x ≠ c := by
    rintro x h1 rfl; rw [hrc] at h1; cases h1
  have hz' : Sized s' := ⟨by rw [e4, hcap, hz.threads], by rw [e5, htab, hz.endpoints],
    by rw [e2, hcap, hz.lent], by rw [e2, hcap, hz.records], by rw [e2, hcap, hz.slots]⟩
  have hqi' := queue_of_ok hz' (unlink_queueOk hqi hcq hcap (by rw [hE, hue]; simp)
    (by rw [hE, hue]; simp) hW (fun x hx => by rw [hR x hx]) (by rw [hrc]; simp))
  refine ⟨⟨hz', ⟨fun j hj => ?_, fun x hx h1 => ?_⟩, fun x hx => ?_, fun x hx =>
    ⟨?_, fun h1 => ?_⟩, fun x hx => ?_⟩, hqi'.1⟩
  · by_cases hji : j = i
    · subst hji; exact hqi'.2
    · have hqj := queueOk_of_linked (hQ.1 j (htab ▸ hj))
      refine (queue_of_ok hz' (queueOk_congr hqj hcap (by rw [hE, hue]; simp [hji])
        (by rw [hE, hue]; simp [hji]) (fun x hx => ?_) fun x hx h1 h2 => ?_)).2
      · have hxi : x ∉ s.queue i := fun hm =>
          hji ((queue_mem hqj hx).1.symm.trans (queue_mem hqi hm).1)
        have hxc : x ≠ c := fun e => hxi (e ▸ hcq)
        have := (hT x).trans ((ite_eq_right hxc).trans (huo x hxi))
        exact ⟨by rw [State.waitAt, this]; rfl, by rw [hR x hxc]⟩
      · rw [hR x (hnc x h1)] at h1
        simp only [State.waitsOn, (hk x).1] at h2
        exact ⟨h1, h2⟩
  · rw [hR x (hnc x h1)] at h1
    rw [htab, (hk x).1]; exact hQ.2 x (hcap ▸ hx) h1
  · by_cases hxc : x = c
    · subst hxc; simp [hrc, hwc]
    · rw [hR x hxc, hW x hxc]; exact hC x (hcap ▸ hx)
  · rw [(hk x).2.1, hsrv]; simp only [(hk _).2.2]; exact (hS x (hcap ▸ hx)).1
  · rw [hsrv, (hk _).2.1]; exact (hS x (hcap ▸ hx)).2 (by simpa [h1] using (hk x).2.2.symm)
  · rw [e2, hsrv]; simp only [(hk _).2.2]; exact hL x (hcap ▸ hx)

/-! ## The checks of a delivery -/

/-- The checks of a delivery read the capabilities, the ledger and one reply record. -/
theorem deliveryChecks_congr {s s' : State} {x : Nat} (hc : s'.caps = s.caps)
    (hl : s'.ledger = s.ledger) (hr : s'.replyAt x = s.replyAt x) :
    s'.deliveryChecks x = s.deliveryChecks x := by
  have hp : s'.processOf = s.processOf := by funext; simp only [State.processOf, State.table, hc]
  have hd : s'.loanDepth x (s'.threadRef x) = s.loanDepth x (s.threadRef x) := by
    simp only [State.loanDepth, State.threadRef, State.table, hc, hl]
  unfold State.deliveryChecks
  rw [hr, hp, hc, hd]

/-- Under `TransfersKept` the source of a queued transfer and the depth of its new path
fail with `StaleReference` alone. -/
theorem transfer_error {s : State} {c : Nat} {t : QueuedTransfer} (h : TransfersKept s)
    (hc : c < s.threadCapacity) (hq : (s.replyAt c).call = .queued)
    (ht : (s.replyAt c).transfer = some t) :
    let source := s.caps.resolveHandle (s.processOf t.source) (handleOf t.source)
      (.source t.rights.toNat)
    (∀ e, source = .error e → e = .staleReference) ∧ ∀ si se e, source = .ok (si, se) →
      s.caps.newPath (s.processOf t.source) si se = .error e → e = .staleReference := by
  have key : ∀ e, s.deliveryChecks c = .error (.ofCapability e) → e = .staleReference :=
    fun e he => by
      rcases (h c hc hq).2 _ he with h' | h' <;> cases e <;>
        first | rfl | (simp only [IpcError.ofCapability, reduceCtorEq] at h')
  refine ⟨fun e he => key e ?_, fun si se e hs he => key e ?_⟩
  · simp only [State.deliveryChecks, ht, he]; rfl
  · simp only [State.deliveryChecks, ht, hs, he]; rfl

/-- A receive would block when the delivery of every queued call is refused. -/
theorem receiveBlocks_iff (s : State) (i : Nat) :
    s.receiveBlocks i = true ↔ ∀ c ∈ s.queue i, ∃ e, s.deliveryChecks c = .error e := by
  simp only [State.receiveBlocks, List.all_eq_true]
  refine forall₂_congr fun c _ => ?_
  cases s.deliveryChecks c <;> simp [isOk]

/-! ## The calls that a receive refuses -/

/-- The state `t` of a receive on endpoint slot `i` that began at `s` and has refused the
calls `done` from the head of the queue: they have no call, the rest is the queue, and of
every other thread at most the link `prev` has changed. -/
structure Rest (s : State) (i : Nat) (done : List Nat) (t : State) : Prop where
  here : i < s.table.capacity .endpoint
  holds : CallsHold t
  caps : t.caps = s.caps
  ledger : t.ledger = s.ledger
  dispatch : t.dispatch = s.dispatch
  bound : ∀ j, (t.endpointAt j).bound = (s.endpointAt j).bound
  nodup : (s.queue i).Nodup
  queue : s.queue i = done ++ t.queue i
  ended : ∀ x ∈ done, (t.replyAt x).call = .none
  kept : ∀ x, x ∉ done → t.threadAt x =
    { s.threadAt x with wait := { s.waitAt x with prev := (t.waitAt x).prev } }
  others : ∀ x, x ∉ s.queue i → t.threadAt x = s.threadAt x

theorem rest_refl {s : State} {i : Nat} (h : CallsHold s) (hi : i < s.table.capacity .endpoint) :
    Rest s i [] s :=
  ⟨hi, h, rfl, rfl, rfl, fun _ => rfl, (queueOk_of_linked (h.queues.1 i hi)).nodup, rfl,
    by simp, fun _ _ => rfl, fun _ _ => rfl⟩

variable {s t : State} {i : Nat} {done : List Nat}

/-- The rest of the queue is linked. -/
theorem Rest.ok (h : Rest s i done t) : QueueOk t i (t.queue i) :=
  queueOk_of_linked (h.holds.queues.1 i (by rw [State.table, h.caps]; exact h.here))

/-- The refused calls are distinct, and none of them is in the rest of the queue. -/
theorem Rest.distinct (h : Rest s i done t) : done.Nodup ∧ ∀ x ∈ t.queue i, x ∉ done := by
  have hn := h.nodup
  rw [h.queue, List.nodup_append] at hn
  exact ⟨hn.1, fun x hx hd => hn.2.2 x hd x hx rfl⟩

/-- A thread not refused has its reply record and the checks of its delivery. -/
theorem Rest.reply (h : Rest s i done t) {x : Nat} (hx : x ∉ done) :
    t.replyAt x = s.replyAt x ∧ t.deliveryChecks x = s.deliveryChecks x := by
  have hr : t.replyAt x = s.replyAt x := by rw [State.replyAt, h.kept x hx]; rfl
  exact ⟨hr, deliveryChecks_congr h.caps h.ledger hr⟩

theorem Rest.transfers (h : Rest s i done t) (hT : TransfersKept s) : TransfersKept t := by
  intro c hc hq
  obtain ⟨hr, hd⟩ := h.reply fun hm => by rw [h.ended c hm] at hq; cases hq
  rw [hr] at hq ⊢
  rw [hd]
  exact hT c (by simpa only [State.threadCapacity, State.table, h.caps] using hc) hq

/-- The refusal of the first call of the rest, which leaves one call less. -/
theorem rest_step (h : Rest s i done t) {c : Nat} (hf : (t.endpointAt i).first = some c) r :
    Rest s i (done ++ [c]) (t.endQueued c r none true) ∧
      (t.queue i).length = ((t.endQueued c r none true).queue i).length + 1 := by
  obtain ⟨l, hl, hp, -⟩ := queue_head h.ok hf
  have hcm : c ∈ t.queue i := by simp [hl]
  obtain ⟨hs, hcl⟩ := queue_mem h.ok hcm
  obtain ⟨hh, hqu⟩ := endQueued_premises h.holds (h.ok.queued c hcm).1 r none true
  rw [hs, hl, List.erase_cons_head] at hqu
  have hT := endQueued_threadAt hcl r none true
  have hbd := endQueued_bound t c r none true
  obtain ⟨e1, e2, e3, -⟩ := PropStepLemmas.endQueued_frame t c r none true
  rw [hs] at hT
  generalize t.endQueued c r none true = u at *
  have hne : ∀ x, x ∉ t.queue i → u.threadAt x = t.threadAt x := fun x hx => by
    have hxc : x ≠ c := fun e => hx (e ▸ hcm)
    rw [hT, ite_eq_right hxc]; exact unlinkQueue_other h.ok hcm hx
  refine ⟨⟨h.here, hh, e1.trans h.caps, e2.trans h.ledger, e3.trans h.dispatch,
    fun j => (hbd j).trans (h.bound j), h.nodup, by rw [h.queue, hl, hqu]; simp, fun x hx => ?_,
    fun x hx => ?_, fun x hx => (hne x fun hm => hx (by rw [h.queue]; simp [hm])).trans
      (h.others x hx)⟩, by rw [hl, hqu]; rfl⟩
  · rcases List.mem_append.1 hx with hx | hx
    · rw [State.replyAt, hne x fun hm => h.distinct.2 x hm hx]; exact h.ended x hx
    · rw [List.mem_singleton.1 hx, State.replyAt, hT]; simp
  · simp only [List.mem_append, List.mem_singleton, not_or] at hx
    have e := hT x
    simp only [hx.2, ↓reduceIte, unlinkQueue_threadAt, hp, reduceCtorEq, false_and] at e
    have key v : { t.threadAt x with wait := { t.waitAt x with prev := v } } = _ := congrArg
      (fun y : ThreadSlot => { y with wait := { y.wait with prev := v } }) (h.kept x hx.1)
    rw [show (u.waitAt x).prev = _ from congrArg (·.wait.prev) e]
    exact e.trans (key _)

/-- With fuel for the queue: each refused call is refused at the start as well, the first
call that is left passes, and `State.takeCall` delivers it, or blocks when none is left. -/
theorem refusals_rest (n : Nat) : ∀ {t : State} {done : List Nat}, Rest s i done t →
    (t.queue i).length ≤ n → let x := refusals t i n
      Rest s i (done ++ x.1.map (·.1)) x.2 ∧
      (∀ y ∈ x.1, s.deliveryChecks y.1 = .error y.2) ∧
      (∀ c, (x.2.endpointAt i).first = some c → s.deliveryChecks c = .ok ()) ∧
      ∀ p f d slots now, f.object.slot.toNat = i → t.takeCall p f d slots now n =
        match (x.2.endpointAt i).first with
        | none => x.2.blockReceive p f d slots now
        | some c => x.2.deliverQueued p f c slots now := by
  induction n with
  | zero =>
    intro t done h hn
    have hf := h.ok.first
    rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hn), List.head?_nil] at hf
    simpa [refusals, hf, State.takeCall] using h
  | succ n ih =>
    intro t done h hn
    cases hf : (t.endpointAt i).first with
    | none => simpa +contextual [refusals, hf, State.takeCall] using h
    | some c =>
      obtain ⟨l, hl, -⟩ := queue_head h.ok hf
      have hck := (h.reply (h.distinct.2 c (by simp [hl]))).2
      cases hd : t.deliveryChecks c with
      | ok u =>
        simp only [refusals, hf, hd]
        exact ⟨by simpa using h, by simp, fun _ hc' => by cases hc'; exact hck.symm.trans hd,
          fun p f d sl now hi => by simp only [State.takeCall, hi, hf, hd]⟩
      | error e =>
        obtain ⟨hs, hlen⟩ := rest_step h hf (some (.status (.refused e)))
        obtain ⟨h1, h2, h3, h4⟩ := ih hs (by omega)
        simp only [refusals, hf, hd]
        exact ⟨by simpa using h1, List.forall_mem_cons.2 ⟨hck.symm.trans hd, h2⟩, h3,
          fun p f d sl now hi => by
            simp only [State.takeCall, hi, hf, hd]; exact h4 p f d sl now hi⟩

/-- A receive that finds the queue empty after its refusals would block. -/
theorem receiveBlocks_of_refusals (h : CallsHold s) (hi : i < s.table.capacity .endpoint)
    (hf : ((refusals s i s.threadCapacity).2.endpointAt i).first = none) :
    s.receiveBlocks i = true := by
  obtain ⟨h1, h2, -⟩ := refusals_rest _ (rest_refl h hi) (queue_length s i)
  refine (receiveBlocks_iff s i).2 fun c hc => ?_
  rw [h1.queue, State.queue, hf, queueFrom_none, List.nil_append, List.append_nil] at hc
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
  exact ⟨x.2, h2 x hx⟩

end Krepi.Proofs.Ipc.Refinement.SpecLemmas
