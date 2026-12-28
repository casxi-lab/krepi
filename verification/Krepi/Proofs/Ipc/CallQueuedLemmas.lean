module

public import Krepi.SpecProperties.Ipc.Invariants
import Mathlib.Util.CountHeartbeats
public import Krepi.Proofs.Ipc.CallFrameLemmas
public import Krepi.Proofs.Ipc.IpcDeliverLemmas
import Krepi.Proofs.Ipc.IpcStateLemmas
import Krepi.Proofs.Ipc.QueueLemmas
import Krepi.Proofs.Ipc.CallQueueLemmas
import Krepi.Proofs.Ipc.EndQueuedLemmas

/-!
# IPC: a call that joins the queue

The state after a call that joins the tail of the queue of its endpoint
(`Queued`, from `queued_ok`): the caller's call queued, its wait begun on
the endpoint after the former last, which has the caller as its next, and
the caller blocked; the bound thread ready when `source_ready` completes its
wait; every other thread slot, the other endpoint slots, the capability
state and the loans kept. Its frame (`queued_frame`) and the invariants that
the frame does not give: well-formed (`queued_wellFormed`), the queues
(`queued_queuesLinked`) and the receivers (`queued_receiversWait`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Ipc.CallQueuedLemmas

open Krepi.Spec.Ipc
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.Capabilities (EntryRef)
open Krepi.Proofs.Ipc.IpcStateLemmas Krepi.Proofs.Ipc.HomesLemmas
open Krepi.Proofs.Ipc.IpcDeliverLemmas
open Krepi.Proofs.Ipc.CallFrameLemmas
open Krepi.Proofs.Ipc.EndQueuedLemmas (waitAt_modifyWait replyAt_modifyReply)

variable {own : Homes}

/-- The state `s'` after the call of thread slot `c` joins the queue of
endpoint slot `i`. -/
structure Queued (s s' : State) (c i : Nat) : Prop where
  callC : (s'.replyAt c).call = .queued
  genC : (s'.replyAt c).generation = (s.replyAt c).generation
  servingC : (s'.replyAt c).serving = (s.replyAt c).serving
  kindC : (s'.waitAt c).kind = .call
  sourceC : (s'.waitAt c).source.slot.toNat = i
  prevC : (s'.waitAt c).prev = (s.endpointAt i).last
  nextC : (s'.waitAt c).next = none
  runC : (s'.threadAt c).run = .blocked
  last : ∀ l, (s.endpointAt i).last = some l → s'.replyAt l = s.replyAt l ∧
    s'.waitAt l = { s.waitAt l with next := some c } ∧ (s'.threadAt l).run = (s.threadAt l).run
  other : ∀ x, x ≠ c → (s.endpointAt i).last ≠ some x → s'.replyAt x = s.replyAt x ∧
    ((s'.waitAt x = s.waitAt x ∧ (s'.threadAt x).run = (s.threadAt x).run) ∨
      ((∃ eps, (s.waitAt x).kind = .waitSet eps) ∧
        s'.waitAt x = { s.waitAt x with kind := .none, prev := none, next := none }))
  endpoint : ∀ j, s'.endpointAt j =
    if j = i then
      { s.endpointAt i with
        first := if (s.endpointAt i).last.isNone then some c else (s.endpointAt i).first,
        last := some c }
    else s.endpointAt j
  caps : s'.caps = s.caps
  tlen : s'.threads.length = s.threads.length
  elen : s'.endpoints.length = s.endpoints.length
  lent : ∀ x, s'.ledger.lentAt x = s.ledger.lentAt x
  dispatch : s'.dispatch = s.dispatch ∨ s'.dispatch = none

theorem acts_call {s : State} {x : Nat} {o : ObjectRef} (h : (s.waitAt x).kind = .call) :
    acts s x o = false := by
  unfold acts; rw [h]

/-- A call that queues and succeeds gives `Queued`. -/
theorem queued_ok {s s' : State} {c i b : Nat} {o : ObjectRef} {es : List EntryRef} {fb : UInt64}
    {w : Words} {t : Option QueuedTransfer} {d now : UInt64}
    (h : ((((s.modifyReply c fun x =>
        { x with call := .queued, badge := fb, words := w, transfer := t }).begin c .call o es
          d).pushQueue i c).sourceReady o b).block c now = .ok s')
    (ho : o.slot.toNat = i) (hc : c < s.threads.length) (hi : i < s.endpoints.length)
    (hl : ∀ l, (s.endpointAt i).last = some l →
      l < s.threads.length ∧ (s.waitAt l).kind = .call ∧ l ≠ c) :
    Queued s s' c i := by
  obtain ⟨bR, bW, bRun, bT, bE, bC, bL, bD⟩ := block_view h
  generalize hs2 : (s.modifyReply c fun x =>
    { x with call := .queued, badge := fb, words := w, transfer := t }).begin c .call o es d = s2
    at bR bW bRun bT bE bC bL bD
  have s2R : ∀ x, s2.replyAt x = if x = c then
      { s.replyAt c with call := .queued, badge := fb, words := w, transfer := t }
      else s.replyAt x := fun x => by
    subst hs2; simp only [State.begin, modifyWait_replyAt, replyAt_modifyReply, hc, and_true]
  have s2W : ∀ x, s2.waitAt x = if x = c then
      { s.waitAt c with kind := .call, source := o, entries := es,
                        generation := (s.waitAt c).generation + 1, deadline := d, pause := none,
                        prev := none, next := none }
      else s.waitAt x := fun x => by
    subst hs2
    simp only [State.begin, waitAt_modifyWait, modifyReply_waitAt, modifyReply_length, hc, and_true]
  have s2Run : ∀ x, (s2.threadAt x).run = (s.threadAt x).run := fun x => by
    subst hs2; simp only [State.begin, modifyWait_run, modifyReply_run]
  have s2E : ∀ j, s2.endpointAt j = s.endpointAt j := fun j => by subst hs2; rfl
  have s2T : s2.threads.length = s.threads.length := by subst hs2; simp [State.begin]
  have s2EL : s2.endpoints.length = s.endpoints.length := by subst hs2; rfl
  have s2C : s2.caps = s.caps := by subst hs2; rfl
  have s2L : ∀ x, s2.ledger.lentAt x = s.ledger.lentAt x := fun x => by subst hs2; rfl
  have s2D : s2.dispatch = s.dispatch := by subst hs2; rfl
  clear hs2
  have hc2 : c < s2.threads.length := s2T ▸ hc
  have hl2 : ∀ l, (s2.endpointAt i).last = some l → l < s2.threads.length := fun l hl' =>
    s2T ▸ (hl l (s2E i ▸ hl')).1
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := CallQueueLemmas.pushQueue_frame s2 i c
  have s3W := CallQueueLemmas.pushQueue_waitAt hc2 hl2
  have s3E := CallQueueLemmas.pushQueue_endpointAt (c := c) (s2EL ▸ hi)
  generalize s2.pushQueue i c = s3 at p1 p2 p3 p4 p5 p6 p7 s3W s3E bR bW bRun bT bE bC bL bD
  obtain ⟨q1, q2, q3, q4, q5⟩ := sourceReady_frame s3 o b
  have s4T := sourceReady_threadAt s3 o b
  generalize s3.sourceReady o b = s4 at q1 q2 q3 q4 q5 s4T bR bW bRun bT bE bC bL bD
  rw [s2E] at s3W s3E
  have nact : ∀ x, (s3.waitAt x).kind = .call → ¬(x = b ∧ acts s3 b o = true) :=
    fun x hk ⟨hxb, ha⟩ => by subst hxb; rw [acts_call hk] at ha; cases ha
  have eR : ∀ x, s'.replyAt x = s2.replyAt x := fun x => by
    rw [bR, ← p6 x]
    simp only [State.replyAt, s4T]
    split
    · rename_i hx; obtain ⟨rfl, -⟩ := hx; rfl
    · rfl
  have eW : ∀ x, ¬(x = b ∧ acts s3 b o = true) → s'.waitAt x = s3.waitAt x := fun x hx => by
    rw [bW]; simp only [State.waitAt, s4T, hx, ↓reduceIte]
  have eRun : ∀ x, x ≠ c → ¬(x = b ∧ acts s3 b o = true) →
      (s'.threadAt x).run = (s.threadAt x).run := fun x hxc hx => by
    rw [bRun]; simp only [s4T, hx, hxc, false_and, ↓reduceIte, p7, s2Run]
  have k3c : (s3.waitAt c).kind = .call := by simp [s3W, s2W]
  have hlc : ∀ l, (s.endpointAt i).last = some l → (s3.waitAt l).kind = .call := fun l hl' => by
    obtain ⟨-, hk, hlc⟩ := hl l hl'
    simp [s3W, s2W, hlc, hl', hk]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun l hl' => ⟨?_, ?_, ?_⟩, fun x hxc hxl => ⟨?_, ?_⟩,
    fun j => ?_, ?_, ?_, ?_, fun x => ?_, ?_⟩
  · rw [eR, s2R]; simp
  · rw [eR, s2R]; simp
  · rw [eR, s2R]; simp
  · rw [eW c (nact c k3c), k3c]
  · rw [eW c (nact c k3c)]; simp [s3W, s2W, ho]
  · rw [eW c (nact c k3c)]; simp [s3W, s2W]
  · rw [eW c (nact c k3c)]; simp [s3W, s2W]
  · rw [bRun]; simp [q5, p4, s2T, hc]
  · have hlc' := (hl l hl').2.2
    rw [eR, s2R]; simp [hlc']
  · have hlc' := (hl l hl').2.2
    rw [eW l (nact l (hlc l hl'))]; simp [s3W, s2W, hlc', hl']
  · exact eRun l (hl l hl').2.2 (nact l (hlc l hl'))
  · rw [eR, s2R]; simp [hxc]
  · have hs3 : s3.waitAt x = s.waitAt x := by simp [s3W, s2W, hxc, hxl]
    by_cases ha : x = b ∧ acts s3 b o = true
    · right
      obtain ⟨rfl, ha⟩ := ha
      obtain ⟨eps, he⟩ := acts_kind ha
      refine ⟨⟨eps, hs3 ▸ he⟩, ?_⟩
      rw [bW]; simp only [State.waitAt, s4T, ha, and_self, ↓reduceIte]
      rw [← State.waitAt, hs3]
      rfl
    · left
      exact ⟨(eW x ha).trans hs3, eRun x hxc ha⟩
  · have : s'.endpointAt j = s3.endpointAt j := by simp only [State.endpointAt, bE, q3]
    rw [this, s3E, s2E]
  · rw [bC, q1, p1, s2C]
  · rw [bT, q5, p4, s2T]
  · rw [bE, q3, p5, s2EL]
  · rw [bL, q2, p2, s2L]
  · rw [q4, p3, s2D] at bD; exact bD

/-- The frame of a call that queues. -/
theorem queued_frame {s s' : State} {c i : Nat} (v : Queued s s' c i) (hw : s.WellFormed)
    (hC : s.CallsWait) : CallFrame s s' c i where
  table := by
    show ThreadsKept s.table s'.caps.objects
    rw [v.caps]; exact threadsKept_refl _
  bound j := by
    rw [v.endpoint]
    split
    · rename_i h; subst h; rfl
    · rfl
  source x hx := by
    by_cases hxl : (s.endpointAt i).last = some x
    · rw [(v.last x hxl).2.1]
    · rcases (v.other x hx hxl).2 with ⟨e, -⟩ | ⟨-, e⟩ <;> rw [e]
  call x hx := by
    by_cases hxl : (s.endpointAt i).last = some x
    · rw [(v.last x hxl).1]
    · rw [(v.other x hx hxl).1]
  gen x := by
    by_cases hxc : x = c
    · subst hxc; exact v.genC
    · by_cases hxl : (s.endpointAt i).last = some x
      · rw [(v.last x hxl).1]
      · rw [(v.other x hxc hxl).1]
  kind x hx := by
    by_cases hxl : (s.endpointAt i).last = some x
    · obtain ⟨-, e2, e3⟩ := v.last x hxl
      exact Or.inl ⟨by rw [e2], e3⟩
    · rcases (v.other x hx hxl).2 with ⟨e, e'⟩ | ⟨⟨eps, he⟩, e⟩
      · exact Or.inl ⟨by rw [e], e'⟩
      · refine Or.inr ⟨by rw [e], ?_⟩
        have hlt := lt_of_kind hw (by rw [he]; simp)
        cases hcall : (s.replyAt x).call with
        | none => rfl
        | _ => exact absurd ((hC x hlt).1.1 (by rw [hcall]; simp)) (by rw [he]; simp)
  callC := by rw [v.callC]; simp
  kindC := v.kindC
  sourceC := v.sourceC
  runC := v.runC

/-- The state after a call that queues is well-formed. -/
theorem queued_wellFormed {s s' : State} {c i : Nat} (v : Queued s s' c i) (hw : s.WellFormed)
    (hshape : s'.ledger.creator = s.ledger.creator ∧
      s'.ledger.lentTo.length = s.ledger.lentTo.length ∧
      s'.ledger.state.records.length = s.ledger.state.records.length)
    (hc : c < s.threadCapacity) : s'.WellFormed := by
  have hK : ThreadsKept s.table s'.table := by
    show ThreadsKept s.table s'.caps.objects
    rw [v.caps]; exact threadsKept_refl _
  obtain ⟨hcap, -, -, -, hcape, hslots⟩ := reads_of_threadsKept hK
  obtain ⟨h1, h2, h3, h4, h5, h6, -, -, h9⟩ := id hw
  have hli := shaped_endpointAt hw i
  simp only [Endpoint.shaped, Bool.and_eq_true] at hli
  refine ⟨hslots ▸ h1, by rw [v.elen, hcape, h2], by rw [v.tlen, hcap, h3],
    by rw [hshape.2.2, hcap, h4], by rw [hshape.1, hcap, h5], by rw [hshape.2.1, hcap, h6],
    endpoints_shaped fun j _ => ?_, threads_shaped fun j _ => ?_, ?_⟩
  · have := shaped_endpointAt hw j
    rw [v.endpoint, hcap]
    split
    · rename_i hj; subst hj
      simp only [Endpoint.shaped, Bool.and_eq_true] at this ⊢
      refine ⟨⟨?_, by simpa using hc⟩, this.2⟩
      split
      · simpa using hc
      · exact this.1.1
    · exact this
  · have ht := shaped_threadAt hw j
    rw [shaped_iff] at ht ⊢
    rw [hcap]
    change 1 ≤ (s'.replyAt j).generation.toNat ∧ (s'.replyAt j).serving.all _ = true ∧
      (s'.waitAt j).prev.all _ = true ∧ (s'.waitAt j).next.all _ = true
    change 1 ≤ (s.replyAt j).generation.toNat ∧ (s.replyAt j).serving.all _ = true ∧
      (s.waitAt j).prev.all _ = true ∧ (s.waitAt j).next.all _ = true at ht
    by_cases hjc : j = c
    · subst hjc
      rw [v.genC, v.servingC, v.prevC, v.nextC]
      exact ⟨ht.1, ht.2.1, hli.1.2, rfl⟩
    · by_cases hjl : (s.endpointAt i).last = some j
      · obtain ⟨e1, e2, -⟩ := v.last j hjl
        rw [e1, e2]
        exact ⟨ht.1, ht.2.1, ht.2.2.1, by simpa using hc⟩
      · obtain ⟨e1, e2⟩ := v.other j hjc hjl
        rw [e1]
        rcases e2 with ⟨e, -⟩ | ⟨-, e⟩
        · rw [e]; exact ht
        · rw [e]; exact ⟨ht.1, ht.2.1, rfl, rfl⟩
  · rw [hcap]
    rcases v.dispatch with h | h
    · rw [h]; exact h9
    · rw [h]; rfl

/-- The queues after a call that queues: the caller at the tail of the queue
of its endpoint, every other queue kept. -/
theorem queued_queuesLinked {s s' : State} {c i : Nat} (v : Queued s s' c i)
    (hw' : s'.WellFormed) (hQ : s.QueuesLinked) (hcall : (s.replyAt c).call = .none)
    (hie : i < s.table.capacity .endpoint) : s'.QueuesLinked := by
  have hK : ThreadsKept s.table s'.table := by
    show ThreadsKept s.table s'.caps.objects
    rw [v.caps]; exact threadsKept_refl _
  obtain ⟨hcap, -, -, -, hcape, -⟩ := reads_of_threadsKept hK
  have h0 := QueueLemmas.queueOk_of_linked (hQ.1 i hie)
  -- a thread with a queued call keeps its call and source, and its wait unless it is the last
  have hcq : ∀ x, (s.replyAt x).call = .queued → x ≠ c := fun x hx h => by
    rw [h, hcall] at hx; cases hx
  have hq : ∀ x, (s.replyAt x).call = .queued → (s.waitAt x).kind = .call →
      (s'.replyAt x).call = .queued ∧ (s'.waitAt x).kind = .call ∧
        (s'.waitAt x).source = (s.waitAt x).source ∧ (s'.waitAt x).prev = (s.waitAt x).prev ∧
        ((s.endpointAt i).last ≠ some x → s'.waitAt x = s.waitAt x) := fun x hx hk => by
    by_cases hxl : (s.endpointAt i).last = some x
    · obtain ⟨e1, e2, -⟩ := v.last x hxl
      rw [e1, e2]
      exact ⟨hx, hk, rfl, rfl, fun h => absurd hxl h⟩
    · obtain ⟨e1, e2⟩ := v.other x (hcq x hx) hxl
      rcases e2 with ⟨e, -⟩ | ⟨⟨eps, he⟩, -⟩
      · rw [e1, e]; exact ⟨hx, hk, rfl, rfl, fun _ => rfl⟩
      · rw [he] at hk; cases hk
  have hns : ∀ x, x ≠ c → (s'.replyAt x).call = (s.replyAt x).call ∧
      (s'.waitAt x).source = (s.waitAt x).source := fun x hx => by
    by_cases hxl : (s.endpointAt i).last = some x
    · obtain ⟨e1, e2, -⟩ := v.last x hxl
      rw [e1, e2]; exact ⟨rfl, rfl⟩
    · obtain ⟨e1, e2⟩ := v.other x hx hxl
      rw [e1]
      rcases e2 with ⟨e, -⟩ | ⟨-, e⟩ <;> rw [e] <;> exact ⟨rfl, rfl⟩
  refine ⟨fun j hj => ?_, fun x hx hqx => ?_⟩
  · rw [hcape] at hj
    by_cases hji : j = i
    · subst hji
      refine QueueLemmas.queueLinked_of_ok hw' (CallQueueLemmas.queueOk_push h0
        (fun hm => hcq c (h0.queued c hm).1 rfl) hcap ?_ ?_ (fun x hx => ?_) (fun l hl' => ?_)
        ⟨v.callC, v.kindC, by simp [State.waitsOn, v.sourceC], by rw [v.prevC, h0.last], v.nextC⟩
        (fun x _ hxc hqx hwx => ?_))
      · rw [v.endpoint]
        simp only [↓reduceIte, h0.last, h0.first]
        cases s.queue j <;> simp
      · rw [v.endpoint]; simp
      · obtain ⟨h1, h2, -⟩ := h0.queued x hx
        obtain ⟨e1, e2, e3, e4, e5⟩ := hq x h1 h2
        exact ⟨by rw [e1, h1], by rw [e2, h2], e3, e4,
          fun hn => by rw [e5 (by rw [h0.last]; exact hn)]⟩
      · rw [← h0.last] at hl'
        rw [(v.last l hl').2.1]
      · obtain ⟨e1, e2⟩ := hns x hxc
        rw [e1] at hqx
        simp only [State.waitsOn, e2] at hwx
        exact ⟨hqx, by simpa [State.waitsOn] using hwx⟩
    · have hE : s'.endpointAt j = s.endpointAt j := by rw [v.endpoint]; simp [hji]
      have hj0 := QueueLemmas.queueOk_of_linked (hQ.1 j hj)
      refine QueueLemmas.queueLinked_of_ok hw' (CallQueueLemmas.queueOk_frame hj0 hcap
        (by rw [hE]) (by rw [hE]) (fun x hx => ?_) (fun x hx hqx hwx => ?_))
      · obtain ⟨h1, h2, h3⟩ := hj0.queued x hx
        obtain ⟨e1, e2, e3, e4, e5⟩ := hq x h1 h2
        refine ⟨e5 fun hl' => ?_, by rw [e1, h1]⟩
        have hm : x ∈ s.queue i := by
          rw [h0.last] at hl'; exact List.mem_of_getLast? hl'
        have := (h0.queued x hm).2.2
        simp only [State.waitsOn, beq_iff_eq] at this h3
        exact hji (h3.symm.trans this)
      · by_cases hxc : x = c
        · subst hxc
          simp only [State.waitsOn, v.sourceC, beq_iff_eq] at hwx
          exact absurd hwx.symm hji
        · obtain ⟨e1, e2⟩ := hns x hxc
          rw [e1] at hqx
          simp only [State.waitsOn, e2] at hwx
          exact hj0.covers x hx hqx hwx
  · rw [hcap] at hx
    rw [hcape]
    by_cases hxc : x = c
    · subst hxc; rw [v.sourceC]; exact hie
    · obtain ⟨e1, e2⟩ := hns x hxc
      rw [e1] at hqx
      rw [e2]
      exact hQ.2 x hx hqx

/-- The receivers after a call that queues, on an endpoint without one. -/
theorem queued_receiversWait {s s' : State} {c i : Nat} (v : Queued s s' c i)
    (hRW : ReceiversWaitFor own s) (hkc : (s.waitAt c).kind ≠ .receive)
    (hrv : (s.endpointAt i).receiver = none)
    (hlk : ∀ l, (s.endpointAt i).last = some l → (s.waitAt l).kind = .call) :
    ReceiversWaitFor own s' := by
  have hK : ThreadsKept s.table s'.table := by
    show ThreadsKept s.table s'.caps.objects
    rw [v.caps]; exact threadsKept_refl _
  obtain ⟨hcap, -, -, -, hcape, -⟩ := reads_of_threadsKept hK
  have hE : ∀ j, (s'.endpointAt j).receiver = (s.endpointAt j).receiver := fun j => by
    rw [v.endpoint]; split
    · rename_i h; subst h; rfl
    · rfl
  -- a thread that waits in a receive keeps its slot
  have hr : ∀ r, (s.waitAt r).kind = .receive →
      s'.replyAt r = s.replyAt r ∧ s'.waitAt r = s.waitAt r := fun r hk => by
    have hrc : r ≠ c := fun h => hkc (h ▸ hk)
    have hrl : (s.endpointAt i).last ≠ some r := fun h => by rw [hlk r h] at hk; cases hk
    obtain ⟨e1, e2⟩ := v.other r hrc hrl
    rcases e2 with ⟨e, -⟩ | ⟨⟨eps, he⟩, -⟩
    · exact ⟨e1, e⟩
    · rw [he] at hk; cases hk
  refine ⟨fun j hj => ?_, fun r hr' hk => ?_⟩
  · rw [hcape] at hj
    have := hRW.1 j hj
    by_cases hji : j = i
    · subst hji
      simp [receiverWaitsFor, hE, hrv]
    · have hEj : s'.endpointAt j = s.endpointAt j := by rw [v.endpoint]; simp [hji]
      simp only [receiverWaitsFor, hEj] at this ⊢
      cases hrj : (s.endpointAt j).receiver with
      | none => rfl
      | some r =>
        rw [hrj] at this
        simp only [Option.all_some, Bool.and_eq_true, beq_iff_eq, State.waitsOn] at this ⊢
        obtain ⟨e1, e2⟩ := hr r this.1.1.1.1.1.2
        rw [e1, e2]
        exact this
  · rw [hcap] at hr'
    have hrc : r ≠ c := fun h => by rw [h, v.kindC] at hk; cases hk
    have hk0 : (s.waitAt r).kind = .receive := by
      by_cases hrl : (s.endpointAt i).last = some r
      · rw [(v.last r hrl).2.1] at hk; exact hk
      · rcases (v.other r hrc hrl).2 with ⟨e, -⟩ | ⟨-, e⟩
        · rw [e] at hk; exact hk
        · rw [e] at hk; cases hk
    obtain ⟨-, e2⟩ := hr r hk0
    obtain ⟨h1, h2⟩ := hRW.2 r hr' hk0
    rw [e2, hcape, hE]
    exact ⟨h1, h2⟩

end Krepi.Proofs.Ipc.CallQueuedLemmas
