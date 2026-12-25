module

public import Krepi.Proofs.Ipc.Refinement.IpcCopiesLemmas
public import Krepi.Proofs.Ipc.Refinement.StandsLemmas
public import Krepi.Statements.Ipc.Premises
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Ipc.IpcStateLemmas
import Krepi.Proofs.Ipc.Refinement.QueueSpecLemmas
import Krepi.Proofs.Ipc.Refinement.WaitCopiesLemmas

/-!
# IPC: the wait that an end finds

`live_of`, `served` and `first_of`, each as an equation for any arguments
(`liveFor`, `servedFor`, `firstFor`), and what they find where the records stand
for those of a state. `LiveAs` relates the live wait of a thread to its slot, and
`FoundAs` the wait that a step of a drain finds to `drained?` and to
`State.servedCall?`. That the endpoint of the wait is live is a hypothesis within
`LiveAs`, so that a withdrawal needs it of the delivered calls alone.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open KrepiGen.Ipc
open Krepi.Spec.Ipc
open Krepi.Spec.Objects (ObjectRef Slot)
open Krepi.Statements Krepi.Statements.Ipc
open Krepi.Statements.Ipc.Objects (refOf)
open Krepi.Proofs.Ipc.IpcStateLemmas (threadRef_slot)
open Krepi.Proofs.Ipc.QueueLemmas (queueOk_of_linked)
open Krepi.Proofs.Ipc.Refinement.CopiesLemmas (waiting_eq)
open Krepi.Proofs.Ipc.Refinement.ObjectsLemmas (refOf_slot_toNat)
open Krepi.Proofs.Ipc.Refinement.RelationLemmas

namespace Krepi.Proofs.Ipc.Refinement.EntryLemmas

/-! ## The functions on the records of the code -/

section Records

variable (I : ipc.Ipc) (c : ipc.IpcCopies) (w : waits.Waits) (wc : waits.WaitCopies)

/-- The live wait of the thread `r`, by the records that the code reads. -/
def liveFor (r : objects.ObjectRef) : Option ipc.ending.Live :=
  (waitFor w wc r).source.bind fun e =>
    match (replyFor I c r).call, (waitFor w wc r).kind with
    | .Queued, _ => some (.Queued (endpointFor I c e))
    | .Delivered, _ => some (.Delivered (endpointFor I c e).bound)
    | .None, .Receive => some (.Receive (endpointFor I c e))
    | .None, _ => none

/-- The delivered call to `e` that its bound thread serves. -/
def servedFor (e : ipc.Endpoint) : Option (objects.ObjectRef × ipc.ending.Live) :=
  (replyFor I c e.bound).serving.bind fun i =>
    let x := rawReply I c i.val
    if callOf x.call = .delivered ∧
        (waitFor w wc x.thread).source.map refOf = some (refOf e.endpoint) then
      some (x.thread, .Delivered e.bound)
    else none

/-- The wait on `e` that a step of its drain ends, with `x` the resolution of its
bound thread. -/
def firstFor (e : ipc.Endpoint) (x : core.result.Result objects.Slot objects.ObjectError) :
    Option (objects.ObjectRef × ipc.ending.Live) :=
  match e.receiver, e.first, x with
  | some i, _, _ => some ((rawReply I c i.val).thread, .Receive e)
  | none, some i, _ => some ((rawReply I c i.val).thread, .Queued e)
  | none, none, .Ok _ => servedFor I c w wc e
  | none, none, .Err _ => none

variable {I c w wc} (he : ShapedPlaces c.endpoint_places) (hr : ShapedPlaces c.reply_places)
  (hw : PlacesShaped wc.index wc.slots.val wc.len.val)

section
include he hr hw

/-- `live_of`, also for a thread that is not live. -/
theorem live_of_eq (r : objects.ObjectRef) :
    ipc.ending.live_of I c w wc r = ok (liveFor I c w wc r) := by
  unfold ipc.ending.live_of liveFor
  simp only [waiting_eq hw, bind_ok]
  cases (waitFor w wc r).source with
  | none => rfl
  | some e =>
    simp only [endpoint_of_eq he, reply_of_eq hr, bind_ok, Option.bind_some]
    cases (replyFor I c r).call <;> cases (waitFor w wc r).kind <;> rfl

end

include hr hw
theorem served_eq (e : ipc.Endpoint) :
    ipc.ending.served I c w wc e = ok (servedFor I c w wc e) := by
  unfold ipc.ending.served servedFor
  simp only [reply_of_eq hr, bind_ok]
  cases (replyFor I c e.bound).serving with
  | none => rfl
  | some i =>
    simp only [reply_at_eq hr, waiting_eq hw, bind_ok, Option.bind_some, same_eq]
    cases (rawReply I c i.val).call <;>
      cases (waitFor w wc (rawReply I c i.val).thread).source <;> try rfl
    rename_i r
    by_cases h : refOf r = refOf e.endpoint <;>
      simp only [callOf, Option.map_some, Option.some.injEq, h, decide_true, decide_false,
        Bool.false_eq_true, and_self, and_false, ↓reduceIte]

theorem first_of_eq (e : ipc.Endpoint)
    (x : core.result.Result objects.Slot objects.ObjectError) :
    ipc.ending.first_of I c w wc e x = ok (firstFor I c w wc e x) := by
  unfold ipc.ending.first_of firstFor
  cases e.receiver <;> cases e.first <;> cases x <;>
    simp only [reply_at_eq hr, served_eq hr hw, bind_ok]

end Records

/-! ## What they are to the state -/

/-- `e` is the record of a live endpoint, as the state has it. -/
def LiveEndpoint (s : State) (e : ipc.Endpoint) : Prop :=
  isOk (s.table.resolve (refOf e.endpoint) .endpoint) = true ∧
    endpointVal e = s.endpointAt e.endpoint.slot.val

/-- What a live wait says of thread slot `i`: its queued call or its receive, with
the record of the endpoint; its delivered call, with the server; or neither. The
record is that of the state when the endpoint of the wait is live. -/
def LiveAs (s : State) (i : Nat) (live : Option ipc.ending.Live) : Prop :=
  let src := (s.waitAt i).source
  let here := isOk (s.table.resolve src .endpoint) = true
  match live with
  | some (.Queued e) => (s.replyAt i).call = .queued ∧
      src.slot.toNat = e.endpoint.slot.val ∧ (here → LiveEndpoint s e)
  | some (.Delivered v) => (s.replyAt i).call = .delivered ∧
      (here → refOf v = (s.endpointAt src.slot.toNat).bound)
  | some (.Receive e) => (s.replyAt i).call = .none ∧ (s.waitAt i).kind = .receive ∧
      src.slot.toNat = e.endpoint.slot.val ∧ (here → LiveEndpoint s e)
  | none => (s.replyAt i).call = .none ∧ (s.waitAt i).kind ≠ .receive

/-- What a drain finds: the thread slot `i`, by a live thread and its live wait, of
which a receive is that of the receiver of its endpoint; or no slot. -/
def FoundAs (s : State) (i : Option Nat) : Option (objects.ObjectRef × ipc.ending.Live) → Prop
  | some (r, live) => i = some r.slot.val ∧ s.liveThread (refOf r) = true ∧
      LiveAs s r.slot.val (some live) ∧ ((s.waitAt r.slot.val).kind = .receive →
        (s.endpointAt (s.waitAt r.slot.val).source.slot.toNat).receiver = some r.slot.val)
  | none => i = none

variable {I : ipc.Ipc} {c : ipc.IpcCopies} {w : waits.Waits} {wc : waits.WaitCopies}
  {q : scheduler.RunQueues} {s : State} {r : objects.ObjectRef} {e : ipc.Endpoint} {i j : Nat}

/-- The endpoint record that the code reads for the reference `src`. -/
theorem endpointFor_live (hE : EndpointsStand (rawEndpoint I c) s) {src : ObjectRef}
    (h : refOf r = src) : src.slot.toNat = (endpointFor I c r).endpoint.slot.val ∧
      (isOk (s.table.resolve src .endpoint) = true → LiveEndpoint s (endpointFor I c r)) := by
  subst h
  unfold LiveEndpoint
  rw [endpointFor_endpoint, refOf_slot_toNat]
  exact ⟨rfl, fun hr => ⟨hr, (hE.endpointFor hr).2⟩⟩

/-- The receiver of an endpoint waits in its receive and has no call. -/
theorem receiver_waits {V : View} (hT : ThreadsStand V s) (hC : s.CallsWait)
    (hR : ReceiverWaits s) (hj : j < s.table.capacity .endpoint)
    (h : (s.endpointAt j).receiver = some i) :
    (s.replyAt i).call = .none ∧ (s.waitAt i).kind = .receive ∧
      (s.waitAt i).source.slot.toNat = j ∧ (s.replyAt i).slots.isSome := by
  obtain ⟨hk, hw, hs⟩ := hR j hj i h
  have hl := ((hT.slot i).waiting fun h => by cases hk.symm.trans h).1
  refine ⟨Decidable.byContradiction fun hc => ?_, hk, by simpa [State.waitsOn] using hw, hs⟩
  cases hk.symm.trans ((hC i (slot_lt hl)).1.1 hc)

/-- The first thread in the queue of an endpoint has a queued call to it. -/
theorem first_queued (hQ : s.QueuesLinked) (hj : j < s.table.capacity .endpoint)
    (h : (s.endpointAt j).first = some i) : (s.replyAt i).call = .queued ∧
      (s.waitAt i).kind = .call ∧ (s.waitAt i).source.slot.toNat = j := by
  have hq := queueOk_of_linked (hQ.1 j hj)
  obtain ⟨l, hl, -⟩ := SpecLemmas.queue_head hq h
  obtain ⟨h1, h2, h3⟩ := hq.queued i (hl ▸ List.mem_cons_self)
  exact ⟨h1, h2, by simpa [State.waitsOn] using h3⟩

variable (hT : ThreadsStand (viewOf I c w wc q) s)
include hT

/-- The reply record of a slot with a call or a receive names its live thread. -/
theorem reply_ref (hN : s.table.numberNat .thread < 2 ^ 64)
    (h : (s.replyAt i).call ≠ .none ∨ (s.replyAt i).slots.isSome) :
    (rawReply I c i).thread.slot.val = i ∧
      s.liveThread (refOf (rawReply I c i).thread) = true := by
  have hr : readReply _ _ (rawReply I c i) = clear (s.replyAt i) := (hT.slot i).reply
  unfold readReply at hr
  split at hr
  · rename_i ho
    rw [← refOf_slot_toNat, ho.1]
    exact ⟨threadRef_slot (slot_lt ho.2), liveThread_threadRef hN ho.2⟩
  · have hs : (clear (s.replyAt i)).slots = (s.replyAt i).slots := by unfold clear; split <;> rfl
    rw [← clear_call, ← hs, ← hr] at h
    rcases h with h | h
    exacts [(h rfl).elim, by cases h]

/-- The code reads the endpoint of a call or of a receive in the wait of its thread. -/
theorem waitFor_source (hl : s.liveThread (refOf r) = true)
    (hk : (s.waitAt r.slot.val).kind = .call ∨ (s.waitAt r.slot.val).kind = .receive) :
    ∃ e, (waitFor w wc r).source = some e ∧ refOf e = (s.waitAt r.slot.val).source := by
  have hr := hT.at_ref hl
  obtain ⟨-, ho, -⟩ := hr.waiting fun h => by rcases hk with hk | hk <;> cases hk.symm.trans h
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (hr.record hk).1
  have hw : waitFor w wc r = (rawWait w wc r.slot.val).wait := ite_eq_left ho
  have he : (waitFor w wc r).source = some e := by rw [hw]; exact he
  have hs := hr.waitFor.2.1
  rw [he] at hs
  exact ⟨e, he, hs⟩

/-- The live wait that the code finds of a live thread. -/
theorem liveFor_spec (hE : EndpointsStand (rawEndpoint I c) s) (hC : s.CallsWait)
    (hl : s.liveThread (refOf r) = true) : LiveAs s r.slot.val (liveFor I c w wc r) := by
  have hr := hT.at_ref hl
  have hc : callOf (replyFor I c r).call = (s.replyAt r.slot.val).call :=
    (replyVal_iff.1 hr.replyFor.2).2.1
  have hk : kindVal _ (waitFor w wc r) = (s.waitAt r.slot.val).kind := hr.waitFor.1
  have hw := (hC _ (liveThread_reads hl).2.2.1).1.1
  have hsrc := waitFor_source hT hl
  unfold liveFor
  cases h : (waitFor w wc r).source with
  | none =>
    have hn := mt hsrc (by rintro ⟨_, h', -⟩; cases h.symm.trans h')
    exact ⟨Decidable.byContradiction fun hq => hn (.inl (hw hq)), fun hk => hn (.inr hk)⟩
  | some e =>
    simp only [h, Option.some.injEq, exists_eq_left'] at hsrc
    have hv := fun hk => endpointFor_live hE (hsrc hk)
    rw [Option.bind_some]
    cases h1 : (replyFor I c r).call <;> rw [h1] at hc
    · unfold kindVal at hk
      cases h2 : (waitFor w wc r).kind <;> rw [h2] at hk <;>
        first
        | exact ⟨hc.symm, hk.symm, hv (.inr hk.symm)⟩
        | exact ⟨hc.symm, fun h => by cases hk.trans h⟩
    · exact ⟨hc.symm, hv (.inl (hw (by rw [← hc]; nofun)))⟩
    · obtain ⟨h3, h4⟩ := hv (.inl (hw (by rw [← hc]; nofun)))
      exact ⟨hc.symm, fun hs => by rw [h3]; exact congrArg Endpoint.bound (h4 hs).2⟩

/-- The call that the live bound thread of `e` serves. -/
theorem servedFor_spec (hC : s.CallsWait) (hS : s.ServingMatches) (he : LiveEndpoint s e)
    (hb : s.liveThread (refOf e.bound) = true) :
    FoundAs s (s.servedCall? (refOf e.endpoint) e.endpoint.slot.val)
      (servedFor I c w wc e) := by
  have hbd : refOf e.bound = (s.endpointAt e.endpoint.slot.val).bound :=
    congrArg Endpoint.bound he.2
  have hsv : (replyFor I c e.bound).serving.map (·.val) = (s.replyAt e.bound.slot.val).serving :=
    (replyVal_iff.1 (hT.at_ref hb).replyFor.2).2.2.2.1
  obtain ⟨-, -, hlt, hN⟩ := liveThread_reads hb
  have hd := (hS _ hlt).1
  unfold State.servedCall? servedFor
  simp only [← hbd, refOf_slot_toNat, hb, Bool.true_and]
  rw [← hsv] at hd ⊢
  cases h0 : (replyFor I c e.bound).serving with
  | none => exact rfl
  | some i =>
    simp only [h0, Option.map_some, Option.all_some, Bool.and_eq_true, beq_iff_eq] at hd
    have hcn : (s.replyAt i.val).call ≠ .none := by rw [hd.1]; nofun
    have hx := (replyVal_iff.1 ((hT.slot i.val).calling hcn).2.2).2.1.trans hd.1
    obtain ⟨h1, h2⟩ := reply_ref hT hN (.inl hcn)
    have hk := (hC i.val (h1 ▸ (liveThread_reads h2).2.2.1)).1.1 hcn
    obtain ⟨src, h3, h4⟩ := waitFor_source hT h2 (.inl (by rw [h1]; exact hk))
    rw [h1] at h4
    simp only [Option.map_some, Option.bind_some, show callOf (rawReply I c i.val).call = _ from hx,
      h3, hd.1, ← h4, beq_self_eq_true, Bool.true_and, true_and, beq_iff_eq, Option.some.injEq]
    by_cases hq : refOf src = refOf e.endpoint
    · simp only [hq, ↓reduceIte]
      refine ⟨congrArg some h1.symm, h2, ?_⟩
      rw [h1]
      exact ⟨⟨hd.1, fun _ => by rw [← h4, hq, refOf_slot_toNat, hbd]⟩,
        fun h => by cases hk.symm.trans h⟩
    · simp only [hq, ↓reduceIte]; exact rfl

/-- The wait that a step of the drain of `e` ends, with `x` the resolution of the
bound thread. -/
theorem firstFor_spec (hC : s.CallsWait) (hQ : s.QueuesLinked) (hS : s.ServingMatches)
    (hR : ReceiverWaits s) (he : LiveEndpoint s e) {R : objects.Slot → Slot → Prop}
    {x : core.result.Result objects.Slot objects.ObjectError}
    (hx : Agrees R Objects.errorOf x (s.table.resolve (refOf e.bound) .thread)) :
    FoundAs s (drained? s (refOf e.endpoint)) (firstFor I c w wc e x) := by
  obtain ⟨-, -, hj, hN⟩ := endpoint_reads he.1
  obtain ⟨ep, b, f, l, v⟩ := e
  unfold drained?
  rw [refOf_slot_toNat, ← he.2]
  cases v with
  | some i =>
    have hr := (congrArg Endpoint.receiver he.2).symm
    obtain ⟨hc, hk, hs, hsl⟩ := receiver_waits hT hC hR hj hr
    obtain ⟨h1, h2⟩ := reply_ref hT hN (.inr hsl)
    refine ⟨congrArg some h1.symm, h2, ?_⟩
    rw [h1]
    exact ⟨⟨hc, hk, hs, fun _ => he⟩, fun _ => by rw [hs]; exact hr⟩
  | none =>
    cases f with
    | some i =>
      obtain ⟨hc, hk, hs⟩ := first_queued hQ hj (congrArg Endpoint.first he.2).symm
      obtain ⟨h1, h2⟩ := reply_ref hT hN (.inl (by rw [hc]; nofun))
      refine ⟨congrArg some h1.symm, h2, ?_⟩
      rw [h1]
      exact ⟨⟨hc, hs, fun _ => he⟩, fun h => by cases hk.symm.trans h⟩
    | none =>
      cases h : s.table.resolve (refOf b) .thread <;> cases x <;> rw [h] at hx <;>
        try exact False.elim hx
      · show s.servedCall? (refOf ep) ep.slot.val = none
        unfold State.servedCall? State.liveThread
        rw [← he.2]
        simp only [endpointVal, h, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        split <;> rfl
      · exact servedFor_spec hT hC hS he (by unfold State.liveThread; rw [h])

end Krepi.Proofs.Ipc.Refinement.EntryLemmas
