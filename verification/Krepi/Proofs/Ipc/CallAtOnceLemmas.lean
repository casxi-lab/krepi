module

public import Krepi.SpecProperties.Ipc.Invariants
import Mathlib.Util.CountHeartbeats
public import Krepi.Proofs.Ipc.CallFrameLemmas
public import Krepi.Proofs.Ipc.IpcDeliverLemmas
import Krepi.Proofs.Ipc.IpcStateLemmas
import Krepi.Proofs.Ipc.IpcEntryLemmas
import Krepi.Proofs.Ipc.QueueLemmas
import Krepi.Proofs.Ipc.CallQueueLemmas
import Krepi.Proofs.Ipc.EndQueuedLemmas

/-!
# IPC: the delivery of a call at once

The state after a call that a receiver takes at once (`AtOnce`, from
`atOnce_ok`): the caller's call delivered, its wait begun on the endpoint
and the caller blocked; the receiver serving it, its receive ended; the
receiver of the endpoint cleared; every other thread slot and endpoint slot
kept. The facts of the receiver (`receiver_facts`), and the invariants
after such a state: well-formed (`atOnce_wellFormed`), the queues
(`atOnce_queuesLinked`) and the receivers (`atOnce_receiversWait`); the
others follow from `CallFrame` and from the lemmas of the delivery.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Ipc.CallAtOnceLemmas

open Krepi.Spec.Ipc
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.Capabilities (EntryRef)
open Krepi.Proofs.Ipc.IpcStateLemmas Krepi.Proofs.Ipc.HomesLemmas
open Krepi.Proofs.Ipc.IpcDeliverLemmas
open Krepi.Proofs.Ipc.CallFrameLemmas
open Krepi.Proofs.Ipc.EndQueuedLemmas (waitAt_modifyWait)

variable {own : Homes}

/-- The state `s'` after the delivery at once of the call of thread slot `c`
to the receiver in thread slot `rv` on endpoint slot `i`. -/
structure AtOnce (s s' : State) (c rv i : Nat) : Prop where
  replyC : s'.replyAt c =
    { s.replyAt c with call := .delivered, badge := 0, words := ⟨0, 0⟩, transfer := none }
  kindC : (s'.waitAt c).kind = .call
  sourceC : (s'.waitAt c).source.slot.toNat = i
  prevC : (s'.waitAt c).prev = none
  nextC : (s'.waitAt c).next = none
  runC : (s'.threadAt c).run = .blocked
  replyR : s'.replyAt rv = { s.replyAt rv with serving := some c, slots := none }
  waitR : s'.waitAt rv =
    { s.waitAt rv with kind := .none, pause := none, prev := none, next := none }
  other : ∀ x, x ≠ c → x ≠ rv → s'.replyAt x = s.replyAt x ∧ s'.waitAt x = s.waitAt x ∧
    (s'.threadAt x).run = (s.threadAt x).run
  endpoint : ∀ j, s'.endpointAt j =
    if j = i then { s.endpointAt i with receiver := none } else s.endpointAt j
  tlen : s'.threads.length = s.threads.length
  elen : s'.endpoints.length = s.endpoints.length
  dispatch : s'.dispatch = s.dispatch ∨ s'.dispatch = none

/-- The delivery at once that succeeds gives `AtOnce`, with the capability
state and the loans of the delivery. -/
theorem atOnce_ok {s s1 s' : State} {c rv i : Nat} {P o : ObjectRef} {en : EntryRef}
    {rp : ObjectRef} {slots : UInt64 × UInt64} {badge : UInt64} {w : Words}
    {t : Option QueuedTransfer} {res : Results} {d now : UInt64}
    (h1 : s.deliver c P rv rp slots badge w t = .ok (s1, res))
    (h2 : ((((s1.modifyEndpoint i fun e => { e with receiver := none }).complete rv (some res)
      none).enqueue rv).begin c .call o [en] d).block c now = .ok s')
    (ho : o.slot.toNat = i) (hc : c < s.threads.length) (hr : rv < s.threads.length)
    (hrc : rv ≠ c) (hi : i < s.endpoints.length) :
    AtOnce s s' c rv i ∧ s'.caps = s1.caps ∧ (∀ x, s'.ledger.lentAt x = s1.ledger.lentAt x) := by
  obtain ⟨hE1, hD1, hT1, -⟩ := deliver_frame h1
  have hT := deliver_threadAt h1 hc hr hrc
  obtain ⟨bR, bW, bRun, bT, bE, bC, bL, bD⟩ := block_view h2
  have hcr : c ≠ rv := Ne.symm hrc
  have hW1 : ∀ x, s1.waitAt x = s.waitAt x := fun x => by
    rw [State.waitAt, hT x]
    by_cases hxc : x = c
    · subst hxc; simp [State.waitAt]
    · by_cases hxr : x = rv
      · subst hxr; simp [hxc, State.waitAt]
      · simp [hxc, hxr, State.waitAt]
  have hRun1 : ∀ x, (s1.threadAt x).run = (s.threadAt x).run := fun x => by
    rw [hT x]
    by_cases hxc : x = c
    · subst hxc; simp
    · by_cases hxr : x = rv
      · subst hxr; simp [hxc]
      · simp [hxc, hxr]
  have eR : ∀ x, s'.replyAt x = (s1.threadAt x).reply := fun x => by
    rw [bR]
    simp only [State.begin, modifyWait_replyAt, State.enqueue, setRun_replyAt, complete_replyAt,
      State.modifyEndpoint, setEndpoint_replyAt]
    rfl
  have eW : ∀ x, s'.waitAt x =
      if x = c then
        { s.waitAt c with kind := .call, source := o, entries := [en],
                          generation := (s.waitAt c).generation + 1, deadline := d, pause := none,
                          prev := none, next := none }
      else if x = rv then
        { s.waitAt rv with kind := .none, pause := none, prev := none, next := none }
      else s.waitAt x := fun x => by
    rw [bW]
    simp only [State.begin, waitAt_modifyWait, State.enqueue, setRun_waitAt, complete_waitAt,
      modifyThread_length, complete_length, State.modifyEndpoint, setEndpoint_waitAt,
      setEndpoint_threads, hW1, hT1, hc, hr, and_true]
    by_cases hxc : x = c
    · subst hxc; simp [hcr]
    · by_cases hxr : x = rv
      · subst hxr; simp [hxc]
      · simp [hxc, hxr]
  have eRun : ∀ x, (s'.threadAt x).run =
      if x = c then .blocked else if x = rv then .ready else (s.threadAt x).run := fun x => by
    rw [bRun]
    simp only [State.begin, modifyWait_run, modifyWait_length, State.enqueue, setRun_run,
      modifyThread_length, complete_run, complete_length, State.modifyEndpoint,
      setEndpoint_threadAt, setEndpoint_threads, hRun1, hT1, hc, hr, and_true]
  have hE1' : ∀ j, s1.endpointAt j = s.endpointAt j := fun j => by
    simp only [State.endpointAt, hE1]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x hxc hxr => ⟨?_, ?_, ?_⟩, fun j => ?_, ?_, ?_, ?_⟩,
    bC, bL⟩
  · rw [eR, hT c]; simp [State.replyAt]
  · rw [eW]; simp
  · rw [eW]; simp [ho]
  · rw [eW]; simp
  · rw [eW]; simp
  · rw [eRun]; simp
  · rw [eR, hT rv]; simp [hrc, State.replyAt]
  · rw [eW]; simp [hrc]
  · rw [eR, hT x]; simp [hxc, hxr, State.replyAt]
  · rw [eW]; simp [hxc, hxr]
  · rw [eRun]; simp [hxc, hxr]
  · have : s'.endpointAt j = (s1.modifyEndpoint i fun e => { e with receiver := none }).endpointAt j := by
      simp only [State.endpointAt, bE]; rfl
    rw [this, State.modifyEndpoint, endpointAt_setEndpoint]
    simp only [hE1', hE1, hi, and_true]
  · rw [bT]; simp [State.begin, State.enqueue, State.modifyEndpoint, hT1]
  · rw [bE]; simp [State.begin, State.modifyWait, State.enqueue, State.complete,
      State.modifyEndpoint, hE1]
  · rcases bD with h | h
    · left; rw [h]; simpa [State.begin, State.modifyWait, State.enqueue, State.complete,
        State.modifyEndpoint] using hD1
    · exact Or.inr h

/-- The receiver of an endpoint slot waits in its receive on the endpoint,
through an entry of its own process, with its slots, serving nothing, with
an empty queue and without a call. -/
theorem receiver_facts {s : State} {i rv : Nat} (hw : s.WellFormed) (hh : HoldsFor own s)
    (hrv : (s.endpointAt i).receiver = some rv) :
    i < s.endpoints.length ∧ rv < s.threadCapacity ∧ rv = (s.endpointAt i).bound.slot.toNat ∧
      (s.waitAt rv).kind = .receive ∧ (s.waitAt rv).source.slot.toNat = i ∧
      (∃ x o, (s.waitAt rv).entries.head? = some x ∧ own rv = some o ∧
        o.slot = x.process ∧ o.generation = x.epoch) ∧
      (s.replyAt rv).serving = none ∧ (s.endpointAt i).first = none ∧
      (s.replyAt rv).call = .none := by
  have hi : i < s.endpoints.length := Nat.lt_of_not_le fun hl => by
    rw [endpointAt_of_le hl] at hrv; cases hrv
  have hR := hh.2.2.2.1.1 i (hw.2.1 ▸ hi)
  simp only [receiverWaitsFor, hrv, Option.all_some, Bool.and_eq_true, beq_iff_eq,
    State.waitsOn, Option.isNone_iff_eq_none] at hR
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hR
  have hlt : rv < s.threadCapacity := by
    have := shaped_endpointAt hw i
    simp only [Endpoint.shaped, hrv, Bool.and_eq_true, Option.all_some, decide_eq_true_eq] at this
    exact this.2
  have hx : ∃ x o, (s.waitAt rv).entries.head? = some x ∧ own rv = some o ∧
      o.slot = x.process ∧ o.generation = x.epoch := by
    cases hh' : (s.waitAt rv).entries.head? with
    | none => rw [hh'] at h4; cases h4
    | some x =>
      rw [hh'] at h4
      cases ho : own rv with
      | none => simp [ho] at h4
      | some o =>
        simp only [ho, Option.any_some, Bool.and_eq_true, beq_iff_eq] at h4
        exact ⟨x, o, rfl, rfl, h4.1, h4.2⟩
  have hcall : (s.replyAt rv).call = .none := by
    have := (hh.2.2.2.2.1 rv hlt).1
    cases hc : (s.replyAt rv).call with
    | none => rfl
    | _ => exact absurd (this.1 (by rw [hc]; simp)) (by rw [h2]; simp)
  exact ⟨hi, hlt, h1, h2, h3, hx, h6, h7, hcall⟩

/-- The frame of a delivery at once. -/
theorem atOnce_frame {s s' : State} {c rv i : Nat} (v : AtOnce s s' c rv i)
    (hK : ThreadsKept s.table s'.table) (hcallR : (s.replyAt rv).call = .none) :
    CallFrame s s' c i where
  table := hK
  bound j := by
    rw [v.endpoint]
    split
    · rename_i h; subst h; rfl
    · rfl
  source x hx := by
    by_cases hxr : x = rv
    · subst hxr; rw [v.waitR]
    · rw [(v.other x hx hxr).2.1]
  call x hx := by
    by_cases hxr : x = rv
    · subst hxr; rw [v.replyR]
    · rw [(v.other x hx hxr).1]
  gen x := by
    by_cases hxc : x = c
    · subst hxc; rw [v.replyC]
    · by_cases hxr : x = rv
      · subst hxr; rw [v.replyR]
      · rw [(v.other x hxc hxr).1]
  kind x hx := by
    by_cases hxr : x = rv
    · subst hxr; exact Or.inr ⟨by rw [v.waitR], hcallR⟩
    · obtain ⟨-, h2, h3⟩ := v.other x hx hxr
      exact Or.inl ⟨by rw [h2], h3⟩
  callC := by rw [v.replyC]; simp
  kindC := v.kindC
  sourceC := v.sourceC
  runC := v.runC

/-- The state after a delivery at once is well-formed. -/
theorem atOnce_wellFormed {s s' : State} {c rv i : Nat} (v : AtOnce s s' c rv i)
    (hK : ThreadsKept s.table s'.table) (hw : s.WellFormed)
    (hshape : s'.ledger.creator = s.ledger.creator ∧
      s'.ledger.lentTo.length = s.ledger.lentTo.length ∧
      s'.ledger.state.records.length = s.ledger.state.records.length)
    (hc : c < s.threadCapacity) : s'.WellFormed := by
  obtain ⟨hcap, -, -, -, hcape, hslots⟩ := reads_of_threadsKept hK
  obtain ⟨h1, h2, h3, h4, h5, h6, -, -, h9⟩ := id hw
  refine ⟨hslots ▸ h1, by rw [v.elen, hcape, h2], by rw [v.tlen, hcap, h3],
    by rw [hshape.2.2, hcap, h4], by rw [hshape.1, hcap, h5], by rw [hshape.2.1, hcap, h6],
    endpoints_shaped fun j _ => ?_, threads_shaped fun j _ => ?_, ?_⟩
  · have := shaped_endpointAt hw j
    rw [v.endpoint, hcap]
    split
    · rename_i hj; subst hj
      simp only [Endpoint.shaped, Bool.and_eq_true] at this ⊢
      exact ⟨this.1, rfl⟩
    · exact this
  · have := shaped_endpointAt hw j
    have ht := shaped_threadAt hw j
    rw [shaped_iff] at ht ⊢
    rw [hcap]
    change 1 ≤ (s'.replyAt j).generation.toNat ∧ (s'.replyAt j).serving.all _ = true ∧
      (s'.waitAt j).prev.all _ = true ∧ (s'.waitAt j).next.all _ = true
    change 1 ≤ (s.replyAt j).generation.toNat ∧ (s.replyAt j).serving.all _ = true ∧
      (s.waitAt j).prev.all _ = true ∧ (s.waitAt j).next.all _ = true at ht
    by_cases hjc : j = c
    · subst hjc
      rw [v.replyC, v.prevC, v.nextC]
      exact ⟨ht.1, ht.2.1, rfl, rfl⟩
    · by_cases hjr : j = rv
      · subst hjr
        rw [v.replyR, v.waitR]
        exact ⟨ht.1, by simpa using hc, rfl, rfl⟩
      · obtain ⟨e1, e2, -⟩ := v.other j hjc hjr
        rw [e1, e2]
        exact ht
  · rw [hcap]
    rcases v.dispatch with h | h
    · rw [h]; exact h9
    · rw [h]; rfl

/-- The queues after a delivery at once: none changes, the caller's call is
delivered. -/
theorem atOnce_queuesLinked {s s' : State} {c rv i : Nat} (v : AtOnce s s' c rv i)
    (hK : ThreadsKept s.table s'.table) (hw' : s'.WellFormed)
    (hQ : s.QueuesLinked) (hkR : (s.waitAt rv).kind = .receive)
    (hcall : (s.replyAt c).call = .none) : s'.QueuesLinked := by
  obtain ⟨hcap, -, -, -, hcape, -⟩ := reads_of_threadsKept hK
  have hq : ∀ x, x ≠ c → (s'.replyAt x).call = (s.replyAt x).call ∧
      (s'.waitAt x).source = (s.waitAt x).source := fun x hx => by
    by_cases hxr : x = rv
    · subst hxr; rw [v.replyR, v.waitR]; exact ⟨rfl, rfl⟩
    · obtain ⟨e1, e2, -⟩ := v.other x hx hxr
      rw [e1, e2]; exact ⟨rfl, rfl⟩
  have hcq : (s'.replyAt c).call ≠ .queued := by rw [v.replyC]; simp
  refine ⟨fun j hj => ?_, fun x hx hqx => ?_⟩
  · rw [hcape] at hj
    have h0 := QueueLemmas.queueOk_of_linked (hQ.1 j hj)
    refine QueueLemmas.queueLinked_of_ok hw' (CallQueueLemmas.queueOk_frame h0 hcap ?_ ?_
      (fun x hx => ?_) (fun x hx hqx hwx => ?_))
    · rw [v.endpoint]; split
      · rename_i h; subst h; rfl
      · rfl
    · rw [v.endpoint]; split
      · rename_i h; subst h; rfl
      · rfl
    · obtain ⟨h1, h2, -⟩ := h0.queued x hx
      have hxc : x ≠ c := fun h => by rw [h, hcall] at h1; cases h1
      have hxr : x ≠ rv := fun h => by rw [h, hkR] at h2; cases h2
      obtain ⟨e1, e2, -⟩ := v.other x hxc hxr
      exact ⟨e2, by rw [e1]⟩
    · have hxc : x ≠ c := fun h => hcq (h ▸ hqx)
      obtain ⟨e1, e2⟩ := hq x hxc
      rw [e1] at hqx
      simp only [State.waitsOn, e2] at hwx
      exact h0.covers x hx hqx hwx
  · rw [hcap] at hx
    have hxc : x ≠ c := fun h => hcq (h ▸ hqx)
    obtain ⟨e1, e2⟩ := hq x hxc
    rw [e1] at hqx
    rw [e2, hcape]
    exact hQ.2 x hx hqx

/-- The receivers after a delivery at once: the endpoint has none, every
other receiver waits as before. -/
theorem atOnce_receiversWait {s s' : State} {c rv i : Nat} (v : AtOnce s s' c rv i)
    (hK : ThreadsKept s.table s'.table) (hRW : ReceiversWaitFor own s)
    (hkc : (s.waitAt c).kind ≠ .receive)
    (hsR : (s.waitAt rv).source.slot.toNat = i) (hrv : (s.endpointAt i).receiver = some rv) :
    ReceiversWaitFor own s' := by
  obtain ⟨hcap, -, -, -, hcape, -⟩ := reads_of_threadsKept hK
  refine ⟨fun j hj => ?_, fun r hr hk => ?_⟩
  · rw [hcape] at hj
    by_cases hji : j = i
    · subst hji
      simp [receiverWaitsFor, v.endpoint]
    · have hE : s'.endpointAt j = s.endpointAt j := by rw [v.endpoint]; simp [hji]
      have := hRW.1 j hj
      simp only [receiverWaitsFor, hE] at this ⊢
      cases hr : (s.endpointAt j).receiver with
      | none => rfl
      | some r =>
        rw [hr] at this
        simp only [Option.all_some, Bool.and_eq_true, beq_iff_eq, State.waitsOn] at this ⊢
        have hrc : r ≠ c := fun h => by rw [h] at this; exact hkc this.1.1.1.1.1.2
        have hrr : r ≠ rv := fun h => by
          rw [h] at this; exact hji (this.1.1.1.1.2.symm.trans hsR)
        obtain ⟨e1, e2, -⟩ := v.other r hrc hrr
        rw [e1, e2]
        exact this
  · rw [hcap] at hr
    have hrc : r ≠ c := fun h => by rw [h, v.kindC] at hk; cases hk
    have hrr : r ≠ rv := fun h => by rw [h, v.waitR] at hk; cases hk
    obtain ⟨-, e2, -⟩ := v.other r hrc hrr
    rw [e2] at hk ⊢
    obtain ⟨h1, h2⟩ := hRW.2 r hr hk
    refine ⟨by rw [hcape]; exact h1, ?_⟩
    rw [v.endpoint]
    split
    · rename_i h
      rw [h, hrv] at h2
      exact absurd (Option.some.inj h2) (Ne.symm hrr)
    · exact h2

end Krepi.Proofs.Ipc.CallAtOnceLemmas
