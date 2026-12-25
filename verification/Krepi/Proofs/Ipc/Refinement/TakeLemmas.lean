module

public import Krepi.Proofs.Ipc.Refinement.DeliverLemmas
public import Krepi.Proofs.Ipc.Refinement.WriteBackLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Ipc.EndQueuedLemmas
import Krepi.Proofs.Ipc.IpcDeliverLemmas
import Krepi.Proofs.Ipc.IpcLedgerLemmas
import Krepi.Proofs.Ipc.Refinement.CapsDeliverySpecLemmas
import Krepi.Proofs.Ipc.Refinement.ConclusionLemmas
import Krepi.Proofs.Ipc.Refinement.DeliveryChecksLemmas
import Krepi.Proofs.Ipc.Refinement.EndStepsLemmas
import Krepi.Proofs.Ipc.Refinement.WalkLemmas
import Krepi.Proofs.Ipc.Refinement.WithdrawLemmas

/-!
# IPC: the calls that a receive takes

`ipc.delivery.take_first` and `ipc.delivery.take`. `take_first_eq` and
`take_body_eq` give the first and one turn of the loop of the second on every path,
with the errors of what they call. `take_first_spec` is the delivery of the first
call against `State.deliverQueued`; what it leaves is a `LastStep`, as the block of a
receive does. `take_spec` is the loop: the calls refused are those of `refusals`,
each written back (`AfterRefusals`), and the first that passes is delivered.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Ipc Krepi.Spec.Ipc Krepi.Statements Krepi.Statements.Ipc
open Krepi.Spec.BudgetLedger (MAX_LOAN_DEPTH)
open Krepi.Spec.Capabilities (Found)
open Krepi.Spec.Objects (ObjectRef WriteSet)
open Krepi.Statements.Ipc.Objects (InPlace refOf tableOf)
open Krepi.Proofs.BudgetLedger (recordAt_setRecord)
open Krepi.Proofs.Capabilities.Refinement (Occupied)
open Krepi.Proofs.Ipc.EndQueuedLemmas (serverOf_eq unlink_endpointAt unlink_frame)
open Krepi.Proofs.Ipc.IpcDeliverLemmas (deliver_frame deliver_threadAt)
open Krepi.Proofs.Ipc.IpcStateLemmas (threadAt_modifyThread threadRef_of_table threadRef_slot)
open Krepi.Proofs.Ipc.QueueLemmas (queueOk_of_linked)
open Krepi.Proofs.Objects.Refinement (spec_iff spec_of_eq word32_toNat)
open Krepi.Proofs.Ipc.Refinement.CapsLemmas (SamePlace deliverCaps_length)
open Krepi.Proofs.Ipc.Refinement.ObjectsLemmas (branch_ok branch_err from_residual_err)
open Krepi.Proofs.Ipc.Refinement.RelationLemmas Krepi.Proofs.Ipc.Refinement.SpecLemmas

namespace Krepi.Proofs.Ipc.Refinement.EntryLemmas

/-! ## The last step of a receive -/

/-- What the last step of a receive leaves, the delivery of a call or the block: the code `y`
for the state `s'` after the code `x`, at rest, for `s`, with exactly the keys `K` staged. -/
structure LastStep (x y : CodeState) (s s' : State) (K : List Krepi.Spec.Objects.Key) :
    Prop where
  stands : ∃ B, y.Stands B s'
  moved : ∀ j, Moved (rawEndpoint x.I x.c) (rawEndpoint y.I y.c) (viewOf x.I x.c x.w x.wc x.q)
    (viewOf y.I y.c y.w y.wc y.q) s s' j
  completion : y.wc.completion = x.wc.completion
  sources : SourcesKept x.wc y.wc
  frame : Frame x.T y.T x.q y.q x.l y.l
  same : y.I = x.I ∧ y.w = x.w ∧ y.t = x.t ∧ y.a = x.a ∧ y.y = x.y
  keys : ∀ k, k ∈ Caps.keysOf y.ws ↔ k ∈ K

theorem room_empty {K : List Krepi.Spec.Objects.Key} {n : Nat} (h : K.length + n ≤ 64) :
    Room .empty K n := by
  have h1 := (nodup_eraseDups (K.filter (· ∉ WriteSet.empty.keys))).length_le_of_subset (l₂ := K)
    fun x hx => (List.mem_filter.1 (List.mem_eraseDups.1 hx)).1
  show 0 + ((K.filter (· ∉ WriteSet.empty.keys)).eraseDups).length + n ≤ 64
  omega

theorem chargeItems_length (s : State) : (chargeItems s).length ≤ 4 := by
  unfold chargeItems; split <;> simp

private theorem takeKeys_length (s : State) (p : Party) (c i : Nat) (sl : UInt64 × UInt64) :
    (takeKeys s p c i sl).length ≤ 27 := by
  have h1 : (s.waitAt c).next.toList.length ≤ 1 := by cases (s.waitAt c).next <;> simp
  have h2 : (deliverItems s c (s.threadRef c) p.thread.slot.toNat p.process sl
      (s.replyAt c).transfer).length ≤ 19 := by
    cases h : deliverCaps s.caps s.processOf p.process (s.threadRef c) sl
        (s.replyAt c).generation (s.replyAt c).transfer with
    | error e => simp [deliverItems, State.deliverKeys, h, Key.capsKeys, capsKeys]
    | ok y =>
      obtain ⟨A, a, b, ks⟩ := y
      rw [deliverItems_eq h, capsKeys, List.length_map]
      exact deliverCaps_length h
  have h3 := chargeItems_length s
  unfold deliverItems at h2
  simp only [takeKeys, List.length_append, List.length_cons, List.length_map]
  omega

private theorem live_eq {s s' : State} (h : PoolsKept s.table s'.table) :
    s'.liveThread = s.liveThread := by
  funext r
  unfold State.liveThread Krepi.Spec.Objects.ObjectTable.resolve
    Krepi.Spec.Objects.ObjectTable.numberNat
  simp only [Krepi.Spec.Objects.Kind.pool?, h.1, (h.2 _ (.inl rfl)).2]

/-- What stays over two steps, of which the first keeps the kind of the wait and the run. -/
private theorem moved_trans {F F₁ F' : Nat → ipc.Endpoint} {V V₁ V' : View} {s s₁ s' : State}
    {i : Nat} (h : Moved F F₁ V V₁ s s₁ i) (h' : Moved F₁ F' V₁ V' s₁ s' i)
    (hp : PoolsKept s.table s₁.table) (hk : (s₁.waitAt i).kind = (s.waitAt i).kind ∧
      (s₁.threadAt i).run = (s.threadAt i).run) : Moved F F' V V' s s' i := by
  obtain ⟨p1, -, p3, -⟩ := hp.reads
  have hO : ∀ {r}, Own s₁ i r → Own s i r := fun ⟨h1, h2⟩ => ⟨by rw [h1, p1], by rwa [← live_eq hp]⟩
  refine ⟨h'.endpoint.elim (fun e => by rw [e]; exact h.endpoint) fun e => .inr ?_,
    h'.reply.elim (fun e => by rw [e]; exact h.reply) fun e => .inr (hO e),
    h'.wait.elim (fun e => by rw [e]; exact h.wait) fun e => .inr (hO e),
    fun e => (h'.kind (e.trans hk.1.symm)).trans (h.kind hk.1),
    fun e => (h'.run (e.trans hk.2.symm)).trans (h.run hk.2)⟩
  simpa only [Current, p3, (hp.2 _ (.inr rfl)).2] using e

/-! ## The delivery of the first call -/

section First

variable {I : ipc.Ipc} {c : ipc.IpcCopies} {w : waits.Waits} {wc : waits.WaitCopies}
  {q : scheduler.RunQueues} {l : ledger.Ledger} {C : capabilities.Tables} {t : objects.ObjectTable}
  {ws : objects.WriteSet} {s : State}

/-- `take_first` on every path: the call out of its queue, the delivery, the source of its
transfer out of the entries and the charge, each error with what was written before it. -/
theorem take_first_eq (h : ShapedPlaces c.reply_places) (i : U32) (v : ipc.Receiver)
    (e : ipc.Endpoint) (now : U64) :
    ipc.delivery.take_first I c w wc C q l t ws i v e now = (do
      let (c₁, wc₁, ws₁) ← ipc.waiting.unlink c w wc t ws e i
      let (r, c₂, C₁, l₁, t₁, b₁, ws₂) ← ipc.delivery.deliver I c₁ C l t ws₁
        (rawReply I c i.val).thread v
      match r with
      | .Err y => ok (.Err y, c₂, wc₁, C₁, q, l₁, t₁, reborrow t b₁, ws₂)
      | .Ok a => do
        let (r, wc₂, t₂, b₂, ws₃) ← waits.deliver w wc₁ t₁ ws₂ (rawReply I c i.val).thread
        match r with
        | .Err y => ok (.Err (.Waits y), c₂, wc₂, C₁, q, l₁, t₂,
            reborrow t fun x => b₁ (reborrow t₁ b₂ x), ws₃)
        | .Ok _ => do
          let (r, q₁, l₂, ws₄) ← scheduler.requeue q l₁ t₂ ws₃ v.party.thread now
          ok (mapResult (fun _ => a) .Scheduler r, c₂, wc₂, C₁, q₁, l₂, t₂,
            reborrow t fun x => b₁ (reborrow t₁ (fun x => b₂ (reborrow t₂ id x)) x), ws₄)) := by
  unfold ipc.delivery.take_first
  simp only [reply_at_eq h, bind_ok]
  congr 1; funext ⟨c₁, wc₁, ws₁⟩
  simp only [uncurry_apply_pair]
  congr 1; funext ⟨r, c₂, C₁, l₁, t₁, b₁, ws₂⟩
  cases r with
  | Err _ => simp only [uncurry_apply_pair, branch_err, from_residual_err, bind_ok]; rfl
  | Ok a =>
    simp only [uncurry_apply_pair, branch_ok, bind_ok]
    congr 1; funext ⟨r, wc₂, t₂, b₂, ws₃⟩
    cases r with
    | Err _ =>
      simp only [uncurry_apply_pair, waited_eq, mapResult, branch_err, from_residual_err, bind_ok]
      rfl
    | Ok _ =>
      simp only [uncurry_apply_pair, waited_eq, mapResult, branch_ok, bind_ok]
      congr 1; funext ⟨r, q₁, l₂, ws₄⟩
      cases r <;> simp only [uncurry_apply_pair, scheduled_eq, mapResult, branch_ok, branch_err,
        from_residual_err, bind_ok] <;> rfl

/-- `DeliverReady` reads the capabilities, the ledger, the reply records and the servers. -/
private theorem deliverReady_congr {s' : State} {c r : Nat} {rp : ObjectRef}
    {sl : UInt64 × UInt64} {o : Option QueuedTransfer} (h : DeliverReady s c r rp sl o)
    (hc : s'.caps = s.caps) (hl : s'.ledger = s.ledger) (hr : ∀ x, s'.replyAt x = s.replyAt x)
    (hv : s'.serverOf = s.serverOf) : DeliverReady s' c r rp sl o := by
  have hp : s'.processOf = s.processOf := by funext; simp only [State.processOf, State.table, hc]
  have hn : s'.threadCapacity = s.threadCapacity := by
    simp only [State.threadCapacity, State.table, hc]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  exact
    { formed := hc ▸ h1, holds := hc ▸ h2, objects := hc ▸ h3, process := hc ▸ h4
      quota := hc ▸ h5, slot := hc ▸ h6, transfer := by rw [hp, hc]; exact h7
      loans := hl ▸ h8
      calls := by simp only [State.LoansFollowCalls, hn, hl, hr, hv]; exact h9
      serving := by simp only [State.ServingMatches, hn, hr, hv]; exact h10
      apart := h11, caller := by rw [hr]; exact h12, idle := by rw [hr]; exact h13
      depth := by
        simp only [State.loanDepth, State.threadRef, State.table, hc, hl] at h14 ⊢; exact h14 }

/-- `take_first` of the first call of the live endpoint `e`, whose delivery the checks pass, by
the running receiver `v`: `State.deliverQueued`, which succeeds. No kind and no run changes. -/
theorem take_first_spec (hU : Usize64) (hD : WaitsDeliver) (hA : SchedulerRequeue)
    {x : CodeState} (h : x.RestsAt s) (hQ : CallsHold s) {v : ipc.Receiver} {i : U32}
    {e : ipc.Endpoint} {f : Found} {now : U64} (hr : Runs s (partyOf v.party))
    (hO : DispatchOwnerLive s) (hN : Times s now.val)
    (hep : isOk (s.table.resolve (refOf e.endpoint) .endpoint) = true)
    (he : endpointVal e = s.endpointAt e.endpoint.slot.val)
    (hf : (s.endpointAt e.endpoint.slot.val).first = some i.val)
    (ho : f.object.slot.toNat = e.endpoint.slot.val)
    (hR : DeliverReady s i.val v.party.thread.slot.val (partyOf v.party).process
      (word64 v.reply, word64 v.transfer) (s.replyAt i.val).transfer) :
    ipc.delivery.take_first x.I x.c x.w x.wc x.T x.q x.l x.t x.ws i v e now
      ⦃ r c' wc' T' q' l' t' back ws' => TableKept x.t t' back ∧
        ∃ (a : Std.Array U64 5#usize) (s' : State) (res : Results), r = .Ok a ∧
          resultsOf (.Success a) = some res ∧
          s.deliverQueued (partyOf v.party) f i.val (word64 v.reply, word64 v.transfer)
            (word64 now) = .ok (s', .results res) ∧
          LastStep x ⟨x.I, c', x.w, wc', T', q', l', t', ws', x.a, x.y⟩ s s'
            (takeKeys s (partyOf v.party) i.val e.endpoint.slot.val
              (word64 v.reply, word64 v.transfer)) ∧
          ∀ j, (s'.waitAt j).kind = (s.waitAt j).kind ∧
            (s'.threadAt j).run = (s.threadAt j).run ⦄ := by
  obtain ⟨I, c, w, wc, C, q, l, t, ws, a₀, y₀⟩ := x
  obtain ⟨⟨hP, hp, hC⟩, -⟩ := h
  dsimp only at hP hp hC ⊢
  have hl : s.liveThread (refOf v.party.thread) = true := hr.1
  obtain ⟨-, hd, hrun⟩ := hr
  have hv : (partyOf v.party).thread.slot.toNat = v.party.thread.slot.val := word32_toNat _
  rw [hv] at hd hrun
  -- the call
  obtain ⟨e1, e2, hes, hnum⟩ := endpoint_reads hep
  have hok := queueOk_of_linked (hQ.queues.1 _ hes)
  obtain ⟨m, hm, hprev, -⟩ := queue_head hok hf
  obtain ⟨hc, hk, -⟩ := hok.queued i.val (by rw [hm]; exact List.mem_cons_self)
  obtain ⟨hlv, hx, hxv⟩ := (hP.threads.slot i.val).calling fun hn => by cases hc.symm.trans hn
  have hcap : i.val < s.threadCapacity := slot_lt hlv
  have hlc := liveThread_threadRef hnum hlv
  have hcode := take_first_eq (I := I) (w := w) (wc := wc) (q := q) (l := l) (C := C) (t := t)
    (ws := ws) hP.ipcHeld.replies i v e now
  generalize hz₀ : (viewOf I c w wc q).reply i.val = z at hx hxv
  obtain rfl : z.thread.slot = i := UScalar.eq_of_val_eq (by
    rw [← word32_toNat z.thread.slot]
    exact (congrArg (·.slot.toNat) hx).trans (threadRef_slot hcap))
  replace hz₀ : rawReply I c z.thread.slot.val = z := hz₀
  replace hxv := hxv.trans (ite_eq_left hc)
  rw [← hx] at hlc
  rw [hz₀] at hcode
  -- the keys
  have hQW := queuedWait_of_callsWait hQ.calls hP.threads.len
  obtain ⟨k, hlk⟩ : ∃ k, (rawWait w wc z.thread.slot.val).queue = k := ⟨_, rfl⟩
  obtain ⟨p1, p2⟩ : k.prev.map (·.val) = (s.waitAt z.thread.slot.val).prev ∧
      k.next.map (·.val) = (s.waitAt z.thread.slot.val).next := by
    rw [← hlk]; exact queued_links hP.threads hQW hc
  rw [hprev] at p1
  obtain ⟨K, hK⟩ : ∃ K, deliverItems s z.thread.slot.val (s.threadRef z.thread.slot.val)
    v.party.thread.slot.val (partyOf v.party).process (word64 v.reply, word64 v.transfer)
      (s.replyAt z.thread.slot.val).transfer = K := ⟨_, rfl⟩
  have hmK : ∀ a, a ∈ takeKeys s (partyOf v.party) z.thread.slot.val e.endpoint.slot.val
      (word64 v.reply, word64 v.transfer) ↔
      a ∈ linkKeys z.thread.slot.val e.endpoint.slot.val [k.prev, k.next] ∨
        a = T v.party.thread.slot.val ∨ a ∈ K ∨ a ∈ chargeItems s := fun a => by
    rw [← hK, mem_unlinkKeys, p1, p2]
    simp only [takeKeys, hv, deliverItems, List.mem_append, List.mem_cons, Option.toList_none,
      List.nil_append, or_assoc]
  have hTk : T z.thread.slot.val ∈
      linkKeys z.thread.slot.val e.endpoint.slot.val [k.prev, k.next] := .head _
  have hR₀ : Room .empty (takeKeys s (partyOf v.party) z.thread.slot.val e.endpoint.slot.val
    (word64 v.reply, word64 v.transfer)) 0 := room_empty (Nat.le_trans (takeKeys_length ..)
      (by decide))
  -- the call out of the queue
  obtain ⟨⟨c₁, wc₁, ws₁⟩, f1, B₁, hs⟩ := spec_iff.1 (unlink_spec hU hP.buffered hP.ipcHeld
    hP.waitsHeld e z.thread.slot (Nat.lt_of_lt_of_le hes hP.endpoints.le) hlk
    (Room.mono hR₀ (fun a ha => .inr ((hmK a).2 (.inl ha))) (Nat.le_refl 0)))
  obtain ⟨E1, T1, -, P1⟩ := unlink_stands hP.endpoints hP.threads hQW hc hep he hlk
  obtain ⟨u1, u2, u3, -, -, u6⟩ := unlink_frame s e.endpoint.slot.val z.thread.slot.val
  have hat := unlinkQueue_threadAt s e.endpoint.slot.val z.thread.slot.val
  have hsv : (s.unlinkQueue e.endpoint.slot.val z.thread.slot.val).serverOf = s.serverOf :=
    serverOf_eq (fun x => by simp only [State.waitAt, hat]) fun j => by
      rw [unlink_endpointAt (by rw [hP.endpoints.len]; exact hes)]
      split
      · next h => rw [h]
      · rfl
  have hdq : ∀ S res s', (s.unlinkQueue e.endpoint.slot.val z.thread.slot.val).deliver
      z.thread.slot.val (s.threadRef z.thread.slot.val) v.party.thread.slot.val
      (partyOf v.party).process (word64 v.reply, word64 v.transfer)
      (s.replyAt z.thread.slot.val).badge (s.replyAt z.thread.slot.val).words
      (s.replyAt z.thread.slot.val).transfer = .ok (S, res) →
      (S.deliverWait z.thread.slot.val).requeue v.party.thread.slot.val (word64 now) = .ok s' →
      s.deliverQueued (partyOf v.party) f z.thread.slot.val (word64 v.reply, word64 v.transfer)
        (word64 now) = .ok (s', .results res) := fun S res s' h1 h2 => by
    unfold State.deliverQueued
    dsimp only
    rw [ho, hv, h1]
    exact congrArg (· >>= fun s2 => pure (s2, ReceiveReturn.results res)) h2
  generalize s.unlinkQueue e.endpoint.slot.val z.thread.slot.val = s₁ at *
  have a1 : s₁.table = s.table := congrArg (·.objects) u1
  have hp₁ : PoolsKept s.table s₁.table := by rw [a1]; exact poolsKept_refl _
  have Q1 := parts_step hP hs.staging u1 u2 hs.ipc hs.waits (hP.runHeld.mono hs.staging.sub)
    (hP.dispatch.congr u3 (threadRef_of_table a1)) (by rw [hs.endpoint]; exact E1)
    (by rw [hs.view]; exact T1)
  have C1 : Caps.StateRepr C t ws₁ B₁ s₁.caps := by
    rw [u1]
    refine hs.staging.caps hC fun a ha => ?_
    rw [mem_unlinkKeys] at ha
    simp only [List.mem_cons, List.mem_map] at ha
    rcases ha with rfl | rfl | ⟨_, -, rfl⟩ <;> exact True.intro
  have K1 : ∀ n, (s₁.waitAt n).kind = (s.waitAt n).kind ∧
      (s₁.threadAt n).run = (s.threadAt n).run := fun n => by
    simp only [State.waitAt, hat n, and_self]
  have M1 : ∀ n, Moved (rawEndpoint I c) (rawEndpoint I c₁) (viewOf I c w wc q)
      (viewOf I c₁ w wc₁ q) s s₁ n := fun n => by
    have hw : ((viewOf I c₁ w wc₁ q).wait n).wait = ((viewOf I c w wc q).wait n).wait := by
      rw [hs.view]; exact relinked_wait ..
    refine ⟨?_, .inl (congrFun (hs.reply I) n), .inl hw, fun _ => congrArg (·.kind) hw,
      fun _ => rfl⟩
    rw [hs.endpoint]
    by_cases hn : n = e.endpoint.slot.val
    · subst hn
      rw [put_self (Nat.lt_of_lt_of_le hes hP.endpoints.le)]
      exact .inr ⟨e1, e2⟩
    · exact .inl (put_ne hn)
  -- the delivery
  have r1 : ∀ n, s₁.replyAt n = s.replyAt n := fun n => (u6 n).1
  have hT : SameLive t s .thread := fun r => by rw [show tableOf t = s.table from hP.objects]
  have hI : deliverItems s₁ z.thread.slot.val (refOf z.thread) v.party.thread.slot.val
      (partyOf v.party).process (word64 v.reply, word64 v.transfer)
        (s.replyAt z.thread.slot.val).transfer = K := by
    rw [← hK, hx]
    simp only [deliverItems, State.deliverKeys, u1, r1, show s₁.processOf = s.processOf by
      funext; simp only [State.processOf, a1]]
  obtain ⟨⟨_, c₂, C₂, l₂, t₂, b₂, ws₂⟩, f2, k2, a, S, res, B₂, rfl, hres, hdel, Q2, C2, g2, party₂,
    M2, hLR, hPk, hled⟩ := spec_iff.1 (deliver_spec (v := v) (x := z)
      (b := (s.replyAt z.thread.slot.val).badge) (m := (s.replyAt z.thread.slot.val).words)
      hU Q1 C1 (hp₁.sameLive hT rfl (.inl rfl)) (by rw [live_eq hp₁]; exact hlc)
      (by rw [live_eq hp₁]; exact hl) (hs.ipc.mono fun _ => List.mem_cons_of_mem _) rfl
      (by rw [hs.reply]; exact (put_eta ..).symm.trans (by rw [hz₀])) rfl
      (hxv.trans (by rw [r1, ← hc]; rfl)) (SamePlace.refl _) (deliverReady_congr hR u1 u2 r1 hsv) (by
        show Room B₁ (_ :: _ :: deliverItems s₁ _ _ _ (partyOf v.party).process _ _) _
        rw [hI]
        refine hs.staging.room (M := []) hR₀ (fun a ha => .inr (.inl ((hmK a).2 (.inl ha))))
          (fun a ha => .inr (.inl ((hmK a).2 ?_))) (Nat.le_refl 0)
        simp only [List.mem_cons] at ha
        rcases ha with rfl | rfl | ha
        exacts [.inl hTk, .inr (.inl rfl), .inr (.inr (.inl ha))]))
  obtain rfl : t = t₂ := k2.1.symm
  replace party₂ := party₂ (by rw [hs.reply]; exact P1 _ hp)
  replace g2 : Grown t ws₁ ws₂ B₁ B₂
    (T z.thread.slot.val :: T v.party.thread.slot.val :: K) K := by rw [← hI]; exact g2
  rw [hx] at hdel
  have hlen : s₁.threads.length = s.threadCapacity := by
    rw [Q1.threads.len, a1]; rfl
  have hSat := deliver_threadAt hdel (by rw [hlen]; exact hcap)
    (by rw [hlen]; exact (liveThread_reads hl).2.2.1) hR.apart
  have K2 : ∀ n, (S.waitAt n).kind = (s₁.waitAt n).kind ∧
      (S.threadAt n).run = (s₁.threadAt n).run := fun n => by
    simp only [State.waitAt, hSat n]
    split
    · next h => rw [h]; exact ⟨rfl, rfl⟩
    · split
      · next h => rw [h]; exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
  obtain ⟨-, d2, -⟩ := deliver_frame hdel
  have hps := hp₁.trans hPk
  have hlS : S.liveThread = s.liveThread := live_eq hps
  have hTS := hps.sameLive hT rfl (.inl rfl)
  -- the entries of the wait
  have kS : (S.waitAt z.thread.slot.val).kind = .call :=
    ((K2 _).1.trans (K1 _).1).trans hk
  have hpd := ThreadsStand.pending (w := w) (wc := wc₁) (q := q) (th := z.thread) Q2.threads
    (by rw [hlS]; exact hlc) rfl rfl (.inl kS)
  have hwx : waitFor w wc₁ z.thread = (rawWait w wc₁ z.thread.slot.val).wait :=
    ite_eq_left (by rw [hpd.own])
  have hkC : (waitFor w wc₁ z.thread).kind = .Call := by
    have hq := (((Q2.threads.at_ref (r := z.thread) (by rw [hlS]; exact hlc)).waitFor).1).trans kS
    revert hq
    unfold kindVal
    split <;> first | exact fun _ => ‹_› | nofun
  have g12 := hs.staging.toGrown.trans g2
  have hR₂ : Room B₂ [T z.thread.slot.val] 0 := Room.mono (room_of_grown (M := []) hR₀
    g12.buffered.formed.2.1 g12.keys (K := takeKeys ..) (fun a ha => .inr (.inl ((hmK a).2 (by
      simp only [List.mem_append, List.mem_cons] at ha
      rcases ha with ha | rfl | rfl | ha
      exacts [.inl ha, .inl hTk, .inr (.inl rfl), .inr (.inr (.inl ha))]))))
    (ks := [T z.thread.slot.val]) (fun a ha => .inr (.inl ((hmK a).2 (.inl (by
      rw [List.mem_singleton.1 ha]; exact hTk))))) (Nat.le_refl 0)) (fun _ h => .inr h)
    (Nat.le_refl 0)
  obtain ⟨⟨_, wc₂, t₃, b₃, ws₃⟩, f3, rfl, k3, w1, w2, w3, w4, w5, g3₀, w7, w8⟩ := spec_iff.1
    (hD hU w wc₁ t ws₂ B₂ z.thread Q2.waitsHeld.shaped Q2.waitsHeld.staged Q2.buffered.repr
      hpd.lt (live_of hTS (by rw [hlS]; exact hlc)) hR₂ hkC)
  obtain rfl : t = t₃ := k3.1.symm
  have g3 := staged_of Q2.buffered g3₀ hR₂
  have hW₃ : waitView w wc₂ = put (waitView w wc₁) z.thread.slot.val
      { waitView w wc₁ z.thread.slot.val with
        wait := { (waitView w wc₁ z.thread.slot.val).wait with
          entries := Std.Array.make 2#usize
            [(waitView w wc₁ z.thread.slot.val).wait.entries.val.getD 0 none, none] } } := by
    funext n
    by_cases hn : n = z.thread.slot.val
    · subst hn; rw [put_self hpd.lt, waitView, w5, hwx]; rfl
    · rw [put_ne hn, waitView, w1 n hn]; rfl
  obtain ⟨S₂, hS₂⟩ : ∃ S₂, S.deliverWait z.thread.slot.val = S₂ := ⟨_, rfl⟩
  have T3 : ThreadsStand (viewOf I c₂ w wc₂ q) S₂ := by
    have h := Q2.threads.thread z.thread.slot.val fun _ => (Q2.threads.slot _).delivered kS
    rw [put_eta, put_eta] at h
    simp only [viewOf, hW₃, endpointsOf_kept (show SourcesKept wc₁ wc₂ from ⟨w3, w4⟩), ← hS₂]
    exact h
  have P3 : PartiesStand (rawReply I c₂) S₂ := by
    have h := party₂.thread Q2.threads z.thread.slot.val fun _ => (party₂ _).delivered
    rw [put_eta] at h
    rw [← hS₂]; exact h
  have K3 : ∀ n, (S₂.waitAt n).kind = (S.waitAt n).kind ∧
      (S₂.threadAt n).run = (S.threadAt n).run := fun n => by
    rw [← hS₂]
    simp only [State.deliverWait, State.modifyWait, State.waitAt, threadAt_modifyThread]
    split
    · next h => rw [h.1]; exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  obtain ⟨q1, q2, q3, q4, q5⟩ : S₂.caps = S.caps ∧ S₂.ledger = S.ledger ∧ S₂.dispatch = S.dispatch ∧
      S₂.endpoints = S.endpoints ∧ S₂.table = S.table := by
    rw [← hS₂]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hp₃ : PoolsKept S.table S₂.table := by rw [q5]; exact poolsKept_refl _
  have Q3 := parts_step Q2 g3 q1 q2 (Q2.ipcHeld.mono g3.sub) ⟨w7, w8⟩ (Q2.runHeld.mono g3.sub)
    (Q2.dispatch.congr q3 hp₃.reads.1)
    (Q2.endpoints.congr hp₃ (by rw [q4]) fun _ => by simp only [State.endpointAt, q4]) T3
  -- the charge
  have hl₃ : S₂.liveThread = s.liveThread := (live_eq hp₃).trans hlS
  have hrun₃ : (S₂.threadAt v.party.thread.slot.val).run = .running :=
    ((K3 _).2.trans ((K2 _).2.trans (K1 _).2)).trans hrun
  have hd₃ : S₂.dispatch = s.dispatch := q3.trans (d2.trans u3)
  have hled₃ : S₂.ledger = lentLedger s z.thread.slot.val v.party.thread.slot.val := by
    rw [q2, hled]; simp only [lentLedger, u2, threadRef_of_table a1]
  have hcls : chargeItems S₂ = chargeItems s := chargeItems_congr hd₃ fun n => by
    simp only [hled₃, lentLedger, recordAt_setRecord]
    split
    · next h => obtain ⟨rfl, -⟩ := h; rfl
    · rfl
  have hO₃ : DispatchOwnerLive S₂ := fun d hd' => by rw [hl₃]; exact hO d (hd₃ ▸ hd')
  have g123 := g12.trans g3.toGrown
  have hrec : ∀ a, a = REC → a ∈ chargeItems s := by
    rintro a rfl; unfold chargeItems; split <;> simp
  have hlr : S₂.liveThread (refOf v.party.thread) = true := by rw [hl₃]; exact hl
  obtain ⟨y, q', l', ws₄, B₄, near, f4, hy, -, -, hn, g4, Q4, hrv, hrr, hLR'⟩ :=
    requeue_spec hU hA Q3 (hp₃.sameLive hTS rfl (.inl rfl)) hO₃
      (times_congr (times_lent hN z.thread.slot.val v.party.thread.slot.val) hd₃ (by rw [hled₃])
        fun n => by rw [hled₃]; exact ⟨rfl, rfl, rfl⟩) hlr (fun _ => by rw [hd₃]; exact hd) (by
      simp only [hrun₃, ↓reduceIte, reduceCtorEq, hcls]
      refine g123.room (M := []) hR₀ (fun a ha => .inr (.inl ((hmK a).2 ?_)))
        (fun a ha => .inr (.inl ((hmK a).2 ?_))) (Nat.le_refl 0)
      · have h1 : a = T z.thread.slot.val → _ := fun h => h ▸ hTk
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
        clear * - h1 ha; tauto
      · have h1 := hrec a
        simp only [List.mem_cons] at ha
        clear * - h1 ha; tauto)
  simp only [hrun₃, ↓reduceIte, reduceCtorEq, hcls, Nat.le_zero, List.length_eq_zero_iff]
    at hy hn g4
  subst hy hn
  have hreq := requeue_fwd (s := S₂) (j := v.party.thread.slot.val) Q3.ledger.pools (by
    have h := (liveAt_of_ref hlr).1
    rwa [show (refOf v.party.thread).slot.toNat = _ from hv] at h) hO₃ (word64 now)
  obtain ⟨z1, -, z2, -⟩ := Krepi.Proofs.Ipc.IpcLedgerLemmas.requeue_frame hreq
  generalize requeued S₂ v.party.thread.slot.val (word64 now) = s' at *
  have g34 := g3.trans g4
  have G := g12.trans g34.toGrown
  simp only [f1, f2, f3, f4, bind_ok, uncurry_apply_pair, mapResult] at hcode
  refine spec_of_eq hcode ⟨tableKept_wrap (tableKept_comp k2 (tableKept_wrap (tableKept_comp k3
    (tableKept_refl t)))), a, s', res, rfl, hres, hdq S res s' hdel (by rw [hS₂]; exact hreq),
    { stands := ⟨B₄, Q4, fun n => ?_, ?_⟩
      moved := fun n => moved_trans (M1 n) (moved_trans (M2 n) ⟨.inl rfl, .inl rfl, ?_,
        fun _ => ?_, fun _ => congrFun hrv n⟩ hPk (K2 n)) hp₁ (K1 n)
      completion := w2.trans hs.same.2.2.2.2
      sources := ⟨w3.trans hs.same.1, w4.trans hs.same.2.1⟩
      frame := ⟨C2.slots_eq.trans hC.slots_eq.symm, (hLR.trans hLR').frame hrr⟩
      same := ⟨rfl, rfl, rfl, rfl, rfl⟩
      keys := G.exactKeys fun a => ?_ }, fun n => ?_⟩
  · have h := P3 n
    simp only [State.threadRef, State.table, State.threadAt, z1, z2] at h ⊢; exact h
  · show Caps.StateRepr C₂ t ws₄ B₄ s'.caps
    rw [z1, q1]
    refine g34.caps C2 fun a ha => ?_
    simp only [List.map_nil, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at ha
    rcases ha with rfl | rfl | rfl | ha
    · exact True.intro
    · simp [Plain]
    · exact True.intro
    · exact plain_charge _ _ ha
  · by_cases h : n = z.thread.slot.val
    · subst h
      have hw : (waitView w wc₂ z.thread.slot.val).wait.thread = z.thread := by
        rw [hW₃, put_self hpd.lt]; exact hpd.own
      show _ ∨ Own S _ (waitView w wc₂ z.thread.slot.val).wait.thread
      rw [hw]
      exact .inr ⟨hx.trans (congrFun hps.reads.1 _).symm, by rw [hlS]; exact hlc⟩
    · exact .inl (by simp only [viewOf, hW₃, put_ne h])
  · simp only [viewOf, hW₃, put]; split
    · next h => rw [h.1]
    · rfl
  · have h1 : a = T z.thread.slot.val → _ := fun h => h ▸ hTk
    have h2 := hrec a
    rw [hmK]
    simp only [List.map_nil, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false]
    clear * - h1 h2; tauto
  · have h := K3 n
    simp only [State.waitAt, State.threadAt, z2] at h ⊢
    exact ⟨h.1.trans ((K2 n).1.trans (K1 n).1), h.2.trans ((K2 n).2.trans (K1 n).2)⟩

end First

/-! ## What a receive knows -/

/-- What a receive of `p` on endpoint slot `i`, into its slots `sl` at the time `now`, knows
before it takes the first call, and after each call refused. -/
structure TakeReady (s : State) (p : Party) (i : Nat) (sl : UInt64 × UInt64) (now : Nat) :
    Prop where
  calls : CallsHold s
  runs : Runs s p
  idle : (s.waitAt p.thread.slot.toNat).kind = .none
  serving : (s.replyAt p.thread.slot.toNat).serving = none
  owner : DispatchOwnerLive s
  times : Times s now
  transfers : TransfersKept s
  loans : s.ledger.LoansMatch
  formed : s.caps.WellFormed
  holds : s.caps.Holds
  objects : s.caps.objects.WellFormed
  process : Occupied s.caps p.process
  apart : sl.1 ≠ sl.2
  slots : ∀ x, x = sl.1 ∨ x = sl.2 →
    x.toNat < s.caps.slots ∧ s.caps.checkTarget p.process x.toNat = .ok ()
  quota : ∀ j ∈ s.queue i,
    QuotaRoom s.caps p.process (if (s.replyAt j).transfer.isSome then 2 else 1)

section Ready

variable {s u : State} {p : Party} {i j : Nat} {sl : UInt64 × UInt64} {now : Nat} {L : List Nat}

theorem TakeReady.rest (h : TakeReady s p i sl now) (hR : Rest s i L u) :
    TakeReady u p i sl now ∧ p.thread.slot.toNat ∉ s.queue i := by
  have hk : p.thread.slot.toNat ∉ s.queue i := fun hm => by
    cases ((queueOk_of_linked (h.calls.queues.1 i hR.here)).queued _ hm).2.1.symm.trans h.idle
  have e := hR.others _ hk
  have ht : u.table = s.table := congrArg (·.objects) hR.caps
  have hl : u.liveThread = s.liveThread := live_eq (by rw [ht]; exact poolsKept_refl _)
  exact ⟨
    { calls := hR.holds
      runs := ⟨by rw [hl]; exact h.runs.1, by rw [hR.dispatch]; exact h.runs.2.1,
        by rw [e]; exact h.runs.2.2⟩
      idle := by rw [State.waitAt, e]; exact h.idle
      serving := by rw [State.replyAt, e]; exact h.serving
      owner := fun d hd => by rw [hl]; exact h.owner d (hR.dispatch ▸ hd)
      times := times_congr h.times hR.dispatch (by rw [hR.ledger]) fun _ => by
        rw [hR.ledger]; exact ⟨rfl, rfl, rfl⟩
      transfers := hR.transfers h.transfers
      loans := hR.ledger ▸ h.loans
      formed := hR.caps ▸ h.formed
      holds := hR.caps ▸ h.holds
      objects := hR.caps ▸ h.objects
      process := hR.caps ▸ h.process
      apart := h.apart
      slots := hR.caps ▸ h.slots
      quota := fun j hj => by
        rw [hR.caps, (hR.reply (hR.distinct.2 j hj)).1]
        exact h.quota j (by rw [hR.queue]; exact List.mem_append_right _ hj) }, hk⟩

/-- The first call can be delivered when its checks pass. -/
theorem TakeReady.deliver (h : TakeReady s p i sl now) (hi : i < s.table.capacity .endpoint)
    (hf : (s.endpointAt i).first = some j) (hd : s.deliveryChecks j = .ok ()) :
    DeliverReady s j p.thread.slot.toNat p.process sl (s.replyAt j).transfer := by
  have hok := queueOk_of_linked (h.calls.queues.1 i hi)
  obtain ⟨_, hl, -⟩ := queue_head hok hf
  have hj : j ∈ s.queue i := by rw [hl]; exact List.mem_cons_self
  obtain ⟨hc, hk, -⟩ := hok.queued j hj
  have hcap : j < s.threadCapacity := h.calls.sized.threads ▸ (queue_mem hok hj).2
  have hr := (liveAt_of_ref h.runs.1).1.1
  rw [deliveryChecks_eq h.transfers hcap hc] at hd
  split at hd
  · next ht =>
    exact
      { formed := h.formed, holds := h.holds, objects := h.objects, process := h.process
        quota := h.quota j hj, slot := h.slots _ (.inl rfl)
        transfer := fun y hy => by
          refine ⟨h.apart, (h.slots _ (.inr rfl)).1, (h.slots _ (.inr rfl)).2,
            (h.transfers j hcap hc).1 y hy, ?_⟩
          rw [hy, transferOk, Option.all_some] at ht
          cases h1 : s.caps.resolveHandle (s.processOf y.source) (handleOf y.source)
              (.source y.rights.toNat) with
          | error e => rw [h1] at ht; cases ht
          | ok a =>
            rw [h1] at ht
            cases h2 : s.caps.newPath (s.processOf y.source) a.1 a.2 with
            | error e => simp only [Except.bind, h2, isOk, Bool.false_eq_true] at ht
            | ok z => exact ⟨a.1, a.2, z, rfl, h2⟩
        loans := h.loans, calls := h.calls.loans, serving := h.calls.serves
        apart := fun e => by rw [e] at hr; subst e; cases hk.symm.trans h.idle
        caller := fun e => by cases hc.symm.trans e
        idle := ⟨fun e => (nomatch
          ((h.calls.calls _ hr).1.1 (by rw [e]; nofun)).symm.trans h.idle), h.serving⟩
        depth := Nat.not_lt.1 fun hm => by rw [ite_eq_left hm] at hd; cases hd }
  · cases hd

end Ready

/-! ## One turn of the loop -/

/-- The slices of an object table, which a borrow of it gives back. -/
abbrev Slices : Type := Slice objects.ProcessSlot × Slice objects.ObjectSlot ×
  Slice objects.ObjectSlot × Slice objects.ObjectSlot × Slice objects.ObjectSlot ×
  Slice objects.CapabilityEntry

def slices (x : objects.ObjectTable) : Slices :=
  (x.processes, x.threads, x.endpoints, x.notifications, x.device_grants, x.capability_tables)

/-- The table `t` with the slices that `b` gives after `g`: what the loop hands back. -/
def closing (t : objects.ObjectTable) (b : objects.ObjectTable → Slices)
    (g : objects.ObjectTable → objects.ObjectTable) : objects.ObjectTable → objects.ObjectTable :=
  fun x =>
    let (s, s1, s2, s3, s4, s5) := b (g x)
    { t with
      processes := s, threads := s1, endpoints := s2, notifications := s3, device_grants := s4
      capability_tables := s5 }

section Loop

variable {bounds : context.Bounds} {codes : ipc.Codes} {t₀ : objects.ObjectTable}

/-- One turn of the loop of `take` on every path: it ends with nothing after `n` calls or at the
end of the queue, with the first call delivered or with an error of what it calls, and goes on
after a refusal that it has written back. -/
theorem take_body_eq {I : ipc.Ipc} {c : ipc.IpcCopies} {w : waits.Waits} {wc : waits.WaitCopies}
    {C : capabilities.Tables} {q : scheduler.RunQueues} {l : ledger.Ledger}
    {t : objects.ObjectTable} {ws : objects.WriteSet} {a : objects.Audit}
    {y : Slice context.Context} (h : ShapedPlaces c.endpoint_places)
    (b : objects.ObjectTable → Slices) (v : ipc.Receiver) (ep : objects.ObjectRef)
    (now n k : U64) :
    ipc.delivery.take_loop.body t₀ bounds codes v.party.thread v.party.process v.reply v.transfer
        ep now n v.party.process b I c w wc C q l t ws a y k =
      if k < n then
        match (endpointFor I c ep).first with
        | none => ok (ControlFlow.done (core.result.Result.Ok none, I, c, w, wc, C, q, l, t, ws, a, y,
            closing t₀ b (reborrow t id)))
        | some j => (do
          let (r, t₁, b₁) ← ipc.delivery.check I c C l t ws j v.party.process
          match r with
          | .Ok _ => do
            let (r, c₁, wc₁, C₁, q₁, l₁, t₂, b₂, ws₁) ← ipc.delivery.take_first I c w wc C q l t₁
              ws j v (endpointFor I c ep) now
            ok (ControlFlow.done (mapResult some id r, I, c₁, w, wc₁, C₁, q₁, l₁, t₂, ws₁, a, y,
              closing t₀ b (reborrow t fun x => b₁ (reborrow t₁
                (fun x => b₂ (reborrow t₂ id x)) x))))
          | .Err e => do
            let (r, c₁, wc₁, q₁, t₂, b₂, ws₁) ← ipc.ending.queued I c w wc q l t₁ ws j
              (endpointFor I c ep) (.Refused e) now
            match r with
            | .Err e => ok (ControlFlow.done (.Err e, I, c₁, w, wc₁, C, q₁, l, t₂, ws₁, a, y,
                closing t₀ b (reborrow t fun x => b₁ (reborrow t₁
                  (fun x => b₂ (reborrow t₂ id x)) x))))
            | .Ok _ => do
              let (r, I₁, c₂, w₁, wc₂, C₁, q₂, l₁, t₃, b₃, ws₂, a₁, y₁) ←
                ipc.transaction.write_back I c₁ w wc₁ C q₁ l t₂ ws₁ a y bounds codes
                  objects.FaultPoint.NONE
              match r with
              | .Err e => ok (ControlFlow.done (.Err e, I₁, c₂, w₁, wc₂, C₁, q₂, l₁, t₃, ws₂, a₁,
                  y₁, closing t₀ b (reborrow t fun x => b₁ (reborrow t₁ (fun x => b₂ (reborrow t₂
                    (fun x => b₃ (reborrow t₃ id x)) x)) x))))
              | .Ok _ => do
                let k' ← k + 1#u64
                ok (ControlFlow.cont (fun x => b (reborrow t (fun x => b₁ (reborrow t₁
                  (fun x => b₂ (reborrow t₂ b₃ x)) x)) x), I₁, c₂, w₁, wc₂, C₁, q₂, l₁, t₃, ws₂,
                  a₁, y₁, k')))
      else ok (ControlFlow.done (core.result.Result.Ok none, I, c, w, wc, C, q, l, t, ws, a, y,
        closing t₀ b (reborrow t id))) := by
  obtain ⟨⟨_, _⟩, _, _⟩ := v
  unfold ipc.delivery.take_loop.body
  split
  · simp only [endpoint_of_eq h, bind_ok]
    cases (endpointFor I c ep).first with
    | none => rfl
    | some j =>
      dsimp only
      congr 1; funext ⟨r, t₁, b₁⟩
      cases r with
      | Ok _ =>
        simp only [uncurry_apply_pair]
        congr 1; funext ⟨r, c₁, wc₁, C₁, q₁, l₁, t₂, b₂, ws₁⟩
        cases r <;> simp only [uncurry_apply_pair, branch_ok, branch_err, from_residual_err,
          mapResult, bind_ok] <;> rfl
      | Err e =>
        simp only [uncurry_apply_pair]
        congr 1; funext ⟨r, c₁, wc₁, q₁, t₂, b₂, ws₁⟩
        cases r with
        | Err _ => simp only [uncurry_apply_pair, branch_err, from_residual_err, bind_ok]; rfl
        | Ok _ =>
          simp only [uncurry_apply_pair, branch_ok, bind_ok]
          congr 1; funext ⟨r, I₁, c₂, w₁, wc₂, C₁, q₂, l₁, t₃, b₃, ws₂, a₁, y₁⟩
          cases r <;> simp only [uncurry_apply_pair, branch_ok, branch_err, from_residual_err,
            bind_ok] <;> rfl
  · rfl

private theorem closing_inPlace {t : objects.ObjectTable} {b : objects.ObjectTable → Slices}
    {g : objects.ObjectTable → objects.ObjectTable} (hb : ∀ x, b x = slices x) (hg : InPlace t g) :
    InPlace t₀ (closing t₀ b g) := fun x => by
  unfold closing; rw [hb, hg x]; rfl

/-- What a receive makes of the queue, from the code `x₀` at the state `s`: `X` has the calls
refused and the state after them. The code `z` is at rest there when no call is left; else the
first that is left is delivered, with the values that `r` holds. -/
def Taken (bounds : context.Bounds) (codes : ipc.Codes) (s : State) (p : Party) (f : Found)
    (i : Nat) (sl : UInt64 × UInt64) (now : UInt64) (x₀ z : CodeState)
    (r : core.result.Result (Option (Std.Array U64 5#usize)) ipc.IpcError)
    (X : List (Nat × IpcError) × State) : Prop :=
  ∃ x, AfterRefusals bounds codes s i x₀ X.1 x X.2 ∧
    match (X.2.endpointAt i).first with
    | none => r = .Ok none ∧ z = x
    | some j => ∃ (a : Std.Array U64 5#usize) (s' : State) (res : Results), r = .Ok (some a) ∧
        resultsOf (.Success a) = some res ∧
        X.2.deliverQueued p f j sl now = .ok (s', .results res) ∧
        LastStep x z X.2 s' (takeKeys X.2 p j i sl) ∧ ChangedOnce s X.2 s'

variable {s : State} {v : ipc.Receiver} {f : Found} {ep : objects.ObjectRef} {now : U64}
  {x₀ : CodeState}

private theorem endKeys_length {w : waits.Waits} {wc : waits.WaitCopies} {u : State} {j : Nat}
    (h : (u.replyAt j).call = .queued) (b : Bool) :
    (endKeys w wc u j b).1.length + (endKeys w wc u j b).2 ≤ 64 := by
  have h1 : (u.waitAt j).prev.toList.length ≤ 1 := by cases (u.waitAt j).prev <;> simp
  have h2 : (u.waitAt j).next.toList.length ≤ 1 := by cases (u.waitAt j).next <;> simp
  have h3 : (deadlineKeys (rawWait w wc j).wait).length ≤ 2 := by
    unfold deadlineKeys; split <;> simp
  simp only [endKeys, h]
  cases b <;> simp only [List.length_append, List.length_cons, List.length_map, List.length_nil,
    Bool.false_eq_true, ↓reduceIte] <;> omega

/-- The loop with `m` calls left, for its body `F`, after the refusals `L`. -/
private theorem take_loop_spec (hU : Usize64) (hC : WaitsComplete) (hE : SchedulerEnqueue)
    (hD : WaitsDeliver) (hA : SchedulerRequeue) (hW : CompletionWriteReturns)
    (hd : BoundsWellFormed bounds) (hr : TakeReady s (partyOf v.party) ep.slot.val
      (word64 v.reply, word64 v.transfer) now.val)
    (hep : isOk (s.table.resolve (refOf ep) .endpoint) = true)
    (ho : f.object.slot.toNat = ep.slot.val) (n : U64) {F : _ → _}
    (hF : ∀ b I c w wc C q l t ws a y k, F (b, I, c, w, wc, C, q, l, t, ws, a, y, k) =
      ipc.delivery.take_loop.body t₀ bounds codes v.party.thread v.party.process v.reply
        v.transfer ep now n v.party.process b I c w wc C q l t ws a y k) (m : Nat) :
    ∀ (L : List (Nat × IpcError)) (x : CodeState) (u : State) b (k : U64),
      (∀ z, b z = slices z) → n.val - k.val = m → (u.queue ep.slot.val).length ≤ m →
      AfterRefusals bounds codes s ep.slot.val x₀ L x u →
      loop F (b, x.I, x.c, x.w, x.wc, x.T, x.q, x.l, x.t, x.ws, x.a, x.y, k)
        ⦃ r I' c' w' wc' T' q' l' t' ws' a' y' back => InPlace t₀ back ∧
          Taken bounds codes s (partyOf v.party) f ep.slot.val (word64 v.reply, word64 v.transfer)
            (word64 now) x₀ ⟨I', c', w', wc', T', q', l', t', ws', a', y'⟩ r
            (L ++ (refusals u ep.slot.val m).1, (refusals u ep.slot.val m).2) ⦄ := by
  induction m with
  | zero =>
    intro L x u b k hb hn hlen h
    have hlt : ¬k < n := Nat.not_lt.2 (Nat.le_of_sub_eq_zero hn)
    have hf : (u.endpointAt ep.slot.val).first = none := by
      rw [h.calls.ok.first, List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hlen)]; rfl
    rw [loop, hF, take_body_eq h.parts.ipcHeld.endpoints, ite_eq_right hlt]
    simp only [bind_ok]
    refine spec_of_eq rfl ?_
    refine ⟨closing_inPlace hb (tableKept_refl x.t).2, x, ?_, ?_⟩
    · simpa only [refusals, List.append_nil] using h
    · simp only [refusals, hf, and_self]
  | succ m ih =>
    intro L x u b k hb hn hlen h
    have hlt : k < n := show k.val < n.val by omega
    obtain ⟨hR, -⟩ := hr.rest h.calls
    have a1 : u.table = s.table := congrArg (·.objects) h.calls.caps
    have hepu : isOk (u.table.resolve (refOf ep) .endpoint) = true := by rw [a1]; exact hep
    have hi := (endpoint_reads hepu).2.2.1
    obtain ⟨he1, he2⟩ : (endpointFor x.I x.c ep).endpoint = ep ∧
      endpointVal (endpointFor x.I x.c ep) = u.endpointAt ep.slot.val :=
        h.parts.endpoints.endpointFor hepu
    have hfv : (endpointFor x.I x.c ep).first.map (·.val) = (u.endpointAt ep.slot.val).first :=
      congrArg Endpoint.first he2
    rw [loop, hF, take_body_eq h.parts.ipcHeld.endpoints, ite_eq_left hlt]
    generalize endpointFor x.I x.c ep = e at *
    subst he1
    rcases hj : e.first with _ | j <;> rw [hj] at hfv <;> have hf := hfv.symm
    · simp only [bind_ok]
      refine spec_of_eq rfl ?_
      refine ⟨closing_inPlace hb (tableKept_refl x.t).2, x, ?_, ?_⟩
      · simpa only [refusals, hf, Option.map_none, List.append_nil] using h
      · simp only [refusals, hf, Option.map_none, and_self]
    replace hf : (u.endpointAt e.endpoint.slot.val).first = some j.val := hf
    obtain ⟨_, hl, -⟩ := queue_head h.calls.ok hf
    have hjq : j.val ∈ u.queue e.endpoint.slot.val := by rw [hl]; exact List.mem_cons_self
    have hc := (h.calls.ok.queued _ hjq).1
    have hs := (queue_mem h.calls.ok hjq).1
    obtain ⟨⟨r, t₁, b₁⟩, f1, ⟨rfl, k1⟩, hk⟩ := spec_iff.1 (delivery_check_spec hU h.parts
      h.parts.objects h.caps hR.objects hR.transfers hc v.party.process)
    rcases r with _ | er
    · -- the first call is delivered
      have hck : u.deliveryChecks j.val = .ok () := hk
      have hv : (partyOf v.party).thread.slot.toNat = v.party.thread.slot.val := word32_toNat _
      obtain ⟨⟨_, c₁, wc₁, C₁, q₁, l₁, t₂, b₂, ws₁⟩, f2, ⟨rfl, k2⟩, a, s', res, rfl, hres, hdq, hL,
        hK⟩ := spec_iff.1 (take_first_spec hU hD hA h.toRestsAt hR.calls hR.runs hR.owner hR.times
          hepu he2 hf ho (hv ▸ hR.deliver hi hf hck))
      simp only [f1, f2, bind_ok, uncurry_apply_pair, mapResult]
      refine spec_of_eq rfl ?_
      refine ⟨closing_inPlace hb (tableKept_wrap (tableKept_comp ⟨rfl, k1⟩
        (tableKept_wrap (tableKept_comp ⟨rfl, k2⟩ (tableKept_refl x.t))))).2, x, ?_, ?_⟩
      · simpa only [refusals, hf, hck, List.append_nil] using h
      · simp only [refusals, hf, hck]
        exact ⟨a, s', res, rfl, hres, hdq, hL, fun n => .inr (hK n)⟩
    · -- the first call is refused, and its end written back
      obtain ⟨e', hck, hp⟩ : ∃ e', u.deliveryChecks j.val = .error e' ∧ _ := hk
      obtain ⟨⟨_, c₁, wc₁, q₁, t₂, b₂, ws₁⟩, f2, rfl, ⟨rfl, k2⟩, hend⟩ := spec_iff.1
        (queued_spec hU hC hE h.parts h.party (fun r => by
          rw [show tableOf x.t = u.table from h.parts.objects]) hR.times hR.calls.calls hc hepu he2
          hs (.Refused er) (room_empty (endKeys_length hc _)))
      have hres : resultsOf (.Refused er) = some (.status (.refused e')) := by
        rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      rw [hres] at hend
      obtain ⟨B', near, hP', hg, -⟩ := hend.parts
      obtain ⟨th, y', c1, c2, c3, c4⟩ := hend.completion
      obtain ⟨⟨_, I₁, c₂, w₁, wc₂, C₁, q₂, l₁, t₃, b₃, ws₂, a₁, y₁⟩, f3, rfl, k3, hnext⟩ :=
        spec_iff.1 (AfterRefusals.next hU hW hd hr.objects hr.formed
          hr.holds.2.2.2.2.2.2.2.1 h hf hp rfl hP' hend.party
          (hg.caps h.caps (plain_end _ _ _ _ _ _)) (moved_iff.1 hend.moved) hend.sources hend.frame.1
          (c4.trans (by simp only [completionOf, c3])) c1 c2)
      obtain ⟨k', f4, hk'⟩ := spec_iff.1 (U64.add_spec (x := k) (y := 1#u64) (by scalar_tac))
      replace hk' : k'.val = k.val + 1 := hk'
      simp only [f1, f2, f3, f4, bind_ok, uncurry_apply_pair]
      have hlen' := (rest_step h.calls hf (some (.status (.refused e')))).2
      refine spec_mono (ih _ ⟨I₁, c₂, w₁, wc₂, C₁, q₂, l₁, t₃, ws₂, a₁, y₁⟩ _ _ k' (fun z => ?_)
        (by omega) (by omega) hnext) ?_
      · rw [hb]
        exact Eq.trans (congrArg slices ((tableKept_wrap (tableKept_comp ⟨rfl, k1⟩ (tableKept_wrap
          (tableKept_comp ⟨rfl, k2⟩ (tableKept_wrap (t₁ := x.t) ⟨rfl, k3⟩))))).2 z)) rfl
      · rintro ⟨r, I', c', w', wc', T', q', l', t', ws', a', y', back⟩ ⟨hi, hT⟩
        refine ⟨hi, ?_⟩
        simpa only [refusals, hf, hck, List.append_assoc, List.singleton_append] using hT

/-- `take` of a receive that will not end at once, on the live endpoint `ep`. -/
theorem take_spec (hU : Usize64) (hC : WaitsComplete) (hE : SchedulerEnqueue)
    (hD : WaitsDeliver) (hA : SchedulerRequeue) (hW : CompletionWriteReturns)
    (hd : BoundsWellFormed bounds) (h₀ : x₀.RestsAt s) (hr : TakeReady s (partyOf v.party)
      ep.slot.val (word64 v.reply, word64 v.transfer) now.val)
    (hep : isOk (s.table.resolve (refOf ep) .endpoint) = true)
    (ho : f.object.slot.toNat = ep.slot.val) :
    ipc.delivery.take x₀.I x₀.c x₀.w x₀.wc x₀.T x₀.q x₀.l x₀.t x₀.ws x₀.a x₀.y bounds codes v ep
      now ⦃ r I' c' w' wc' T' q' l' t' back ws' a' y' => InPlace x₀.t back ∧
        Taken bounds codes s (partyOf v.party) f ep.slot.val (word64 v.reply, word64 v.transfer)
          (word64 now) x₀ ⟨I', c', w', wc', T', q', l', t', ws', a', y'⟩ r
          (refusals s ep.slot.val s.threadCapacity) ⦄ := by
  have ht : tableOf x₀.t = s.table := h₀.parts.objects
  obtain ⟨n, hn, hv⟩ := spec_iff.1 (thread_capacity_spec (t := x₀.t) (by rw [ht]; exact hr.objects))
  replace hv : n.val = s.threadCapacity := by rw [hv, ht]; rfl
  unfold ipc.delivery.take ipc.delivery.take_loop
  simp only [ObjectsLemmas.counts_eq, hn, bind_ok]
  obtain ⟨⟨r, I', c', w', wc', T', q', l', t', ws', a', y', back⟩, e, hb, hT⟩ := spec_iff.1
    (take_loop_spec (t₀ := x₀.t) (f := f) hU hC hE hD hA hW hd hr hep ho n
      (F := fun (b, I, c, w, wc, C, q, l, t, ws, a, y, k) => ipc.delivery.take_loop.body x₀.t
        bounds codes v.party.thread v.party.process v.reply v.transfer ep now n v.party.process b I
        c w wc C q l t ws a y k) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl) n.val [] x₀ s
      slices 0#u64 (fun _ => rfl) (by simp) (by rw [hv]; exact queue_length s _)
      (afterRefusals_nil h₀ (rest_refl hr.calls (endpoint_reads hep).2.2.1)))
  rw [hv] at hT
  exact spec_of_eq (a := (r, I', c', w', wc', T', q', l', t', back, ws', a', y'))
    ((congrArg (fun z => Aeneas.Std.bind z _) e).trans (bind_ok ..)) ⟨hb, hT⟩

end Loop

end Krepi.Proofs.Ipc.Refinement.EntryLemmas
