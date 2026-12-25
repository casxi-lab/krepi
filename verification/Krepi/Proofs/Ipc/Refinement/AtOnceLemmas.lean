module

public import Krepi.Proofs.Ipc.Refinement.DeliverLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Ipc.IpcDeliverLemmas
import Krepi.Proofs.Ipc.Refinement.ConclusionLemmas
import Krepi.Proofs.Ipc.Refinement.ViewSpecLemmas

/-!
# IPC: the call that finds a receiver

`ipc.delivery.at_once`. `at_once_eq` gives it on every path by `deliver`, `complete` and
`suspend`, whose errors it carries, each with what was written before it.
`at_once_spec` is the path that a call takes, against `State.deliverAtOnce`, which
succeeds: the relation after, the reply records, the completion of the receiver, the
exact keys and what stays. The step shows nothing of the receivers that the reply
records name; for that `AtOnce` says what the reply records and the entries are.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Ipc Krepi.Spec.Ipc Krepi.Statements Krepi.Statements.Ipc
open Krepi.Spec.Capabilities (EntryRef Found)
open Krepi.Spec.Objects (ObjectRef WriteSet)
open Krepi.Statements.Ipc.Objects (refOf tableOf)
open Krepi.Statements.Ipc.Caps (entryRefOf)
open Krepi.Proofs.BudgetLedger (recordAt_setRecord)
open Krepi.Proofs.Ipc.EndQueuedLemmas (wakeTail wakeTail_reads)
open Krepi.Proofs.Ipc.IpcDeliverLemmas (deliver_frame deliver_threadAt)
open Krepi.Proofs.Objects.Refinement (spec_iff spec_of_eq word32_toNat)
open Krepi.Proofs.Ipc.Refinement.CapsLemmas (SamePlace)
open Krepi.Proofs.Ipc.Refinement.ObjectsLemmas (branch_ok branch_err from_residual_err exc_ok_bind)
open Krepi.Proofs.Ipc.Refinement.RelationLemmas
open Krepi.Proofs.Ipc.Refinement.SpecLemmas (LiveAt chargedState lentLedger block_fwd times_congr
  times_lent deliverAtOnce_view)

namespace Krepi.Proofs.Ipc.Refinement.EntryLemmas

variable {I : ipc.Ipc} {c c₀ : ipc.IpcCopies} {w : waits.Waits} {wc : waits.WaitCopies}
  {q : scheduler.RunQueues} {l : ledger.Ledger} {C : capabilities.Tables} {t : objects.ObjectTable}
  {ws : objects.WriteSet} {B : WriteSet} {th vt : objects.ObjectRef} {v : ipc.Receiver}
  {e : ipc.Endpoint} {a : capabilities.EntryRef} {dl now : U64} {s s' S : State} {p : Party}
  {f : Found} {m : Words} {o : Option QueuedTransfer} {res : Results}

/-! ## The function on every path -/

variable (I c w wc q l C t ws th v e a dl now) in
/-- `at_once` on every path: the delivery, the endpoint without its receiver, the end of the wait
of the receiver, and the wait and the stop of the caller. -/
theorem at_once_eq : ipc.delivery.at_once I c w wc C q l t ws th v e a dl now = (do
    let (r, c₁, C₁, l₁, t₁, b₁, ws₁) ← ipc.delivery.deliver I c C l t ws th v
    match r with
    | .Err y => ok (.Err y, c₁, wc, C₁, q, l₁, t₁, reborrow t b₁, ws₁)
    | .Ok x => do
      let (_, ws₂) ← objects.write_set.WriteSet.stage ws₁ t₁ (.Slot .Endpoint e.endpoint.slot)
      let c₂ ← ipc.copies.set_endpoint c₁ { e with receiver := none }
      let (r, wc₁, q₁, t₂, b₂, ws₃) ← ipc.waiting.complete w wc q l₁ t₁ ws₂ v.party.thread
        (.Success x) now
      match r with
      | .Err y => ok (.Err y, c₂, wc₁, C₁, q₁, l₁, t₂,
          reborrow t fun x => b₁ (reborrow t₁ b₂ x), ws₃)
      | .Ok _ => do
        let (r, wc₂, q₂, l₂, t₃, b₃, ws₄) ← ipc.waiting.suspend w wc₁ q₁ l₁ t₂ ws₃ th .Call
          e.endpoint a none dl now
        ok (r, c₂, wc₂, C₁, q₂, l₂, t₃, reborrow t fun x =>
          b₁ (reborrow t₁ (fun x => b₂ (reborrow t₂ b₃ x)) x), ws₄)) := by
  unfold ipc.delivery.at_once
  congr 1; funext ⟨r, c₁, C₁, l₁, t₁, b₁, ws₁⟩
  cases r with
  | Err _ => simp only [uncurry_apply_pair, branch_err, from_residual_err, bind_ok]; rfl
  | Ok x =>
    simp only [uncurry_apply_pair, branch_ok, endpoint_key_eq, bind_ok]
    congr 1; funext ⟨_, ws₂⟩
    simp only [uncurry_apply_pair]
    congr 1; funext c₂
    congr 1; funext ⟨r, wc₁, q₁, t₂, b₂, ws₃⟩
    cases r with
    | Err _ => simp only [uncurry_apply_pair, branch_err, from_residual_err, bind_ok]; rfl
    | Ok _ => simp only [uncurry_apply_pair, branch_ok, bind_ok]; rfl

private theorem bind_inv {α β : Type} {x : Result α} {g : α → Result β} {b : β}
    (h : Aeneas.Std.bind x g = ok b) : ∃ y, x = ok y ∧ g y = ok b := by
  cases x with
  | ret y => exact ⟨y, rfl, by rwa [bind_ok] at h⟩
  | vis _ _ => rw [bind_vis] at h; exact absurd h vis_not_ok
  | div => rw [bind_div] at h; exact absurd h div_not_ok

/-- The reply records that `deliver` leaves when it succeeds, on copies held with the keys of the
two threads. -/
theorem deliver_replies {K : List Krepi.Spec.Objects.Key} (hF : Few K) (hc : IpcHeld c K)
    {x : ipc.Reply} (hx : replyFor I c x.thread = x) (hk : T x.thread.slot.val ∈ K)
    (hv : T v.party.thread.slot.val ∈ K) (h1 : x.thread.slot.val < 256)
    (h2 : v.party.thread.slot.val < 256) (hvk : v.party.thread.slot.val ≠ x.thread.slot.val)
    {y c' C' l' t' b ws'}
    (h : ipc.delivery.deliver I c C l t ws x.thread v = ok (.Ok y, c', C', l', t', b, ws')) :
    rawReply I c' = put (put (rawReply I c) x.thread.slot.val (withoutCall x .Delivered))
      v.party.thread.slot.val { replyFor I c v.party.thread with
        receive := none, serving := some x.thread.slot } := by
  obtain ⟨c₁, e1, r1, -, d1⟩ :=
    spec_iff.1 (set_reply_put hF hc (withoutCall x .Delivered) h1 hk)
  replace r1 : rawReply I c₁ = put (rawReply I c) x.thread.slot.val (withoutCall x .Delivered) :=
    r1 I
  have hy : replyFor I c₁ v.party.thread = replyFor I c v.party.thread := by
    unfold replyFor; rw [r1, put_ne hvk]
  have ht := replyFor_thread (I := I) (c := c) v.party.thread
  generalize replyFor I c v.party.thread = z at hy ht ⊢
  obtain ⟨c₂, e2, r2, -⟩ := spec_iff.1 (set_reply_put hF d1
    { z with receive := none, serving := some x.thread.slot } (by rw [← ht] at h2; exact h2)
    (by rw [← ht] at hv; exact hv))
  rw [deliver_eq hc.replies hx] at h
  simp only [e1, reply_of_eq d1.replies, hy, e2, bind_ok] at h
  obtain ⟨⟨_ | _, _, _⟩, -, h⟩ := bind_inv h <;>
    simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at h
  obtain ⟨⟨_ | _, _, _, _, _⟩, -, h⟩ := bind_inv h <;>
    simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at h
  obtain ⟨⟨_ | _, _, _⟩, -, h⟩ := bind_inv h <;>
    simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at h
  iterate 2
    obtain ⟨⟨_, _⟩, -, h⟩ := bind_inv h
    simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl, -⟩ := h
  rw [r2, r1, ← ht]

/-! ## The specification -/

/-- After the delivery, which leads to `S`, the rest of `State.deliverAtOnce` succeeds. -/
private theorem deliverAtOnce_fwd {d : Dispatch} {i j : Nat} (hi : p.thread.slot.toNat = i)
    (h : s.deliver i p.thread j (((s.waitAt j).entries.head?.map s.processOf).getD default)
      ((s.replyAt j).slots.getD (0, 0)) f.badge m o = .ok (S, res))
    (hp : ThreadPoolsAgree S.ledger.state.table S.caps.objects) (hd : S.dispatch = some d)
    (hk : d.thread = i) (ht : LiveAt S i) (ho : DispatchOwnerLive S) (dl now : UInt64) :
    ∃ s', s.deliverAtOnce p f j m o dl now = .ok (s', .blocked) ∧
      ((wakeTail (S.modifyEndpoint f.object.slot.toNat fun e => { e with receiver := none }) j
        (some res) none true).begin i .call f.object [f.entry] dl).block i now = .ok s' ∧
      s'.caps = S.caps ∧ s'.ledger = (chargedState S d now).ledger ∧ s'.dispatch = none ∧
      s'.endpoints.length = S.endpoints.length := by
  subst hk
  have hb := block_fwd (s := (wakeTail (S.modifyEndpoint f.object.slot.toNat fun e =>
    { e with receiver := none }) j (some res) none true).begin d.thread .call f.object [f.entry] dl)
    hp hd ht ho now
  refine ⟨_, ?_, hb, rfl, rfl, rfl, List.length_set ..⟩
  unfold State.deliverAtOnce
  dsimp only
  rw [hi, h]
  exact congrArg (· >>= fun s4 => pure (s4, CallReturn.blocked)) hb

/-- A loan keeps the keys of a charge. -/
private theorem chargeItems_lent {i j : Nat} (hd : S.dispatch = s.dispatch)
    (hl : S.ledger = lentLedger s i j) : chargeItems S = chargeItems s := by
  have hc : ∀ n, (S.ledger.state.recordAt n).cls = (s.ledger.state.recordAt n).cls := fun n => by
    simp only [hl, lentLedger, recordAt_setRecord]
    split
    · next h => obtain ⟨rfl, -⟩ := h; rfl
    · rfl
  unfold chargeItems; rw [hd]; simp only [hc]

private theorem live_kept (hP : PoolsKept s.table S.table) {r : ObjectRef}
    (h : s.liveThread r = true) : S.liveThread r = true := by
  rw [← h]
  unfold State.liveThread Krepi.Spec.Objects.ObjectTable.resolve
    Krepi.Spec.Objects.ObjectTable.numberNat
  simp only [Krepi.Spec.Objects.Kind.pool?, hP.1, (hP.2 _ (.inl rfl)).2]

/-- What `State.deliverAtOnce` of the call of thread slot `i`, made through the entry `a`, to the
receiver in slot `j` leaves of the reply records, of the kinds and of the entries. -/
structure AtOnce (s s' : State) (i j : Nat) (a : EntryRef) : Prop where
  caller : s'.replyAt i = { s.replyAt i with
    call := .delivered, badge := 0, words := ⟨0, 0⟩, transfer := none }
  wait : (s'.waitAt i).kind = .call ∧ (s'.waitAt i).entries = [a]
  receiver : s'.replyAt j = { s.replyAt j with serving := some i, slots := none }
  ended : (s'.waitAt j).kind = .none ∧ (s'.waitAt j).entries = (s.waitAt j).entries
  other : ∀ n, n ≠ i → n ≠ j → s'.threadAt n = s.threadAt n

/-- The records after the call against `State.deliverAtOnce`, and what stays of those before it.
`S` is the state after the delivery, which has replaced the reply records by `R`. -/
private theorem at_once_stands {F F₁ F' : Nat → ipc.Endpoint} {V V' : View}
    {R : Nat → ipc.Reply} {g : U64} {u : UInt64} (hV : ThreadsStand V s)
    (hE : EndpointsStand F₁ S) (hR : ThreadsStand { V with reply := R } S)
    (hP : PoolsKept s.table S.table) (hM : ∀ j, Moved F F₁ V { V with reply := R } s S j)
    (hl : s.liveThread (refOf th) = true) (hv : s.liveThread (refOf vt) = true)
    (hvk : vt.slot.val ≠ th.slot.val) (hpk : p.thread.slot.toNat = th.slot.val)
    (hd : s.dispatch.map (·.thread) = some th.slot.val)
    (hrun : (s.threadAt th.slot.val).run = .running) (hk : (s.waitAt vt.slot.val).kind = .receive)
    (hc : (s.replyAt vt.slot.val).call = .none)
    (hep : isOk (s.table.resolve (refOf e.endpoint) .endpoint) = true)
    (hev : endpointVal e = s.endpointAt e.endpoint.slot.val)
    (hf : f.object = refOf e.endpoint ∧ f.entry = entryRefOf a)
    (hg : word64 g = (s.waitAt th.slot.val).generation + 1)
    (hdel : s.deliver th.slot.val p.thread vt.slot.val
      (((s.waitAt vt.slot.val).entries.head?.map s.processOf).getD default)
      ((s.replyAt vt.slot.val).slots.getD (0, 0)) f.badge m o = .ok (S, res))
    (hs : s.deliverAtOnce p f vt.slot.val m o (word64 dl) u = .ok (s', .blocked))
    (hb : ((wakeTail (S.modifyEndpoint f.object.slot.toNat fun e => { e with receiver := none })
      vt.slot.val (some res) none true).begin th.slot.val .call f.object [f.entry]
        (word64 dl)).block th.slot.val u = .ok s')
    (hn : s'.endpoints.length = S.endpoints.length)
    (hF : F' = put F₁ e.endpoint.slot.val { e with receiver := none })
    (hV' : V' = { V with
      reply := R
      wait := put (put V.wait vt.slot.val (endedWait (V.wait vt.slot.val) none)) th.slot.val
        (begunWait th .Call e.endpoint a none g dl)
      run := put (put V.run vt.slot.val (vt, .Ready)) th.slot.val
        ((put V.run vt.slot.val (vt, .Ready) th.slot.val).1, .Blocked) }) :
    EndpointsStand F' s' ∧ ThreadsStand V' s' ∧ (∀ j, Moved F F' V V' s s' j) ∧
      (∀ j, (s'.threadAt j).results =
        if j = vt.slot.val then some res else (s.threadAt j).results) ∧
      AtOnce s s' th.slot.val vt.slot.val f.entry := by
  subst hF hV'
  obtain ⟨t1, -, t3, -⟩ := liveThread_reads hl
  obtain ⟨r1, -, r3, -⟩ := liveThread_reads hv
  obtain ⟨e1, e2, e3, -⟩ := endpoint_reads hep
  have t4 := Nat.lt_of_lt_of_le t3 hV.le
  have r4 := Nat.lt_of_lt_of_le r3 hV.le
  replace t3 : th.slot.val < s.threads.length := by rw [hV.len]; exact t3
  replace r3 : vt.slot.val < s.threads.length := by rw [hV.len]; exact r3
  obtain ⟨-, -, g1, g2, -, g3⟩ := hP.reads
  obtain ⟨f1, f2, f3, -⟩ := deliver_frame hdel
  have hk1 := (deliver_threadAt hdel t3 r3 hvk th.slot.val).trans (ite_eq_left rfl)
  have hv1 := (deliver_threadAt hdel t3 r3 hvk vt.slot.val).trans
    ((ite_eq_right hvk).trans (ite_eq_left rfl))
  obtain ⟨S', res', h1, i1, -, v3, v4⟩ := deliverAtOnce_view hs hpk
    (by rw [hf.1]; exact word32_toNat _) t3 r3 hvk (i := e.endpoint.slot.val)
    (by rw [← f1, hE.len, g3]; exact e3) hd
  obtain ⟨rfl, rfl⟩ : S = S' ∧ res = res' := Prod.mk.inj (Except.ok.inj (hdel.symm.trans h1))
  have hP' : PoolsKept S.table s'.table := by
    rw [show s'.table = S.table from congrArg (·.objects) i1]; exact poolsKept_refl _
  have ak := (v4 th.slot.val).trans (ite_eq_left rfl)
  have av := (v4 vt.slot.val).trans ((ite_eq_right hvk).trans (ite_eq_left rfl))
  have hA : AtOnce s s' th.slot.val vt.slot.val f.entry :=
    ⟨congrArg (·.reply) ak, ⟨congrArg (·.wait.kind) ak, congrArg (·.wait.entries) ak⟩,
      congrArg (·.reply) av, ⟨congrArg (·.wait.kind) av, congrArg (·.wait.entries) av⟩,
      fun j h1 h2 => (v4 j).trans ((ite_eq_right h1).trans (ite_eq_right h2))⟩
  obtain ⟨-, z1, -, hw⟩ := (hV.at_ref hl).running (by rw [hrun]; nofun)
  have hkn : (s.threadAt vt.slot.val).wait.kind ≠ .none := fun h => nomatch hk.symm.trans h
  have hbr : (s.threadAt vt.slot.val).run = .blocked :=
    Decidable.byContradiction fun hb => hkn ((hV.at_ref hv).running hb).2.2.2
  -- the threads, by the steps of the specification
  obtain ⟨s2, -, -⟩ := complete_stands (th := vt)
    (hR.congr (s' := S.modifyEndpoint f.object.slot.toNat fun e => { e with receiver := none })
      (poolsKept_refl _) rfl fun _ => rfl) (live_kept hP hv)
    (fun h => hkn ((congrArg (·.wait.kind) hv1).symm.trans h))
    (fun h => nomatch hc.symm.trans ((congrArg (·.reply.call) hv1).symm.trans h)) none true
    (some res)
  have hx := ((hR.at_ref (live_kept hP hl)).calling (by
    rw [hk1]; show CallState.delivered ≠ .none; nofun)).2.1
  have hg' : (s.waitAt th.slot.val).generation = ((wakeTail (S.modifyEndpoint
      f.object.slot.toNat fun e => { e with receiver := none }) vt.slot.val (some res) none
        true).waitAt th.slot.val).generation := by
    rw [(wakeTail_reads (by rw [← f3] at r3; exact r3) _ _ _ _).2.1, ite_eq_right hvk.symm]
    exact (congrArg (·.wait.generation) hk1).symm
  rw [hg'] at hg
  rw [hf.1, hf.2] at hb
  rw [hf.1] at hg s2
  have s3 := (suspend_stands (tr := none) s2 (live_kept hP hl) (by rw [← hd, ← f2]; rfl)
    (refOf_inj.1 hx) ((congrArg (fun z => refOf (Prod.fst z)) (put_ne hvk.symm)).trans z1)
    (.inl ⟨rfl, rfl⟩) hg hb).1
  refine ⟨hE.write hP' hn (by rw [g1]; exact e1) (by rw [g2]; exact e2) fun j => ?_, s3,
    fun j => ?_, fun j => ?_, hA⟩
  · rw [v3 j, show S.endpointAt j = s.endpointAt j by unfold State.endpointAt; rw [f1], ← hev]; rfl
  · have hf : put F₁ e.endpoint.slot.val { e with receiver := none } j = F j ∨
        Current s .endpoint j (refOf (put F₁ e.endpoint.slot.val { e with receiver := none }
          j).endpoint) (endpointRef s j) := by
      by_cases hj : j = e.endpoint.slot.val
      · subst hj
        rw [put_self (Nat.lt_of_lt_of_le e3 (g3 ▸ hE.le))]
        exact .inr ⟨e1, e2⟩
      · rw [put_ne hj]; exact (hM j).endpoint
    have hr := (hM j).reply
    by_cases h1 : j = th.slot.val
    · subst h1
      refine ⟨hf, hr, .inr ?_, fun h => (nomatch hA.wait.1.symm.trans (h.trans hw)), fun h =>
        nomatch (show _ = RunState.blocked from congrArg (·.run) ak).symm.trans (h.trans hrun)⟩
      simp only [put_self t4]; exact ⟨t1, hl⟩
    by_cases h2 : j = vt.slot.val
    · subst h2
      refine ⟨hf, hr, .inr ?_, fun h => (nomatch hA.ended.1.symm.trans (h.trans hk)), fun h =>
        nomatch (show _ = RunState.ready from congrArg (·.run) av).symm.trans (h.trans hbr)⟩
      simp only [put_ne hvk, put_self r4]
      show Own s _ (V.wait vt.slot.val).wait.thread
      rw [refOf_inj.1 ((hV.at_ref hv).waiting hkn).2.1]
      exact ⟨r1, hv⟩
    · have hz : ∀ {α : Type} (z : Nat → α) x y,
          put (put z vt.slot.val x) th.slot.val y j = z j :=
        fun _ _ _ => (put_ne h1).trans (put_ne h2)
      exact ⟨hf, hr, .inl (congrArg waits.WaitRecord.wait (hz ..)),
        fun _ => congrArg (fun y : waits.WaitRecord => y.wait.kind) (hz ..), fun _ => hz ..⟩
  · rw [v4 j]
    by_cases h1 : j = th.slot.val
    · subst h1; rw [ite_eq_left rfl, ite_eq_right hvk.symm]
    · rw [ite_eq_right h1]
      by_cases h2 : j = vt.slot.val <;> simp only [h2, ↓reduceIte]

/-! ## The call -/

/-- `at_once` of the running thread `th`, whose deadline has not passed, to the receiver `v` that
waits at the live endpoint `e`: `State.deliverAtOnce`, which succeeds. The relation holds of the
copies `c₀`; those of the call, `c`, have the record `x` of the call beside them, whose key is not
staged yet. -/
theorem at_once_spec (hU : Usize64) (hB : WaitsBegin) (hC : WaitsComplete) (hS : SchedulerBlock)
    (hE : SchedulerEnqueue) (h : Parts I c₀ w wc q l t ws B s) (hA : Caps.StateRepr C t ws B s.caps)
    (hT : SameLive t s .thread) (hO : DispatchOwnerLive s) (hN : Times s now.val)
    (hW : s.CallsWait) (hc : IpcHeld c (T th.slot.val :: B.keys))
    (he : rawEndpoint I c = rawEndpoint I c₀) {x : ipc.Reply}
    (hx : rawReply I c = put (rawReply I c₀) th.slot.val x) (ht : x.thread = th)
    (hy : replyVal x = { s.replyAt th.slot.val with
      call := .queued, badge := f.badge, words := m, transfer := o })
    (hp : p.thread = refOf th) (hr : Runs s p) (hnp : NoPause s th.slot.val)
    (hf : f.object = refOf e.endpoint ∧ f.entry = entryRefOf a)
    (hep : isOk (s.table.resolve (refOf e.endpoint) .endpoint) = true)
    (hev : endpointVal e = s.endpointAt e.endpoint.slot.val)
    (hv : s.liveThread (refOf v.party.thread) = true)
    (hk : (s.waitAt v.party.thread.slot.val).kind = .receive)
    (hsl : (s.replyAt v.party.thread.slot.val).slots = some (word64 v.reply, word64 v.transfer))
    {rp : ObjectRef} (hrp : ((s.waitAt v.party.thread.slot.val).entries.head?.map
      s.processOf).getD default = rp) (hpl : SamePlace rp (refOf v.party.process))
    (hD : DeliverReady s th.slot.val v.party.thread.slot.val rp (word64 v.reply, word64 v.transfer)
      o)
    (hg : (s.waitAt th.slot.val).generation.toNat < 2 ^ 64 - 1)
    (hdl : dl.val = 0 ∨ now.val < dl.val)
    (hR : Room B (directKeys w wc s th.slot.val v.party.thread.slot.val e.endpoint.slot.val
      (capsKeys (deliverKeysOf s p v.party.thread.slot.val o)) [])
      ((if dl.val = 0 then 0 else 2) + 1)) :
    ipc.delivery.at_once I c w wc C q l t ws th v e a dl now ⦃ r c' wc' C' q' l' t' back ws' =>
      r = .Ok () ∧ TableKept t t' back ∧ ∃ (s' : State) (B' : WriteSet) (near : List Nat),
        let i := th.slot.val
        let j := v.party.thread.slot.val
        let K := capsKeys (deliverKeysOf s p j o)
        s.deliverAtOnce p f j m o (word64 dl) (word64 now) = .ok (s', .blocked) ∧
        Parts I c' w wc' q' l' t ws' B' s' ∧ Caps.StateRepr C' t ws' B' s'.caps ∧
        near.length ≤ 1 ∧ Grown t ws ws' B B' (directKeys w wc s i j e.endpoint.slot.val K
          (deadlineKeys (rawWait w wc' i).wait) ++ near.map T) K ∧
        rawReply I c' = put (put (rawReply I c) i (withoutCall x .Delivered)) j
          { replyFor I c v.party.thread with receive := none, serving := some th.slot } ∧
        (∃ y, wc'.completion = some ⟨v.party.thread, .Success y, .Six⟩) ∧
        Completed s s' wc'.completion ∧ SourcesKept wc wc' ∧ Frame C C' q q' l l' ∧
        (∀ n, Moved (rawEndpoint I c₀) (rawEndpoint I c') (viewOf I c₀ w wc q)
          (viewOf I c' w wc' q') s s' n) ∧
        AtOnce s s' i j f.entry ⦄ := by
  subst ht
  have hl : s.liveThread (refOf x.thread) = true := hp ▸ hr.1
  have hpk : p.thread.slot.toNat = x.thread.slot.val := by rw [hp]; exact word32_toNat _
  obtain ⟨-, hd, hrun⟩ := hr
  rw [hpk] at hd hrun
  have hvk := hD.apart
  have hwk := ((h.threads.at_ref hl).running (by rw [hrun]; nofun)).2.2.2
  have hcn : (s.replyAt v.party.thread.slot.val).call = .none := Decidable.byContradiction fun hn =>
    nomatch hk.symm.trans ((hW _ (liveThread_reads hv).2.2.1).1.1 hn)
  have hrec : ∀ y, y = REC → y ∈ chargeItems s := by
    rintro y rfl; unfold chargeItems; split <;> simp
  have hm : ∀ K L y, y ∈ directKeys w wc s x.thread.slot.val v.party.thread.slot.val
      e.endpoint.slot.val K L ↔ y = T x.thread.slot.val ∨ y = T v.party.thread.slot.val ∨
        y = E e.endpoint.slot.val ∨ y ∈ K ∨
        y ∈ deadlineKeys (rawWait w wc v.party.thread.slot.val).wait ∨ y ∈ chargeItems s ∨ y ∈ L :=
    fun K L y => by simp only [directKeys, List.mem_append, List.mem_cons, or_assoc]
  obtain ⟨K, hK⟩ : ∃ K, capsKeys (deliverKeysOf s p v.party.thread.slot.val o) = K := ⟨_, rfl⟩
  have hK' : deliverItems s x.thread.slot.val (refOf x.thread) v.party.thread.slot.val rp
      (word64 v.reply, word64 v.transfer) o = K := by
    rw [← hK]; simp only [deliverKeysOf, hpk, hrp, hsl, Option.getD_some]; rw [hp]
  rw [hK] at hR
  -- the delivery
  obtain ⟨⟨r, c₁, C₁, l₁, t₁, b₁, ws₁⟩, x1, y1, y, S, res, B₁, rfl, hres, hdel, h₁, hA₁, gD, -, hM,
    hLR, hP, hSl⟩ := spec_iff.1 (deliver_spec hU h hA hT hl hv hc he hx rfl hy hpl hD (by
      rw [hK']
      exact Room.mono hR (fun z hz => .inr ((hm _ _ z).2 (by
        simp only [List.mem_cons] at hz; clear * - hz; tauto))) (Nat.zero_le _)))
  obtain rfl : t = t₁ := y1.1.symm
  replace gD : Grown t ws ws₁ B B₁
    (T x.thread.slot.val :: T v.party.thread.slot.val :: K) K := by rw [← hK']; exact gD
  obtain ⟨-, f2, -⟩ := deliver_frame hdel
  have hT₁ := hP.sameLive hT rfl (.inl rfl)
  have hN₁ : Times S now.val := times_congr
    (times_lent hN x.thread.slot.val v.party.thread.slot.val) f2 (by rw [hSl])
    fun i => by rw [hSl]; exact ⟨rfl, rfl, rfl⟩
  have hO₁ : DispatchOwnerLive S := fun d hd => live_kept hP (hO d (f2 ▸ hd))
  have hcs := chargeItems_lent f2 hSl
  have hl₁ := live_kept hP hl
  have hrep := deliver_replies (I := I) (x := x) (few_keys h₁.buffered) (hc.mono fun z hz =>
      (gD.keys z).2 ((List.mem_cons.1 hz).elim (fun hz => .inr (hz ▸ List.mem_cons_self)) .inl))
    (by unfold replyFor; rw [hx, put_self (Nat.lt_of_lt_of_le (liveThread_reads hl).2.2.1
      h.threads.le), ite_eq_left rfl]) ((gD.keys _).2 (.inr (by simp)))
    ((gD.keys _).2 (.inr (by simp)))
    (Nat.lt_of_lt_of_le (liveThread_reads hl).2.2.1 h.threads.le)
    (Nat.lt_of_lt_of_le (liveThread_reads hv).2.2.1 h.threads.le) hvk x1
  -- the endpoint and the end of the wait of the receiver
  obtain ⟨ws₂, B₂, x2, g2⟩ := stage_step hU h₁.buffered (.Slot .Endpoint e.endpoint.slot)
    (E e.endpoint.slot.val) rfl (gD.room (M := []) hR
      (fun z hz => .inr (.inl ((hm _ _ z).2 (by
        simp only [List.mem_cons] at hz; clear * - hz; tauto))))
      (fun z hz => .inr (.inl ((hm _ _ z).2 (.inr (.inr (.inl (List.mem_singleton.1 hz)))))))
      (Nat.zero_le _))
  obtain ⟨c₂, x3, b2, b3, b4⟩ := spec_iff.1 (set_endpoint_put g2.buffered
    (h₁.ipcHeld.mono g2.sub) { e with receiver := none }
    (Nat.lt_of_lt_of_le (endpoint_reads hep).2.2.1 h.endpoints.le)
    ((g2.keys _).2 (.inr (List.mem_singleton.2 rfl))))
  have g12 := gD.trans g2.toGrown
  have hpd := ThreadsStand.pending (w := w) (wc := wc) (q := q) h.threads hv rfl rfl (.inr hk)
  obtain ⟨⟨r, wc₁, q₁, t₂, b₂, ws₃⟩, x4, rfl, y4, B₃, near, hn, g3, w1, z1, v1, v2, sk, cp, rr,
    cu⟩ := spec_iff.1 (complete_spec hU hC hE g2.buffered (h₁.waitsHeld.mono g2.sub)
      (h₁.runHeld.mono g2.sub) hpd (live_of hT hv) (.Success y)
      (fun _ => (h₁.ledger.available hU hT₁ hN₁ ⟨rfl, rfl⟩ (live_kept hP hv)).imp fun _ => And.left)
      (g12.room (M := []) hR
        (fun z hz => .inr (.inl ((hm _ _ z).2 (by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
          clear * - hz; tauto))))
        (fun z hz => .inr (.inl ((hm _ _ z).2 (by
          have := hrec z
          simp only [wakes, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false] at hz
          clear * - this hz; tauto))))
        (by simp only [wakes, ↓reduceIte, List.length_nil]; exact Nat.le_add_left ..)))
  obtain rfl : t = t₂ := y4.1.symm
  simp only [wakes, pauseOf, completionOf, ↓reduceIte] at hn g3 v1 v2 cp
  -- the wait and the stop of the caller
  have g123 := g12.trans g3.toGrown
  obtain ⟨⟨r, wc₂, q₂, l₂, t₃, b₃, ws₄⟩, x5, rfl, y5, B₄, g, d, hdk, g4, w2, z2, hgn, v3, v4, sk2,
    cp2, rr2, cu2, hsd, hL, hF⟩ := spec_iff.1 (suspend_spec (s := S) hU hB hS g3.buffered w1 z1
      (by rw [cu]; exact h₁.dispatch) h₁.ledger hT₁ hO₁ hN₁ hl₁ (by rw [f2]; exact hd)
      (ThreadsStand.idle h.threads hl (by rw [v1]; exact (put_ne hvk.symm).symm) hwk hnp hg) .Call
      e.endpoint a none hdl (g123.room (M := near.map T) hR
        (fun z hz => by
          have := hrec z
          simp only [hm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
          clear * - this hz; tauto)
        (fun z hz => .inr (.inl ((hm _ _ z).2 (by
          simp only [List.mem_cons, hcs] at hz; clear * - hz; tauto))))
        (by rw [List.length_map, Nat.add_comm]; exact Nat.add_le_add_left hn _)))
  obtain rfl : t = t₃ := y5.1.symm
  have hq := at_once_eq I c w wc q l C t ws x.thread v e a dl now
  simp only [x1, x2, x3, x4, x5, bind_ok, uncurry_apply_pair] at hq
  -- the specification and the relation after
  have hdt : d.thread = x.thread.slot.val := by rw [← f2, hsd] at hd; exact Option.some.inj hd
  have hdel' : s.deliver x.thread.slot.val p.thread v.party.thread.slot.val
      (((s.waitAt v.party.thread.slot.val).entries.head?.map s.processOf).getD default)
      ((s.replyAt v.party.thread.slot.val).slots.getD (0, 0)) f.badge m o = .ok (S, res) := by
    rw [hp, hrp, hsl]; exact hdel
  obtain ⟨s', hs, hb, i1, i2, i3, i4⟩ := deliverAtOnce_fwd hpk hdel' h₁.ledger.pools hsd hdt
    ⟨(liveThread_reads hl₁).2.2.1, (liveThread_reads hl₁).1 ▸ hl₁⟩ hO₁ (word64 dl) (word64 now)
  obtain ⟨m1, m2, m3, m4, m5⟩ := at_once_stands (V' := viewOf I c₂ w wc₂ q₂)
    (R := rawReply I c₁) h.threads h₁.endpoints h₁.threads hP hM hl hv hvk hpk hd hrun hk hcn hep
    hev hf hgn hdel' hs hb i4 (b2 I)
    (by simp only [viewOf, v3, v4, v1, v2, b3, endpointsOf_kept sk2, endpointsOf_kept sk])
  have g34 := g3.trans g4
  have G := g2.trans g34
  obtain ⟨j1, j2, j3⟩ := h₁.ledger.step (c := (chargedState S d (word64 now)).ledger) h₁.ledgerHeld
    G.toGrown hL hF (by simp [chargeItems, hsd]) ⟨rfl, rfl, _, rfl⟩
  have Gd := gD.trans G.toGrown
  have hA₂ : Caps.StateRepr C₁ t ws₄ B₄ S.caps := G.caps hA₁ fun z hz => by
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | ((((rfl | hz) | rfl) | ⟨_, -, rfl⟩) | ((rfl | hz) | hz))
    · exact True.intro
    · exact True.intro
    · exact plain_deadline _ _ hz
    · simp [Plain]
    · exact True.intro
    · exact True.intro
    · exact plain_deadline _ _ hz
    · exact plain_charge _ _ hz
  subst hK
  refine spec_of_eq hq ⟨rfl, tableKept_wrap (tableKept_comp y1 (tableKept_wrap (tableKept_comp y4
      (tableKept_wrap y5)))), s', B₄, near, hs,
    ⟨G.buffered, (G.result.trans h₁.objects).trans (congrArg (·.objects) i1.symm), b4.mono g34.sub,
      w2, z2, j2, m1, m2, by rw [cu2]; exact ⟨i3, nofun⟩, j1.congr i2 ?_⟩,
    by rw [i1]; exact hA₂, hn, ⟨Gd.buffered, fun z => ?_, ?_⟩, (b3 I).trans hrep, ⟨y, ?_⟩,
    ?_, ⟨sk2.1.trans sk.1, sk2.2.trans sk.2⟩, ⟨hA₁.slots_eq.trans hA.slots_eq.symm,
      (hLR.trans j3).frame ⟨rr2.1.trans rr.1, rr2.2.1.trans rr.2.1, rr2.2.2.trans rr.2.2⟩⟩, m3, m5⟩
  · rw [show s'.table = S.table from congrArg (·.objects) i1]; exact poolsKept_refl _
  · have := hrec z
    rw [Gd.keys]
    simp only [hm, hcs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    clear * - this; tauto
  · simpa only [List.append_nil] using Gd.kept
  · rw [cp2, cp, hpd.form]
  · rw [cp2, cp, hpd.form]
    exact ⟨rfl, (liveThread_reads hv).1, fun j => (m4 j).trans (congrArg (fun r =>
      if j = v.party.thread.slot.val then r else (s.threadAt j).results) hres.symm)⟩

end Krepi.Proofs.Ipc.Refinement.EntryLemmas
