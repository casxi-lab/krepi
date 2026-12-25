module

public import Krepi.Proofs.Ipc.Refinement.EndReadsLemmas
public import Krepi.Proofs.Ipc.Refinement.EndStepsLemmas
public import Krepi.Proofs.Ipc.Refinement.LoanSpecLemmas
public import Krepi.Proofs.Ipc.Refinement.PathSpecLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Ipc.IpcLedgerLemmas
import Krepi.Proofs.Ipc.Refinement.ConclusionLemmas
import Krepi.Proofs.Ipc.Refinement.WithdrawLemmas
import Krepi.Proofs.Objects.PropertiesLemmas

/-!
# IPC: the end of a delivered call, and the end of any wait

`delivered_spec` is `ipc.ending.delivered` against `State.withdrawChain` and then `endTailU`, for
any live server whose withdrawal is ready, as `running_ready` gives it for one that runs.
`ending_settle_spec` is `ipc.ending.settle` against `endLive`, for the wait that was found of a live
thread: `endLive` succeeds, and with room for its keys the code leaves `Ended`.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Ipc
open Krepi.Spec.Ipc
open Krepi.Spec.Objects (WriteSet)
open Krepi.Statements Krepi.Statements.Ipc
open Krepi.Statements.Ipc.Objects (refOf tableOf)
open Krepi.Statements.Ipc.Caps (entryRefOf)
open Krepi.Proofs.Ipc.EndQueuedLemmas (replyAt_modifyReply)
open Krepi.Proofs.Ipc.IpcStateLemmas (liveThread_of_table threadAt_modifyThread threadRef_of_table)
open Krepi.Proofs.Objects.Refinement (spec_iff spec_of_eq word64_toNat)
open Krepi.Proofs.Ipc.Refinement.ObjectsLemmas (branch_ok branch_err from_residual_err
  refOf_slot_toNat)
open Krepi.Proofs.Ipc.Refinement.RelationLemmas
open Krepi.Proofs.Ipc.Refinement.SpecLemmas

namespace Krepi.Proofs.Ipc.Refinement.EntryLemmas

variable {I : ipc.Ipc} {c : ipc.IpcCopies} {w : waits.Waits} {wc : waits.WaitCopies}
  {q : scheduler.RunQueues} {l : ledger.Ledger} {t : objects.ObjectTable}
  {ws : objects.WriteSet} {B : WriteSet} {s s' : State} {a v r th : objects.ObjectRef} {now : U64}

/-! ## The end of a delivered call -/

/-- `set_reply` of the record `x`, which the code made of the one that it reads for the live
thread `r` as `f` makes the one of the state: it keeps the receiver and queues no call. -/
theorem reply_write {K : List Krepi.Spec.Objects.Key} (hF : Few K) (hi : IpcHeld c K)
    (hV : ThreadsStand (viewOf I c w wc q) s) (hP : PartiesStand (rawReply I c) s)
    (hl : s.liveThread (refOf r) = true) (hk : T r.slot.val ∈ K)
    {f : ReplyRecord → ReplyRecord} (hs : s' = s.modifyReply r.slot.val f) {x : ipc.Reply}
    (hx : x.thread = r ∧ x.receive = (replyFor I c r).receive)
    (hr : replyVal x = clear (f (s.replyAt r.slot.val)))
    (hq : (f (s.replyAt r.slot.val)).call = .queued → (s.replyAt r.slot.val).call = .queued)
    (hf : (f (s.replyAt r.slot.val)).slots = (s.replyAt r.slot.val).slots) :
    ∃ c', ipc.copies.set_reply c x = ok c' ∧ IpcHeld c' K ∧
      (∀ I, rawEndpoint I c' = rawEndpoint I c) ∧
      (∀ j, rawReply I c' j = rawReply I c j ∨ j = r.slot.val ∧ (rawReply I c' j).thread = r) ∧
      ThreadsStand (viewOf I c' w wc q) s' ∧ PartiesStand (rawReply I c') s' ∧
      s'.replyAt r.slot.val = f (s.replyAt r.slot.val) ∧
      ∀ j, (s'.threadAt j).wait = (s.threadAt j).wait ∧ (s'.threadAt j).run = (s.threadAt j).run ∧
        (s'.threadAt j).results = (s.threadAt j).results := by
  obtain ⟨rfl, hx⟩ := hx
  subst hs
  obtain ⟨ho, -, hcap, -⟩ := liveThread_reads hl
  have h256 := Nat.lt_of_lt_of_le hcap hV.le
  obtain ⟨c', e, r1, r2, i'⟩ := spec_iff.1 (set_reply_put hF hi x h256 hk)
  obtain ⟨T1, P1⟩ := reply_stands hV hl hr hq
  have hp := hP x.thread.slot.val
  rw [← ho] at hp
  have hp : PartyRepr (refOf x.thread) (replyFor I c x.thread) (s.threadAt x.thread.slot.val) := by
    unfold replyFor; split
    · exact hp
    · exact fun v _ hv => by cases hv
  refine ⟨c', e, i', r2, fun j => ?_, ?_, ?_, ?_, fun j => ?_⟩
  · rw [r1 I]
    by_cases hj : j = x.thread.slot.val
    · subst hj; rw [put_self h256]; exact .inr ⟨rfl, rfl⟩
    · rw [put_ne hj]; exact .inl rfl
  · unfold viewOf; rw [r1 I]; exact T1
  · rw [r1 I]; exact P1 _ hP (hp.setReply hx hf)
  · rw [replyAt_modifyReply, ite_eq_left ⟨rfl, by rw [hV.len]; exact hcap⟩]
  · unfold State.modifyReply
    rw [threadAt_modifyThread]
    split
    · next h => rw [h.1]; exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩

/-- What the steps on the ledger read, from the relation. -/
theorem loanFacts_of_parts (h : Parts I c w wc q l t ws B s) (hM : s.ledger.LoansMatch)
    (hF : s.LoansFollowCalls) : LoanFacts s := by
  refine ⟨⟨h.threads.len, h.endpoints.len, h.ledger.loans, h.ledger.repr.length_eq.trans ?_,
    (ledger_reads h.ledger.pools).2.2⟩, h.ledger.pools, hM, hF⟩
  show (tableOf t).capacity .thread = s.caps.objects.capacity .thread
  rw [← h.objects]
  simp only [Krepi.Spec.Objects.ObjectTable.capacity,
    (Krepi.Proofs.Objects.props_result_caps B (tableOf t)).1]

/-- A thread that runs has no call: its withdrawal is ready, looks for a loan at that thread alone
and makes no thread ready. -/
theorem running_ready (h : Parts I c w wc q l t ws B s) (hM : s.ledger.LoansMatch)
    (hF : s.LoansFollowCalls) (hW : s.CallsWait) (hl : s.liveThread (refOf r) = true)
    (hr : (s.threadAt r.slot.val).run = .running) :
    WithdrawReady s r.slot.val ∧ (s.replyAt r.slot.val).call = .none ∧
      probed s r.slot.val 8 = [r.slot.val] ∧ requeueNear s r.slot.val = 0 := by
  have hn : (s.replyAt r.slot.val).call = .none := Decidable.byContradiction fun hn => by
    cases ((hW _ (liveThread_reads hl).2.2.1).1.1 hn).symm.trans
      ((h.threads.at_ref hl).running (by rw [hr]; nofun)).2.2.2
  have hp : ∀ n, probed s r.slot.val (n + 1) = [r.slot.val] := fun n => by rw [probed, hn]; simp
  have hw : WithdrawReady s r.slot.val := withdrawReady (loanFacts_of_parts h hM hF)
    (by rw [← refOf_slot_toNat]; exact (liveAt_of_ref hl).1) hW fun h => by cases hn.symm.trans h
  refine ⟨hw, hn, hp 7, ?_⟩
  unfold requeueNear lastOf
  rw [hw.chain, show probed s _ Krepi.Spec.BudgetLedger.MAX_LOAN_DEPTH = _ from hp 7]
  cases hs : hasSource s r.slot.val <;> simp [hs, hr]

/-- The end of a delivered call after the withdrawal and the requeue: the two keys, the two reply
records and the end of the wait, with its error. `t₁` and `b₁` are the table and the borrow of the
withdrawal from the table `t`. -/
def deliveredTail (I : ipc.Ipc) (c : ipc.IpcCopies) (w : waits.Waits) (wc : waits.WaitCopies)
    (q : scheduler.RunQueues) (l : ledger.Ledger) (t t₁ : objects.ObjectTable)
    (b₁ : objects.ObjectTable → objects.ObjectTable) (ws : objects.WriteSet)
    (a v : objects.ObjectRef) (o : waits.Outcome) (now : U64) :
    Result (core.result.Result Unit ipc.IpcError × ipc.IpcCopies × waits.WaitCopies ×
      scheduler.RunQueues × ledger.Ledger × objects.ObjectTable ×
      (objects.ObjectTable → objects.ObjectTable) × objects.WriteSet) := do
  let (_, ws₁) ← objects.write_set.WriteSet.stage ws t₁ (.Slot .Thread a.slot)
  let (_, ws₂) ← objects.write_set.WriteSet.stage ws₁ t₁ (.Slot .Thread v.slot)
  let n ← (replyFor I c a).generation + 1#u64
  let c₁ ← ipc.copies.set_reply c { withoutCall (replyFor I c a) .None with generation := n }
  let x ← ipc.copies.reply_of I c₁ v
  let c₂ ← ipc.copies.set_reply c₁ { x with serving := none }
  let (r, wc', q', t', b, ws') ← ipc.waiting.complete w wc q l t₁ ws₂ a o now
  ok (r, c₂, wc', q', l, t', reborrow t fun x => b₁ (reborrow t₁ b x), ws')

/-- `delivered` on every path: the withdrawal, the requeue of the last source, each with its error,
and `deliveredTail`. -/
theorem delivered_eq (h : ShapedPlaces c.reply_places) (a v : objects.ObjectRef)
    (o : waits.Outcome) (now : U64) :
    ipc.ending.delivered I c w wc q l t ws a v o now = (do
      let (r, l₁, t₁, b₁, ws₁) ← ipc.ending.withdraw I c w wc l t ws v
      match r with
      | .Err y => ok (.Err y, c, wc, q, l₁, t₁, reborrow t b₁, ws₁)
      | .Ok none => deliveredTail I c w wc q l₁ t t₁ b₁ ws₁ a v o now
      | .Ok (some j) =>
        let (y, q₁, l₂, ws₂) ← scheduler.requeue q l₁ t₁ ws₁ j now
        let z ← ipc.checks.requeued y
        match z with
        | .Err y => ok (.Err y, c, wc, q₁, l₂, t₁,
            reborrow t fun x => b₁ (reborrow t₁ id x), ws₂)
        | .Ok _ => deliveredTail I c w wc q₁ l₂ t t₁ b₁ ws₂ a v o now) := by
  unfold ipc.ending.delivered deliveredTail
  simp only [reply_of_eq h, thread_key_eq, without_call_eq, bind_ok]
  congr 1; funext ⟨r, l₁, t₁, b₁, ws₁⟩
  rcases r with (_ | j) | y
  · simp only [uncurry_apply_pair, branch_ok, bind_ok]; rfl
  · simp only [uncurry_apply_pair, branch_ok, bind_ok]
    congr 1; funext ⟨y, q₁, l₂, ws₂⟩
    simp only [uncurry_apply_pair]
    congr 1; funext z
    cases z <;> simp only [branch_ok, branch_err, from_residual_err, bind_ok] <;> rfl
  · simp only [uncurry_apply_pair, branch_err, from_residual_err, bind_ok]; rfl

/-- `delivered` for the live caller `a` of a delivered call and the live server `v`, whose
withdrawal is ready and leads to `s₁`; `hS` and `hr` are for the slots that it probes. It leaves
the state after `endTailU`. -/
theorem delivered_spec (hU : Usize64) (hC : WaitsComplete) (hE : SchedulerEnqueue)
    (hA : SchedulerRequeue) (h : Parts I c w wc q l t ws B s) (hP : PartiesStand (rawReply I c) s)
    (hT : SameLive t s .thread) (hN : Times s now.val) (hW : s.CallsWait)
    (hO : DispatchOwnerLive s) (ha : s.liveThread (refOf a) = true)
    (hd : (s.replyAt a.slot.val).call = .delivered) (hv : s.liveThread (refOf v) = true)
    (hw : WithdrawReady s v.slot.val) {s₁ : State}
    (hs₁ : s.withdrawChain v.slot.val (word64 now) = .ok s₁)
    (hS : ∀ j ∈ probed s v.slot.val 8, (s.replyAt j).call = .delivered →
      s.liveThread (s.endpointAt (s.waitAt j).source.slot.toNat).bound = true)
    (hr : ∀ j ∈ probed s v.slot.val 8, (s.threadAt j).run = .running →
      s.dispatch.map (·.thread) = some j) (o : waits.Outcome)
    (hR : Room B (deliveredKeys w wc s a.slot.val v.slot.val (wakes o))
      (requeueNear s v.slot.val + if wakes o then 1 else 0)) :
    ipc.ending.delivered I c w wc q l t ws a v o now ⦃ r c' wc' q' l' t' back ws' =>
      r = .Ok () ∧ TableKept t t' back ∧ EndStep I c c' w wc wc' q q' l l' t ws ws' B s
        (endTailU s₁ a.slot.val v.slot.val (resultsOf o) ((pauseOf o).map entryRefOf) (wakes o))
        a.slot.val o (deliveredKeys w wc s a.slot.val v.slot.val (wakes o),
          requeueNear s v.slot.val + if wakes o then 1 else 0) ⦄ := by
  have hL : ∀ k, k ∈ deliveredKeys w wc s a.slot.val v.slot.val (wakes o) ↔
      k ∈ (probed s v.slot.val 8).map T ++ requeueKeys s v.slot.val ++
        [T a.slot.val, T v.slot.val] ∨ k ∈ T a.slot.val ::
          deadlineKeys (rawWait w wc a.slot.val).wait ++ if wakes o then [REC] else [] :=
    fun k => by
      simp only [deliveredKeys, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      exact iff_of_eq (by ac_rfl)
  obtain ⟨last, l₁, b₁, ws₁, q₁, l₂, ws₂, B₂, s₀, near, e1, hk, e2, hs₀, hPE, hn, g₁, h₁, hz, hq,
      hl₁⟩ := withdraw_requeue hU hA h hT hW hO hN hv hw hS hr (Room.mono hR (fun k hk =>
    .inr ((hL k).2 (.inl (List.mem_append_left _ hk)))) (Nat.le_add_right _ _))
  obtain rfl : s₁ = s₀ := Except.ok.inj (hs₁.symm.trans hs₀)
  obtain ⟨f1, -, f3, -⟩ := IpcLedgerLemmas.withdrawChain_frame hs₁
  have ht : s₁.table = s.table := congrArg (·.objects) f1
  have hat : ∀ j, s₁.threadAt j = s.threadAt j := fun j => by simp only [State.threadAt, f3]
  have hcap := (liveThread_reads ha).2.2.1
  -- the two slots
  generalize (probed s v.slot.val 8).map T ++ requeueKeys s v.slot.val = L at hL g₁
  have room : ∀ {ws' B' L'}, Staging t ws ws' B B' L' →
      (∀ x ∈ L', x ∈ L ++ [T a.slot.val, T v.slot.val] ∨ x ∈ near.map T) →
      ∀ k ∈ [T a.slot.val, T v.slot.val], Room B' [k] 0 := fun g hx k hk =>
    g.room (M := near.map T) hR
      (fun x h => (hx x h).elim (fun h => .inr (.inl ((hL x).2 (.inl h)))) fun h => .inr (.inr h))
      (fun x h => .inr (.inl ((hL x).2 (.inl (List.mem_append_right _
        (by rw [List.mem_singleton.1 h]; exact hk))))))
      (by rw [List.length_map]; exact Nat.le_trans hn (Nat.le_add_right _ _))
  obtain ⟨ws₃, B₃, e3, g₃⟩ := stage_step hU g₁.buffered (.Slot .Thread a.slot) (T a.slot.val) rfl
    (room g₁ (fun x hx => by simp only [List.mem_append] at hx ⊢; tauto) _ (by simp))
  obtain ⟨ws₄, B₄, e4, g₄⟩ := stage_step hU g₃.buffered (.Slot .Thread v.slot) (T v.slot.val) rfl
    (room (g₁.trans g₃) (fun x hx => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto) _
      (by simp))
  have g₂ := g₃.trans g₄
  have g := g₁.trans g₂
  have hg : Staging t ws ws₄ B B₄ (L ++ [T a.slot.val, T v.slot.val] ++ near.map T) :=
    ⟨⟨g.buffered, fun k => (g.keys k).trans (by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      exact iff_of_eq (by ac_rfl)), g.kept⟩, g.result⟩
  -- the reply record of the caller
  have ha₁ : s₁.liveThread (refOf a) = true := by rw [liveThread_of_table ht]; exact ha
  have hd₁ : (s₁.replyAt a.slot.val).call = .delivered := by rw [State.replyAt, hat]; exact hd
  have hx : (replyFor I c a).thread = a ∧ replyVal (replyFor I c a) =
    clear (s₁.replyAt a.slot.val) := (h₁.threads.at_ref ha₁).replyFor
  have hgen : word64 (replyFor I c a).generation = (s₁.replyAt a.slot.val).generation :=
    (replyVal_iff.1 hx.2).1
  have hlt : (replyFor I c a).generation.val < 2 ^ 64 - 1 := by
    rw [← word64_toNat, hgen, State.replyAt, hat]
    exact (hW _ hcap).2 (by rw [hd]; nofun)
  obtain ⟨n, e5, hn'⟩ := spec_iff.1 (U64.add_spec (x := (replyFor I c a).generation) (y := 1#u64)
    (by scalar_tac))
  obtain ⟨s₂, hs₂⟩ : ∃ s₂, s₂ = s₁.modifyReply a.slot.val fun x =>
    { x with generation := x.generation + 1, call := .none } := ⟨_, rfl⟩
  obtain ⟨c₁, e6, i₁, r₁, m₁, T₁, P₁, a₂, u₁⟩ := reply_write (few_keys g₂.buffered)
    (h₁.ipcHeld.mono g₂.sub) h₁.threads
    (fun j => by rw [threadRef_of_table ht, hat]; exact hP j) ha₁
    ((g₂.keys (T a.slot.val)).2 (.inr (by simp))) hs₂
    (x := { withoutCall (replyFor I c a) .None with generation := n }) ⟨hx.1, rfl⟩ (by
      show { replyVal (replyFor I c a) with
        generation := word64 n, call := .none, badge := 0, words := ⟨0, 0⟩, transfer := none } = _
      rw [hx.2, word64_succ hn', hgen]
      simp only [clear, hd₁, reduceCtorEq, ↓reduceIte]) nofun rfl
  -- the reply record of the server
  have k₂ : s₂.table = s.table := by subst hs₂; exact ht
  have hv₂ : s₂.liveThread (refOf v) = true := by rw [liveThread_of_table k₂]; exact hv
  have hy : (replyFor I c₁ v).thread = v ∧ replyVal (replyFor I c₁ v) =
    clear (s₂.replyAt v.slot.val) := (T₁.at_ref hv₂).replyFor
  obtain ⟨s₃, hs₃⟩ : ∃ s₃, s₃ = s₂.modifyReply v.slot.val fun x => { x with serving := none } :=
    ⟨_, rfl⟩
  obtain ⟨c₂, e7, i₂, r₂, m₂, T₂, P₂, -, u₂⟩ := reply_write (few_keys g₂.buffered) i₁ T₁ P₁ hv₂
    ((g₂.keys (T v.slot.val)).2 (.inr (by simp))) hs₃
    (x := { replyFor I c₁ v with serving := none }) ⟨hy.1, rfl⟩ (by
      show { replyVal (replyFor I c₁ v) with serving := none } = _
      rw [hy.2]
      by_cases hc : (s₂.replyAt v.slot.val).call = .queued <;>
        simp only [clear, hc, ↓reduceIte]) id rfl
  have hc₃ : (s₃.replyAt a.slot.val).call = .none := by
    rw [hs₃, replyAt_modifyReply]
    split <;> first
      | exact congrArg (·.call) a₂ | (rename_i h; rw [← h.1]; exact congrArg (·.call) a₂)
  obtain ⟨j1, j2, j3, j4⟩ : s₃.caps = s₁.caps ∧ s₃.ledger = s₁.ledger ∧ s₃.dispatch = s₁.dispatch ∧
    s₃.endpoints = s₁.endpoints := by subst hs₃ hs₂; exact ⟨rfl, rfl, rfl, rfl⟩
  have hF : rawEndpoint I c₂ = rawEndpoint I c := (r₂ I).trans (r₁ I)
  have h₃ : Parts I c₂ w wc q₁ l₂ t ws₄ B₄ s₃ := parts_step h₁ g₂ j1 j2 i₂
    (h₁.waitsHeld.mono g₂.sub) (h₁.runHeld.mono g₂.sub)
    (h₁.dispatch.congr j3 (threadRef_of_table (congrArg (·.objects) j1)))
    (by rw [hF]; subst hs₃ hs₂; exact ⟨h₁.endpoints.le, h₁.endpoints.len, h₁.endpoints.slot⟩) T₂
  have own : ∀ {r}, s.liveThread (refOf r) = true → ∀ {j x}, j = r.slot.val ∧ x = r → Own s j x :=
    fun h _ _ hj => by obtain ⟨rfl, rfl⟩ := hj; exact ⟨(liveThread_reads h).1, h⟩
  have hm : ∀ j, Moved (rawEndpoint I c) (rawEndpoint I c₂) (viewOf I c w wc q)
      (viewOf I c₂ w wc q₁) s s₃ j := fun j => by
    refine ⟨.inl (by rw [hF]), ?_, .inl rfl, fun _ => rfl, fun _ => congrFun hz j⟩
    show rawReply I c₂ j = rawReply I c j ∨ Own s j (rawReply I c₂ j).thread
    rcases m₂ j with h | h
    · rw [h]; exact (m₁ j).imp_right (own ha)
    · exact .inr (own hv h)
  obtain ⟨⟨r', wc', q', t', b₂, ws'⟩, e8, rfl, hk', hend⟩ := spec_iff.1 (complete_ends (now := now)
    (th := a) (keys := (deliveredKeys w wc s a.slot.val v.slot.val (wakes o),
      requeueNear s v.slot.val + if wakes o then 1 else 0)) hU hC hE hg h₃ P₂ hT hN
    (by rw [j2]; exact hPE) ha (.inl ((hW _ hcap).1.1 (by rw [hd]; nofun)))
    (by rw [hc₃]; nofun) (j1.trans f1)
    (fun j => by simp only [State.waitAt, u₂ j, u₁ j, hat, and_self]) hm ⟨rfl, rfl⟩
    (hl₁.frame hq) o hL (Nat.add_le_add_right hn _) hR)
  refine spec_of_eq (a := (.Ok (), c₂, wc', q', l₂, t', reborrow t fun x => b₁ (reborrow t b₂ x),
    ws')) ?_ ⟨rfl, tableKept_wrap (tableKept_comp hk (tableKept_wrap hk')), by
      subst hs₃ hs₂; exact hend⟩
  rcases last with _ | j
  · obtain ⟨rfl, rfl, rfl⟩ := e2
    simp only [ipc.ending.delivered, e1, bind_ok, uncurry_apply_pair, branch_ok, thread_key_eq,
      e3, e4, reply_of_eq h.ipcHeld.replies, e5, without_call_eq, e6, reply_of_eq i₁.replies, e7,
      e8]
    rfl
  · obtain ⟨x, e2, e2'⟩ := e2
    simp only [ipc.ending.delivered, e1, bind_ok, uncurry_apply_pair, branch_ok, e2, e2',
      thread_key_eq, e3, e4, reply_of_eq h.ipcHeld.replies, e5, without_call_eq, e6,
      reply_of_eq i₁.replies, e7, e8]
    rfl

/-! ## The end of any wait -/

/-- What `settle`, `reply_deleted` and `drain_step` have beside the relation, all of it for the
end of a delivered call. -/
structure Settling (t : objects.ObjectTable) (s : State) (now : Nat) : Prop where
  same : SameLive t s .thread
  owner : DispatchOwnerLive s
  running : RunningIsCurrent s
  times : Times s now
  calls : s.CallsWait
  serving : s.ServingMatches
  follow : s.LoansFollowCalls
  loans : s.ledger.LoansMatch
  sources : SourcesCurrent s
  servers : ServersLive s

/-- `settle` of `ending` on every path: nothing without a wait, else the end of that wait with its
error. -/
theorem ending_settle_eq (th : objects.ObjectRef) (live : Option ipc.ending.Live)
    (o : waits.Outcome) (now : U64) :
    ipc.ending.settle I c w wc q l t ws th live o now = match live with
      | none => ok (.Ok .None, c, wc, q, l, t, reborrow t id, ws)
      | some (.Queued e) => (do
        let (r, c', wc', q', t', b, ws') ← ipc.ending.queued I c w wc q l t ws th.slot e o now
        ok (mapResult (fun _ => .Settled) id r, c', wc', q', l, t', reborrow t b, ws'))
      | some (.Delivered v) => (do
        let (r, c', wc', q', l', t', b, ws') ← ipc.ending.delivered I c w wc q l t ws th v o now
        ok (mapResult (fun _ => .Settled) id r, c', wc', q', l', t', reborrow t b, ws'))
      | some (.Receive e) => (do
        let (r, c', wc', q', t', b, ws') ← ipc.ending.received I c w wc q l t ws th e o now
        ok (mapResult (fun _ => .Settled) id r, c', wc', q', l, t', reborrow t b, ws')) := by
  unfold ipc.ending.settle
  rcases live with _ | (e | v | e)
  · rfl
  all_goals
    dsimp only
    congr 1; funext x
    obtain ⟨r, x⟩ := x
    cases r <;> simp only [uncurry_apply_pair, branch_ok, branch_err, from_residual_err,
      bind_ok] <;> rfl

/-- `settle` of `ending` for the live thread `th` and the wait `live` that was found of it, which
is that of the receiver of its endpoint when it is a receive. The end of the specification
succeeds; the room is a premise after it, as in the statements. -/
theorem ending_settle_spec (hU : Usize64) (hC : WaitsComplete) (hE : SchedulerEnqueue)
    (hA : SchedulerRequeue) (h : Parts I c w wc q l t ws B s) (hP : PartiesStand (rawReply I c) s)
    (hX : Settling t s now.val) (hl : s.liveThread (refOf th) = true) {live : ipc.ending.Live}
    (hL : LiveAs s th.slot.val (some live)) (hv : (s.waitAt th.slot.val).kind = .receive →
      (s.endpointAt (s.waitAt th.slot.val).source.slot.toNat).receiver = some th.slot.val)
    (o : waits.Outcome) :
    ∃ s', endLive s th.slot.val (resultsOf o) ((pauseOf o).map entryRefOf) (wakes o)
        (word64 now) = .ok s' ∧
      (Room B (endKeys w wc s th.slot.val (wakes o)).1 (endKeys w wc s th.slot.val (wakes o)).2 →
        ∃ c' wc' q' l' t' back ws', ipc.ending.settle I c w wc q l t ws th (some live) o now =
            ok (.Ok .Settled, c', wc', q', l', t', back, ws') ∧ TableKept t t' back ∧
          Ended I c c' w wc wc' q q' l l' t ws ws' s s' th.slot.val
            (endKeys w wc s th.slot.val (wakes o)) ∧
          wc'.completion.isSome = (resultsOf o).isSome) := by
  have hcap := (liveThread_reads hl).2.2.1
  have hk := (hX.calls _ hcap).1.1
  have here := hX.sources _ hcap
  rcases live with e | v | e
  · obtain ⟨hc, hj, he⟩ := hL
    have he := he (here (.inl (hk (by rw [hc]; nofun))))
    simp only [endLive, hc]
    refine ⟨_, rfl, fun hR => ?_⟩
    obtain ⟨⟨_, c', wc', q', t', b, ws'⟩, e1, rfl, hb, hs⟩ := spec_iff.1 (queued_spec (now := now)
      (i := th.slot) hU hC hE h hP hX.same hX.times hX.calls hc he.1 he.2 hj o hR)
    exact ⟨c', wc', q', l, t', reborrow t b, ws', by
      simp only [ipc.ending.settle, e1, bind_ok, uncurry_apply_pair, branch_ok]; rfl,
      tableKept_wrap hb, hs.ended h.buffered⟩
  · obtain ⟨hc, hb⟩ := hL
    have hb := hb (here (.inl (hk (by rw [hc]; nofun))))
    have hvl : s.liveThread (refOf v) = true := by rw [hb]; exact hX.servers _ hcap hc
    have hvs : s.serverOf th.slot.val = v.slot.val := by rw [State.serverOf, ← hb, refOf_slot_toNat]
    have hw : WithdrawReady s v.slot.val := withdrawReady
      (loanFacts_of_parts h hX.loans hX.follow) (by
        rw [← refOf_slot_toNat]; exact (liveAt_of_ref hvl).1)
      hX.calls fun _ => ⟨hX.serving, hX.servers, hX.sources⟩
    obtain ⟨s₁, hs₁⟩ : ∃ s₁, s.withdrawChain v.slot.val (word64 now) = .ok s₁ :=
      ⟨_, withdrawChain_fwd hw h.ledger.pools hX.owner _⟩
    simp only [endLive, hc]
    refine ⟨_, endDelivered_fwd (by rw [hvs]; exact hs₁) ((hX.serving _ hcap).2 hc) _ _ _,
      fun hR => ?_⟩
    simp only [endKeys, hc, hvs] at hR ⊢
    obtain ⟨⟨_, c', wc', q', l', t', b, ws'⟩, e1, rfl, hb, hs⟩ := spec_iff.1 (delivered_spec
      (a := th) hU hC hE hA h hP hX.same hX.times hX.calls hX.owner hl hc hvl hw hs₁
      (fun j hj => hX.servers j (hw.probe j hj).1.1) (fun j hj => hX.running j (hw.probe j hj).1.1)
      o hR)
    exact ⟨c', wc', q', l', t', reborrow t b, ws', by
      simp only [ipc.ending.settle, e1, bind_ok, uncurry_apply_pair, branch_ok]; rfl,
      tableKept_wrap hb, hs.ended h.buffered⟩
  · obtain ⟨hc, hr, hj, he⟩ := hL
    have he := he (here (.inr hr))
    simp only [endLive, hc]
    refine ⟨_, rfl, fun hR => ?_⟩
    obtain ⟨⟨_, c', wc', q', t', b, ws'⟩, e1, rfl, hb, hs⟩ := spec_iff.1 (received_spec
      (now := now) hU hC hE h hP hX.same hX.times hl hc hr he.1 he.2 hj
      (by rw [← hj]; exact hv hr) o hR)
    exact ⟨c', wc', q', l, t', reborrow t b, ws', by
      simp only [ipc.ending.settle, e1, bind_ok, uncurry_apply_pair, branch_ok]; rfl,
      tableKept_wrap hb, hs.ended h.buffered⟩

end Krepi.Proofs.Ipc.Refinement.EntryLemmas
