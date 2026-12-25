module

public import Krepi.Proofs.Ipc.Refinement.LedgerPartLemmas
public import Krepi.Proofs.Ipc.Refinement.PartsLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Ipc.Refinement.ChecksLemmas
import Krepi.Proofs.Ipc.Refinement.ConclusionLemmas
import Krepi.Proofs.Ipc.Refinement.EndReadsLemmas
import Krepi.Proofs.Ipc.Refinement.LedgerValuesLemmas
import Krepi.Proofs.Ipc.Refinement.StagedLemmas

/-!
# IPC: the withdrawal from a server and the requeue after it

`ipc.ending.withdraw` on every path (`withdraw_eq`): the walk along the calls with
the errors of the ledger. Where the withdrawal is ready it leaves the ledger of the
specification, with the slots probed staged (`withdraw_spec`). `requeue_spec` is
`scheduler.requeue` of a live thread that runs, is ready or is blocked, against
`requeued`, with the result that `checks.requeued` and `checks.scheduled` take from
it: after a withdrawal and after a loan. `withdraw_requeue` joins the two against
`State.withdrawChain`, with the keys of `requeueKeys` and `requeueNear`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open KrepiGen.Ipc
open Krepi.Spec.Ipc
open Krepi.Spec.BudgetLedger (MAX_LOAN_DEPTH)
open Krepi.Spec.Objects (WriteSet)
open Krepi.Statements Krepi.Statements.Ipc
open Krepi.Statements.Ipc.Objects (refOf tableOf)
open Krepi.Proofs.Ipc.IpcStateLemmas (threadRef_slot)
open Krepi.Proofs.Objects.Refinement (spec_iff spec_of_eq)
open Krepi.Proofs.Ipc.Refinement.ObjectsLemmas (branch_ok branch_err from_residual_err
  refOf_slot_toNat)
open Krepi.Proofs.Ipc.Refinement.RelationLemmas
open Krepi.Proofs.Ipc.Refinement.SpecLemmas

namespace Krepi.Proofs.Ipc.Refinement.EntryLemmas

variable {I : ipc.Ipc} {c : ipc.IpcCopies} {w : waits.Waits} {wc : waits.WaitCopies}
  {q q' : scheduler.RunQueues} {l l' : ledger.Ledger} {t : objects.ObjectTable}
  {ws ws' : objects.WriteSet} {B B' : WriteSet} {s s' : State} {L L' : List Krepi.Spec.Objects.Key}
  {r : objects.ObjectRef} {now : U64}

/-! ## A step on the ledger and the scheduling states -/

/-- A step on the ledger, the dispatch and the links of the run queues. -/
theorem parts_ledger (h : Parts I c w wc q l t ws B s) (hg : Staging t ws ws' B B' L)
    (hf : s'.caps = s.caps ∧ s'.endpoints = s.endpoints ∧ s'.threads = s.threads)
    (hL : LedgerStands l' t s') (hH : LedgerHeld l' B') (hQ : RunHeld q' B')
    (hv : runView q' = runView q) (hd : DispatchStands q'.copies.record.current s') :
    Parts I c w wc q' l' t ws' B' s' := by
  obtain ⟨h1, h2, h3⟩ := hf
  have hp : PoolsKept s.table s'.table := by unfold State.table; rw [h1]; exact poolsKept_refl _
  have hV : viewOf I c w wc q' = viewOf I c w wc q := by unfold viewOf; rw [hv]
  refine ⟨hg.buffered, hg.result.trans (h.objects.trans (by rw [h1])), h.ipcHeld.mono hg.sub,
    h.waitsHeld.mono hg.sub, hQ, hH, h.endpoints.congr hp (by rw [h2]) fun i => ?_, ?_, hd, hL⟩
  · simp only [State.endpointAt, h2]
  · rw [hV]
    exact h.threads.congr hp (by rw [h3]) fun i => by simp only [State.threadAt, h3]

private theorem staging_keys (h : Staging t ws ws' B B' L) (hL : ∀ k, k ∈ L ↔ k ∈ L') :
    Staging t ws ws' B B' L' :=
  ⟨⟨h.buffered, fun k => by rw [h.keys, hL], h.kept⟩, h.result⟩

/-! ## The withdrawal on every path -/

/-- What the loop of `ipc.ending.withdraw` returns with `n` probes left, at the thread `r` and
with `last` the last one withdrawn. -/
def withdrawFor (I : ipc.Ipc) (c : ipc.IpcCopies) (w : waits.Waits) (wc : waits.WaitCopies)
    (t : objects.ObjectTable) : Nat → ledger.Ledger → objects.WriteSet → objects.ObjectRef →
    Option objects.ObjectRef →
    Result (core.result.Result (Option objects.ObjectRef) ipc.IpcError × ledger.Ledger ×
      objects.WriteSet)
  | 0, l, ws, _, last => ok (.Ok last, l, ws)
  | n + 1, l, ws, r, last => do
    let (x, l', ws') ← ledger.withdraw l t ws r
    match x with
    | .Err e => ok (.Err (.Ledger e), l', ws')
    | .Ok .None => ok (.Ok last, l', ws')
    | .Ok .Withdrawn => do
      let o ← ipc.ending.live_of I c w wc r
      match o with
      | some (.Delivered v) => withdrawFor I c w wc t n l' ws' v (some r)
      | _ => ok (.Ok (some r), l', ws')

theorem withdraw_loop_eq (n : Nat) : ∀ (l : ledger.Ledger) (ws : objects.WriteSet)
    (r : objects.ObjectRef) (last : Option objects.ObjectRef) (k : U8), 8 - k.val = n →
    ipc.ending.withdraw_loop I c w wc l t.capacities t.first t.processes t.threads t.endpoints
      t.notifications t.device_grants t.capability_tables t.directory t.counts t.kernel ws r last
      k = withdrawFor I c w wc t n l ws r last := by
  have hM : ledger.MAX_LOAN_DEPTH.val = 8 := LedgerLemmas.max_loan_depth_val
  induction n with
  | zero =>
    intro l ws r last k hk
    have hlt : ¬k < ledger.MAX_LOAN_DEPTH := fun h => by
      have h : k.val < ledger.MAX_LOAN_DEPTH.val := h
      omega
    unfold ipc.ending.withdraw_loop
    rw [loop]
    simp only [ipc.ending.withdraw_loop.body, hlt, ↓reduceIte, bind_ok, withdrawFor]
  | succ n ih =>
    intro l ws r last k hk
    have hlt : k < ledger.MAX_LOAN_DEPTH := show k.val < ledger.MAX_LOAN_DEPTH.val by omega
    obtain ⟨m, hm, hv⟩ := spec_iff.1 (U8.add_spec (x := k) (y := 1#u8) (by scalar_tac))
    have hv : m.val = k.val + 1 := hv
    unfold ipc.ending.withdraw_loop at ih ⊢
    rw [loop]
    conv_lhs =>
      arg 1
      simp only [ipc.ending.withdraw_loop.body, hlt, ↓reduceIte, withdrawn_eq, hm]
    rw [Std.bind_assoc, withdrawFor]
    refine congrArg (Std.bind (ledger.withdraw l t ws r)) (funext ?_)
    rintro ⟨(_ | _) | e, l', ws'⟩
    · simp only [bind_ok, uncurry_apply_pair, branch_ok, ↓reduceIte, Std.bind_assoc]
      refine congrArg (Std.bind (ipc.ending.live_of I c w wc r)) (funext ?_)
      rintro (_ | (_ | v | _)) <;> simp only [bind_ok]
      exact ih l' ws' v (some r) m (by omega)
    · simp only [bind_ok, uncurry_apply_pair, branch_ok, Bool.false_eq_true, ↓reduceIte]
    · simp only [bind_ok, uncurry_apply_pair, branch_err, from_residual_err]

/-- `withdraw`: at most 8 probes, the first of the server. -/
theorem withdraw_eq (r : objects.ObjectRef) : ipc.ending.withdraw I c w wc l t ws r = (do
    let (x, l', ws') ← withdrawFor I c w wc t 8 l ws r none
    ok (x, l', t, fun x => { x with
      capacities := t.capacities, first := t.first, directory := t.directory,
      counts := t.counts, kernel := t.kernel }, ws')) := by
  unfold ipc.ending.withdraw
  rw [withdraw_loop_eq 8 l ws r none 0#u8 rfl]

/-! ## The withdrawal of the specification -/

/-- The walk with `n` probes left, after the slots `L`. -/
private theorem withdrawFor_spec (hU : Usize64) (hT : SameLive t s .thread) (hC : s.CallsWait)
    (n : Nat) : ∀ (L : List Nat) (l : ledger.Ledger) (ws : objects.WriteSet) (B : WriteSet)
    (r : objects.ObjectRef) (last : Option objects.ObjectRef),
    Parts I c w wc q l t ws B (withdrawing s L) → s.liveThread (refOf r) = true →
    ((L ++ probed s r.slot.val n).filter (hasSource s)).Nodup →
    (∀ j ∈ probed s r.slot.val n, (s.replyAt j).call = .delivered →
      isOk (s.table.resolve (s.waitAt j).source .endpoint) = true ∧
        s.liveThread (s.endpointAt (s.waitAt j).source.slot.toNat).bound = true) →
    last.map refOf = (L.filter (hasSource s)).getLast?.map s.threadRef →
    Room B ((probed s r.slot.val n).map T) 0 →
    ∃ o l' ws' B', withdrawFor I c w wc t n l ws r last = ok (.Ok o, l', ws') ∧
      o.map refOf =
        ((L ++ probed s r.slot.val n).filter (hasSource s)).getLast?.map s.threadRef ∧
      Staging t ws ws' B B' ((probed s r.slot.val n).map T) ∧
      Parts I c w wc q l' t ws' B' (withdrawing s (L ++ probed s r.slot.val n)) ∧
      LedgerRest l l' := by
  induction n with
  | zero =>
    intro L l ws B r last h _ _ _ hlast _
    simp only [probed, List.append_nil, List.map_nil]
    exact ⟨last, l, ws, B, rfl, hlast, .refl h.buffered, h, rfl⟩
  | succ n ih =>
    intro L l ws B r last h hl hn hp hlast hR
    have hP : probed s r.slot.val (n + 1) = r.slot.val ::
      if hasSource s r.slot.val && (s.replyAt r.slot.val).call == .delivered then
        probed s (s.serverOf r.slot.val) n else [] := rfl
    have hm : r.slot.val ∈ probed s r.slot.val (n + 1) := List.mem_cons_self
    obtain ⟨l₁, ws₁, B₁, he, hg, h₁, hH₁, hr₁⟩ := h.ledger.withdraw hU h.ledgerHeld h.buffered hT
      hl hn (Room.mono hR (fun k hk => .inr (List.mem_singleton.1 hk ▸
        List.mem_map_of_mem hm)) (Nat.le_refl 0))
    have h₁ := parts_ledger (s' := withdrawing s (L ++ [r.slot.val])) h hg ⟨rfl, rfl, rfl⟩ h₁ hH₁
      (h.runHeld.mono hg.sub) rfl (h.dispatch.congr rfl rfl)
    cases hs : hasSource s r.slot.val with
    | false =>
      have hP : probed s r.slot.val (n + 1) = [r.slot.val] := by rw [hP, hs]; rfl
      rw [hP]
      refine ⟨last, l₁, ws₁, B₁, ?_, ?_, hg, h₁, hr₁⟩
      · simp only [withdrawFor, he, hs, Bool.false_eq_true, ↓reduceIte, bind_ok,
          uncurry_apply_pair]
      · rw [List.filter_append, List.filter_cons_of_neg (by rw [hs]; nofun), List.filter_nil,
          List.append_nil]
        exact hlast
    | true =>
      have hlast : (some r).map refOf =
          ((L ++ [r.slot.val]).filter (hasSource s)).getLast?.map s.threadRef := by
        rw [List.filter_append, List.filter_cons_of_pos hs, List.filter_nil, List.getLast?_concat]
        exact congrArg some (liveThread_reads hl).1
      obtain ⟨o, ho, hd⟩ : ∃ o, ipc.ending.live_of I c w wc r = ok o ∧ LiveAs s r.slot.val o :=
        ⟨_, live_of_eq h.ipcHeld h.waitsHeld.shaped r,
          liveFor_spec (s := withdrawing s L) h.threads h.endpoints hC hl⟩
      cases hc : (s.replyAt r.slot.val).call == .delivered with
      | false =>
        have hP : probed s r.slot.val (n + 1) = [r.slot.val] := by
          rw [hP, hc, Bool.and_false]; rfl
        rw [hP]
        refine ⟨some r, l₁, ws₁, B₁, ?_, hlast, hg, h₁, hr₁⟩
        simp only [withdrawFor, he, hs, ↓reduceIte, bind_ok, uncurry_apply_pair, ho]
        rcases o with _ | (_ | v | _) <;> obtain ⟨hd, -⟩ := hd <;>
          first | rfl | (rw [hd] at hc; cases hc)
      | true =>
        have hc' := beq_iff_eq.1 hc
        obtain ⟨v, rfl, hv⟩ : ∃ v, o = some (.Delivered v) ∧
            refOf v = (s.endpointAt (s.waitAt r.slot.val).source.slot.toNat).bound := by
          rcases o with _ | (_ | v | _) <;> obtain ⟨hd, h'⟩ := hd <;>
            first | exact ⟨v, rfl, h' (hp _ hm hc').1⟩ | cases hd.symm.trans hc'
        have hq : v.slot.val = s.serverOf r.slot.val := by
          unfold State.serverOf; rw [← hv]; exact (refOf_slot_toNat v).symm
        have hP : probed s r.slot.val (n + 1) = r.slot.val :: probed s v.slot.val n := by
          rw [hP, hs, hc, hq]; rfl
        have hv : s.liveThread (refOf v) = true := by rw [hv]; exact (hp _ hm hc').2
        rw [hP] at hn hp hR ⊢
        obtain ⟨o, l₂, ws₂, B₂, he', ho', hg', h₂, hr₂⟩ := ih (L ++ [r.slot.val]) l₁ ws₁ B₁ v
          (some r) h₁ hv (by rw [List.append_assoc]; exact hn)
          (fun j hj => hp j (List.mem_cons_of_mem _ hj)) hlast
          (hg.room (M := []) hR (fun k hk => .inr (.inl (List.mem_singleton.1 hk ▸
            List.mem_cons_self))) (fun k hk => .inr (.inl (List.mem_cons_of_mem _ hk)))
            (Nat.le_refl 0))
        rw [List.append_assoc] at ho' h₂
        exact ⟨o, l₂, ws₂, B₂, by simp only [withdrawFor, he, hs, ↓reduceIte, bind_ok,
          uncurry_apply_pair, ho, he'], ho', hg.trans hg', h₂, hr₁.trans hr₂⟩

/-- `withdraw` from the live thread `r` whose withdrawal is ready, with the servers of the calls
that it meets live: the ledger of `Composed.finish`, the last thread withdrawn, and the slots
probed staged. -/
theorem withdraw_spec (hU : Usize64) (h : Parts I c w wc q l t ws B s)
    (hT : SameLive t s .thread) (hC : s.CallsWait) (hl : s.liveThread (refOf r) = true)
    (hw : WithdrawReady s r.slot.val)
    (hS : ∀ j ∈ probed s r.slot.val 8, (s.replyAt j).call = .delivered →
      s.liveThread (s.endpointAt (s.waitAt j).source.slot.toNat).bound = true)
    (hR : Room B ((probed s r.slot.val 8).map T) 0) :
    ipc.ending.withdraw I c w wc l t ws r ⦃ x l' t' back ws' => TableKept t t' back ∧
      ∃ o B', x = .Ok o ∧ o.map refOf = (lastOf s r.slot.val).map s.threadRef ∧
        Staging t ws ws' B B' ((probed s r.slot.val 8).map T) ∧
        Parts I c w wc q l' t ws' B' { s with ledger := withdrawnLedger s r.slot.val } ∧
        LedgerRest l l' ⦄ := by
  have hc : s.chainOf r.slot.val = ([] ++ probed s r.slot.val 8).filter (hasSource s) := hw.chain
  obtain ⟨o, l', ws', B', he, ho, hg, h₁, hr⟩ := withdrawFor_spec hU hT hC 8 [] l ws B r none h hl
    (hc ▸ hw.nodup) (fun j hj hd => ⟨(hw.probe j hj).2 hd, hS j hj hd⟩) rfl hR
  rw [← hc] at ho
  rw [withdraw_eq, he]
  simp only [bind_ok, uncurry_apply_pair]
  exact spec_of_eq rfl ⟨tableKept_refl t, o, B', rfl, ho, hg, parts_ledger h hg ⟨rfl, rfl, rfl⟩
    (LedgerStands.withdrawn (v := r.slot.val) h₁.ledger hw) h₁.ledgerHeld h₁.runHeld rfl
    (h.dispatch.congr rfl rfl), hr⟩

/-! ## The requeue -/

/-- The keys of a charge read the dispatch and the classes of the records, which a loan and a
withdrawal keep. -/
theorem chargeItems_congr (hd : s'.dispatch = s.dispatch) (hc : ∀ i,
    (s'.ledger.state.recordAt i).cls = (s.ledger.state.recordAt i).cls) :
    chargeItems s' = chargeItems s := by
  unfold chargeItems; rw [hd]; simp only [hc]

/-- What the scheduler holds of a live thread, by its scheduling state in the state. -/
private theorem run_cases (h : Parts I c w wc q l t ws B s) (hl : s.liveThread (refOf r) = true) :
    let x := rawState q r.slot.val
    let u := (s.threadAt r.slot.val).run
    x.thread = r ∧ x.state = .Running ∧ u = .running ∨
      x.thread = r ∧ x.state = .Ready ∧ u = .ready ∨
      (x.thread ≠ r ∨ x.state = .New ∨ x.state = .Blocked ∨ x.state = .Removed) ∧ u = .blocked := by
  have hz : (if refOf (rawState q r.slot.val).thread = refOf r ∧ true = true then
    runOf (rawState q r.slot.val).state else .blocked) = (s.threadAt r.slot.val).run :=
      (h.threads.at_ref hl).run
  dsimp only
  rw [← hz]
  by_cases ht : (rawState q r.slot.val).thread = r
  · rw [ite_eq_left ⟨congrArg refOf ht, rfl⟩]
    cases (rawState q r.slot.val).state <;> simp [ht, runOf]
  · rw [ite_eq_right fun h => ht (refOf_inj.1 h.1)]; exact .inr (.inr ⟨.inl ht, rfl⟩)

/-- The keys of a charge and of the requeue after it are those of the statement. -/
private theorem keys_charge {a b d e k : Krepi.Spec.Objects.Key} :
    k ∈ [b, d, a] ++ [a, e] ↔ k ∈ [e, a, e, a, b, d] := by
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto

/-- The neighbours of thread slot `i` in its queue, each the head or a slot. -/
private theorem keys_near {i : Nat} {b e : Krepi.Spec.Objects.Key} (hb : b = REC ∨ ∃ j, b = T j)
    (he : e = REC ∨ ∃ j, e = T j) : ∃ near : List Nat, near.length ≤ 2 ∧
      ∀ k, k ∈ [T i, b, e, REC] ↔ k ∈ [REC, T i] ++ near.map T := by
  rcases hb with rfl | ⟨m, rfl⟩ <;> rcases he with rfl | ⟨n, rfl⟩
  · exact ⟨[], Nat.zero_le _, fun k => by simp; tauto⟩
  · exact ⟨[n], Nat.le_succ _, fun k => by simp; tauto⟩
  · exact ⟨[m], Nat.le_succ _, fun k => by simp; tauto⟩
  · exact ⟨[m, n], Nat.le_refl _, fun k => by simp; tauto⟩

/-- `scheduler.requeue` of the live thread `r`, which is that of the dispatch when it runs. The
dispatch goes on with the owner of the present context, after a loan or a withdrawal. A thread
that is neither running nor ready stays, which `checks.requeued` accepts. -/
theorem requeue_spec (hU : Usize64) (hA : SchedulerRequeue) (h : Parts I c w wc q l t ws B s)
    (hT : SameLive t s .thread) (hO : DispatchOwnerLive s) (hN : Times s now.val)
    (hl : s.liveThread (refOf r) = true)
    (hc : (s.threadAt r.slot.val).run = .running → s.dispatch.map (·.thread) = some r.slot.val)
    (hR : Room B (REC :: T r.slot.val ::
        if (s.threadAt r.slot.val).run = .running then chargeItems s else [])
      (if (s.threadAt r.slot.val).run = .ready then 2 else 0)) :
    ∃ x q' l' ws' B', ∃ near : List Nat, scheduler.requeue q l t ws r now = ok (x, q', l', ws') ∧
      x = (if (s.threadAt r.slot.val).run = .blocked then .Err .InvalidState else .Ok ()) ∧
      ipc.checks.requeued x = ok (.Ok ()) ∧
      ((s.threadAt r.slot.val).run ≠ .blocked → ipc.checks.scheduled x = ok (.Ok ())) ∧
      near.length ≤ (if (s.threadAt r.slot.val).run = .ready then 2 else 0) ∧
      Staging t ws ws' B B' ((REC :: T r.slot.val ::
        if (s.threadAt r.slot.val).run = .running then chargeItems s else []) ++ near.map T) ∧
      Parts I c w wc q' l' t ws' B' (requeued s r.slot.val (word64 now)) ∧
      runView q' = runView q ∧ RunRest q q' ∧ LedgerRest l l' := by
  have hi : r.slot.val < 256 := Nat.lt_of_lt_of_le (liveThread_reads hl).2.2.1 h.threads.le
  obtain ⟨a, ha, ho⟩ := h.ledger.available hU hT hN ⟨rfl, rfl⟩ hl
  obtain ⟨h1, h2, h3⟩ := hA hU q l t ws r now a h.runHeld.shaped hi ha
  have stays : (s.threadAt r.slot.val).run ≠ .running → requeued s r.slot.val (word64 now) = s :=
    fun hn => by unfold requeued; split <;> first | exact ite_eq_right fun h => hn h.2 | rfl
  rcases run_cases h hl with ⟨ht, hx, hz⟩ | ⟨ht, hx, hz⟩ | ⟨hd, hz⟩ <;>
    simp only [hz, reduceCtorEq, ↓reduceIte, ne_eq, not_true_eq_false, not_false_eq_true,
      forall_const] at hR hc stays ⊢
  · obtain ⟨d, hcur, rfl, hsd⟩ := h.dispatch.current hc (liveThread_reads hl).1
    have hK : chargeItems s = [REC, T d.thread.slot.val, T (refOf d.owner).slot.toNat,
      CLS (s.ledger.state.recordAt (refOf d.owner).slot.toNat).cls] := by
        simp only [chargeItems, hsd]
    rw [hK] at hR ⊢
    obtain ⟨l₁, ws₁, B₁, he, hg, hL, hH, hr⟩ := h.ledger.charge (d := d) hU h.ledgerHeld h.buffered
      hT hN hO (hcur ▸ h.dispatch) hsd hl (.Slot .Thread d.thread.slot)
      (Room.mono hR (fun k hk => .inr (keys_charge.1 (List.mem_append_left _ hk)))
        (Nat.le_refl 0))
    have hR₁ : Room B₁ [T d.thread.slot.val, REC] 0 := hg.room (M := []) hR
      (fun k hk => .inr (.inl (keys_charge.1 (List.mem_append_left _ hk))))
      (fun k hk => .inr (.inl (keys_charge.1 (List.mem_append_right _ hk)))) (Nat.le_refl 0)
    obtain ⟨⟨x, q', l', ws'⟩, hq, rfl, rfl, hrr, hsame, hrec, hS, h4, h5⟩ := spec_iff.1
      (h1 d l₁ ws₁ B₁ ht hx hcur rfl (h.runHeld.mono hg.sub).staged hg.buffered.repr hR₁ he)
    have hg' := staged_of hg.buffered hS hR₁
    have hs' : requeued s d.thread.slot.val (word64 now) =
        { chargedState s ⟨d.thread.slot.val, word64 d.start, refOf d.owner⟩ (word64 now) with
          dispatch := some ⟨d.thread.slot.val, word64 now, s.contextOwner d.thread.slot.val⟩ } := by
      unfold requeued; rw [hsd]; simp only [hz, and_self, ↓reduceIte]
    have hv : runView q' = runView q := funext fun j => Prod.ext (hsame j).1 (hsame j).2
    have hk := staging_keys (hg.trans hg') fun _ => keys_charge
    refine ⟨_, _, _, _, _, [], hq, rfl, rfl, rfl, Nat.le_refl 0, hk, ?_, hv, hrr, hr⟩
    rw [hs']
    refine parts_ledger h hk ⟨rfl, rfl, rfl⟩ (hL.congr rfl (poolsKept_refl _)) (hH.mono hg'.sub)
      ⟨h4, h5⟩ hv ?_
    rw [hrec, ← ho]
    exact ⟨rfl, by rintro _ ⟨⟩; exact h.dispatch.ref d hcur⟩
  · rw [stays]
    obtain ⟨⟨x, q', l', ws'⟩, hq, rfl, rfl, hrr, hsame, hcur, b, e, hb, he, hS, h4, h5⟩ :=
      spec_iff.1 (h2 B ht hx h.runHeld.staged h.buffered.repr
        (Room.mono hR (fun _ hk => .inr ((List.Perm.swap ..).mem_iff.1 hk)) (Nat.le_refl 2)))
    obtain ⟨near, hn, hL⟩ := keys_near (i := r.slot.val) hb he
    have hg := staged_of h.buffered hS (ObjectsLemmas.room_subset (xs := near.map T) hR
      (fun k hk => List.mem_append.1 ((hL k).1 hk)) (by simpa using hn))
    have hv : runView q' = runView q := funext fun j => Prod.ext (hsame j).1 (hsame j).2
    exact ⟨_, _, _, _, _, near, hq, rfl, rfl, rfl, hn, staging_keys hg hL,
      parts_ledger h hg ⟨rfl, rfl, rfl⟩ h.ledger (h.ledgerHeld.mono hg.sub) ⟨h4, h5⟩ hv
        (hcur ▸ h.dispatch), hv, hrr, rfl⟩
  · rw [stays]
    have hR : Room B [T r.slot.val, REC] 0 :=
      Room.mono hR (fun _ hk => .inr ((List.Perm.swap ..).mem_iff.1 hk)) (Nat.le_refl 0)
    obtain ⟨⟨x, q', l', ws'⟩, hq, rfl, rfl, rfl, hS⟩ := spec_iff.1 (h3 B hd h.buffered.repr hR)
    have hg := staged_of h.buffered hS hR
    exact ⟨_, _, _, _, _, [], hq, rfl, rfl, by simp, Nat.le_refl 0,
      staging_keys hg fun _ => (List.Perm.swap ..).mem_iff,
      parts_ledger h hg ⟨rfl, rfl, rfl⟩ h.ledger (h.ledgerHeld.mono hg.sub)
        (h.runHeld.mono hg.sub) rfl h.dispatch, rfl, ⟨rfl, rfl, rfl⟩, rfl⟩

/-! ## The withdrawal with its requeue -/

/-- `withdraw` from the live thread `r` and, when it gives a thread, the requeue of that one:
`State.withdrawChain`. The premises are those of `withdraw_spec` and, for every slot that the
withdrawal probes, that a thread which runs is that of the dispatch. -/
theorem withdraw_requeue (hU : Usize64) (hA : SchedulerRequeue)
    (h : Parts I c w wc q l t ws B s) (hT : SameLive t s .thread) (hC : s.CallsWait)
    (hO : DispatchOwnerLive s) (hN : Times s now.val) (hl : s.liveThread (refOf r) = true)
    (hw : WithdrawReady s r.slot.val)
    (hS : ∀ j ∈ probed s r.slot.val 8, (s.replyAt j).call = .delivered →
      s.liveThread (s.endpointAt (s.waitAt j).source.slot.toNat).bound = true)
    (hc : ∀ j ∈ probed s r.slot.val 8, (s.threadAt j).run = .running →
      s.dispatch.map (·.thread) = some j)
    (hR : Room B ((probed s r.slot.val 8).map T ++ requeueKeys s r.slot.val)
      (requeueNear s r.slot.val)) :
    ∃ o l₁ back ws₁ q' l' ws' B' s', ∃ near : List Nat,
      ipc.ending.withdraw I c w wc l t ws r = ok (.Ok o, l₁, t, back, ws₁) ∧
      TableKept t t back ∧
      (match o with
        | none => q' = q ∧ l' = l₁ ∧ ws' = ws₁
        | some j => ∃ x, scheduler.requeue q l₁ t ws₁ j now = ok (x, q', l', ws') ∧
          ipc.checks.requeued x = ok (.Ok ())) ∧
      s.withdrawChain r.slot.val (word64 now) = .ok s' ∧
      (s'.ledger.state.ledger.P = s.ledger.state.ledger.P ∧
        s'.ledger.state.ledger.E = s.ledger.state.ledger.E) ∧
      near.length ≤ requeueNear s r.slot.val ∧
      Staging t ws ws' B B'
        ((probed s r.slot.val 8).map T ++ requeueKeys s r.slot.val ++ near.map T) ∧
      Parts I c w wc q' l' t ws' B' s' ∧ runView q' = runView q ∧ RunRest q q' ∧
      LedgerRest l l' := by
  have hf := withdrawChain_fwd hw h.ledger.pools hO (word64 now)
  obtain ⟨⟨_, l₁, t', back, ws₁⟩, he, hk, o, B₁, rfl, ho, hg, h₁, hr₁⟩ := spec_iff.1
    (withdraw_spec hU h hT hC hl hw hS
      (Room.mono hR (fun k hk => .inr (List.mem_append_left _ hk)) (Nat.zero_le _)))
  obtain rfl : t = t' := hk.1.symm
  unfold requeueKeys requeueNear at hR ⊢
  cases hj : lastOf s r.slot.val with
  | none =>
    simp only [hj] at hf ho hR ⊢
    obtain rfl := Option.map_eq_none_iff.1 ho
    rw [withdrawnLedger_nil (List.getLast?_eq_none_iff.1 hj)] at h₁
    exact ⟨none, l₁, back, ws₁, q, l₁, ws₁, B₁, s, [], he, hk, ⟨rfl, rfl, rfl⟩, hf, ⟨rfl, rfl⟩,
      Nat.le_refl 0, by simpa only [List.map_nil, List.append_nil] using hg, h₁, rfl,
      ⟨rfl, rfl, rfl⟩, hr₁⟩
  | some j =>
    simp only [hj] at hf ho hR ⊢
    obtain ⟨p, rfl, hp⟩ := Option.map_eq_some_iff.1 ho
    have hm := List.mem_of_getLast? hj
    rw [hw.chain] at hm
    have hm : j ∈ probed s r.slot.val 8 := (List.mem_filter.1 hm).1
    have hlj := (hw.probe j hm).1
    obtain rfl : p.slot.val = j := by rw [← refOf_slot_toNat, hp, threadRef_slot hlj.1]
    have hK : chargeItems { s with ledger := withdrawnLedger s r.slot.val } = chargeItems s :=
      chargeItems_congr rfl fun i => by
        simp only [withdrawnLedger, (withdrawnAt_reads _ _).2.2.2]; split <;> rfl
    have hL : (withdrawnLedger s r.slot.val).state.ledger = s.ledger.state.ledger :=
      (withdrawnAt_reads _ _).1
    have hq := requeued_clock { s with ledger := withdrawnLedger s r.slot.val } p.slot.val
      (word64 now)
    simp only [hL] at hq
    obtain ⟨x, q', l', ws', B', near, hr, -, hx, -, hn, hg', h₂, hv, hrr, hr₂⟩ :=
      requeue_spec (s := { s with ledger := withdrawnLedger s r.slot.val }) hU hA h₁ hT hO
        (times_withdrawn hN _)
        (by rw [hp]; exact hlj.2) (hc _ hm) (by
          rw [hK]
          exact hg.room (M := []) hR (fun k hk => .inr (.inl (List.mem_append_left _ hk)))
            (fun k hk => .inr (.inl (List.mem_append_right _ hk))) (Nat.le_of_eq (Nat.zero_add _)))
    rw [hK] at hg'
    refine ⟨some p, l₁, back, ws₁, q', l', ws', B', _, near, he, hk, ⟨x, hr, hx⟩, hf, hq, hn,
      ?_, h₂, hv, hrr, hr₁.trans hr₂⟩
    rw [List.append_assoc]
    exact hg.trans hg'

end Krepi.Proofs.Ipc.Refinement.EntryLemmas
