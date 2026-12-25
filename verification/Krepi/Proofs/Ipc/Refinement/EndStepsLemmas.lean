module

public import Krepi.Proofs.Ipc.Refinement.CapsPartLemmas
public import Krepi.Proofs.Ipc.Refinement.LedgerPartLemmas
public import Krepi.Proofs.Ipc.Refinement.PartsLemmas
public import Krepi.Proofs.Ipc.Refinement.QueueStepLemmas
public import Krepi.Proofs.Ipc.Refinement.WaitStepLemmas
public import Krepi.Statements.Ipc.Ends
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Ipc.EndReceiveLemmas
import Krepi.Proofs.Ipc.Refinement.ConclusionLemmas
import Krepi.Proofs.Ipc.Refinement.QueueSpecLemmas

/-!
# IPC: the end of a queued call and of a receive

`queued_spec` and `received_spec` are `ipc.ending.queued` and `ipc.ending.received`
against `State.endQueued` and `State.endReceive`. Both leave an `EndStep`, which
holds the relation for the state after, what stays, the completion and the keys;
`EndStep.ended` is `Ended` of the statements. `complete_ends` is the last step of
every end of a wait, after any writes that keep the kinds, the runs and the results.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Ipc
open Krepi.Spec.Ipc (State ReplyRecord isOk)
open Krepi.Spec.Objects (Key WriteSet)
open Krepi.Statements Krepi.Statements.Ipc
open Krepi.Statements.Ipc.Objects (refOf tableOf)
open Krepi.Statements.Ipc.Caps (entryRefOf)
open Krepi.Proofs.Ipc.EndQueuedLemmas (wakeTail wakeTail_frame wakeTail_threadAt endQueued_eq
  replyAt_modifyReply unlink_frame)
open Krepi.Proofs.Ipc.IpcStateLemmas (threadAt_modifyThread threadRef_of_table threadRef_slot)
open Krepi.Proofs.Objects.Refinement (spec_iff spec_of_eq word32_toNat)
open Krepi.Proofs.Ipc.Refinement.RelationLemmas

namespace Krepi.Proofs.Ipc.Refinement.EntryLemmas

variable {I : ipc.Ipc} {c c' c₀ : ipc.IpcCopies} {w : waits.Waits} {wc wc' wc₀ : waits.WaitCopies}
  {q q' q₀ : scheduler.RunQueues} {l l' l₀ : ledger.Ledger} {t : objects.ObjectTable}
  {ws ws' ws₀ : objects.WriteSet} {B B' B₀ : WriteSet} {L : List Key} {s s' s₀ : State}
  {V : View} {th : objects.ObjectRef} {e : ipc.Endpoint} {x : ipc.Reply} {now : U64} {i : Nat}
  {o : waits.Outcome} {keys : List Key × Nat}

/-! ## What the end of a wait leaves -/

/-- What the end of the wait of thread slot `i` with the outcome `o` leaves, from the
state `s` to `s'`: `Ended` of the statements with the relation in its parts, the keys
`keys.1` staged with those of at most `keys.2` thread slots, and the completion. -/
structure EndStep (I : ipc.Ipc) (c c' : ipc.IpcCopies) (w : waits.Waits) (wc wc' : waits.WaitCopies)
    (q q' : scheduler.RunQueues) (l l' : ledger.Ledger) (t : objects.ObjectTable)
    (ws ws' : objects.WriteSet) (B : WriteSet) (s s' : State) (i : Nat) (o : waits.Outcome)
    (keys : List Key × Nat) : Prop where
  parts : ∃ (B' : WriteSet) (near : List Nat), Parts I c' w wc' q' l' t ws' B' s' ∧
    Staging t ws ws' B B' (keys.1 ++ near.map T) ∧ near.length ≤ keys.2
  party : PartiesStand (rawReply I c') s'
  moved : ∀ j, Moved (rawEndpoint I c) (rawEndpoint I c') (viewOf I c w wc q)
    (viewOf I c' w wc' q') s s' j
  completion : ∃ (th : objects.ObjectRef) (y : waits.Wait), refOf th = s.threadRef i ∧
    th.slot.val = i ∧ y.form = .Six ∧ wc'.completion = completionOf th y o
  completed : Completed s s' wc'.completion
  sources : SourcesKept wc wc'
  frame : Frame' q q' l l'

theorem EndStep.ended (h : EndStep I c c' w wc wc' q q' l l' t ws ws' B s s' i o keys)
    (hb : Buffered t ws B) : Ended I c c' w wc wc' q q' l l' t ws ws' s s' i keys ∧
      wc'.completion.isSome = (resultsOf o).isSome := by
  obtain ⟨B', near, hP, hg, hn⟩ := h.parts
  obtain ⟨th, y, -, hi, -, hd⟩ := h.completion
  obtain ⟨hr, hz⟩ := moved_iff.1 h.moved
  refine ⟨⟨⟨B', stateRepr_parts.2 ⟨hP, h.party⟩⟩, h.completed, fun d hc => ?_, h.frame, hz, hr,
    h.sources, hg.kept, hg.stages hb near hn fun k => by
      simp only [List.mem_append, List.mem_map, @eq_comm _ k]⟩, ?_⟩
  · rw [hd] at hc
    cases o <;> simp only [completionOf, Option.some.injEq, reduceCtorEq] at hc <;>
      (subst hc; exact hi)
  · rw [hd]
    cases o with
    | Refused e => cases e <;> rfl
    | _ => rfl

/-- The keys of an end are not those of an entry of a capability table. -/
theorem plain_end (w : waits.Waits) (wc : waits.WaitCopies) (s : State) (i : Nat) (b : Bool)
    (near : List Nat) : ∀ k ∈ (endKeys w wc s i b).1 ++ near.map T, Plain k := by
  have hb : ∀ k ∈ if b then [REC] else [], Plain k := by cases b <;> simp [Plain]
  have hT : ∀ xs : List Nat, ∀ k ∈ xs.map T, Plain k := fun xs => by simp [Plain]
  have hd := plain_deadline (rawWait w wc i).wait
  refine List.forall_mem_append.2 ⟨?_, hT near⟩
  unfold endKeys
  dsimp only
  split
  · simp only [List.forall_mem_append, List.forall_mem_cons]
    exact ⟨⟨True.intro, True.intro, hT _⟩, hd, hb⟩
  · exact plain_delivered w wc s i _ b
  · simp only [List.forall_mem_append, List.forall_mem_cons]
    exact ⟨True.intro, True.intro, hd, hb⟩

/-! ## The steps before the end -/

private theorem pools_of_caps (h : s'.caps = s.caps) : PoolsKept s.table s'.table := by
  rw [State.table, State.table, h]; exact poolsKept_refl _

/-- A step that writes no ledger. -/
theorem parts_step (h : Parts I c w wc q l t ws B s) (hs : Staging t ws ws' B B' L)
    (hc : s'.caps = s.caps) (hl : s'.ledger = s.ledger) (hi : IpcHeld c' B'.keys)
    (hw : WaitsHeld wc' B') (hr : RunHeld q' B') (hd : DispatchStands q'.copies.record.current s')
    (hE : EndpointsStand (rawEndpoint I c') s') (hT : ThreadsStand (viewOf I c' w wc' q') s') :
    Parts I c' w wc' q' l t ws' B' s' :=
  ⟨hs.buffered, by rw [hs.result, h.objects, hc], hi, hw, hr, h.ledgerHeld.mono hs.sub, hE, hT, hd,
    h.ledger.congr hl (pools_of_caps hc)⟩

/-- The write of the reply record of a live thread, which queues no call. -/
theorem reply_stands {r : ReplyRecord} (h : ThreadsStand V s)
    (hl : s.liveThread (refOf x.thread) = true) (hr : replyVal x = clear r)
    (hq : r.call = .queued → (s.replyAt x.thread.slot.val).call = .queued) :
    let s' := s.modifyReply x.thread.slot.val fun _ => r
    ThreadsStand { V with reply := put V.reply x.thread.slot.val x } s' ∧
      ∀ R, PartiesStand R s →
        PartyRepr (refOf x.thread) x { s.threadAt x.thread.slot.val with reply := r } →
        PartiesStand (put R x.thread.slot.val x) s' := by
  obtain ⟨h1, h2, -⟩ := liveThread_reads hl
  have ht := h.thread x.thread.slot.val fun _ => (h.slot _).setReply h2 h1 hr hq
  rw [put_eta, put_eta] at ht
  exact ⟨ht, fun R hR hp => hR.thread h _ fun _ => by rw [← h1]; exact hp⟩

/-- Of a thread slot it changes the reply record alone. -/
private theorem modifyReply_at (s : State) (i : Nat) (f : ReplyRecord → ReplyRecord) (j : Nat) :
    ∃ r, (s.modifyReply i f).threadAt j = { s.threadAt j with reply := r } := by
  unfold State.modifyReply
  rw [threadAt_modifyThread]
  split
  · next h => exact ⟨f (s.threadAt i).reply, by rw [h.1]⟩
  · exact ⟨_, rfl⟩

private theorem put_or {α : Type} {f : Nat → α} {i j : Nat} {a : α} (P : α → Prop)
    (h : j = i → P a) : put f i a j = f j ∨ P (put f i a j) := by
  by_cases hj : j = i ∧ i < 256
  · exact .inr (by rw [show put f i a j = a from ite_eq_left hj]; exact h hj.1)
  · exact .inl (ite_eq_right hj)

/-! ## The last step -/

/-- `complete` as the last step of the end of the wait of the live thread `th`. The end
began at the code and the state `₀`, wrote the records of `hm` and staged the keys `L`
and `near`; `keys` has the rest of the keys. -/
theorem complete_ends (hU : Usize64) (hC : WaitsComplete) (hE : SchedulerEnqueue)
    {near : List Nat} (hs : Staging t ws₀ ws B₀ B (L ++ near.map T))
    (h : Parts I c w wc q l t ws B s) (hP : PartiesStand (rawReply I c) s)
    (hT : SameLive t s₀ .thread) (hN : Times s₀ now.val)
    (hPE : s.ledger.state.ledger.P = s₀.ledger.state.ledger.P ∧
      s.ledger.state.ledger.E = s₀.ledger.state.ledger.E) (hl : s₀.liveThread (refOf th) = true)
    (hk : (s₀.waitAt th.slot.val).kind = .call ∨ (s₀.waitAt th.slot.val).kind = .receive)
    (hc : (s.replyAt th.slot.val).call ≠ .queued) (hcs : s.caps = s₀.caps)
    (hv : ∀ j, (s.waitAt j).kind = (s₀.waitAt j).kind ∧ (s.threadAt j).run = (s₀.threadAt j).run ∧
      (s.threadAt j).results = (s₀.threadAt j).results)
    (hm : ∀ j, Moved (rawEndpoint I c₀) (rawEndpoint I c) (viewOf I c₀ w wc₀ q₀)
      (viewOf I c w wc q) s₀ s j)
    (hq : SourcesKept wc₀ wc) (hf : Frame' q₀ q l₀ l) (o : waits.Outcome)
    (hL : ∀ k, k ∈ keys.1 ↔ k ∈ L ∨ k ∈ T th.slot.val ::
      deadlineKeys (rawWait w wc th.slot.val).wait ++ if wakes o then [REC] else [])
    (hn : near.length + (if wakes o then 1 else 0) ≤ keys.2) (hR : Room B₀ keys.1 keys.2) :
    ipc.waiting.complete w wc q l t ws th o now ⦃ r wc' q' t' back ws' =>
      r = .Ok () ∧ TableKept t t' back ∧ EndStep I c₀ c w wc₀ wc' q₀ q' l₀ l t ws₀ ws' B₀ s₀
        (wakeTail s th.slot.val (resultsOf o) ((pauseOf o).map entryRefOf) (wakes o)) th.slot.val
        o keys ⦄ := by
  have ht : s.table = s₀.table := congrArg (·.objects) hcs
  have hT' : SameLive t s .thread := fun r => by rw [ht]; exact hT r
  have hl' : s.liveThread (refOf th) = true := by rw [State.liveThread, ht]; exact hl
  obtain ⟨ho, -, hi, -⟩ := liveThread_reads hl
  rw [← (hv th.slot.val).1] at hk
  have hk' : (s.waitAt th.slot.val).kind ≠ .none := fun hn => by
    rcases hk with hk | hk <;> cases hn.symm.trans hk
  have hp := ThreadsStand.pending (w := w) (wc := wc) (q := q) h.threads hl' rfl rfl hk
  obtain ⟨⟨r, wc', q', t', back, ws'⟩, he, rfl, hb, B', near', hn', hs', hw', hr', hwv, hz, hq',
      hcp, hrr, hcur⟩ := spec_iff.1 (complete_spec (now := now) hU hC hE h.buffered h.waitsHeld
    h.runHeld hp (live_of hT' hl') o
    (fun _ => (h.ledger.available hU hT' hN hPE hl').imp fun _ => And.left)
    (hs.room (M := near.map T) hR
      (fun k hk => (List.mem_append.1 hk).elim (fun hk => .inr (.inl ((hL k).2 (.inl hk))))
        fun hk => .inr (.inr hk))
      (fun k hk => .inr (.inl ((hL k).2 (.inr hk)))) (by rwa [List.length_map])))
  obtain ⟨S1, S2, S3⟩ := complete_stands h.threads hl' hk' hc (pauseOf o) (wakes o) (resultsOf o)
  obtain ⟨w1, w2, -, w4, -⟩ :=
    wakeTail_frame s th.slot.val (resultsOf o) ((pauseOf o).map entryRefOf) (wakes o)
  have hat := wakeTail_threadAt (s := s) (c := th.slot.val) (by rw [h.threads.len, ht]; exact hi)
    (resultsOf o) ((pauseOf o).map entryRefOf) (wakes o)
  refine spec_of_eq he ⟨rfl, hb, ?_⟩
  generalize wakeTail s th.slot.val (resultsOf o) ((pauseOf o).map entryRefOf) (wakes o) = s'
    at S1 S2 S3 w1 w2 w4 hat ⊢
  have hV : viewOf I c w wc' q' = { viewOf I c w wc q with
      wait := put (waitView w wc) th.slot.val
        (endedWait (waitView w wc th.slot.val) (pauseOf o))
      run := put (runView q) th.slot.val (th, if wakes o then .Ready else .Blocked) } := by
    simp only [viewOf, hwv, hz, endpointsOf_kept hq']
  have hres : ∀ j, (s'.threadAt j).results = if j = th.slot.val then
      (resultsOf o).orElse fun _ => (s₀.threadAt j).results else (s₀.threadAt j).results :=
    fun j => by
      rw [hat, ← (hv j).2.2]; by_cases hj : j = th.slot.val <;> simp only [hj, ↓reduceIte]
  refine
    { parts := ⟨B', near ++ near', parts_step h hs' w1 w2 (h.ipcHeld.mono hs'.sub) hw' hr'
        (by rw [hcur]; exact S3 _ h.dispatch)
        (h.endpoints.congr (pools_of_caps w1) (congrArg List.length w4) fun j => by
          rw [State.endpointAt, w4]; rfl) (by rw [hV]; exact S1),
        ⟨⟨hs'.buffered, fun k => ?_, (hs.trans hs').kept⟩, (hs.trans hs').result⟩, ?_⟩
      party := S2 _ hP
      moved := fun j => ?_
      completion := ⟨th, _, ho, rfl, hp.form, hcp⟩
      completed := ?_
      sources := ⟨hq'.1.trans hq.1, hq'.2.trans hq.2⟩
      frame := ⟨hrr.1.trans hf.1, hrr.2.1.trans hf.2.1, hrr.2.2.trans hf.2.2.1, hf.2.2.2⟩ }
  · rw [(hs.trans hs').keys]
    simp only [List.map_append, List.mem_append, hL]
    tauto
  · rw [List.length_append]; exact Nat.le_trans (Nat.add_le_add_left hn' _) hn
  · by_cases hj : j = th.slot.val
    · subst hj
      have h1 : ((viewOf I c w wc' q').wait th.slot.val).wait.thread = th := by
        rw [hV]
        exact (congrArg (fun y : waits.WaitRecord => y.wait.thread) (put_self hp.lt)).trans hp.own
      refine ⟨(hm _).endpoint, (hm _).reply, .inr (by rw [h1]; exact ⟨ho, hl⟩),
        fun hn => absurd ?_ hk', fun hr => Eq.trans ?_ ((hm _).run (hv _).2.1)⟩
      · rw [(hv _).1, ← hn, State.waitAt, hat]; simp only [↓reduceIte]
      · rw [hV]
        refine (put_self hp.lt).trans (Eq.trans ?_ hp.run.symm)
        cases hb : wakes o
        · rfl
        · rw [hat, ← (hv _).2.1] at hr
          simp only [hb, ↓reduceIte] at hr
          exact absurd ((h.threads.at_ref hl').running (by rw [← hr]; nofun)).2.2.2 hk'
    · have h1 : (viewOf I c w wc' q').wait j = (viewOf I c w wc q).wait j := by
        rw [hV]; exact put_ne hj
      have h2 : (viewOf I c w wc' q').run j = (viewOf I c w wc q).run j := by
        rw [hV]; exact put_ne hj
      exact ⟨(hm j).endpoint, (hm j).reply, by rw [h1]; exact (hm j).wait,
        fun _ => by rw [h1]; exact (hm j).kind (hv j).1, fun _ => h2.trans ((hm j).run (hv j).2.1)⟩
  · rw [hcp]
    cases o with
    | Cancelled => exact fun j => (hres j).trans (ite_self _)
    | Refused e => cases e <;> exact ⟨hp.form, ho, hres⟩
    | _ => exact ⟨hp.form, ho, hres⟩

/-- `set_reply` of the record `x` of the thread whose wait ends, then `complete`. The step
before them, on the queue or on the receiver of the endpoint `e`, led from `s` to `s'`. -/
theorem reply_ends (hU : Usize64) (hC : WaitsComplete) (hE : SchedulerEnqueue)
    (h : Parts I c w wc q l t ws B s) (hP : PartiesStand (rawReply I c) s)
    (hT : SameLive t s .thread) (hN : Times s now.val)
    (hl : s.liveThread (refOf x.thread) = true)
    (hk : (s.waitAt x.thread.slot.val).kind = .call ∨ (s.waitAt x.thread.slot.val).kind = .receive)
    (hr : isOk (s.table.resolve (refOf e.endpoint) .endpoint) = true)
    {f : Nat → waits.WaitRecord}
    (hs : QueueStep t w ws ws' B B' c c' wc wc' L e.endpoint.slot.val e f)
    (hf : ∀ j, (f j).wait = (rawWait w wc j).wait) (hi : T x.thread.slot.val ∈ L)
    (hc : s'.caps = s.caps ∧ s'.ledger = s.ledger ∧ s'.dispatch = s.dispatch)
    (hv : ∀ j, ∃ p n, s'.threadAt j =
      { s.threadAt j with wait := { s.waitAt j with prev := p, next := n } })
    (hF : EndpointsStand (put (rawEndpoint I c) e.endpoint.slot.val e) s')
    (hV : ThreadsStand (viewOf I c' w wc' q) s') {r : ReplyRecord} (hx : replyVal x = clear r)
    (hq : r.call ≠ .queued)
    (hp : PartyRepr (refOf x.thread) x { s'.threadAt x.thread.slot.val with reply := r })
    (o : waits.Outcome) (hR : Room B keys.1 keys.2)
    (hL : (∀ k, k ∈ keys.1 ↔ k ∈ L ∨ k ∈ T x.thread.slot.val ::
        deadlineKeys (rawWait w wc x.thread.slot.val).wait ++ if wakes o then [REC] else []) ∧
      keys.2 = if wakes o then 1 else 0) :
    ∃ c₂ wc₂ q₂ t₂ back ws₂, ipc.copies.set_reply c' x = ok c₂ ∧
      ipc.waiting.complete w wc' q l t ws' x.thread o now = ok (.Ok (), wc₂, q₂, t₂, back, ws₂) ∧
      TableKept t t₂ back ∧ EndStep I c c₂ w wc wc₂ q q₂ l l t ws ws₂ B s
        (wakeTail (s'.modifyReply x.thread.slot.val fun _ => r) x.thread.slot.val (resultsOf o)
          ((pauseOf o).map entryRefOf) (wakes o)) x.thread.slot.val o keys := by
  obtain ⟨u1, u2, u3⟩ := hc
  obtain ⟨ho, -, hcap, -⟩ := liveThread_reads hl
  have ht : s'.table = s.table := congrArg (·.objects) u1
  obtain ⟨c₂, f1, r1, r2, i2⟩ := spec_iff.1 (set_reply_put (few_keys hs.staging.buffered) hs.ipc x
    (Nat.lt_of_lt_of_le hcap h.threads.le) ((hs.staging.keys _).2 (.inr hi)))
  have ha : (s'.modifyReply x.thread.slot.val fun _ => r).replyAt x.thread.slot.val = r :=
    (replyAt_modifyReply ..).trans (ite_eq_left ⟨rfl, by rw [hV.len, ht]; exact hcap⟩)
  have hF' : rawEndpoint I c₂ = put (rawEndpoint I c) e.endpoint.slot.val e :=
    (r2 I).trans (hs.endpoint I)
  have hX : rawReply I c₂ = put (rawReply I c) x.thread.slot.val x := by
    rw [← hs.reply I]; exact r1 I
  obtain ⟨T2, P2⟩ := reply_stands hV (by rw [State.liveThread, ht]; exact hl) hx
    fun h => absurd h hq
  have hm : ∀ j, Moved (rawEndpoint I c) (rawEndpoint I c₂) (viewOf I c w wc q)
      (viewOf I c₂ w wc' q) s (s'.modifyReply x.thread.slot.val fun _ => r) j := fun j => by
    have hw : (waitView w wc' j).wait = (waitView w wc j).wait := by
      simp only [waitView, bare, hs.wait, hf]
    refine ⟨?_, ?_, .inl hw, fun _ => congrArg (·.kind) hw, fun _ => rfl⟩
    · rw [hF']
      exact put_or (fun a : ipc.Endpoint =>
        Current s .endpoint j (refOf a.endpoint) (endpointRef s j)) fun hj => by
          subst hj; exact ⟨(endpoint_reads hr).1, (endpoint_reads hr).2.1⟩
    · show rawReply I c₂ j = rawReply I c j ∨ Own s j (rawReply I c₂ j).thread
      rw [hX]
      exact put_or (fun a : ipc.Reply => Own s j a.thread) fun hj => by subst hj; exact ⟨ho, hl⟩
  obtain ⟨⟨r₂, wc₂, q₂, t₂, back, ws₂⟩, f2, rfl, hb, hend⟩ := spec_iff.1 (complete_ends (now := now)
    (near := []) hU hC hE (by rw [List.map_nil, List.append_nil]; exact hs.staging)
    (parts_step (s' := s'.modifyReply x.thread.slot.val fun _ => r) h hs.staging u1 u2 i2 hs.waits
      (h.runHeld.mono hs.staging.sub) (h.dispatch.congr u3 (threadRef_of_table ht))
      (by rw [hF']; exact ⟨hF.le, hF.len, hF.slot⟩) (by unfold viewOf; rw [r1 I]; exact T2))
    (by rw [hX]; exact P2 _ (hP.links (pools_of_caps u1) hv) hp) hT hN
    (show _ = _ ∧ _ = _ from u2 ▸ ⟨rfl, rfl⟩) hl hk
    (by rw [ha]; exact hq) u1
    (fun j => by
      obtain ⟨_, h1⟩ := modifyReply_at s' x.thread.slot.val (fun _ => r) j
      obtain ⟨_, _, h2⟩ := hv j
      simp only [State.waitAt, h1, h2, and_self])
    hm ⟨hs.same.1, hs.same.2.1⟩ ((LedgerRest.refl l).frame ⟨rfl, rfl, rfl⟩) o
    (fun k => by rw [hs.wait, hf]; exact hL.1 k)
    (by rw [hL.2]; exact Nat.le_of_eq (Nat.zero_add _)) hR)
  exact ⟨c₂, wc₂, q₂, t₂, back, ws₂, f1, f2, hb, hend⟩

/-! ## The two ends -/

/-- `queued` on every path: the call out of its queue, its reply record without the call, and what
`complete` gives, with its error. -/
theorem queued_eq (h : ShapedPlaces c.reply_places) (i : U32) (e : ipc.Endpoint)
    (o : waits.Outcome) (now : U64) :
    ipc.ending.queued I c w wc q l t ws i e o now = (do
      let (c₁, wc₁, ws₁) ← ipc.waiting.unlink c w wc t ws e i
      let c₂ ← ipc.copies.set_reply c₁ (withoutCall (rawReply I c i.val) .None)
      let (r, wc₂, q', t', b, ws₂) ← ipc.waiting.complete w wc₁ q l t ws₁
        (rawReply I c i.val).thread o now
      ok (r, c₂, wc₂, q', t', reborrow t b, ws₂)) := by
  simp only [ipc.ending.queued, reply_at_eq h, without_call_eq, bind_ok]
  rfl

/-- `queued` for the queued call of thread slot `i`, with the endpoint `e` of its wait. -/
theorem queued_spec (hU : Usize64) (hC : WaitsComplete) (hE : SchedulerEnqueue)
    (h : Parts I c w wc q l t ws B s) (hP : PartiesStand (rawReply I c) s)
    (hT : SameLive t s .thread) (hN : Times s now.val) (hW : s.CallsWait) {i : U32}
    (hc : (s.replyAt i.val).call = .queued)
    (hr : isOk (s.table.resolve (refOf e.endpoint) .endpoint) = true)
    (he : endpointVal e = s.endpointAt e.endpoint.slot.val)
    (hj : (s.waitAt i.val).source.slot.toNat = e.endpoint.slot.val) (o : waits.Outcome)
    (hR : Room B (endKeys w wc s i.val (wakes o)).1 (endKeys w wc s i.val (wakes o)).2) :
    ipc.ending.queued I c w wc q l t ws i e o now ⦃ r c' wc' q' t' back ws' =>
      r = .Ok () ∧ TableKept t t' back ∧ EndStep I c c' w wc wc' q q' l l t ws ws' B s
        (s.endQueued i.val (resultsOf o) ((pauseOf o).map entryRefOf) (wakes o)) i.val o
        (endKeys w wc s i.val (wakes o)) ⦄ := by
  obtain ⟨-, -, hes, hnum⟩ := endpoint_reads hr
  obtain ⟨hlv, hx, hxv⟩ := (h.threads.slot i.val).calling fun hn => by cases hc.symm.trans hn
  have hcap : i.val < s.threadCapacity := slot_lt hlv
  have hl := liveThread_threadRef hnum hlv
  have hk := (hW _ hcap).1.1 (by rw [hc]; nofun)
  generalize hx₀ : (viewOf I c w wc q).reply i.val = x at hx hxv
  obtain rfl : x.thread.slot = i := UScalar.eq_of_val_eq (by
    rw [← word32_toNat x.thread.slot]
    exact (congrArg (·.slot.toNat) hx).trans (threadRef_slot hcap))
  replace hx₀ : rawReply I c x.thread.slot.val = x := hx₀
  replace hxv := hxv.trans (ite_eq_left hc)
  rw [← hx] at hl
  have hQ := queuedWait_of_callsWait hW h.threads.len
  obtain ⟨k, hlk⟩ : ∃ k, (rawWait w wc x.thread.slot.val).queue = k := ⟨_, rfl⟩
  obtain ⟨p1, p2⟩ : k.prev.map (·.val) = (s.waitAt x.thread.slot.val).prev ∧
      k.next.map (·.val) = (s.waitAt x.thread.slot.val).next := by
    rw [← hlk]; exact queued_links h.threads hQ hc
  have hL : (∀ y, y ∈ (endKeys w wc s x.thread.slot.val (wakes o)).1 ↔
      y ∈ linkKeys x.thread.slot.val e.endpoint.slot.val [k.prev, k.next] ∨
        y ∈ T x.thread.slot.val :: deadlineKeys (rawWait w wc x.thread.slot.val).wait ++
          if wakes o then [REC] else []) ∧
      (endKeys w wc s x.thread.slot.val (wakes o)).2 = if wakes o then 1 else 0 := by
    simp only [endKeys, hc, hj, ← p1, ← p2, mem_unlinkKeys, List.mem_append, List.mem_cons,
      and_true]
    exact fun y => by tauto
  obtain ⟨⟨c₁, wc₁, ws₁⟩, f1, B₁, hs⟩ := spec_iff.1 (unlink_spec hU h.buffered h.ipcHeld
    h.waitsHeld e x.thread.slot (Nat.lt_of_lt_of_le hes h.endpoints.le) hlk
    (Room.mono hR (fun y hy => .inr ((hL.1 y).2 (.inl hy))) (Nat.zero_le _)))
  obtain ⟨E1, T1, -, P1⟩ := unlink_stands h.endpoints h.threads hQ hc hr he hlk
  obtain ⟨u1, u2, u3, -, -, u6⟩ := unlink_frame s e.endpoint.slot.val x.thread.slot.val
  have hat := SpecLemmas.unlinkQueue_threadAt s e.endpoint.slot.val x.thread.slot.val
  rw [endQueued_eq, hj]
  generalize s.unlinkQueue e.endpoint.slot.val x.thread.slot.val = s₁ at *
  obtain ⟨c₂, wc', q', t', back, ws', f2, f3, hb, hend⟩ := reply_ends (now := now)
    (e := withoutLinks e k) (x := withoutCall x .None) (r := { s₁.replyAt x.thread.slot.val with
      call := .none, badge := 0, words := ⟨0, 0⟩, transfer := none })
    hU hC hE h hP hT hN hl (.inl hk) hr hs (relinked_wait _ _ _ _ _ _ _) (.head _) ⟨u1, u2, u3⟩
    (fun j => ⟨_, _, hat j⟩) E1 (by rw [hs.view]; exact T1)
    (by rw [replyVal_withoutCall, hxv, State.replyAt, (u6 _).1]; rfl) nofun
    (by
      have hp := P1 _ hP x.thread.slot.val
      rw [hx₀, threadRef_of_table (congrArg (·.objects) u1), ← hx] at hp
      exact hp.setReply rfl rfl) o hR hL
  replace f3 : ipc.waiting.complete w wc₁ q l t ws₁ x.thread o now = _ := f3
  refine spec_of_eq (a := (.Ok (), c₂, wc', q', t', reborrow t back, ws')) ?_
    ⟨rfl, tableKept_wrap hb, hend⟩
  simp only [ipc.ending.queued, reply_at_eq h.ipcHeld.replies, hx₀, f1, without_call_eq, f2, f3,
    bind_ok, uncurry_apply_pair]
  rfl

/-- `received` on every path: the two keys staged, whether the buffer takes them or not, the two
records written, and what `complete` gives, with its error. -/
theorem received_eq (th : objects.ObjectRef) (e : ipc.Endpoint) (o : waits.Outcome) (now : U64) :
    ipc.ending.received I c w wc q l t ws th e o now = (do
      let (_, ws₁) ← objects.write_set.WriteSet.stage ws t (.Slot .Thread th.slot)
      let (_, ws₂) ← objects.write_set.WriteSet.stage ws₁ t (.Slot .Endpoint e.endpoint.slot)
      let c₁ ← ipc.copies.set_endpoint c { e with receiver := none }
      let x ← ipc.copies.reply_of I c₁ th
      let c₂ ← ipc.copies.set_reply c₁ { x with receive := none }
      let (r, wc', q', t', b, ws') ← ipc.waiting.complete w wc q l t ws₂ th o now
      ok (r, c₂, wc', q', t', reborrow t b, ws')) := by
  simp only [ipc.ending.received, thread_key_eq, endpoint_key_eq, bind_ok]
  rfl

/-- `received` for the thread `th`, the receiver of the endpoint `e` of its wait. -/
theorem received_spec (hU : Usize64) (hC : WaitsComplete) (hE : SchedulerEnqueue)
    (h : Parts I c w wc q l t ws B s) (hP : PartiesStand (rawReply I c) s)
    (hT : SameLive t s .thread) (hN : Times s now.val)
    (hl : s.liveThread (refOf th) = true) (hc : (s.replyAt th.slot.val).call = .none)
    (hk : (s.waitAt th.slot.val).kind = .receive)
    (hr : isOk (s.table.resolve (refOf e.endpoint) .endpoint) = true)
    (he : endpointVal e = s.endpointAt e.endpoint.slot.val)
    (hj : (s.waitAt th.slot.val).source.slot.toNat = e.endpoint.slot.val)
    (hv : (s.endpointAt e.endpoint.slot.val).receiver = some th.slot.val) (o : waits.Outcome)
    (hR : Room B (endKeys w wc s th.slot.val (wakes o)).1
      (endKeys w wc s th.slot.val (wakes o)).2) :
    ipc.ending.received I c w wc q l t ws th e o now ⦃ r c' wc' q' t' back ws' =>
      r = .Ok () ∧ TableKept t t' back ∧ EndStep I c c' w wc wc' q q' l l t ws ws' B s
        (s.endReceive th.slot.val (resultsOf o) ((pauseOf o).map entryRefOf) (wakes o)) th.slot.val
        o (endKeys w wc s th.slot.val (wakes o)) ⦄ := by
  obtain ⟨h1, h2, hes, -⟩ := endpoint_reads hr
  have hx : (replyFor I c th).thread = th ∧ replyVal (replyFor I c th) =
    clear (s.replyAt th.slot.val) := (h.threads.at_ref hl).replyFor
  generalize hx₀ : replyFor I c th = x at hx
  obtain ⟨rfl, hxv⟩ := hx
  have hL : (∀ y, y ∈ (endKeys w wc s x.thread.slot.val (wakes o)).1 ↔
      y ∈ [T x.thread.slot.val] ++ [E e.endpoint.slot.val] ∨
        y ∈ T x.thread.slot.val :: deadlineKeys (rawWait w wc x.thread.slot.val).wait ++
          if wakes o then [REC] else []) ∧
      (endKeys w wc s x.thread.slot.val (wakes o)).2 = if wakes o then 1 else 0 := by
    simp only [endKeys, hc, hj, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      and_true]
    exact fun y => by tauto
  have hL₁ := fun y hy => (hL.1 y).2 (.inl hy)
  obtain ⟨ws₁, B₁, f1, g1⟩ := stage_step hU h.buffered (.Slot .Thread x.thread.slot)
    (T x.thread.slot.val) rfl (Room.mono hR (fun k hk =>
      .inr (hL₁ k (List.mem_append_left _ hk))) (Nat.zero_le _))
  obtain ⟨ws₂, B₂, f2, g2⟩ := stage_step hU g1.buffered (.Slot .Endpoint e.endpoint.slot)
    (E e.endpoint.slot.val) rfl (g1.room (M := []) hR
      (fun k hk => .inr (.inl (hL₁ k (List.mem_append_left _ hk))))
      (fun k hk => .inr (.inl (hL₁ k (List.mem_append_right _ hk)))) (Nat.zero_le _))
  have hs := g1.trans g2
  obtain ⟨c₁, f3, r1, r2, i1⟩ := spec_iff.1 (set_endpoint_put hs.buffered (h.ipcHeld.mono hs.sub)
    { e with receiver := none } (Nat.lt_of_lt_of_le hes h.endpoints.le)
    ((hs.keys _).2 (.inr (.tail _ (.head _)))))
  rw [EndReceiveLemmas.endReceive_eq, hj, State.modifyEndpoint]
  simp only [hv, beq_self_eq_true, ↓reduceIte]
  obtain ⟨c₂, wc', q', t', back, ws', f4, f5, hb, hend⟩ := reply_ends (now := now)
    (e := { e with receiver := none }) (x := { x with receive := none })
    (s' := s.setEndpoint e.endpoint.slot.val
      { s.endpointAt e.endpoint.slot.val with receiver := none })
    (r := { s.replyAt x.thread.slot.val with slots := none }) hU hC hE h hP hT hN hl (.inr hk) hr
    ⟨hs, i1, h.waitsHeld.mono hs.sub, ⟨rfl, rfl, rfl, rfl, rfl⟩, r1, r2, rfl⟩ (fun _ => rfl)
    (.head _) ⟨rfl, rfl, rfl⟩ (fun _ => ⟨_, _, rfl⟩)
    (h.endpoints.set (e := { e with receiver := none }) h1 h2 (by rw [← he]; rfl))
    (by unfold viewOf; rw [r2]; exact ⟨h.threads.le, h.threads.len, h.threads.slot⟩)
    (show { replyVal x with slots := none } = _ by
      simp only [hxv, clear, hc, reduceCtorEq, ↓reduceIte])
    (fun hn => by cases hc.symm.trans hn) (.none rfl) o hR hL
  refine spec_of_eq (a := (.Ok (), c₂, wc', q', t', reborrow t back, ws')) ?_
    ⟨rfl, tableKept_wrap hb, hend⟩
  have hy : replyFor I c₁ x.thread = x := by
    unfold replyFor at hx₀ ⊢; rw [r2 I]; exact hx₀
  simp only [ipc.ending.received, thread_key_eq, endpoint_key_eq, f1, f2, f3,
    reply_of_eq i1.replies, hy, f4, f5, bind_ok, uncurry_apply_pair]
  rfl

end Krepi.Proofs.Ipc.Refinement.EntryLemmas
