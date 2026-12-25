module

public import Krepi.Statements.Ipc.Call
public import Krepi.Proofs.Ipc.Refinement.CallCheckLemmas
public import Krepi.Proofs.Ipc.Refinement.PartsLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Ipc.CallFrameLemmas
import Krepi.Proofs.Ipc.CallQueueLemmas
import Krepi.Proofs.Ipc.Refinement.AtOnceLemmas
import Krepi.Proofs.Ipc.Refinement.CapsPartLemmas
import Krepi.Proofs.Ipc.Refinement.ConclusionLemmas
import Krepi.Proofs.Ipc.Refinement.EndReadsLemmas
import Krepi.Proofs.Ipc.Refinement.PartyLemmas
import Krepi.Proofs.Ipc.Refinement.QueueCallLemmas
import Krepi.Proofs.Ipc.Refinement.QueueSpecLemmas
import Krepi.Proofs.Ipc.Refinement.ViewSpecLemmas
import Krepi.Proofs.Objects.TableLemmas

/-!
# IPC: the entry of a call

`called_queued` and `called_direct` are the two paths of a call that blocks, by `queue_call` and
by `at_once`. On both the specification succeeds before the room in the buffer is known
(`queue_ok`, `at_once_ok`), since the statement gives the room for a success alone. `call_spec` is
the statement `Call` with the relation in parts: of the receivers that the reply records name it
says nothing at the caller, whose wait is that of a call (`BlockedCall`).
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Ipc Krepi.Spec.Ipc Krepi.Statements Krepi.Statements.Ipc
open Krepi.Spec.BudgetLedger (MAX_LOAN_DEPTH)
open Krepi.Spec.Capabilities (Found)
open Krepi.Spec.Objects (Kind ObjectRef ObjectTable WriteSet)
open Krepi.Statements.Ipc.Caps (Kept foundOf)
open Krepi.Statements.Ipc.Objects (InPlace refOf)
open Krepi.Proofs.Ipc.IpcStateLemmas (threadRef_slot)
open Krepi.Proofs.Ipc.QueueLemmas (queueOk_of_linked)
open Krepi.Proofs.Objects.Refinement (spec_iff spec_of_eq word64_toNat)
open Krepi.Proofs.Ipc.Refinement.CapsLemmas (SamePlace)
open Krepi.Proofs.Ipc.Refinement.ObjectsLemmas (exc_ok_bind refOf_slot_toNat)
open Krepi.Proofs.Ipc.Refinement.RelationLemmas
open Krepi.Proofs.Ipc.Refinement.SpecLemmas

namespace Krepi.Proofs.Ipc.Refinement.EntryLemmas

variable {I : ipc.Ipc} {c : ipc.IpcCopies} {w : waits.Waits} {wc : waits.WaitCopies}
  {C : capabilities.Tables} {q : scheduler.RunQueues} {l : ledger.Ledger}
  {t : objects.ObjectTable} {ws : objects.WriteSet} {B : WriteSet} {s : State} {p : Party}
  {th : objects.ObjectRef} {f : capabilities.Found} {o : Option ipc.QueuedTransfer} {dl now : U64}
  {h : UInt64} {x : Option TransferArg}

/-! ## The specification of a call that blocks -/

/-- The stop of the thread of the dispatch succeeds, whatever the threads and the endpoints. -/
private theorem block_ok {S u : State} {k : Nat} (h1 : u.caps = S.caps) (h2 : u.ledger = S.ledger)
    (h3 : u.dispatch = S.dispatch) (hp : ThreadPoolsAgree S.ledger.state.table S.caps.objects)
    (hd : S.dispatch.map (·.thread) = some k) (ht : LiveAt S k) (ho : DispatchOwnerLive S)
    (now : UInt64) : ∃ s', u.block k now = .ok s' ∧ s'.caps = S.caps := by
  obtain ⟨d, hd', rfl⟩ := Option.map_eq_some_iff.1 hd
  obtain ⟨a, b, e, f, g⟩ := u
  dsimp only at h1 h2 h3
  subst h1 h2 h3
  exact ⟨_, block_fwd (s := ⟨S.caps, S.ledger, e, f, S.dispatch⟩) hp hd' ht ho now, rfl⟩

private theorem queue_ok {k : Nat} (hk : p.thread.slot.toNat = k)
    (hp : ThreadPoolsAgree s.ledger.state.table s.caps.objects)
    (hd : s.dispatch.map (·.thread) = some k) (ht : LiveAt s k) (ho : DispatchOwnerLive s)
    (f : Found) (m : Words) (y : Option QueuedTransfer) (dl now : UInt64) :
    ∃ s', s.queueCall p f m y dl now = .ok (s', .blocked) := by
  have h1 := Krepi.Proofs.Ipc.CallFrameLemmas.sourceReady_frame
  have h2 := Krepi.Proofs.Ipc.CallQueueLemmas.pushQueue_frame
  unfold State.queueCall
  dsimp only
  rw [hk]
  generalize hu : State.sourceReady _ _ _ = u
  obtain ⟨s', h, -⟩ := block_ok (S := s) (u := u) (by subst hu; exact (h1 ..).1.trans (h2 ..).1)
    (by subst hu; exact (h1 ..).2.1.trans (h2 ..).2.1)
    (by subst hu; exact (h1 ..).2.2.2.1.trans (h2 ..).2.2.1) hp hd ht ho now
  rw [h]
  exact ⟨s', rfl⟩

private theorem at_once_ok {k j : Nat} {rp : ObjectRef} {sl : UInt64 × UInt64}
    {o : Option QueuedTransfer} (hF : LoanFacts s) (hD : DeliverReady s k j rp sl o)
    (hk : p.thread.slot.toNat = k) (hr : Runs s p) (hj : LiveAt s j) (hO : DispatchOwnerLive s)
    (hrp : ((s.waitAt j).entries.head?.map s.processOf).getD default = rp)
    (hsl : (s.replyAt j).slots = some sl) (f : Found) (m : Words) (dl now : UInt64) :
    ∃ s', s.deliverAtOnce p f j m o dl now = .ok (s', .blocked) ∧ PoolsKept s.table s'.table := by
  obtain ⟨hl, hd, -⟩ := hr
  obtain ⟨ht, hr⟩ := liveAt_of_ref hl
  rw [hk] at hd ht hr
  have hcr : ∃ z, s.caps.objects.resolve p.thread .thread = .ok z := by
    unfold State.liveThread State.table at hl
    split at hl <;> [exact ⟨_, ‹_›⟩; cases hl]
  obtain ⟨A, a, b, ks, hc⟩ : ∃ A a b ks, deliverCaps s.caps s.processOf rp p.thread sl
      (s.replyAt k).generation o = .ok (A, a, b, ks) := by
    obtain ⟨_, _, -, -, -, -, hc⟩ := CapsLemmas.deliverCaps_succeeds
      (g := (s.replyAt k).generation) (f := s.processOf) hD.formed hD.holds hD.objects hD.process
      hcr hD.quota hD.slot.1 hD.slot.2 hD.transfer
    cases o with
    | none => exact ⟨_, _, _, _, hc⟩
    | some _ => obtain ⟨_, _, _, _, -, -, -, -, -, hc⟩ := hc; exact ⟨_, _, _, _, hc⟩
  have hdel := (deliver_ready hF hD.serving ht hj hD.apart hD.caller hD.idle.1 hD.idle.2
    hD.depth).2
  rw [hr] at hdel
  obtain ⟨S, res, hs, s1, s2, s3⟩ : ∃ S res, s.deliver k p.thread j rp sl f.badge m o =
      .ok (S, res) ∧ S.caps = A ∧ S.ledger = lentLedger s k j ∧ S.dispatch = s.dispatch := by
    unfold State.deliver
    simp only [hc, Except.mapError, exc_ok_bind, State.withLedger, hdel]
    exact ⟨_, _, rfl, rfl, rfl, rfl⟩
  have hP : PoolsKept s.table S.table := by
    unfold State.table; rw [s1]
    exact deliverCaps_pools hD.formed hD.holds hD.objects hD.process hc
  have hlv : ∀ r, s.liveThread r = true → S.liveThread r = true := fun r h => by
    unfold State.liveThread ObjectTable.resolve ObjectTable.numberNat at h ⊢
    simpa only [Kind.pool?, hP.1, (hP.2 _ (.inl rfl)).2] using h
  obtain ⟨p1, p2, p3⟩ := hF.pools
  obtain ⟨s', hb, hc'⟩ := block_ok (S := S) (u := (((S.modifyEndpoint f.object.slot.toNat fun e =>
      { e with receiver := none }).complete j (some res) none).enqueue j).begin k .call f.object
        [f.entry] dl) rfl rfl rfl
    (by rw [s2]; exact ⟨p1.trans hP.1, p2.trans (hP.2 _ (.inl rfl)).1,
      fun i => (p3 i).trans ((hP.2 _ (.inl rfl)).2 i)⟩)
    (by rw [s3]; exact hd)
    ⟨by rw [hP.reads.2.2.2.2.1]; exact ht.1, by rw [hP.reads.1]; exact hlv _ ht.2⟩
    (fun d h => hlv _ (hO d (s3 ▸ h))) now
  refine ⟨s', ?_, by unfold State.table at hP ⊢; rw [hc']; exact hP⟩
  unfold State.deliverAtOnce
  dsimp only
  rw [hk, hrp, hsl, Option.getD_some, hs]
  exact congrArg (· >>= fun s4 => pure (s4, CallReturn.blocked)) hb

/-! ## The call that blocks -/

/-- What `Call` says of a call of `p` that blocks, with the relation in parts: of the receivers
that the reply records name nothing at the caller, whose wait is that of a call. -/
def BlockedCall (I : ipc.Ipc) (c c' : ipc.IpcCopies) (w : waits.Waits) (wc wc' : waits.WaitCopies)
    (C C' : capabilities.Tables) (q q' : scheduler.RunQueues) (l l' : ledger.Ledger)
    (t : objects.ObjectTable) (ws ws' : objects.WriteSet) (s s' : State) (p : Party) (h : UInt64)
    (x : Option TransferArg) : Prop :=
  let k := p.thread.slot.toNat
  (∃ B', Parts I c' w wc' q' l' t ws' B' s' ∧ Caps.StateRepr C' t ws' B' s'.caps) ∧
    ((s'.waitAt k).kind = .call ∧
      ∀ j ≠ k, PartyRepr (s'.threadRef j) (rawReply I c' j) (s'.threadAt j)) ∧
    Frame C C' q q' l l' ∧ RunKept q q' s s' ∧ RecordsKept I I c c' w w wc wc' s s' ∧
    ∃ f src, s.lookupCall p h x = .ok (f, src) ∧
      let i := f.object.slot.toNat
      let begun := deadlineKeys (rawWait w wc' k).wait
      match (s.endpointAt i).receiver with
      | some v =>
        let delivered := capsKeys (deliverKeysOf s p v (heldTransfer s p src x))
        SourcesKept wc wc' ∧ Completed s s' wc'.completion ∧
          (∃ d, wc'.completion = some d ∧ d.thread.slot.val = v) ∧
          Kept ws ws' delivered ∧
          Stages ws ws' (directKeys w wc s k v i delivered begun) 1
      | none =>
        let bound := (s.endpointAt i).bound
        (∀ j, (s'.threadAt j).results = (s.threadAt j).results) ∧ Kept ws ws' [] ∧
          if wokenBySet s f.object bound then
            SetsKept w wc wc' ∧
              (∃ (thread registered : objects.ObjectRef) (p : Nat) (report : U64),
                refOf thread = bound ∧ refOf registered = f.object ∧
                  registeredAt w wc thread registered = some p ∧ report.val.testBit p ∧
                  wc'.completion = some ⟨thread, .Success
                    (Std.Array.make 5#usize [report, 0#u64, 0#u64, 0#u64, 0#u64]), .Six⟩) ∧
              Stages ws ws' (queuedKeys s k i begun ++ wokenKeys w wc bound.slot.toNat) 1
          else
            SourcesKept wc wc' ∧ wc'.completion = none ∧ Stages ws ws' (queuedKeys s k i begun) 0

variable (I c w wc C q l t ws B s p th f o dl now h x) in
/-- What a call of the thread `th` that blocks has of the premises of `Call` and of its checks,
which found the endpoint of `f` and the transfer `o`. -/
structure Calling : Prop extends CheckedCall s p h x (foundOf f) (o.map queuedTransferOf) where
  parts : Parts I c w wc q l t ws B s
  party : PartiesStand (rawReply I c) s
  caps : Caps.StateRepr C t ws B s.caps
  objects : s.caps.objects.WellFormed
  same : SameLive t s .thread
  empty : wc.completion = none
  thread : p.thread = refOf th
  runs : Runs s p
  pause : NoPause s th.slot.val
  owner : DispatchOwnerLive s
  times : Times s now.val
  calls : s.CallsWait
  deadline : dl.val = 0 ∨ now.val < dl.val

private theorem Calling.caller (hC : Calling I c w wc C q l t ws B s p th f o dl now h x) :
    s.liveThread (refOf th) = true ∧ p.thread.slot.toNat = th.slot.val ∧
      LiveAt s th.slot.val ∧ s.dispatch.map (·.thread) = some th.slot.val ∧
      (s.waitAt th.slot.val).kind = .none ∧
      (s.waitAt th.slot.val).generation.toNat < 2 ^ 64 - 1 := by
  have hl : s.liveThread (refOf th) = true := hC.thread ▸ hC.runs.1
  have hk : p.thread.slot.toNat = th.slot.val := by rw [hC.thread, refOf_slot_toNat]
  obtain ⟨-, hd, hr⟩ := hC.runs
  rw [hk] at hd hr
  have ht := (liveAt_of_ref hl).1
  rw [refOf_slot_toNat] at ht
  exact ⟨hl, hk, ht, hd, ((hC.parts.threads.at_ref hl).running (by rw [hr]; nofun)).2.2.2,
    hk ▸ hC.generation⟩

/-- The room of a call that blocks is room for the key of its caller. -/
private theorem room_caller {f : Found} {y : Option QueuedTransfer}
    (hR : CallRoom w wc s p f y dl B) : Room B [T p.thread.slot.toNat] 0 := by
  unfold CallRoom at hR
  dsimp only at hR
  repeat' split at hR
  all_goals exact Room.mono hR (fun y hy => .inr (by
    rw [List.mem_singleton.1 hy]; simp [directKeys, queuedKeys])) (Nat.zero_le _)

/-- The write of the record of a call, whose key is not staged yet. -/
private theorem queued_record (hC : Calling I c w wc C q l t ws B s p th f o dl now h x)
    (hR : Room B [T p.thread.slot.toNat] 0) (m : Std.Array U64 2#usize) :
    ∃ c₁ z, queuedReply I c th f.badge m o = z ∧ z.thread = th ∧ z.message = m ∧ z.transfer = o ∧
      ipc.copies.set_reply c z = ok c₁ ∧ rawReply I c₁ = put (rawReply I c) th.slot.val z ∧
      rawEndpoint I c₁ = rawEndpoint I c ∧ IpcHeld c₁ (T th.slot.val :: B.keys) ∧
      replyVal z = { s.replyAt th.slot.val with
        call := .queued, badge := (foundOf f).badge, words := wordsOf m,
        transfer := o.map queuedTransferOf } := by
  obtain ⟨hl, hk, -⟩ := hC.caller
  rw [hk] at hR
  have ht : (queuedReply I c th f.badge m o).thread = th := replyFor_thread th
  obtain ⟨a1, a2, a3⟩ : word64 (replyFor I c th).generation = (s.replyAt th.slot.val).generation ∧
      ((replyFor I c th).receive.map fun v => (word64 v.reply, word64 v.transfer)) =
        (s.replyAt th.slot.val).slots ∧
      (replyFor I c th).serving.map (·.val) = (s.replyAt th.slot.val).serving :=
    have h := replyVal_iff.1 (hC.parts.threads.at_ref hl).replyFor.2
    ⟨h.1, h.2.2.1, h.2.2.2.1⟩
  obtain ⟨c₁, e, r1, n1, h1⟩ := spec_iff.1 (set_reply_put (few_room hR)
    (hC.parts.ipcHeld.mono fun _ => List.mem_cons_of_mem _) (queuedReply I c th f.badge m o)
    (by rw [ht]; exact Nat.lt_of_lt_of_le (liveThread_reads hl).2.2.1 hC.parts.threads.le)
    (by rw [ht]; exact List.mem_cons_self))
  refine ⟨c₁, _, rfl, ht, rfl, rfl, e, by rw [r1 I, ht], n1 I, h1, ?_⟩
  unfold replyVal queuedReply
  simp only [a1, a2, a3]
  rfl

/-- The keys of a growth, as `Call` names them. -/
private theorem stages_of {ws' : objects.WriteSet} {B' : WriteSet}
    {K ch : List Krepi.Spec.Objects.Key} {near : List Nat} {n : Nat}
    (h : Grown t ws ws' B B' (K ++ near.map T) ch) (hb : Buffered t ws B) (hn : near.length ≤ n) :
    Stages ws ws' K n := h.stages hb near hn fun k => by
  rw [List.mem_append, List.mem_map]
  exact or_congr_right (or_congr_right (exists_congr fun i => and_congr_right fun _ => eq_comm))

private theorem plain_queued (w : waits.Waits) (wc : waits.WaitCopies) (s : State) (k i j : Nat)
    (x : waits.Wait) (b : Bool) (near : List Nat) : ∀ y ∈ queuedKeys s k i (deadlineKeys x) ++
      (if b then wokenKeys w wc j else []) ++ near.map T, Plain y := by
  have hb : ∀ y ∈ if b then wokenKeys w wc j else [], Plain y := by
    cases b
    · simp
    · simp only [↓reduceIte, wokenKeys, List.forall_mem_append, List.forall_mem_cons]
      exact ⟨⟨True.intro, by simp [Plain], plain_deadline _⟩, plain_notice _ _ _⟩
  simp only [queuedKeys, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map]
  exact ⟨⟨⟨⟨⟨True.intro, True.intro, fun _ _ => True.intro⟩, plain_charge s⟩, plain_deadline x⟩,
    hb⟩, fun _ _ => True.intro⟩

/-- A call that joins the queue of an endpoint without a receiver, against `State.queueCall`. -/
theorem called_queued (hU : Usize64) (hB : WaitsBegin) (hR : WaitsSourceReady)
    (hS : SchedulerBlock) (hE : SchedulerEnqueue)
    (hC : Calling I c w wc C q l t ws B s p th f o dl now h x) (hQ : s.QueuesLinked)
    (hSB : SetWaiterBound s) (hWL : WaitSetsLinked I c w wc s)
    (hn : (s.endpointAt f.object.slot.val).receiver = none) (m : Std.Array U64 2#usize)
    {W : (objects.ObjectTable → objects.ObjectTable) → objects.ObjectTable → objects.ObjectTable}
    (hW : ∀ g, InPlace t (reborrow t g) → InPlace t (W g)) :
    ∃ s', s.queueCall p (foundOf f) (wordsOf m) (o.map queuedTransferOf) (word64 dl) (word64 now) =
        .ok (s', .blocked) ∧
      (CallRoom w wc s p (foundOf f) (o.map queuedTransferOf) dl B →
        called I c w wc C q l t ws W th f o m dl none now ⦃ r c' wc' C' q' l' t' back ws' =>
          TableKept t t' back ∧ r = .Ok .Blocked ∧
            BlockedCall I c c' w wc wc' C C' q q' l l' t ws ws' s s' p h x ⦄) := by
  obtain ⟨hl, hk, ht, hd, -, hg⟩ := hC.caller
  obtain ⟨s', hs⟩ := queue_ok hk hC.parts.ledger.pools hd ht hC.owner (foundOf f) (wordsOf m)
    (o.map queuedTransferOf) (word64 dl) (word64 now)
  refine ⟨s', hs, fun hRm => ?_⟩
  have hi := (endpoint_reads hC.live).2.2.1
  have hfi : (foundOf f).object.slot.toNat = f.object.slot.val := refOf_slot_toNat _
  obtain ⟨c₁, z, ez, rfl, rfl, rfl, e1, r1, n1, h1, zv⟩ := queued_record hC (room_caller hRm) m
  have hb := bound_linked hC.parts.endpoints hSB hWL hC.objects hC.live
  obtain ⟨e2, e3⟩ : (endpointFor I c f.object).endpoint = f.object ∧
    endpointVal (endpointFor I c f.object) = s.endpointAt f.object.slot.val :=
      ⟨endpointFor_endpoint _, (hC.parts.endpoints.endpointFor hC.live).2⟩
  obtain ⟨e, he⟩ : ∃ e, endpointFor I c f.object = e := ⟨_, rfl⟩
  rw [he] at hb e2 e3
  have e4 : e.receiver = none :=
    Option.map_eq_none_iff.1 ((congrArg Endpoint.receiver e3).trans hn)
  have hbd : (s.endpointAt f.object.slot.val).bound = refOf e.bound := by rw [← e3]; rfl
  obtain ⟨⟨_, c₂, wc₂, q₂, l₂, t₂, b₂, ws₂⟩, e5, rfl, hk₂, s'', B', near, hs', hnr, G, hP', hcp, hF,
    hrep, hM, hJ, hend⟩ := spec_iff.1 (queue_call_spec (p := p) (f := foundOf f) (e := e)
      (entry := f.entry) hU hB hR hS hE hC.parts h1 r1 n1 hC.same hC.owner hC.times hQ hC.calls
      hC.thread hC.runs hC.pause ⟨congrArg refOf e2.symm, rfl⟩ zv (by rw [e2]; exact hC.live)
      (by rw [e2]; exact e3) e4 hb hg hC.deadline hRm)
  obtain rfl : s' = s'' := (Prod.mk.inj (Except.ok.inj (hs.symm.trans hs'))).1
  have hq : called I c w wc C q l t ws W z.thread f z.transfer z.message dl none now =
      ok (.Ok .Blocked, c₂, wc₂, C, q₂, l₂, t₂, W (reborrow t b₂), ws₂) := by
    simp only [called, ez, he, receiverFor, e4, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte, Option.bind_none, e1, e5, bind_ok, uncurry_apply_pair]
    rfl
  obtain ⟨m1, m2⟩ := moved_iff.1 hM
  obtain ⟨src, hlk, -⟩ := hC.looked
  refine spec_of_eq hq ⟨⟨hk₂.1, hW _ (tableKept_wrap hk₂).2⟩, rfl,
    ⟨B', hP', by rw [hcp]; exact G.caps hC.caps (plain_queued _ _ _ _ _ _ _ _ _)⟩,
    ⟨by rw [hk]; exact hJ.kind, fun j hj => ?_⟩, ⟨rfl, hF⟩, m2, m1, _, src, hlk, ?_⟩
  · rw [hk] at hj
    have hqo := queueOk_of_linked (hQ.1 _ hi)
    obtain ⟨-, -, -, v⟩ := queueCall_view hs hk hfi (by rw [hC.parts.threads.len]; exact ht.1)
      (by rw [hC.parts.endpoints.len]; exact hi)
      (fun a ha => (queue_mem hqo ((queue_last hqo).2 a ha)).2) hd
    rw [show s'.threadRef j = s.threadRef j by unfold State.threadRef State.table; rw [hcp],
      hrep, put_ne hj, v j, ite_eq_right hj]
    split
    · exact (hC.party j).ended (s.waitAt j).pause .ready (s.threadAt j).results
    · split <;> exact hC.party j
  · rw [e2] at hend G hnr
    simp only [hfi, hk, hn, hbd, refOf_slot_toNat]
    refine ⟨hJ.results, G.kept, ?_⟩
    replace hnr : near.length ≤ if wokenBySet s (foundOf f).object (refOf e.bound) then 1 else 0 :=
      hnr
    have G' := G.toGrown
    replace hend : if wokenBySet s (foundOf f).object (refOf e.bound) then _ else _ := hend
    cases hwk : wokenBySet s (foundOf f).object (refOf e.bound) <;>
      rw [show wokenBySet s (refOf f.object) (refOf e.bound) = _ from hwk] at G' <;>
      rw [hwk] at hend hnr
    · exact ⟨hend.1, hend.2.trans hC.empty, stages_of
        (by simpa only [Bool.false_eq_true, ↓reduceIte, List.append_nil] using G') hC.parts.buffered
        hnr⟩
    · obtain ⟨a1, n, rp, a2, a3, a4⟩ : SetsKept w wc wc₂ ∧ _ := hend
      exact ⟨a1, ⟨e.bound, f.object, n, rp, rfl, rfl, a2, a3, a4⟩,
        stages_of G' hC.parts.buffered hnr⟩

/-- What the clause on the receivers says of a thread that waits in a receive. -/
private theorem party_at {own : ObjectRef} {x : ipc.Reply} {u : ThreadSlot} {v : ipc.Receiver}
    (h : PartyRepr own x u) (hk : u.wait.kind = .receive) (hs : u.reply.slots.isSome = true)
    (hx : x.receive = some v) : refOf v.party.thread = own ∧ ∃ e, u.wait.entries.head? = some e ∧
      word32 v.party.process.slot = e.process ∧ word64 v.party.process.generation = e.epoch := by
  have _ := hk
  unfold PartyRepr at h
  apply h <;> assumption

/-- A call that is delivered at once to the receiver of the endpoint, against
`State.deliverAtOnce`. -/
theorem called_direct (hU : Usize64) (hB : WaitsBegin) (hE : WaitsComplete) (hS : SchedulerBlock)
    (hQ : SchedulerEnqueue) (hC : Calling I c w wc C q l t ws B s p th f o dl now h x)
    (hR : ReceiverWaits s) (hY : ReceiverReady s f.object.slot.val x.isSome)
    (h1 : s.caps.WellFormed) (h2 : s.caps.Holds) (hV : s.ServingMatches) (hF : s.LoansFollowCalls)
    (hL : s.ledger.LoansMatch) {j : Nat} (hj : (s.endpointAt f.object.slot.val).receiver = some j)
    (m : Std.Array U64 2#usize)
    {W : (objects.ObjectTable → objects.ObjectTable) → objects.ObjectTable → objects.ObjectTable}
    (hW : ∀ g, InPlace t (reborrow t g) → InPlace t (W g)) :
    ∃ s', s.deliverAtOnce p (foundOf f) j (wordsOf m) (o.map queuedTransferOf) (word64 dl)
        (word64 now) = .ok (s', .blocked) ∧
      (CallRoom w wc s p (foundOf f) (o.map queuedTransferOf) dl B →
        called I c w wc C q l t ws W th f o m dl none now ⦃ r c' wc' C' q' l' t' back ws' =>
          TableKept t t' back ∧ r = .Ok .Blocked ∧
            BlockedCall I c c' w wc wc' C C' q q' l l' t ws ws' s s' p h x ⦄) := by
  obtain ⟨hl, hk, ht, -, kn, hg⟩ := hC.caller
  have hi := (endpoint_reads hC.live).2.2.1
  have hfi : (foundOf f).object.slot.toNat = f.object.slot.val := refOf_slot_toNat _
  obtain ⟨e4, e5⟩ : (endpointFor I c f.object).endpoint = f.object ∧
    endpointVal (endpointFor I c f.object) = s.endpointAt f.object.slot.val :=
      ⟨endpointFor_endpoint _, (hC.parts.endpoints.endpointFor hC.live).2⟩
  obtain ⟨e, he⟩ : ∃ e, endpointFor I c f.object = e := ⟨_, rfl⟩
  rw [he] at e4 e5
  -- the receiver that the code reads is that of the endpoint
  have hv := receiverFor_receiver hC.parts.threads hR hi e5
  rw [hj] at hv
  obtain ⟨v, ev, e2, e3⟩ := hv
  obtain ⟨hcn, hkn, -, -⟩ := receiver_waits hC.parts.threads hC.calls hR hi hj
  obtain ⟨hr, en, hen, p1, p2⟩ := party_at (hC.party j) hkn
    ((congrArg Option.isSome e3).trans rfl) e2
  have hlt := ((hC.parts.threads.slot j).waiting fun hk => by cases hkn.symm.trans hk).1
  have hv : s.liveThread (refOf v.party.thread) = true :=
    hr ▸ liveThread_threadRef (liveThread_reads hl).2.2.2 hlt
  obtain rfl : v.party.thread.slot.val = j := by
    rw [← refOf_slot_toNat, hr]; exact threadRef_slot (slot_lt hlt)
  -- the delivery succeeds
  obtain ⟨hsv, hq⟩ := hY _ hj
  obtain ⟨⟨z, hz⟩, q1, q2, q3, q4⟩ := hq en hen _ _ e3
  have hD : DeliverReady s th.slot.val v.party.thread.slot.val (s.processOf en)
      (word64 v.reply, word64 v.transfer) (o.map queuedTransferOf) :=
    { formed := h1, holds := h2, objects := hC.objects, loans := hL, calls := hF, serving := hV
      process := by
        obtain ⟨a, ha, -, a1, a2⟩ := Krepi.Proofs.Objects.resolve_ok hz
        cases ha
        exact ⟨z, a1, a2⟩
      quota := by rw [hC.isSome]; exact q3
      slot := ⟨q1, q2⟩
      transfer := fun y hy => by
        obtain ⟨b1, b2, b3⟩ := q4 (by rw [← hC.isSome, hy]; rfl)
        exact ⟨b1, b2, b3, hC.source y hy⟩
      apart := fun hk => by rw [hk] at hkn; cases hkn.symm.trans kn
      caller := fun hc => by cases kn.symm.trans ((hC.calls _ ht.1).1.1 (by rw [hc]; nofun))
      idle := ⟨by rw [hcn]; nofun, hsv⟩
      depth := by
        have h := hC.depth (by rw [hfi, hj]; rfl)
        rwa [hk, hC.thread, (liveThread_reads hl).1] at h }
  have hrp := congrArg (fun y => (y.map s.processOf).getD default) hen
  have hvl := (liveAt_of_ref hv).1
  rw [refOf_slot_toNat] at hvl
  obtain ⟨s', hs, hPk⟩ := at_once_ok ⟨sized_of_parts hC.parts, hC.parts.ledger.pools, hL, hF⟩ hD hk
    hC.runs hvl hC.owner hrp e3 (foundOf f) (wordsOf m) (word64 dl) (word64 now)
  refine ⟨s', hs, fun hRm => ?_⟩
  obtain ⟨c₁, z, ez, rfl, rfl, rfl, e1, r1, n1, n2, zv⟩ := queued_record hC (room_caller hRm) m
  simp only [CallRoom, hk, hfi, hj] at hRm
  obtain ⟨⟨_, c₂, wc₂, C₂, q₂, l₂, t₂, b₂, ws₂⟩, e6, rfl, hk₂, s'', B', near, hs', hP', hA', hnr, G,
    hrep, ⟨y, hcm⟩, hco, hsk, hFr, hM, hA⟩ := spec_iff.1 (at_once_spec (p := p) (f := foundOf f)
      (e := e) (a := f.entry) (v := v) hU hB hE hS hQ hC.parts hC.caps hC.same hC.owner hC.times
      hC.calls n2 n1 r1 rfl zv hC.thread hC.runs hC.pause ⟨congrArg refOf e4.symm, rfl⟩
      (by rw [e4]; exact hC.live) (by rw [e4]; exact e5) hv hkn e3 hrp ⟨p1.symm, p2.symm⟩ hD hg
      hC.deadline (by rw [e4]; exact hRm))
  obtain rfl : s' = s'' := (Prod.mk.inj (Except.ok.inj (hs.symm.trans hs'))).1
  have hq : called I c w wc C q l t ws W z.thread f z.transfer z.message dl none now =
      ok (.Ok .Blocked, c₂, wc₂, C₂, q₂, l₂, t₂, W (reborrow t b₂), ws₂) := by
    simp only [called, ez, he, ev, e1, e6, bind_ok, uncurry_apply_pair]
    rfl
  obtain ⟨m1, m2⟩ := moved_iff.1 hM
  obtain ⟨src, hlk, hh⟩ := hC.looked
  refine spec_of_eq hq ⟨⟨hk₂.1, hW _ (tableKept_wrap hk₂).2⟩, rfl, ⟨B', hP', hA'⟩,
    ⟨by rw [hk]; exact hA.wait.1, fun n hn => ?_⟩, hFr, m2, m1, _, src, hlk, ?_⟩
  · rw [hk] at hn
    by_cases hnv : n = v.party.thread.slot.val
    · exact .none (by rw [hnv]; exact congrArg (·.slots) hA.receiver)
    · rw [congrFun hPk.reads.1 n, hrep, put_ne hnv, put_ne hn, r1, put_ne hn, hA.other n hn hnv]
      exact hC.party n
  · rw [e4] at G
    simp only [hfi, hk, hj, hh]
    exact ⟨hsk, hco, ⟨_, hcm, rfl⟩, G.kept, stages_of G hC.parts.buffered hnr⟩

/-! ## The entry -/

/-- `Call`, but for what the relation says of the receivers that the reply records name, which it
says of every slot but that of the caller (`BlockedCall`). -/
theorem call_spec :
    Usize64 → WaitsBegin → WaitsComplete → WaitsSourceReady → SchedulerBlock → SchedulerEnqueue →
    ∀ (I : ipc.Ipc) (c : ipc.IpcCopies) (w : waits.Waits) (wc : waits.WaitCopies)
      (C : capabilities.Tables) (q : scheduler.RunQueues) (l : ledger.Ledger)
      (t : objects.ObjectTable) (ws : objects.WriteSet) (B : WriteSet) (s : State)
      (caller : ipc.Party) (endpoint : U64) (message : Std.Array U64 2#usize) (deadline : U64)
      (transfer : Option ipc.Transfer) (served : Bool) (now : U64),
      let p := partyOf caller
      let k := p.thread.slot.toNat
      let x := transfer.map transferArgOf
      let looked := s.lookupCall p (word64 endpoint) x
      let result :=
        s.call p (word64 endpoint) (wordsOf message) (word64 deadline) x served (word64 now)
      StateRepr I c w wc q l t ws B s → Caps.StateRepr C t ws B s.caps → Caps.Stored C t s.caps →
      wc.completion = none → Runs s p → NoPause s k → DispatchOwnerLive s → Times s now.val →
      s.QueuesLinked → s.CallsWait → s.ServingMatches → s.LoansFollowCalls →
      s.ledger.LoansMatch → ReceiverWaits s → SourcesCurrent s → SetWaiterBound s →
      WaitSetsLinked I c w wc s → s.caps.WellFormed → s.caps.Holds → s.caps.objects.WellFormed →
      (∀ f src, looked = .ok (f, src) → ReceiverReady s f.object.slot.toNat x.isSome) →
      (∀ f src s', looked = .ok (f, src) → result = .ok (s', .blocked) →
        CallRoom w wc s p f (heldTransfer s p src x) deadline B) →
      ipc.call I c w wc C q l t ws caller endpoint message deadline transfer served now
        ⦃ r c' wc' C' q' l' t' back ws' =>
        TableKept t t' back ∧
          match r, result with
          | .Err e, .error y => ErrRel e y ∧ C' = C ∧ Same c c' wc wc' q q' l l' ws ws'
          | .Ok (.Results o), .ok (s', .ended results) =>
            resultsOf o = some results ∧ s' = s ∧ C' = C ∧ Same c c' wc wc' q q' l l' ws ws'
          | .Ok .Blocked, .ok (s', .blocked) =>
            BlockedCall I c c' w wc wc' C C' q q' l l' t ws ws' s s' p (word64 endpoint) x
          | _, _ => False ⦄ := by
  intro hU hB hE hR hS hQ I c w wc C q l t ws B s caller ep m dl x sv now
  dsimp only
  intro hs hA hSt hcp hr hpa hO hN hQL hW hV hF hL hRW hSC hSB hWL h1 h2 h3 hY hRm
  obtain ⟨hP, hp⟩ := stateRepr_parts.1 hs
  have hk : (partyOf caller).thread.slot.toNat = caller.thread.slot.val := refOf_slot_toNat _
  obtain ⟨r, W, hWk, hM, hcode⟩ := call_checked hU hP hA hSt h1 h3 hW hSC hRW hr.1 ep dl now m x sv
  rw [hcode, call_eq]
  rw [call_eq] at hRm
  rcases meets_cases hM with ⟨⟨f, o⟩, y, rfl, hc, rfl⟩ | ⟨e, y, rfl, hc, he⟩ <;> rw [hc] at hRm ⊢
  swap
  · exact spec_of_eq rfl ⟨⟨rfl, hWk _ (tableKept_refl t).2⟩, he, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨a, ha, haN⟩ : ∃ a, endedAt dl now sv = a ∧
    a.isNone = (!passed (word64 dl) (word64 now) && sv) := ⟨_, rfl, endedAt_isNone ..⟩
  simp only [ha, exc_ok_bind] at hRm ⊢
  rcases a with _ | a
  swap
  · -- the end at once
    unfold endedAt at ha
    cases hpd : passed (word64 dl) (word64 now) <;> cases sv <;>
      simp only [hpd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, reduceCtorEq] at ha <;>
      subst ha <;> simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;>
      exact spec_of_eq rfl ⟨⟨rfl, hWk _ (tableKept_refl t).2⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl⟩
  obtain ⟨hpd, rfl⟩ : passed (word64 dl) (word64 now) = false ∧ sv = true := by
    revert haN; cases passed (word64 dl) (word64 now) <;> cases sv <;> simp
  have hch := checked_of h1 hpd hc
  obtain ⟨src, hlk, hh⟩ := hch.looked
  have hfi : (foundOf f).object.slot.toNat = f.object.slot.val := refOf_slot_toNat _
  have hC : Calling I c w wc C q l t ws B s (partyOf caller) caller.thread f o dl now (word64 ep)
      (x.map transferArgOf) :=
    { hch with
      parts := hP, party := hp, caps := hA, objects := h3, empty := hcp, thread := rfl, runs := hr
      same := fun r => by rw [hSt.objects_eq]; rfl
      pause := hk ▸ hpa, owner := hO, times := hN, calls := hW
      deadline := by
        unfold passed at hpd
        simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not,
          word64_toNat, Nat.not_le] at hpd
        exact hpd.imp_left fun h => (word64_toNat dl).symm.trans (congrArg (·.toNat) h) }
  replace hRm := fun s' => hRm _ src s' hlk
  rw [hh] at hRm
  simp only [hpd, Bool.false_eq_true, Bool.not_true, ↓reduceIte, hfi] at hRm ⊢
  rcases hj : (s.endpointAt f.object.slot.val).receiver with _ | j <;> simp only [hj] at hRm ⊢
  · obtain ⟨s', hs', hB⟩ := called_queued hU hB hR hS hQ hC hQL hSB hWL hj m hWk
    obtain ⟨⟨_, _⟩, e, hb, rfl, hB⟩ := spec_iff.1 (hB (hRm _ hs'))
    rw [hs']
    exact spec_of_eq e ⟨hb, hB⟩
  · obtain ⟨s', hs', hB⟩ := called_direct hU hB hE hS hQ hC hRW (hfi ▸ hY _ _ hlk) h1 h2 hV hF hL hj
      m hWk
    obtain ⟨⟨_, _⟩, e, hb, rfl, hB⟩ := spec_iff.1 (hB (hRm _ hs'))
    rw [hs']
    exact spec_of_eq e ⟨hb, hB⟩

end Krepi.Proofs.Ipc.Refinement.EntryLemmas
