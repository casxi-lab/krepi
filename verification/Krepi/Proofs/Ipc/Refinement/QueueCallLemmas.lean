module

public import Krepi.Proofs.Ipc.Refinement.PartsLemmas
public import Krepi.Proofs.Ipc.Refinement.QueueStepLemmas
public import Krepi.Proofs.Ipc.Refinement.WaitStepLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Ipc.CallFrameLemmas
import Krepi.Proofs.Ipc.CallQueueLemmas
import Krepi.Proofs.Ipc.PropStepLemmas
import Krepi.Proofs.Ipc.Refinement.ConclusionLemmas
import Krepi.Proofs.Ipc.Refinement.LedgerPartLemmas
import Krepi.Proofs.Ipc.Refinement.QueueSpecLemmas
import Krepi.Proofs.Ipc.Refinement.ViewSpecLemmas

/-!
# IPC: the call that joins a queue

`ipc.waiting.queue_call`. `queue_call_eq` gives it on every path by `source_ready`,
`wake`, `suspend` and `push`, whose errors it carries but for that of the first.
`queue_call_spec` is the path that a call takes, against `State.queueCall`, whether
it wakes the bound thread by its wait set or not: the relation after, the exact
keys and what stays. `wake_bound` is the step on the bound thread. The step shows
nothing of the receiver that the reply record of the caller names; it says what
the reply record and the entries of the wait of the caller are. `bound_linked` gives
its premise on the bound thread from those of the entry.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Ipc
open Krepi.Spec.Ipc
open Krepi.Spec.Objects (WriteSet)
open Krepi.Spec.Capabilities (Found)
open Krepi.Statements Krepi.Statements.Ipc
open Krepi.Statements.Ipc.Objects (refOf tableOf)
open Krepi.Statements.Ipc.Caps (entryRefOf)
open Krepi.Proofs.Objects.Refinement (spec_iff spec_of_eq)
open Krepi.Proofs.Ipc.Refinement.ObjectsLemmas
  (branch_ok branch_err from_residual_err refOf_slot_toNat)
open Krepi.Proofs.Ipc.Refinement.RelationLemmas
open Krepi.Proofs.Ipc.Refinement.SpecLemmas (LiveAt chargedState block_fwd queueCall_view)

namespace Krepi.Proofs.Ipc.Refinement.EntryLemmas

variable {I : ipc.Ipc} {c c₁ : ipc.IpcCopies} {w : waits.Waits} {wc wc' : waits.WaitCopies}
  {q : scheduler.RunQueues} {l : ledger.Ledger} {t : objects.ObjectTable} {ws : objects.WriteSet}
  {B : WriteSet} {s s' : State} {F F' : Nat → ipc.Endpoint} {V V' : View} {x : ipc.Reply}
  {e : ipc.Endpoint} {entry : capabilities.EntryRef} {b ep : objects.ObjectRef} {dl now : U64}
  {k : Bool}

/-! ## The function on every path -/

/-- The thread that `source_ready` gives, none with an error. -/
def wokenOf : core.result.Result (Option objects.ObjectRef) waits.WaitsError →
    Option objects.ObjectRef
  | .Ok o => o
  | .Err _ => none

/-- `queue_call` on every path: an error of `source_ready` counts as no thread, that of
`wake` and that of `suspend` end the function. -/
theorem queue_call_eq (c : ipc.IpcCopies) (w : waits.Waits) (wc : waits.WaitCopies)
    (q : scheduler.RunQueues) (l : ledger.Ledger) (t : objects.ObjectTable)
    (ws : objects.WriteSet) (x : ipc.Reply) (e : ipc.Endpoint) (entry : capabilities.EntryRef)
    (dl now : U64) : ipc.waiting.queue_call c w wc q l t ws x e entry dl now = (do
      let (a, wc₁, t₁, b₁, ws₁) ← waits.source_ready w wc t ws e.endpoint e.bound
      let (r₁, q₁, t₂, b₂, ws₂) ← ipc.waiting.wake q l t₁ ws₁ (wokenOf a) now
      match r₁ with
      | .Err y => ok (.Err y, c, wc₁, q₁, l, t₂, reborrow t fun x => b₁ (reborrow t₁ b₂ x), ws₂)
      | .Ok _ => do
        let (r₂, wc₂, q₂, l₂, t₃, b₃, ws₃) ← ipc.waiting.suspend w wc₁ q₁ l t₂ ws₂ x.thread .Call
          e.endpoint entry (x.transfer.map (·.source)) dl now
        match r₂ with
        | .Err y => ok (.Err y, c, wc₂, q₂, l₂, t₃,
            reborrow t fun x => b₁ (reborrow t₁ (fun x => b₂ (reborrow t₂ b₃ x)) x), ws₃)
        | .Ok _ => do
          let (c', wc₃, ws₄) ← ipc.waiting.push c w wc₂ t₃ ws₃ e x.thread.slot
          ok (.Ok (), c', wc₃, q₂, l₂, t₃, reborrow t fun x => b₁ (reborrow t₁ (fun x =>
            b₂ (reborrow t₂ (fun x => b₃ (reborrow t₃ id x)) x)) x), ws₄)) := by
  have hw : ∀ a, ipc.waiting.waiter a = ok (wokenOf a) := waiter_eq
  unfold ipc.waiting.queue_call
  congr 1; funext ⟨a, wc₁, t₁, b₁, ws₁⟩
  simp only [uncurry_apply_pair, hw, source_of_eq, bind_ok]
  congr 1; funext ⟨r₁, q₁, t₂, b₂, ws₂⟩
  cases r₁ with
  | Err _ => simp only [uncurry_apply_pair, branch_err, from_residual_err, bind_ok]; rfl
  | Ok _ =>
    simp only [uncurry_apply_pair, branch_ok, bind_ok]
    congr 1; funext ⟨r₂, wc₂, q₂, l₂, t₃, b₃, ws₃⟩
    cases r₂ with
    | Err _ => simp only [uncurry_apply_pair, branch_err, from_residual_err, bind_ok]; rfl
    | Ok _ => simp only [uncurry_apply_pair, branch_ok, bind_ok]; rfl

/-! ## The bound thread -/

theorem registered_iff :
    (registeredAt w wc b ep).isSome = true ↔ refOf ep ∈ endpointsOf w wc b := by
  unfold registeredAt endpointsOf
  rw [List.find?_isSome, List.mem_filterMap]
  refine exists_congr fun p => and_congr_right fun _ => ?_
  cases heldAt w wc b p with
  | none => simp
  | some y => cases hy : y.source.kind <;> simp [hy]

theorem waitSet_of_woken {o r : Krepi.Spec.Objects.ObjectRef} (h : wokenBySet s o r = true) :
    ∃ eps, (s.waitAt r.slot.toNat).kind = .waitSet eps := by
  unfold wokenBySet at h
  split at h
  · exact ⟨_, ‹_›⟩
  · cases h

/-- Of a live bound thread the code and the state tell alike whether the call wakes it. -/
theorem woken_iff (h : ThreadsStand (viewOf I c w wc q) s) (hl : s.liveThread (refOf b) = true) :
    wokenBySet s (refOf ep) (refOf b) = true ↔
      (waitFor w wc b).kind = .WaitSet ∧ (registeredAt w wc b ep).isSome = true := by
  have hk : kindVal (endpointsOf w wc) (waitFor w wc b) = (s.waitAt b.slot.val).kind :=
    (SlotRepr.waitFor (h.at_ref hl)).1
  have ho : (waitFor w wc b).kind = .WaitSet → (waitFor w wc b).thread = b := by
    unfold waitFor
    by_cases ho : refOf (rawWait w wc b.slot.val).wait.thread = refOf b <;>
      simp only [ho, ↓reduceIte]
    · exact fun _ => refOf_inj.1 ho
    · simp [NEW]
  rw [wokenBySet, refOf_slot_toNat, ← hk, registered_iff]
  cases hw : (waitFor w wc b).kind with
  | WaitSet => simp [kindVal, hw, ho hw]
  | _ => simp [kindVal, hw]

/-- What the threads have registered stays with the sources of their wait sets. -/
theorem endpointsOf_sets (h : SetsKept w wc wc') : endpointsOf w wc' = endpointsOf w wc := by
  have hb : ∀ a : Option waits.Registered, (a.bind fun y => match y.source.kind with
      | .Endpoint => some (refOf y.source.object)
      | .Notification => none) = (a.map (·.source)).bind fun y => match y.kind with
      | .Endpoint => some (refOf y.object)
      | .Notification => none := by rintro (_ | _) <;> rfl
  funext r
  obtain ⟨h1, h2⟩ := h r.slot.val
  refine congrArg (List.filterMap · _) (funext fun p => (hb _).trans
    ((congrArg (Option.bind · _) ?_).trans (hb _).symm))
  unfold heldAt
  dsimp only
  rw [h1]
  split
  · exact h2 p
  · rfl

/-- The wait records `f'` and the scheduling states `z'` after `source_ready` and `wake`
of the bound thread `b`, which was woken when `k`: another record may have changed its
links in the queue of a notification that it waits on. -/
structure Woken (f f' : Nat → waits.WaitRecord)
    (z z' : Nat → objects.ObjectRef × scheduler.RunState) (b : objects.ObjectRef) (k : Bool) :
    Prop where
  wait : k = true → f' b.slot.val = endedWait (f b.slot.val) none
  other : ∀ j, ¬(j = b.slot.val ∧ k = true) → (f' j).wait = (f j).wait ∧
    ((f' j).queue = (f j).queue ∨ (f j).wait.kind = .Notification)
  run : z' = if k then put z b.slot.val (b, .Ready) else z

private theorem mem_wokenKeys (ho : (rawWait w wc b.slot.val).wait.thread = b)
    {y : Krepi.Spec.Objects.Key} :
    y ∈ wokenKeys w wc b.slot.val ↔ y ∈ [T b.slot.val, REC] ∨
      y ∈ T b.slot.val :: noticeKeys w wc b ++ deadlineKeys (rawWait w wc b.slot.val).wait := by
  simp only [wokenKeys, ho, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  tauto

/-- `source_ready` and `wake`: the bound thread ready with its completion when the state
wakes it, and otherwise nothing. -/
theorem wake_bound (hU : Usize64) (hR : WaitsSourceReady) (hE : SchedulerEnqueue)
    (h : Parts I c w wc q l t ws B s) (hT : SameLive t s .thread) (hN : Times s now.val)
    (hk : wokenBySet s (refOf ep) (refOf b) = k)
    (hb : k = true → s.liveThread (refOf b) = true ∧ WaitSetLinked w wc b ∧
      Room B (wokenKeys w wc b.slot.val) 1) :
    ∃ a wc₁ b₁ ws₁ q₁ b₂ ws₂ B₂, ∃ near : List Nat,
      waits.source_ready w wc t ws ep b = ok (a, wc₁, t, b₁, ws₁) ∧ TableKept t t b₁ ∧
      ipc.waiting.wake q l t ws₁ (wokenOf a) now = ok (.Ok (), q₁, t, b₂, ws₂) ∧
      TableKept t t b₂ ∧ near.length ≤ (if k then 1 else 0) ∧
      Staging t ws ws₂ B B₂ ((if k then wokenKeys w wc b.slot.val else []) ++ near.map T) ∧
      WaitsHeld wc₁ B₂ ∧ RunHeld q₁ B₂ ∧ RunRest q q₁ ∧
      q₁.copies.record.current = q.copies.record.current ∧
      Woken (waitView w wc) (waitView w wc₁) (runView q) (runView q₁) b k ∧
      if k then SetsKept w wc wc₁ ∧ ∃ (p : Nat) (report : U64),
        registeredAt w wc b ep = some p ∧ report.val.testBit p ∧
          wc₁.completion = some ⟨b, .Success
            (Std.Array.make 5#usize [report, 0#u64, 0#u64, 0#u64, 0#u64]), .Six⟩
      else wc₁ = wc := by
  have hA := hR hU w wc t ws B ep b h.waitsHeld.shaped h.waitsHeld.staged h.buffered.repr
  cases k with
  | false =>
    have hn : ¬Live t b ∨ (waitFor w wc b).kind ≠ .WaitSet ∨ registeredAt w wc b ep = none := by
      refine Classical.byContradiction fun hn => ?_
      simp only [not_or, ne_eq, Classical.not_not] at hn
      obtain ⟨h1, h2, h3⟩ := hn
      have hl : s.liveThread (refOf b) = true := by
        rw [Live, hT] at h1; revert h1; unfold State.liveThread isOk
        cases s.table.resolve (refOf b) .thread <;> exact id
      have := (woken_iff (ep := ep) h.threads hl).2 ⟨h2, Option.isSome_iff_ne_none.2 h3⟩
      rw [hk] at this; cases this
    obtain ⟨⟨a, wc₁, t₁, b₁, ws₁⟩, he, h1, h2, ht, ha⟩ := spec_iff.1 (hA.2 hn)
    obtain rfl : t = t₁ := ht.1.symm
    obtain ⟨rfl, rfl⟩ : wc₁ = wc ∧ ws₁ = ws := ⟨h1, h2⟩
    have ha : wokenOf a = none := by rcases ha with rfl | ⟨_, rfl⟩ <;> rfl
    exact ⟨a, _, b₁, _, q, _, _, B, [], he, ht, by rw [ha]; exact wake_eq none now,
      tableKept_refl t, Nat.le_refl 0, .refl h.buffered, h.waitsHeld, h.runHeld, ⟨rfl, rfl, rfl⟩,
      rfl, ⟨nofun, fun _ _ => ⟨rfl, .inl rfl⟩, rfl⟩, rfl⟩
  | true =>
    obtain ⟨hl, hL, hRm⟩ := hb rfl
    obtain ⟨h2, h3⟩ := (woken_iff h.threads hl).1 hk
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 h3
    have hs := h.threads.at_ref hl
    have hn : (s.threadAt b.slot.val).wait.kind ≠ .none := by
      obtain ⟨eps, he⟩ := waitSet_of_woken hk
      rw [refOf_slot_toNat] at he
      exact fun hn => by cases hn.symm.trans he
    have ho : (rawWait w wc b.slot.val).wait.thread = b := refOf_inj.1 (hs.waiting hn).2.1
    obtain ⟨c1, c2, c3, -⟩ := hs.code hn
    have hi := Nat.lt_of_lt_of_le (liveThread_reads hl).2.2.1 h.threads.le
    have hK := fun y => mem_wokenKeys (y := y) ho
    have hR₁ := Room.mono (m := 0) hRm (fun y hy => .inr ((hK y).2 (.inr hy))) (Nat.zero_le _)
    have hA := hA.1 p hi (live_of hT hl) h2 hp hL
    simp only [show waitFor w wc b = (rawWait w wc b.slot.val).wait by
      simp only [waitFor, ho, ↓reduceIte]] at hA
    obtain ⟨⟨a, wc₁, t₁, b₁, ws₁⟩, he, h1, ht, ⟨links, hrec⟩, ⟨report, hbit, hcp⟩, hset, hoth, hS,
      a1, a2⟩ := spec_iff.1 (hA hR₁)
    obtain rfl : t = t₁ := ht.1.symm
    obtain rfl : a = _ := h1
    have g := staged_of h.buffered hS hR₁
    obtain ⟨cr, hcr, -⟩ := h.ledger.available hU hT hN ⟨rfl, rfl⟩ hl
    obtain ⟨⟨r, q₁, t₂, b₂, ws₂⟩, he', h1', ht', B₂, near, hnr, g', hr', hz, hq, hcur⟩ :=
      spec_iff.1 (wake_spec hU hE g.buffered (h.runHeld.mono g.sub) hi
        (Prod.ext (refOf_inj.1 c1) c2) true (fun _ => ⟨cr, hcr⟩) fun _ => g.room (M := []) hRm
          (fun y hy => .inr (.inl ((hK y).2 (.inr hy))))
          (fun y hy => .inr (.inl ((hK y).2 (.inl hy)))) (Nat.le_refl 1))
    obtain rfl : t = t₂ := ht'.1.symm
    obtain rfl : r = _ := h1'
    refine ⟨_, wc₁, b₁, ws₁, q₁, b₂, ws₂, B₂, near, he, ht, he', ht', hnr,
      ⟨⟨g'.buffered, fun y => ?_, (g.trans g').kept⟩, (g.trans g').result⟩,
      WaitsHeld.mono ⟨a1, a2⟩ g'.sub, hr', hq, hcur, ⟨fun _ => ?_, fun j hj => ?_, hz⟩,
      (ite_eq_left rfl).mpr ⟨hset, p, report, hp, hbit, hcp.trans
        (by rw [show (rawWait w wc b.slot.val).wait.form = .Six from c3])⟩⟩
    · rw [(g.trans g').keys]
      exact or_congr_right (List.mem_append.trans ((or_congr_right List.mem_append).trans
        (or_left_comm.trans (or_assoc.symm.trans
          ((or_congr_left (hK y).symm).trans List.mem_append.symm)))))
    · simp only [waitView, hrec]; rfl
    · obtain ⟨h1, h2⟩ := hoth j fun h => hj ⟨h, rfl⟩
      exact ⟨bare_wait_iff.2 h1, h2⟩

/-! ## The specification -/

/-- The call of the current thread that joins a queue succeeds: only the stop of the caller
could fail. -/
private theorem queueCall_fwd {d : Dispatch} {p : Party}
    (hp : ThreadPoolsAgree s.ledger.state.table s.caps.objects) (hd : s.dispatch = some d)
    (hk : p.thread.slot.toNat = d.thread) (ht : LiveAt s d.thread) (ho : DispatchOwnerLive s)
    (f : Found) (m : Words) (y : Option QueuedTransfer) (dl now : UInt64) :
    ∃ s', s.queueCall p f m y dl now = .ok (s', .blocked) ∧ s'.caps = s.caps ∧
      s'.ledger = (chargedState s d now).ledger ∧ s'.dispatch = none ∧
      s'.endpoints.length = s.endpoints.length ∧ s'.threads.length = s.threads.length := by
  have h1 := fun u : State => CallQueueLemmas.pushQueue_frame u f.object.slot.toNat d.thread
  have h2 := fun u : State => CallFrameLemmas.sourceReady_frame u f.object
    (s.endpointAt f.object.slot.toNat).bound.slot.toNat
  unfold State.queueCall
  dsimp only
  rw [hk]
  generalize hu : State.sourceReady _ _ _ = u
  have h3 : u.caps = s.caps ∧ u.ledger = s.ledger ∧ u.dispatch = s.dispatch ∧
      u.endpoints.length = s.endpoints.length ∧ u.threads.length = s.threads.length := by
    subst hu
    exact ⟨(h2 _).1.trans (h1 _).1, (h2 _).2.1.trans (h1 _).2.1,
      (h2 _).2.2.2.1.trans (h1 _).2.2.1,
      (congrArg List.length (h2 _).2.2.1).trans (h1 _).2.2.2.2.1,
      (h2 _).2.2.2.2.trans ((h1 _).2.2.2.1.trans
        ((List.length_set ..).trans (List.length_set ..)))⟩
  obtain ⟨uc, ul, ue, ut, ud⟩ := u
  dsimp only at h3
  obtain ⟨rfl, rfl, rfl, l1, l2⟩ := h3
  rw [block_fwd (s := ⟨s.caps, s.ledger, ue, ut, s.dispatch⟩) (d := d) hp hd ht ho]
  exact ⟨_, rfl, rfl, rfl, rfl, l1, (List.length_set ..).trans l2⟩

/-! ## The relation -/

/-- A record that waits on a notification may change its links. -/
private theorem kept_slot {sets : objects.ObjectRef → List Krepi.Spec.Objects.ObjectRef}
    {own : Krepi.Spec.Objects.ObjectRef} {live : Bool} {y y' : waits.WaitRecord}
    {z : objects.ObjectRef × scheduler.RunState} {u : ThreadSlot}
    (h : SlotRepr sets own live x y z u) (hc : u.reply.call = .queued → u.wait.kind = .call)
    (hw : y'.wait = y.wait) (hl : y'.queue = y.queue ∨ y.wait.kind = .Notification) :
    SlotRepr sets own live x y' z u := by
  obtain ⟨a, m⟩ := y'
  obtain rfl : a = y.wait := hw
  refine h.links (p := u.wait.prev) (n := u.wait.next) (fun hq => by rw [hc hq]; nofun) m
    fun hq h1 h2 => ?_
  rcases (show m = y.queue ∨ _ from hl) with rfl | hl
  · exact ⟨h1, h2⟩
  · have hk := congrArg WaitRecord.kind (h.queued hq (by rw [hc hq]; nofun)).2
    rw [hc hq] at hk
    simp [waitVal, kindVal, hl] at hk

/-- Each wait record after the wait `y` of slot `i` has begun and `i` has joined the queue
behind another thread `o`. -/
private theorem pushed_at {f : Nat → waits.WaitRecord} {y : waits.WaitRecord} {o : Option U32}
    {i : U32} (hi : i.val < 256) (ho : ∀ a, o = some a → a.val ≠ i.val ∧ a.val < 256) (j : Nat) :
    pushed (put f i.val y) o i j = if j = i.val then { y with queue := ⟨o, none⟩ }
      else if o.map (·.val) = some j then { f j with queue := { (f j).queue with next := some i } }
      else f j := by
  unfold pushed relinked linkPrev
  dsimp only
  by_cases hj : j = i.val
  · subst hj
    rw [put_self hi, ite_eq_left rfl]
    cases o with
    | none => rw [linkNext, put_self hi]
    | some a => rw [linkNext, put_ne (ho a rfl).1.symm, put_self hi]
  · rw [put_ne hj, ite_eq_right hj]
    cases o with
    | none => rw [linkNext, put_ne hj]; simp
    | some a =>
      by_cases ha : a.val = j
      · subst ha
        rw [linkNext, put_self (ho a rfl).2, put_ne hj]; simp
      · rw [linkNext, put_ne (Ne.symm ha), put_ne hj]; simp [ha]

/-- What `State.queueCall` of thread slot `i` leaves of the threads that `Parts` does not say:
the reply record `x` of the caller and the entry `a` of its wait, the results, and of every
other thread what the clause on the receivers reads. -/
structure JoinedQueue (s s' : State) (i : Nat) (x : ipc.Reply)
    (a : Krepi.Spec.Capabilities.EntryRef) : Prop where
  reply : s'.replyAt i = replyVal x
  kind : (s'.waitAt i).kind = .call
  entry : (s'.waitAt i).entries.head? = some a
  results : ∀ j, (s'.threadAt j).results = (s.threadAt j).results
  other : ∀ j ≠ i, s'.replyAt j = s.replyAt j ∧ (s'.waitAt j).entries = (s.waitAt j).entries ∧
    ((s'.waitAt j).kind = .receive → (s.waitAt j).kind = .receive)

/-- The records after the call against `State.queueCall`, and what stays: `f₁` and `z₁` are
those after `source_ready` and `wake`. -/
private theorem queued_stands (hE : EndpointsStand F s) (hT : ThreadsStand V s)
    (hQ : s.QueuesLinked) (hC : s.CallsWait) (hl : s.liveThread (refOf x.thread) = true)
    (hd : s.dispatch.map (·.thread) = some x.thread.slot.val)
    (hrun : (s.threadAt x.thread.slot.val).run = .running)
    (hep : isOk (s.table.resolve (refOf e.endpoint) .endpoint) = true)
    (he : endpointVal e = s.endpointAt e.endpoint.slot.val) {p : Party}
    (hp : p.thread = refOf x.thread) {f : Found}
    (hf : f.object = refOf e.endpoint ∧ f.entry = entryRefOf entry)
    (hx : replyVal x = { s.replyAt x.thread.slot.val with
      call := .queued, badge := f.badge, words := wordsOf x.message,
      transfer := x.transfer.map queuedTransferOf })
    (hk : wokenBySet s (refOf e.endpoint) (refOf e.bound) = k)
    (hb : k = true → s.liveThread (refOf e.bound) = true)
    (hkb : ¬(x.thread.slot.val = e.bound.slot.val ∧ k = true)) {g : U64}
    (hg : word64 g = (s.waitAt x.thread.slot.val).generation + 1)
    {f₁ : Nat → waits.WaitRecord} {z₁ : Nat → objects.ObjectRef × scheduler.RunState}
    (hW : Woken V.wait f₁ V.run z₁ e.bound k)
    (hF : F' = put F e.endpoint.slot.val (withLast e x.thread.slot))
    (hV : V'.sets = V.sets ∧ V'.reply = put V.reply x.thread.slot.val x)
    (hy : V'.wait = pushed (put f₁ x.thread.slot.val
      (begunWait x.thread .Call e.endpoint entry (x.transfer.map (·.source)) g dl)) e.last
        x.thread.slot)
    (hz : V'.run = put z₁ x.thread.slot.val ((z₁ x.thread.slot.val).1, .Blocked)) {u : UInt64}
    (hs : s.queueCall p f (wordsOf x.message) (x.transfer.map queuedTransferOf) (word64 dl) u =
      .ok (s', .blocked))
    (hn : s'.endpoints.length = s.endpoints.length)
    (hm : s'.threads.length = s.threads.length) :
    EndpointsStand F' s' ∧ ThreadsStand V' s' ∧ (∀ j, Moved F F' V V' s s' j) ∧
      JoinedQueue s s' x.thread.slot.val x f.entry := by
  subst hF
  obtain ⟨t1, t2, t3, -⟩ := liveThread_reads hl
  obtain ⟨e1, e2, e3, -⟩ := endpoint_reads hep
  have hi := Nat.lt_of_lt_of_le t3 hT.le
  obtain ⟨-, hzk, -, hw⟩ := (hT.at_ref hl).running (by rw [hrun]; nofun)
  have hcall : ∀ j, (s.replyAt j).call = .queued → (s.waitAt j).kind = .call := fun j hj =>
    (hC j (Nat.lt_of_lt_of_eq (PropStepLemmas.lt_length (.inl (by rw [hj]; nofun))) hT.len)).1.1
      (by rw [hj]; nofun)
  have hq := QueueLemmas.queueOk_of_linked (hQ.1 _ e3)
  have hlast : ∀ a, e.last.map (·.val) = some a →
      (s.replyAt a).call = .queued ∧ a < s.threads.length := fun a ha => by
    have hm := (SpecLemmas.queue_last hq).2 a (by rw [← he]; exact ha)
    exact ⟨(hq.queued a hm).1, (SpecLemmas.queue_mem hq hm).2⟩
  obtain ⟨v1, -, v3, v4⟩ := queueCall_view hs (by rw [hp, refOf_slot_toNat])
    (by rw [hf.1, refOf_slot_toNat]) (Nat.lt_of_lt_of_eq t3 hT.len.symm)
    (Nat.lt_of_lt_of_eq e3 hE.len.symm)
    (fun a ha => (hlast a (by rw [← he] at ha; exact ha)).2) hd
  have htr : (x.transfer.map queuedTransferOf).map (·.source) =
      (x.transfer.map (·.source)).map entryRefOf := by cases x.transfer <;> rfl
  rw [← he, hf.1, hf.2, ← hx, htr,
    show (endpointVal e).bound.slot.toNat = e.bound.slot.val from refOf_slot_toNat _,
    show wokenBySet s (refOf e.endpoint) (endpointVal e).bound = k from hk] at v4
  have hA := (v4 _).trans (ite_eq_left rfl)
  have hY := fun j => (congrFun hy j).trans (pushed_at hi (fun a ha => by
    obtain ⟨h1, h2⟩ := hlast a.val (by rw [ha]; rfl)
    refine ⟨fun h => ?_, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_eq h2 hT.len) hT.le⟩
    cases (hcall _ (h ▸ h1)).symm.trans hw) j)
  have o3 : ∀ j, ¬(j = e.bound.slot.val ∧ k = true) → z₁ j = V.run j := fun j hj => by
    rw [hW.run]
    cases k
    · rfl
    · exact put_ne fun h => hj ⟨h, rfl⟩
  have key : ∀ j, SlotRepr V.sets (s.threadRef j) (threadLive s j) (V'.reply j) (V'.wait j)
        (V'.run j) (s'.threadAt j) ∧
      Moved F F V V' s s' j ∧ (s'.threadAt j).results = (s.threadAt j).results ∧
      (j ≠ x.thread.slot.val →
        s'.replyAt j = s.replyAt j ∧ (s'.waitAt j).entries = (s.waitAt j).entries ∧
          ((s'.waitAt j).kind = .receive → (s.waitAt j).kind = .receive)) := fun j => by
    by_cases hj : j = x.thread.slot.val
    · subst hj
      have r3 := (hY _).trans (ite_eq_left rfl)
      refine ⟨?_, ⟨.inl rfl, .inr ?_, .inr ?_, fun h => ?_, fun h => ?_⟩,
        congrArg (·.results) hA, fun h => absurd rfl h⟩
      · rw [r3, hA, hV.2, hz, put_self hi, put_self hi, ← t1, t2]
        exact SlotRepr.begun ⟨e.last, none⟩ _ rfl rfl (by rw [hx]; rfl) rfl
          (by rw [o3 _ hkb]; exact hzk) (.inl ⟨rfl, rfl⟩) hg
      · rw [hV.2, put_self hi]; exact ⟨t1, hl⟩
      · rw [r3]; exact ⟨t1, hl⟩
      · cases ((congrArg (·.wait.kind) hA).symm.trans (h.trans hw) : WaitKind.call = .none)
      · cases ((congrArg (·.run) hA).symm.trans (h.trans hrun) :
          Krepi.Spec.Ipc.RunState.blocked = .running)
    · have r1 : V'.reply j = V.reply j := by rw [hV.2, put_ne hj]
      have r2 : V'.run j = z₁ j := by rw [hz, put_ne hj]
      have r3 := (hY j).trans (ite_eq_right hj)
      have hB := (v4 j).trans (ite_eq_right hj)
      by_cases hjb : j = e.bound.slot.val ∧ k = true
      · obtain ⟨rfl, rfl⟩ := hjb
        have hB := hB.trans (ite_eq_left ⟨rfl, rfl⟩)
        have b1 := (liveThread_reads (hb rfl)).1
        obtain ⟨eps, hk⟩ := waitSet_of_woken hk
        rw [refOf_slot_toNat] at hk
        have hn : (s.threadAt e.bound.slot.val).wait.kind ≠ .none := fun h => by
          cases h.symm.trans hk
        have hcq : (s.threadAt e.bound.slot.val).reply.call ≠ .queued := fun h => by
          cases (hcall _ h).symm.trans hk
        obtain ⟨c1, -, -, c4⟩ := (hT.slot _).code hn
        have c4 : (s.waitAt e.bound.slot.val).pause = none := c4
        have r3 := (r3.trans (ite_eq_right fun h => hcq (hlast _ h).1)).trans (hW.wait rfl)
        have r2 : V'.run e.bound.slot.val = (e.bound, .Ready) := r2.trans (by
          rw [hW.run]
          exact put_self (Nat.lt_of_lt_of_le (liveThread_reads (hb rfl)).2.2.1 hT.le))
        have hwt := ((hT.slot _).waiting hn).2.1
        refine ⟨?_, ⟨.inl rfl, .inl r1, .inr ?_, fun h => ?_, fun h => absurd
          ((hT.slot _).running fun h' => ?_).2.2.2 hn⟩, congrArg (·.results) hB, fun _ =>
          ⟨congrArg (·.reply) hB, congrArg (·.wait.entries) hB, fun h => ?_⟩⟩
        · have hs := (hT.slot e.bound.slot.val).ended hn hcq none true
            (s.threadAt e.bound.slot.val).results
          simp only [↓reduceIte, show (V.run e.bound.slot.val).1 = e.bound from
            refOf_inj.1 (c1.trans b1.symm)] at hs
          rw [show (none : Option capabilities.EntryRef).map entryRefOf = _ from c4.symm] at hs
          rw [r1, r2, r3, hB]
          exact hs
        · rw [r3]; exact ⟨hwt, (congrArg s.liveThread (hwt.trans b1.symm)).trans (hb rfl)⟩
        · cases ((congrArg (·.wait.kind) hB).symm.trans (h.trans hk) : WaitKind.none = .waitSet eps)
        · cases ((congrArg (·.run) hB).symm.trans (h.trans h') :
            Krepi.Spec.Ipc.RunState.ready = .blocked)
        · cases ((congrArg (·.wait.kind) hB).symm.trans h : WaitKind.none = .receive)
      · have hB := hB.trans (ite_eq_right hjb)
        obtain ⟨o1, o2⟩ := hW.other j hjb
        have r2 := r2.trans (o3 j hjb)
        have hs := kept_slot (hT.slot j) (hcall j) o1 o2
        obtain ⟨n1, ⟨n, n2⟩, n3⟩ : (V'.wait j).wait = (f₁ j).wait ∧ (∃ n, s'.threadAt j =
            { s.threadAt j with wait := { s.waitAt j with next := n } }) ∧
            SlotRepr V.sets (s.threadRef j) (threadLive s j) (V.reply j) (V'.wait j) (V.run j)
              (s'.threadAt j) := by
          by_cases ha : e.last.map (·.val) = some j
          · rw [r3.trans (ite_eq_left ha), hB.trans (ite_eq_left ha)]
            exact ⟨rfl, ⟨_, rfl⟩, hs.links (p := (s.waitAt j).prev) (n := some x.thread.slot.val)
              (fun hq h => by cases (hcall j hq).symm.trans h) _ fun _ h1 _ => ⟨h1, rfl⟩⟩
          · rw [r3.trans (ite_eq_right ha), hB.trans (ite_eq_right ha)]
            exact ⟨rfl, ⟨(s.waitAt j).next, rfl⟩, hs⟩
        exact ⟨by rw [r1, r2]; exact n3, ⟨.inl rfl, .inl r1, .inl (n1.trans o1),
          fun _ => congrArg (·.kind) (n1.trans o1), fun _ => r2⟩, congrArg (·.results) n2,
          fun _ => ⟨congrArg (·.reply) n2, congrArg (·.wait.entries) n2,
            fun h => (congrArg (·.wait.kind) n2).symm.trans h⟩⟩
  have hu := CallQueueLemmas.pushQueue_frame s e.endpoint.slot.val x.thread.slot.val
  have ho : ∀ {a : State}, a.caps = s.caps → PoolsKept a.table s'.table := fun {a} ha => by
    rw [State.table, State.table, ha, v1]; exact poolsKept_refl _
  refine ⟨(push_stands (i := x.thread.slot) hE hT (fun j hj => by rw [hcall j hj]; nofun) hep he
    (SpecLemmas.queue_last hq).1).1.congr (ho hu.1) (hn.trans hu.2.2.2.2.1.symm) fun j => by
      rw [v3, CallQueueLemmas.pushQueue_endpointAt (Nat.lt_of_lt_of_eq e3 hE.len.symm)],
    hT.of_slots (ho rfl) hm fun j _ => by rw [hV.1]; exact (key j).1,
    fun j => ⟨?_, (key j).2.1.reply, (key j).2.1.wait, (key j).2.1.kind, (key j).2.1.run⟩,
    ⟨congrArg (·.reply) hA, congrArg (·.wait.kind) hA,
      (congrArg (·.wait.entries.head?) hA).trans (congrArg some hf.2.symm),
      fun j => (key j).2.2.1, fun j => (key j).2.2.2⟩⟩
  by_cases hj : j = e.endpoint.slot.val
  · subst hj
    rw [put_self (Nat.lt_of_lt_of_le e3 hE.le)]
    exact .inr ⟨e1, e2⟩
  · exact .inl (put_ne hj)

/-! ## The step of the call -/

private theorem Idle.congr {th : objects.ObjectRef} {n : UInt64} (h : Idle w wc th n)
    (hv : (waitView w wc' th.slot.val).wait = (waitView w wc th.slot.val).wait) :
    Idle w wc' th n := by
  obtain ⟨d, hd⟩ : ∃ d, waitFor w wc' th = { waitFor w wc th with deadlines := d } := by
    obtain ⟨d, hd⟩ := bare_wait_iff.1 hv
    unfold waitFor
    rw [hd]
    dsimp only
    split
    · exact ⟨_, rfl⟩
    · exact ⟨NEW.deadlines, rfl⟩
  exact ⟨h.lt, by rw [hd]; exact h.kind, by rw [hd]; exact h.pause,
    by rw [hd]; exact h.generation, h.next⟩

/-- The keys of a call that joins a queue, step by step: `W` are those of the bound thread, `N`
that of its neighbour in a run queue and `D` those of the deadline. -/
private theorem queued_keys {i j : Nat} {o : Option U32}
    (ho : (s.endpointAt j).last = o.map (·.val)) (W N D : List Krepi.Spec.Objects.Key)
    (y : Krepi.Spec.Objects.Key) :
    (y ∈ T i :: chargeItems s → y ∈ queuedKeys s i j [] ++ W) ∧
      (y ∈ linkKeys i j [o] → y ∈ queuedKeys s i j [] ++ W) ∧
      (y ∈ W ++ N ++ (T i :: D ++ chargeItems s) → y ∈ queuedKeys s i j [] ++ W ∨ y ∈ N ++ D) ∧
      (y ∈ W ++ N ++ (T i :: D ++ chargeItems s) ++ linkKeys i j [o] ↔
        y ∈ queuedKeys s i j D ++ W ++ N) := by
  simp only [queuedKeys, mem_pushKeys, ho, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false]
  tauto

/-- The thread slots of a charge are among them. -/
private theorem charged_keys {d : Dispatch} (hd : s.dispatch = some d) {i j : Nat}
    {D : List Krepi.Spec.Objects.Key} (a : Nat) (ha : a ∈ [d.owner.slot.toNat, i]) :
    T a ∈ queuedKeys s i j D := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> simp [queuedKeys, chargeItems, hd]

/-- `queue_call` of the running thread, whose deadline has not passed, at a live endpoint
without a receiver: `State.queueCall`, which succeeds. The reply record `x` of the caller is
written in the copies `c₁`, and its key not yet staged. -/
theorem queue_call_spec (hU : Usize64) (hB : WaitsBegin) (hR : WaitsSourceReady)
    (hS : SchedulerBlock) (hE : SchedulerEnqueue) (h : Parts I c w wc q l t ws B s)
    (hc : IpcHeld c₁ (T x.thread.slot.val :: B.keys))
    (hc₁ : rawReply I c₁ = put (rawReply I c) x.thread.slot.val x)
    (hc₂ : rawEndpoint I c₁ = rawEndpoint I c) (hT : SameLive t s .thread)
    (hO : DispatchOwnerLive s) (hN : Times s now.val) (hQ : s.QueuesLinked) (hC : s.CallsWait)
    {p : Party} (hp : p.thread = refOf x.thread) (hr : Runs s p)
    (hnp : NoPause s x.thread.slot.val) {f : Found}
    (hf : f.object = refOf e.endpoint ∧ f.entry = entryRefOf entry)
    (hx : replyVal x = { s.replyAt x.thread.slot.val with
      call := .queued, badge := f.badge, words := wordsOf x.message,
      transfer := x.transfer.map queuedTransferOf })
    (hep : isOk (s.table.resolve (refOf e.endpoint) .endpoint) = true)
    (he : endpointVal e = s.endpointAt e.endpoint.slot.val) (hrc : e.receiver = none)
    (hb : wokenBySet s (refOf e.endpoint) (refOf e.bound) = true →
      s.liveThread (refOf e.bound) = true ∧ WaitSetLinked w wc e.bound)
    (hg : (s.waitAt x.thread.slot.val).generation.toNat < 2 ^ 64 - 1)
    (hdl : dl.val = 0 ∨ now.val < dl.val) {y : Option QueuedTransfer}
    (hRm : CallRoom w wc s p f y dl B) :
    ipc.waiting.queue_call c₁ w wc q l t ws x e entry dl now ⦃ r c' wc' q' l' t' back ws' =>
      r = .Ok () ∧ TableKept t t' back ∧ ∃ (s' : State) (B' : WriteSet) (near : List Nat),
        let i := x.thread.slot.val
        let woken := wokenBySet s (refOf e.endpoint) (refOf e.bound)
        s.queueCall p f (wordsOf x.message) (x.transfer.map queuedTransferOf) (word64 dl)
          (word64 now) = .ok (s', .blocked) ∧
        near.length ≤ (if woken then 1 else 0) ∧
        Staging t ws ws' B B' (queuedKeys s i e.endpoint.slot.val
          (deadlineKeys (rawWait w wc' i).wait) ++
          (if woken then wokenKeys w wc e.bound.slot.val else []) ++ near.map T) ∧
        Parts I c' w wc' q' l' t ws' B' s' ∧ s'.caps = s.caps ∧ Frame' q q' l l' ∧
        rawReply I c' = put (rawReply I c) i x ∧
        (∀ j, Moved (rawEndpoint I c) (rawEndpoint I c') (viewOf I c w wc q)
          (viewOf I c' w wc' q') s s' j) ∧
        JoinedQueue s s' i x f.entry ∧
        if woken then SetsKept w wc wc' ∧ ∃ (n : Nat) (report : U64),
          registeredAt w wc e.bound e.endpoint = some n ∧ report.val.testBit n ∧
            wc'.completion = some ⟨e.bound, .Success
              (Std.Array.make 5#usize [report, 0#u64, 0#u64, 0#u64, 0#u64]), .Six⟩
        else SourcesKept wc wc' ∧ wc'.completion = wc.completion ⦄ := by
  have hl : s.liveThread (refOf x.thread) = true := hp ▸ hr.1
  have hpk : p.thread.slot.toNat = x.thread.slot.val := by rw [hp, refOf_slot_toNat]
  obtain ⟨-, hd, hrun⟩ := hr
  rw [hpk] at hd hrun
  obtain ⟨t1, -, t3, -⟩ := liveThread_reads hl
  have e3 := (endpoint_reads hep).2.2.1
  have hkn := ((h.threads.at_ref hl).running (by rw [hrun]; nofun)).2.2.2
  have hla : (s.endpointAt e.endpoint.slot.val).last = e.last.map (·.val) := by rw [← he]; rfl
  generalize hW : wokenBySet s (refOf e.endpoint) (refOf e.bound) = k at hb ⊢
  have hRm : Room B (queuedKeys s x.thread.slot.val e.endpoint.slot.val [] ++
      if k then wokenKeys w wc e.bound.slot.val else [])
      ((if dl.val = 0 then 0 else 2) + if k then 1 else 0) := by
    have h3 : (s.endpointAt e.endpoint.slot.val).receiver = none := by
      rw [← he]; exact congrArg (Option.map _) hrc
    have h4 : (s.endpointAt e.endpoint.slot.val).bound = refOf e.bound := by rw [← he]; rfl
    simp only [CallRoom, hpk, hf.1, refOf_slot_toNat, h3, h4, hW] at hRm
    cases k <;> simpa using hRm
  generalize hWk : (if k then wokenKeys w wc e.bound.slot.val else []) = W at hRm
  have hK := queued_keys (i := x.thread.slot.val) hla W
  obtain ⟨a, wc₁, b₁, ws₁, q₁, b₂, ws₂, B₂, near, x1, y1, x2, y2, hn, g1, w1, z1, rr, cu, hWr,
    hcp⟩ := wake_bound (now := now) hU hR hE h hT hN hW fun hk => ⟨(hb hk).1, (hb hk).2,
      Room.mono hRm (fun y hy => .inr (List.mem_append_right _
        (by rwa [← hWk, ite_eq_left hk]))) (by rw [ite_eq_left hk]; exact Nat.le_add_left ..)⟩
  rw [hWk] at g1
  have hkb : ¬(x.thread.slot.val = e.bound.slot.val ∧ k = true) := fun ⟨hj, hk⟩ => by
    obtain ⟨eps, hk⟩ := waitSet_of_woken (hW.trans hk)
    rw [refOf_slot_toNat, ← hj] at hk
    cases hkn.symm.trans hk
  obtain ⟨⟨r, wc₂, q₂, l₂, t₃, b₃, ws₃⟩, x3, rfl, y3, B₃, g, d, hdk, g2, w2, z2, hgn, hv, hz, sk,
    cp, rr2, cu2, hsd, hL, hF⟩ := spec_iff.1 (suspend_spec hU hB hS g1.buffered w1 z1
      (by rw [cu]; exact h.dispatch) h.ledger hT hO hN hl hd
      ((ThreadsStand.idle h.threads hl rfl hkn hnp hg).congr (hWr.other _ hkb).1) .Call e.endpoint
      entry (x.transfer.map (·.source)) hdl (g1.room (M := near.map T) hRm
        (fun y hy => .inr ((List.mem_append.1 hy).imp_left (List.mem_append_right _)))
        (fun y hy => .inr (.inl ((hK [] [] y).1 hy)))
        (by rw [List.length_map, Nat.add_comm]; exact Nat.add_le_add_left hn _)))
  obtain rfl : t = t₃ := y3.1.symm
  have g3 := g1.trans g2
  obtain ⟨⟨c₂, wc₃, ws₄⟩, x4, B₄, hq⟩ := spec_iff.1 (push_spec (w := w) hU g3.buffered
    (hc.mono fun y hy => (g3.keys y).2 ((List.mem_cons.1 hy).symm.imp_right
      fun (hy : y = _) => hy ▸ List.mem_append_right _ (List.mem_append_left _
        List.mem_cons_self))) w2 e x.thread.slot
    (Nat.lt_of_lt_of_le e3 h.endpoints.le)
    (g3.room (M := near.map T ++ deadlineKeys (rawWait w wc₂ x.thread.slot.val).wait) hRm
      (fun y hy => .inr ((hK _ _ y).2.2.1 hy)) (fun y hy => .inr (.inl ((hK [] [] y).2.1 hy)))
      (by
        rw [Nat.add_zero, List.length_append, List.length_map, Nat.add_comm]
        exact Nat.add_le_add hdk hn)))
  have hq' := queue_call_eq c₁ w wc q l t ws x e entry dl now
  simp only [x1, x2, x3, x4, bind_ok, uncurry_apply_pair] at hq'
  have hdt : d.thread = x.thread.slot.val := by rw [hsd] at hd; exact Option.some.inj hd
  obtain ⟨s', hs, i1, i2, i3, i4, i5⟩ := queueCall_fwd h.ledger.pools hsd (hpk.trans hdt.symm)
    (hdt ▸ ⟨t3, t1 ▸ hl⟩) hO f (wordsOf x.message) (x.transfer.map queuedTransferOf) (word64 dl)
    (word64 now)
  have sk' : SourcesKept wc₁ wc₃ := ⟨hq.same.1.trans sk.1, hq.same.2.1.trans sk.2⟩
  have hsets : endpointsOf w wc₃ = endpointsOf w wc := (endpointsOf_kept sk').trans (by
    cases k
    · obtain rfl : wc₁ = wc := hcp; rfl
    · exact endpointsOf_sets (And.left hcp))
  obtain ⟨m1, m2, m3, m4⟩ := queued_stands (V' := viewOf I c₂ w wc₃ q₂) h.endpoints h.threads
    hQ hC hl hd hrun hep he hp hf hx hW (fun hk => (hb hk).1) hkb hgn hWr
    ((hq.endpoint I).trans (by rw [hc₂])) ⟨hsets, (hq.reply I).trans hc₁⟩
    ((congrArg View.wait (hq.view (I := I) (q := q₂))).trans (by rw [hv])) hz hs i4 i5
  have hw3 : (rawWait w wc₃ x.thread.slot.val).wait = (rawWait w wc₂ x.thread.slot.val).wait := by
    rw [hq.wait]; exact relinked_wait ..
  have G := g3.trans hq.staging
  have G : Staging t ws ws₄ B B₄ (queuedKeys s x.thread.slot.val e.endpoint.slot.val
      (deadlineKeys (rawWait w wc₃ x.thread.slot.val).wait) ++ W ++ near.map T) :=
    ⟨⟨G.buffered, fun y => by rw [G.keys, hw3]; exact or_congr_right (hK _ _ y).2.2.2, G.kept⟩,
      G.result⟩
  obtain ⟨j1, j2, j3⟩ := h.ledger.step (c := (chargedState s d (word64 now)).ledger) h.ledgerHeld
    G.toGrown hL hF (fun j hj => List.mem_append_left _ (List.mem_append_left _
      (charged_keys hsd j hj))) ⟨rfl, rfl, _, rfl⟩
  subst hWk
  refine spec_of_eq hq' ⟨rfl, tableKept_wrap (tableKept_comp y1 (tableKept_wrap (tableKept_comp y2
      (tableKept_wrap (tableKept_comp y3 (tableKept_refl t)))))), s', B₄, near, hs, hn, G,
    ⟨G.buffered, G.result.trans (h.objects.trans (congrArg (·.objects) i1.symm)), hq.ipc, hq.waits,
      z2.mono hq.staging.sub, j2, m1, m2, by rw [cu2]; exact ⟨i3, nofun⟩, j1.congr i2 ?_⟩, i1,
    j3.frame ⟨rr2.1.trans rr.1, rr2.2.1.trans rr.2.1, rr2.2.2.trans rr.2.2⟩,
    (hq.reply I).trans hc₁, m3, m4, ?_⟩
  · rw [show s'.table = s.table from congrArg (·.objects) i1]; exact poolsKept_refl _
  · have hcc := hq.same.2.2.2.2.trans cp
    cases k
    · obtain rfl : wc₁ = wc := hcp
      exact ⟨sk', hcc⟩
    · obtain ⟨n1, n, rp, n2, n3, n4⟩ := hcp
      refine ⟨?_, n, rp, n2, n3, hcc.trans n4⟩
      simp only [SetsKept, rawSet, sk'.1] at n1 ⊢
      exact n1

/-- The premise `hb` of `queue_call_spec` for the record that the code reads of a live endpoint: of
an endpoint with another record in its slot the bound thread has no pool, and is not live. -/
theorem bound_linked (hE : EndpointsStand (rawEndpoint I c) s) (hS : SetWaiterBound s)
    (hL : WaitSetsLinked I c w wc s) (hw : s.caps.objects.WellFormed)
    (hep : isOk (s.table.resolve (refOf ep) .endpoint) = true)
    (hk : wokenBySet s (refOf (endpointFor I c ep).endpoint) (refOf (endpointFor I c ep).bound) =
      true) :
    s.liveThread (refOf (endpointFor I c ep).bound) = true ∧
      WaitSetLinked w wc (endpointFor I c ep).bound := by
  obtain ⟨e1, -, e3, -⟩ := endpoint_reads hep
  have hv : refOf (endpointFor I c ep).bound = (s.endpointAt ep.slot.val).bound :=
    congrArg Endpoint.bound (hE.endpointFor hep).2
  have hl : s.liveThread (refOf (endpointFor I c ep).bound) = true := by
    rw [endpointFor_endpoint, hv] at hk
    rw [hv]
    unfold wokenBySet at hk
    split at hk
    · exact hS _ e3 _ ‹_› (e1 ▸ List.contains_iff_mem.1 hk)
    · cases hk
  refine ⟨hl, ?_⟩
  unfold endpointFor at hl ⊢
  split
  · exact hL _ e3
  · rename_i ho
    rw [ite_eq_right ho] at hl
    obtain ⟨h1, -, -, h2⟩ := liveThread_reads hl
    have h1 : 0 = (UInt64.ofNat (s.table.numberNat .thread)).toNat := congrArg (·.pool.toNat) h1
    rw [UInt64.toNat_ofNat_of_lt' h2] at h1
    exact absurd h1 (Nat.ne_of_lt (Nat.lt_of_lt_of_le hw.2.1 (Nat.le_add_right ..)))

end Krepi.Proofs.Ipc.Refinement.EntryLemmas
