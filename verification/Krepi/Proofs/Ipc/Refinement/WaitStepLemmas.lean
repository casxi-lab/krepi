module

public import Krepi.Proofs.Ipc.Refinement.ChecksLemmas
public import Krepi.Proofs.Ipc.Refinement.GrowthLemmas
public import Krepi.Proofs.Ipc.Refinement.LoanSpecLemmas
public import Krepi.Proofs.Ipc.Refinement.PartyLemmas
public import Krepi.Proofs.Ipc.EndQueuedLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Ipc.IpcLedgerLemmas
import Krepi.Proofs.Ipc.Refinement.ConclusionLemmas
import Krepi.Proofs.Ipc.Refinement.LedgerEntryLemmas
import Krepi.Proofs.Ipc.Refinement.StagedLemmas
import Krepi.Proofs.Ipc.Refinement.WaitCopiesLemmas

/-!
# IPC: the beginning and the end of a wait

`ipc.waiting.wake`, `complete` and `suspend`. The equations `wake_eq`,
`complete_eq` and `suspend_eq` give each on every path by the functions of the
waits and of the scheduler that it calls, whose errors it carries. The triples
`wake_spec`, `complete_spec` and `suspend_spec` give the paths that the entries
take, from the assumptions on those functions: the keys staged, the views and the
ledger after. `ThreadsStand.pending` and `ThreadsStand.idle` give their premises on
the records of the thread, and `complete_stands` and `suspend_stands` move the
relation to the state after `State.complete` and after `State.begin` with
`State.block`.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Ipc
open Krepi.Spec.Ipc
open Krepi.Spec.Objects (WriteSet)
open Krepi.Statements Krepi.Statements.Ipc
open Krepi.Statements.Ipc.Objects (refOf tableOf)
open Krepi.Statements.Ipc.Caps (entryRefOf)
open Krepi.Proofs.Ipc.EndQueuedLemmas (wakeTail)
open Krepi.Proofs.Objects.Refinement (spec_iff spec_of_eq word32_toNat word64_toNat)
open Krepi.Proofs.Ipc.Refinement.RelationLemmas
open Krepi.Proofs.Ipc.Refinement.SpecLemmas (LiveAt chargedState ledgerCharge_fwd)

namespace Krepi.Proofs.Ipc.Refinement.EntryLemmas

variable {w : waits.Waits} {wc wc' : waits.WaitCopies} {q : scheduler.RunQueues}
  {l : ledger.Ledger} {t : objects.ObjectTable} {ws ws' : objects.WriteSet} {B B' : WriteSet}
  {th : objects.ObjectRef} {now : U64} {s s' : State} {V : View}
  {L L' : List Krepi.Spec.Objects.Key}

/-! ## The functions on every path -/

/-- The backward function `b` within the borrow of `t` that the translation adds. -/
def reborrow (t : objects.ObjectTable) (b : objects.ObjectTable → objects.ObjectTable) :
    objects.ObjectTable → objects.ObjectTable := fun x =>
  { b x with
    capacities := t.capacities, first := t.first, directory := t.directory,
    counts := t.counts, kernel := t.kernel }

/-- `wake`: nothing without a thread, else `enqueue` with its error. -/
theorem wake_eq (woken : Option objects.ObjectRef) (now : U64) :
    ipc.waiting.wake q l t ws woken now = match woken with
      | none => ok (.Ok (), q, t, reborrow t id, ws)
      | some th => (do
        let (r, q', ws') ← scheduler.enqueue q l t ws th now
        ok (mapResult id .Scheduler r, q', t, reborrow t id, ws')) := by
  cases woken with
  | none => rfl
  | some th => simp only [ipc.waiting.wake, scheduled_eq, bind_ok]; rfl

/-- `complete`: the end of the wait at the generation that the code reads, with its
error, then `wake`. -/
theorem complete_eq (h : WaitsShaped wc) (th : objects.ObjectRef) (o : waits.Outcome) (now : U64) :
    ipc.waiting.complete w wc q l t ws th o now = (do
      let (r, wc', t', b, ws') ← waits.complete w wc t ws th (waitFor w wc th).generation o
      match r with
      | .Ok woken => do
        let (r', q', t₂, b₂, ws₂) ← ipc.waiting.wake q l t' ws' woken now
        ok (r', wc', q', t₂, reborrow t fun x => b (reborrow t' b₂ x), ws₂)
      | .Err e => ok (.Err (.Waits e), wc', q, t', reborrow t b, ws')) := by
  simp only [ipc.waiting.complete, CopiesLemmas.waiting_eq h.1, bind_ok]; rfl

/-- `suspend`: the beginning of the wait with its error, then `block` with its. -/
theorem suspend_eq (th : objects.ObjectRef) (kind : waits.IpcWait) (ep : objects.ObjectRef)
    (entry : capabilities.EntryRef) (tr : Option capabilities.EntryRef) (dl now : U64) :
    ipc.waiting.suspend w wc q l t ws th kind ep entry tr dl now = (do
      let (r, wc', t', b, ws') ← waits.begin w wc t ws th kind ep entry tr dl now
      match r with
      | .Ok _ => do
        let (r', q', l', ws₂) ← scheduler.block q l t' ws' now
        ok (mapResult id .Scheduler r', wc', q', l', t',
          reborrow t fun x => b (reborrow t' id x), ws₂)
      | .Err e => ok (.Err (.Waits e), wc', q, l, t', reborrow t b, ws')) := by
  unfold ipc.waiting.suspend
  congr 1
  funext ⟨r, wc', t', b, ws'⟩
  cases r <;> simp only [uncurry_apply_pair, waited_eq, mapResult, bind_ok, scheduled_eq,
    ObjectsLemmas.branch_ok, ObjectsLemmas.branch_err, ObjectsLemmas.from_residual_err] <;> rfl

/-! ## What the triples share -/

private theorem staging_congr (h : Staging t ws ws' B B' L) (hL : ∀ k, k ∈ L ↔ k ∈ L') :
    Staging t ws ws' B B' L' :=
  ⟨⟨h.buffered, fun k => by rw [h.keys, hL], h.kept⟩, h.result⟩

private theorem linksOnly_view {i : Nat} (h : LinksOnly w wc wc' i) (hi : i < 256)
    {y : waits.WaitRecord} (hy : bare (rawWait w wc' i) = y) :
    waitView w wc' = put (waitView w wc) i y := by
  funext j
  by_cases hj : j = i
  · subst hj; rw [put_self hi]; exact hy
  · obtain ⟨hq, links, hl⟩ := h j hj
    rw [put_ne hj]
    simp only [waitView, bare, hq, hl]

/-- What a thread has registered in its wait set stays with the sources. -/
theorem endpointsOf_kept (h : SourcesKept wc wc') : endpointsOf w wc' = endpointsOf w wc := by
  funext r; unfold endpointsOf heldAt rawSet; rw [h.1]

theorem live_of (hT : SameLive t s .thread) (hr : s.liveThread (refOf th) = true) : Live t th := by
  rw [Live, hT, ← hr]
  unfold State.liveThread isOk
  cases s.table.resolve (refOf th) .thread <;> rfl

/-! ## The end of a wait -/

/-- The record of a wait that has ended with the pause `p`. -/
def endedWait (y : waits.WaitRecord) (p : Option capabilities.EntryRef) : waits.WaitRecord :=
  { y with wait := { y.wait with kind := .None, pause := p } }

/-- The records of the thread `th`, which waits in a call or in a receive. -/
structure Pending (w : waits.Waits) (wc : waits.WaitCopies) (q : scheduler.RunQueues)
    (th : objects.ObjectRef) : Prop where
  lt : th.slot.val < 256
  own : (rawWait w wc th.slot.val).wait.thread = th
  kind : (rawWait w wc th.slot.val).wait.kind = .Call ∨
    (rawWait w wc th.slot.val).wait.kind = .Receive
  form : (rawWait w wc th.slot.val).wait.form = .Six
  run : runView q th.slot.val = (th, .Blocked)

/-- The relation gives the records of a waiting thread. -/
theorem ThreadsStand.pending (h : ThreadsStand V s) (hr : s.liveThread (refOf th) = true)
    (hv : V.wait th.slot.val = waitView w wc th.slot.val)
    (hz : V.run th.slot.val = runView q th.slot.val)
    (hk : (s.waitAt th.slot.val).kind = .call ∨ (s.waitAt th.slot.val).kind = .receive) :
    Pending w wc q th := by
  have hs := h.at_ref hr
  rw [hv, hz] at hs
  have hn : (s.threadAt th.slot.val).wait.kind ≠ .none := fun hn => by
    rcases hk with hk | hk <;> cases hn.symm.trans hk
  obtain ⟨-, ho, hd⟩ := hs.waiting hn
  obtain ⟨c1, c2, c3, -⟩ := hs.code hn
  have hd : kindVal V.sets (rawWait w wc th.slot.val).wait = (s.waitAt th.slot.val).kind :=
    congrArg WaitRecord.kind (dropLinks_mono (c' := .none) nofun hd)
  refine ⟨Nat.lt_of_lt_of_le (liveThread_reads hr).2.2.1 h.le, refOf_inj.1 ho, ?_, c3,
    Prod.ext (refOf_inj.1 c1) c2⟩
  revert hd
  unfold kindVal
  rcases hk with hk | hk <;> rw [hk] <;> split <;> intro hd <;> first
    | exact .inl ‹_› | exact .inr ‹_› | cases hd

/-- `wake` of the blocked thread `th` when `b`: the thread ready. -/
theorem wake_spec (hU : Usize64) (hE : SchedulerEnqueue) (hb : Buffered t ws B) (hr : RunHeld q B)
    (hi : th.slot.val < 256) (hz : runView q th.slot.val = (th, .Blocked)) (b : Bool)
    (hc : b = true → ∃ a, ledger.available l t th now = ok (.Ok a))
    (hR : b = true → Room B [T th.slot.val, REC] 1) :
    ipc.waiting.wake q l t ws (if b then some th else none) now ⦃ r q' t' back ws' =>
      r = .Ok () ∧ TableKept t t' back ∧ ∃ (B' : WriteSet) (near : List Nat),
        near.length ≤ (if b then 1 else 0) ∧
        Staging t ws ws' B B' ((if b then [T th.slot.val, REC] else []) ++ near.map T) ∧
        RunHeld q' B' ∧
        runView q' = put (runView q) th.slot.val (th, if b then .Ready else .Blocked) ∧
        RunRest q q' ∧ q'.copies.record.current = q.copies.record.current ⦄ := by
  cases b with
  | false =>
    have hv := put_eta (f := runView q) (i := th.slot.val)
    rw [hz] at hv
    exact spec_of_eq (wake_eq none now) ⟨rfl, tableKept_refl t, B, [], Nat.le_refl 0, .refl hb, hr,
      hv.symm, ⟨rfl, rfl, rfl⟩, rfl⟩
  | true =>
    obtain ⟨a, ha⟩ := hc rfl
    obtain ⟨⟨r, q', ws'⟩, he, rfl, hq, hcur, -, h1, h2, h3, last, hl, hS, h4, h5⟩ :=
      spec_iff.1 (hE hU q l t ws B th now a hr.shaped hr.staged hb.repr hi (hR rfl) ha
        (congrArg Prod.fst hz) (congrArg Prod.snd hz))
    obtain ⟨near, hn, hL⟩ : ∃ near : List Nat, near.length ≤ 1 ∧
        ∀ k, k ∈ [T th.slot.val, last, REC] ↔ k ∈ [T th.slot.val, REC] ++ near.map T := by
      rcases hl with rfl | ⟨j, rfl⟩
      · exact ⟨[], Nat.zero_le _, fun k => by simp⟩
      · exact ⟨[j], Nat.le_refl _, fun k => by simp; tauto⟩
    have hw := wake_eq (l := l) (q := q) (t := t) (ws := ws) (some th) now
    simp only [he, bind_ok, uncurry_apply_pair] at hw
    refine spec_of_eq hw ⟨rfl, tableKept_refl t, _, near, hn,
      staging_congr (staged_of hb hS ?_) hL, ⟨h4, h5⟩, ?_, hq, hcur⟩
    · exact ObjectsLemmas.room_subset (xs := near.map T) (hR rfl)
        (fun k hk => List.mem_append.1 ((hL k).1 hk)) (by simpa using hn)
    · funext j
      by_cases hj : j = th.slot.val
      · subst hj; rw [put_self hi]; exact Prod.ext h1 h2
      · rw [put_ne hj]; exact Prod.ext (h3 j hj).1 (h3 j hj).2

/-- `complete` of a thread that waits in a call or in a receive, for every outcome. -/
theorem complete_spec (hU : Usize64) (hC : WaitsComplete) (hE : SchedulerEnqueue)
    (hb : Buffered t ws B) (hw : WaitsHeld wc B) (hr : RunHeld q B) (hp : Pending w wc q th)
    (hl : Live t th) (o : waits.Outcome)
    (hc : wakes o = true → ∃ a, ledger.available l t th now = ok (.Ok a))
    (hR : Room B (T th.slot.val :: deadlineKeys (rawWait w wc th.slot.val).wait ++
      if wakes o then [REC] else []) (if wakes o then 1 else 0)) :
    ipc.waiting.complete w wc q l t ws th o now ⦃ r wc' q' t' back ws' =>
      r = .Ok () ∧ TableKept t t' back ∧ ∃ (B' : WriteSet) (near : List Nat),
        near.length ≤ (if wakes o then 1 else 0) ∧
        Staging t ws ws' B B' (T th.slot.val :: deadlineKeys (rawWait w wc th.slot.val).wait ++
          (if wakes o then [REC] else []) ++ near.map T) ∧
        WaitsHeld wc' B' ∧ RunHeld q' B' ∧
        waitView w wc' = put (waitView w wc) th.slot.val
          (endedWait (waitView w wc th.slot.val) (pauseOf o)) ∧
        runView q' = put (runView q) th.slot.val (th, if wakes o then .Ready else .Blocked) ∧
        SourcesKept wc wc' ∧ wc'.completion = completionOf th (rawWait w wc th.slot.val).wait o ∧
        RunRest q q' ∧ q'.copies.record.current = q.copies.record.current ⦄ := by
  have hx : waitFor w wc th = (rawWait w wc th.slot.val).wait := by
    simp only [waitFor, hp.own, ↓reduceIte]
  have hR₁ := Room.mono (K' := T th.slot.val :: deadlineKeys (rawWait w wc th.slot.val).wait)
    hR (fun k hk => .inr (List.mem_append_left _ hk)) (Nat.zero_le _)
  have hC := hC hU w wc t ws B th (waitFor w wc th).generation o hw.shaped hw.staged hb.repr hp.lt
    hl (hx ▸ hR₁) (hx ▸ hp.kind) rfl
  obtain ⟨⟨r, wc', t', b, ws₁⟩, he, rfl, hk, hlinks, hs1, hs2, ⟨links, hrec⟩, hcp, hS, h1, h2⟩ :=
    spec_iff.1 hC
  rw [hx] at hrec hcp hS h2
  obtain rfl : t = t' := hk.1.symm
  have hg := staged_of hb hS hR₁
  obtain ⟨⟨r', q', t', b', ws₂⟩, he', rfl, hk', B', near, hn, hg', hr', hz', hq, hcur⟩ :=
    spec_iff.1 (wake_spec (l := l) (now := now) hU hE hg.buffered (hr.mono hg.sub) hp.lt hp.run
      (wakes o) hc fun ho =>
        hg.room (M := []) hR (fun k hk => .inr (.inl (List.mem_append_left _ hk)))
        (fun k hk => by simp [ho] at hk ⊢; tauto) (by simp [ho]))
  have hcq := complete_eq (l := l) (q := q) (t := t) (ws := ws) (w := w) hw.shaped th o now
  simp only [he, bind_ok, uncurry_apply_pair, he'] at hcq
  refine spec_of_eq hcq ⟨rfl, tableKept_wrap (tableKept_comp hk (tableKept_wrap hk')),
    B', near, hn, staging_congr (hg.trans hg') fun k => ?_, WaitsHeld.mono ⟨h1, h2⟩ hg'.sub, hr',
    linksOnly_view hlinks hp.lt (by rw [hrec]; rfl), hz', ⟨hs1, hs2⟩, hcp, hq, hcur⟩
  cases wakes o <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] <;> tauto

/-- `complete` against `State.complete`, with `State.enqueue` when `b`: the views of
`complete_spec` stand for the state after. A queued call has left its queue. -/
theorem complete_stands (h : ThreadsStand V s) (hr : s.liveThread (refOf th) = true)
    (hk : (s.waitAt th.slot.val).kind ≠ .none) (hc : (s.replyAt th.slot.val).call ≠ .queued)
    (p : Option capabilities.EntryRef) (b : Bool) (a : Option Results) :
    let s' := wakeTail s th.slot.val a (p.map entryRefOf) b
    ThreadsStand { V with
        wait := put V.wait th.slot.val (endedWait (V.wait th.slot.val) p)
        run := put V.run th.slot.val (th, if b then .Ready else .Blocked) } s' ∧
      (∀ R, PartiesStand R s → PartiesStand R s') ∧
      ∀ cur, DispatchStands cur s → DispatchStands cur s' := by
  have hs' : wakeTail s th.slot.val a (p.map entryRefOf) b = s.modifyThread th.slot.val fun _ =>
      { s.threadAt th.slot.val with
        wait := { s.waitAt th.slot.val with
          kind := .none, pause := p.map entryRefOf, prev := none, next := none }
        run := if b then .ready else (s.threadAt th.slot.val).run
        results := a.orElse fun _ => (s.threadAt th.slot.val).results } := by
    cases b
    · rfl
    · exact modifyThread_modifyThread s _ _ fun u => { u with run := .ready }
  have hz : (if b then ((V.run th.slot.val).1, .Ready) else V.run th.slot.val) =
      (th, if b then scheduler.RunState.Ready else .Blocked) := by
    obtain ⟨h1, h2, -⟩ := (h.at_ref hr).code hk
    cases b <;> exact Prod.ext (refOf_inj.1 h1) (by first | exact h2 | rfl)
  intro s'
  rw [show s' = _ from hs']
  refine ⟨?_, fun R hR => ?_, fun cur hD => hD.congr rfl rfl⟩
  · have ht := h.thread th.slot.val fun _ => (h.slot th.slot.val).ended hk hc p b
      (a.orElse fun _ => (s.threadAt th.slot.val).results)
    rwa [put_eta, hz] at ht
  · have ht := hR.thread h th.slot.val fun _ => (hR th.slot.val).ended (p.map entryRefOf)
      (if b then .ready else (s.threadAt th.slot.val).run)
      (a.orElse fun _ => (s.threadAt th.slot.val).results)
    rwa [put_eta] at ht

/-! ## The beginning of a wait -/

/-- The records of the thread `th`, which does not wait, is not paused and has a
generation after `n`. -/
structure Idle (w : waits.Waits) (wc : waits.WaitCopies) (th : objects.ObjectRef) (n : UInt64) :
    Prop where
  lt : th.slot.val < 256
  kind : (waitFor w wc th).kind = .None
  pause : (waitFor w wc th).pause = none
  generation : word64 (waitFor w wc th).generation = n
  next : n.toNat < 2 ^ 64 - 1

/-- The relation gives the records of a live thread that does not wait. -/
theorem ThreadsStand.idle (h : ThreadsStand V s) (hr : s.liveThread (refOf th) = true)
    (hv : V.wait th.slot.val = waitView w wc th.slot.val)
    (hk : (s.waitAt th.slot.val).kind = .none) (hp : (s.waitAt th.slot.val).pause = none)
    (hg : (s.waitAt th.slot.val).generation.toNat < 2 ^ 64 - 1) :
    Idle w wc th (s.waitAt th.slot.val).generation := by
  have hs := h.at_ref hr
  rw [hv] at hs
  obtain ⟨w1, -, -, w4, -, w6⟩ := hs.waitFor
  refine ⟨Nat.lt_of_lt_of_le (liveThread_reads hr).2.2.1 h.le, ?_,
    Option.map_eq_none_iff.1 (w6.trans hp), w4, hg⟩
  replace w1 := w1.trans hk
  unfold kindVal at w1
  split at w1 <;> first | assumption | cases w1

/-- The keys of a charge of the dispatch `d`. -/
private abbrev chargeKeys (s : State) (d : scheduler.Dispatch) : List Krepi.Spec.Objects.Key :=
  [T d.owner.slot.val, CLS (s.ledger.state.recordAt d.owner.slot.val).cls, T d.thread.slot.val]

/-- The charge of the present dispatch `d`, whose thread is live, succeeds: the ledger
after it is that of `chargedState`. -/
private theorem charge_step (hU : Usize64) (hb : Buffered t ws B) (hL : LedgerStands l t s)
    (hT : SameLive t s .thread) (hO : DispatchOwnerLive s) (hN : Times s now.val)
    {d : scheduler.Dispatch} {d' : Dispatch}
    (hd : d' = ⟨d.thread.slot.val, word64 d.start, refOf d.owner⟩) (hsd : s.dispatch = some d')
    (hl : s.liveThread (refOf d.thread) = true) (hR : Room B (chargeKeys s d) 0) :
    ∃ l' ws' B', ledger.charge_if l t ws (some ⟨d.thread, d.owner, d.start⟩)
        (.Slot .Thread d.thread.slot) now = ok (.Ok (), l', ws') ∧
      Staging t ws ws' B B' (chargeKeys s d) ∧
      Ledger.StateRepr l' t
        { (chargedState s d' (word64 now)).ledger.state with table := tableOf t } ∧
      Ledger.Frame [d.owner.slot.val, d.thread.slot.val] l l' := by
  obtain ⟨hth, -, hcap, -⟩ := liveThread_reads hl
  obtain ⟨⟨r, l', ws'⟩, hc, hW, hS, hF⟩ := spec_iff.1 (LedgerLemmas.charge_if_spec hU l t
    { s.ledger.state with table := tableOf t } ws B (some ⟨d.thread, d.owner, d.start⟩)
    (.Slot .Thread d.thread.slot) now hL.repr hb.repr fun c hc => by
      cases hc
      have := hN.2.2.2.2 _ hsd
      simp only [hd, refOf, word32_toNat, word64_toNat] at this
      exact ⟨hN.1, this⟩)
  have hq := ledgerCharge_fwd hT (d := d') (by rw [hd]; exact ⟨hcap, hth ▸ hl⟩) (hO _ hsd)
    (word64 now)
  rw [hd] at hq
  rw [hth, hq] at hW
  cases r with
  | Err e => exact hW.elim
  | Ok _ => exact ⟨l', ws', _, hc, staged_of hb hS hR, hd ▸ hW.2, hF rfl⟩

private theorem suspend_keys {a r o c : Krepi.Spec.Objects.Key}
    {dk : List Krepi.Spec.Objects.Key} (k : Krepi.Spec.Objects.Key) :
    (k ∈ a :: dk ++ [o, c, a] → k ∈ a :: [r, a, o, c] ∨ k ∈ dk) ∧
      (k ∈ [o, c, a] ++ [a, r] → k ∈ a :: [r, a, o, c]) ∧
      (k ∈ a :: dk ++ [o, c, a] ++ [a, r] ↔ k ∈ a :: dk ++ [r, a, o, c]) := by
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto

/-- `suspend` of the running thread `th`: its wait begun, the thread blocked, and the
dispatch `d` of the state charged up to `now`. -/
theorem suspend_spec (hU : Usize64) (hW : WaitsBegin) (hS : SchedulerBlock)
    (hb : Buffered t ws B) (hw : WaitsHeld wc B) (hr : RunHeld q B)
    (hD : DispatchStands q.copies.record.current s) (hL : LedgerStands l t s)
    (hT : SameLive t s .thread) (hO : DispatchOwnerLive s) (hN : Times s now.val)
    (hl : s.liveThread (refOf th) = true) (hd : s.dispatch.map (·.thread) = some th.slot.val)
    {n : UInt64} (hi : Idle w wc th n) (kind : waits.IpcWait) (ep : objects.ObjectRef)
    (entry : capabilities.EntryRef) (tr : Option capabilities.EntryRef) {dl : U64}
    (hdl : dl.val = 0 ∨ now.val < dl.val)
    (hR : Room B (T th.slot.val :: chargeItems s) (if dl.val = 0 then 0 else 2)) :
    ipc.waiting.suspend w wc q l t ws th kind ep entry tr dl now ⦃ r wc' q' l' t' back ws' =>
      r = .Ok () ∧ TableKept t t' back ∧ ∃ (B' : WriteSet) (g : U64) (d : Dispatch),
        (deadlineKeys (rawWait w wc' th.slot.val).wait).length ≤ (if dl.val = 0 then 0 else 2) ∧
        Staging t ws ws' B B' (T th.slot.val :: deadlineKeys (rawWait w wc' th.slot.val).wait ++
          chargeItems s) ∧
        WaitsHeld wc' B' ∧ RunHeld q' B' ∧ word64 g = n + 1 ∧
        waitView w wc' = put (waitView w wc) th.slot.val (begunWait th kind ep entry tr g dl) ∧
        runView q' = put (runView q) th.slot.val ((runView q th.slot.val).1, .Blocked) ∧
        SourcesKept wc wc' ∧ wc'.completion = wc.completion ∧ RunRest q q' ∧
        q'.copies.record.current = none ∧ s.dispatch = some d ∧
        Ledger.StateRepr l' t
          { (chargedState s d (word64 now)).ledger.state with table := tableOf t } ∧
        Ledger.Frame [d.owner.slot.toNat, th.slot.val] l l' ⦄ := by
  obtain ⟨d, hcur, rfl, hsd⟩ := hD.current hd (liveThread_reads hl).1
  have hci : chargeItems s = [REC, T d.thread.slot.val, T d.owner.slot.val,
      CLS (s.ledger.state.recordAt d.owner.slot.val).cls] := by
    simp only [chargeItems, hsd, refOf, word32_toNat]
  have hgen : (waitFor w wc d.thread).generation.val < 2 ^ 64 - 1 := by
    have := hi.next; rwa [← hi.generation, word64_toNat] at this
  obtain ⟨⟨r, wc', t', b, ws₁⟩, he, rfl, hk, hlinks, hcp, hs1, hs2, ⟨g, links, hg, -, hrec⟩, hS1,
      h1, h2⟩ := spec_iff.1 (hW hU w wc t ws B d.thread kind ep entry tr dl now hw.shaped hw.staged
    hb.repr hi.lt (live_of hT hl) (Room.mono hR (fun k hk => .inr (List.mem_singleton.1 hk ▸
      List.mem_cons_self)) (Nat.le_refl _)) hi.kind hi.pause hdl hgen)
  obtain rfl : t = t' := hk.1.symm
  have hn : (deadlineKeys (rawWait w wc' d.thread.slot.val).wait).length ≤
      (if dl.val = 0 then 0 else 2) := by
    by_cases h0 : dl.val = 0 <;> simp [deadlineKeys, hrec, h0]
  have hv := linksOnly_view hlinks hi.lt
    (show _ = begunWait d.thread kind ep entry tr g dl by rw [hrec]; rfl)
  clear hrec hlinks
  generalize hdk : deadlineKeys (rawWait w wc' d.thread.slot.val).wait = dk at hn hS1 h2
  have hkeys := suspend_keys (a := T d.thread.slot.val) (r := REC) (o := T d.owner.slot.val)
    (c := CLS (s.ledger.state.recordAt d.owner.slot.val).cls) (dk := dk)
  rw [← hci] at hkeys
  have g1 := staged_of hb hS1 (ObjectsLemmas.room_subset (xs := dk) hR
    (fun k hk => (hkeys k).1 (List.mem_append_left _ hk)) hn)
  obtain ⟨l₁, ws₂, B₂, hc, g2, hl₁, hF⟩ := charge_step hU g1.buffered hL hT hO hN rfl hsd hl
    (g1.room hR (M := dk) (fun k hk => .inr ((hkeys k).1 (List.mem_append_left _ hk)))
      (fun k hk => .inr (.inl ((hkeys k).2.1 (List.mem_append_left _ hk)))) hn)
  have hR₂ := (g1.trans g2).room (ks := [T d.thread.slot.val, REC]) (m := 0) hR
    (fun k hk => .inr ((hkeys k).1 hk))
    (fun k hk => .inr (.inl ((hkeys k).2.1 (List.mem_append_right _ hk)))) hn
  obtain ⟨⟨r₂, q', l', ws₃⟩, hbl, rfl, rfl, hq, hoth, hrd, ⟨left, hri⟩, hS3, h3, h4⟩ :=
    spec_iff.1 (hS hU q l t ws₁ now d l₁ ws₂ B₂ hr.shaped ((hr.mono g1.sub).mono g2.sub).staged hcur
      hi.lt g2.buffered.repr hR₂ hc)
  have g3 := staged_of g2.buffered hS3 hR₂
  have hsq := suspend_eq (w := w) (wc := wc) (q := q) (l := l) (t := t) (ws := ws) d.thread kind ep
    entry tr dl now
  simp only [he, bind_ok, uncurry_apply_pair, hbl] at hsq
  refine spec_of_eq hsq ⟨rfl, tableKept_wrap (tableKept_comp hk (tableKept_refl t)), _, g, _,
    by rw [hdk]; exact hn, staging_congr ((g1.trans g2).trans g3) fun k => by
      rw [hdk]; exact (hkeys k).2.2,
    WaitsHeld.mono ⟨h1, h2⟩ (g2.trans g3).sub,
    ⟨h3, h4⟩, by rw [word64_succ hg, hi.generation], hv, ?_, ⟨hs1, hs2⟩, hcp, hq, by rw [hrd], hsd,
    hl₁, ?_⟩
  · funext j
    by_cases hj : j = d.thread.slot.val
    · subst hj; rw [put_self hi.lt, runView, hri]; rfl
    · rw [put_ne hj, runView, runView, hoth j hj]
  · simpa only [refOf, word32_toNat] using hF

/-- Thread slot `u` after the beginning of a wait that stops its thread. -/
def begunSlot (u : ThreadSlot) (k : WaitKind) (ep : objects.ObjectRef)
    (entry : capabilities.EntryRef) (tr : Option capabilities.EntryRef) (dl : U64) : ThreadSlot :=
  { u with
    wait := ⟨k, refOf ep, entryRefOf entry :: (tr.map entryRefOf).toList, u.wait.generation + 1,
      word64 dl, none, none, none⟩
    run := .blocked }

/-- `suspend` against `State.begin` and `State.block`: the views of `suspend_spec`
stand for the state after. The clause on the receiver that the reply record names is
a premise, since the entries of the wait change. -/
theorem suspend_stands (h : ThreadsStand V s) (hr : s.liveThread (refOf th) = true)
    (hd : s.dispatch.map (·.thread) = some th.slot.val) (hx : (V.reply th.slot.val).thread = th)
    (hz : refOf (V.run th.slot.val).1 = refOf th) {kind : waits.IpcWait} {k : WaitKind}
    (hk : kind = .Call ∧ k = .call ∨ kind = .Receive ∧ k = .receive) {ep : objects.ObjectRef}
    {entry : capabilities.EntryRef} {tr : Option capabilities.EntryRef} {g dl : U64}
    (hg : word64 g = (s.waitAt th.slot.val).generation + 1) {u : UInt64}
    (hs : (s.begin th.slot.val k (refOf ep) (entryRefOf entry :: (tr.map entryRefOf).toList)
      (word64 dl)).block th.slot.val u = .ok s') :
    ThreadsStand { V with
        wait := put V.wait th.slot.val (begunWait th kind ep entry tr g dl)
        run := put V.run th.slot.val ((V.run th.slot.val).1, .Blocked) } s' ∧
      (∀ R, PartiesStand R s → PartyRepr (refOf th) (R th.slot.val)
          (begunSlot (s.threadAt th.slot.val) k ep entry tr dl) → PartiesStand R s') ∧
      DispatchStands none s' := by
  obtain ⟨r1, r2, -⟩ := liveThread_reads hr
  obtain ⟨s1, ⟨hn, -⟩ | ⟨d, c, -, -, -, rfl⟩, rfl⟩ := IpcLedgerLemmas.block_ok hs
  · obtain ⟨d, hd, hc⟩ := Option.map_eq_some_iff.1 hd
    exact absurd hc (hn d hd)
  have hs' : ((s.begin th.slot.val k (refOf ep) (entryRefOf entry :: (tr.map entryRefOf).toList)
      (word64 dl)).modifyThread th.slot.val fun t => { t with run := .blocked }) =
      s.modifyThread th.slot.val fun _ => begunSlot (s.threadAt th.slot.val) k ep entry tr dl :=
    modifyThread_modifyThread s _ (fun t => { t with wait := { t.wait with
      kind := k, source := refOf ep, entries := entryRefOf entry :: (tr.map entryRefOf).toList,
      generation := t.wait.generation + 1, deadline := word64 dl, pause := none, prev := none,
      next := none } }) fun t => { t with run := .blocked }
  refine ⟨?_, fun R hR hp => ?_, rfl, nofun⟩
  · have hy := (h.slot th.slot.val).reply
    simp only [readReply, hx, r1, r2, and_self, ↓reduceIte] at hy
    have ht := h.thread (u := begunSlot (s.threadAt th.slot.val) k ep entry tr dl) th.slot.val
      fun _ => SlotRepr.begun (ep := ep) (entry := entry) (tr := tr) (dl := dl) UNLINKED _ r2
        ((congrArg refOf hx).trans r1) hy r1 (hz.trans r1) hk hg
    rw [put_eta] at ht
    exact ht.congr (poolsKept_refl _) (congrArg (·.threads.length) hs')
      fun j => congrArg (·.threadAt j) hs'
  · have ht := hR.thread h th.slot.val fun _ => r1 ▸ hp
    rw [put_eta, ← hs'] at ht
    exact ht

end Krepi.Proofs.Ipc.Refinement.EntryLemmas
