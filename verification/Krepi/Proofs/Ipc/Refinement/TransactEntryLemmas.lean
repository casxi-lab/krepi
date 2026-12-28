module

public import Krepi.Statements.Ipc.Composition
public import Krepi.Proofs.Ipc.Refinement.DiscardLemmas
public import Krepi.Proofs.Ipc.Refinement.TransactEndLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Ipc.IpcEntryLemmas
import Krepi.Proofs.Ipc.PropStepLemmas
import Krepi.Proofs.Ipc.Refinement.CallEntryLemmas
import Krepi.Proofs.Ipc.Refinement.CapsPartLemmas
import Krepi.Proofs.Ipc.Refinement.EndEntryLemmas
import Krepi.Proofs.Ipc.Refinement.EndStepsLemmas
import Krepi.Proofs.Ipc.Refinement.FromWaitsLemmas
import Krepi.Proofs.Ipc.Refinement.ReceiveEntryLemmas
import Krepi.Proofs.Ipc.Refinement.TransactPremiseLemmas
import Krepi.Proofs.Ipc.Refinement.TransactRoomLemmas

/-!
# IPC: the entry of a transaction and what the transaction leaves

`enter_spec` takes the refinement statements of the six entries to one form,
`Entered`: from values at rest an entry fails and changes nothing, or leaves values
that stand for the state of the specification, over tables that stand for the state of
`Op.left`. `Detail` keeps what each statement concludes of the answer, the completion
and the saved contexts. `Closed` is what a transaction leaves after either end of its
write set: kept (`closed_kept`) or discarded (`closed_dropped`).
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Ipc
open Krepi.Spec.Ipc
open Krepi.Spec.Objects (WriteSet)
open Krepi.Statements Krepi.Statements.Ipc
open Krepi.Statements.Ipc.Caps (Kept)
open Krepi.Statements.Ipc.Objects (refOf tableOf)
open Krepi.Proofs.Ipc.IpcEntryLemmas (drainStep_ok endDelivered_ok endTail replyDeleted_ok
  settle_ok)
open Krepi.Proofs.Ipc.IpcLedgerLemmas (withdrawChain_frame)
open Krepi.Proofs.Ipc.PropStepLemmas (endQueued_frame)
open Krepi.Proofs.Objects.Refinement (spec_iff spec_of_eq)
open Krepi.Proofs.Ipc.Refinement.CapsLemmas (stored_of_empty)
open Krepi.Proofs.Ipc.Refinement.DiscardLemmas Krepi.Proofs.Ipc.Refinement.EntryLemmas
open Krepi.Proofs.Ipc.Refinement.FromWaitsLemmas Krepi.Proofs.Ipc.Refinement.RelationLemmas
open Krepi.Proofs.Ipc.Refinement.TransactEndLemmas
open Krepi.Proofs.Ipc.Refinement.TransactPremiseLemmas
open Krepi.Proofs.Ipc.Refinement.TransactRoomLemmas

namespace Krepi.Proofs.Ipc.Refinement.TransactEntryLemmas

/-! ## The values as a code -/

/-- The values of a transaction as the code of a write-back, -/
abbrev code (x : Values) : CodeState :=
  ⟨x.I, x.c, x.w, x.wc, x.T, x.q, x.l, x.t, x.ws, x.audit, x.contexts⟩

/-- and back. -/
abbrev values (x : CodeState) : Values :=
  ⟨x.I, x.c, x.w, x.wc, x.T, x.q, x.l, x.t, x.ws, x.a, x.y⟩

theorem rests_iff {own : Homes} {x : Values} {s : State} :
    Rests own x s ↔ (code x).RestsAt s ∧ s.Sound own := by
  simp only [Rests, restsAt_iff, and_assoc]

/-- Values at rest are what the last write-back left. -/
theorem written_of_rest {x : CodeState} {s : State} (h : x.RestsAt s) :
    Written x.I x.w x.T x.q x.l x.t s :=
  have ⟨h1, h2, h3⟩ := restsAt_iff.1 h
  ⟨x.c, x.wc, x.T, x.q.copies, x.l.copies, x.ws, rfl, h3, h1, h2⟩

/-! ## What an entry leaves -/

/-- The write set hands over the results of the thread of slot `i` when `some` is
true, and of no other thread. -/
def HandsOver (s s' : State) (i : Nat) (some : Bool) (d : Option waits.Completion) : Prop :=
  d.isSome = some ∧ (∀ e, d = .some e → e.thread.slot.val = i) ∧ Completed s s' d

/-- What the refinement statement of the entry `o` concludes of its answer `a`, of the
completed wait in the copies of `y` and of the saved contexts, of which `receive` alone
writes any. An entry that ends at once, or finds no wait to end, leaves `x`. -/
def Detail (o : Op) (env : Env) (x : Values) (s : State) (a : Answer) (y : Values) : Prop :=
  (o.receives = false → y.contexts = x.contexts) ∧
    match o, a with
    | .call caller endpoint message deadline transfer served now, .returned r =>
      let p := partyOf caller
      let t := transfer.map transferArgOf
      match r, s.call p (word64 endpoint) (wordsOf message) (word64 deadline) t served
        (word64 now) with
      | .Err e, .error z => ErrRel e z
      | .Ok (.Results v), .ok (s', .ended results) =>
        resultsOf v = some results ∧ s' = s ∧ y = x
      | .Ok .Blocked, .ok (s', .blocked) =>
        ∃ f src, s.lookupCall p (word64 endpoint) t = .ok (f, src) ∧
          let e := s.endpointAt f.object.slot.toNat
          match e.receiver with
          | some v => HandsOver s s' v true y.wc.completion
          | none =>
            (∀ j, (s'.threadAt j).results = (s.threadAt j).results) ∧
              if wokenBySet s f.object e.bound then
                ∃ (thread registered : objects.ObjectRef) (p : Nat) (report : U64),
                  refOf thread = e.bound ∧ refOf registered = f.object ∧
                    registeredAt x.w x.wc thread registered = some p ∧ report.val.testBit p ∧
                    y.wc.completion = some ⟨thread, .Success
                      (Std.Array.make 5#usize [report, 0#u64, 0#u64, 0#u64, 0#u64]), .Six⟩
              else y.wc.completion = none
      | _, _ => False
    | .receive receiver endpoint deadline replySlot transferSlot served now, .returned r =>
      let p := partyOf receiver
      match r, s.receive p (word64 endpoint) (word64 deadline) (word64 replySlot)
        (word64 transferSlot) served (word64 now) with
      | .Err e, .error z => ErrRel e z
      | .Ok v, .ok (s', results) =>
        Returned v results ∧
          if passed (word64 deadline) (word64 now) || !served then s' = s ∧ y = x
          else
            y.wc.completion = none ∧
              ∃ f, s.receiveChecks p (word64 endpoint) (word64 replySlot)
                  (word64 transferSlot) = .ok f ∧
                ContextsAfter env.bounds env.codes s
                  (refusals s f.object.slot.toNat s.threadCapacity).1 x.contexts y.contexts
      | _, _ => False
    | .reply replier handle message now, .returned r =>
      let p := partyOf replier
      match r, s.reply p (word64 handle) (wordsOf message) (word64 now) with
      | .Err e, .error z => ErrRel e z
      | .Ok (.Results v), .ok (s', results) =>
        resultsOf v = some results ∧
          ∃ f, s.caps.lookupFor p.process (word64 handle) .reply = .ok f ∧
            HandsOver s s' f.object.slot.toNat true y.wc.completion
      | _, _ => False
    | .settle thread outcome now, .settled r =>
      match r, s.settle (refOf thread) (outcomeOf outcome) (word64 now) with
      | .Err e, .error z => ErrRel e z
      | .Ok .None, .ok (s', .none) => s' = s ∧ y = x
      | .Ok .Settled, .ok (s', .settled) =>
        HandsOver s s' thread.slot.val (outcomeOf outcome).results.isSome y.wc.completion
      | _, _ => False
    | .replyDeleted caller generation now, .settled r =>
      match r, s.replyDeleted (refOf caller) (word64 generation) (word64 now) with
      | .Ok .None, .ok (s', .none) => s' = s ∧ y = x
      | .Ok .Settled, .ok (s', .settled) =>
        HandsOver s s' caller.slot.val true y.wc.completion
      | _, _ => False
    | .drainStep endpoint now, .drained r =>
      match r, s.drainStep (refOf endpoint) (word64 now) with
      | .Err e, .error z => ErrRel e z
      | .Ok (.Drained b), .ok (s', .drained b') => refOf b = b' ∧ s' = s ∧ y = x
      | .Ok .More, .ok (s', .more) =>
        ∃ i, drained? s (refOf endpoint) = some i ∧ HandsOver s s' i true y.wc.completion
      | _, _ => False
    | _, _ => False

/-- What the entry `o` leaves from the values `x`, at rest for the sound state `s`: its
answer `a` and the values `y`. -/
structure Entered (own : Homes) (o : Op) (env : Env) (x : Values) (s : State) (a : Answer)
    (y : Values) : Prop where
  /-- An entry that fails changes nothing, and the specification gives an error. -/
  failed : a.passed = false → y = x ∧ ∃ e, o.next s = .error e
  /-- One that succeeds leaves values that stand for the state of the specification. -/
  stands : a.passed = true → ∃ next B, o.next s = .ok next ∧ (code y).Stands B next
  /-- In both cases the copies keep their shape, -/
  shaped : ∃ B z, (code y).Stands B z
  /-- and the tables stand for the state that a discard leaves. -/
  written : Written y.I y.w y.T y.q y.l y.t (o.left s)
  audit : y.audit = x.audit
  detail : Detail o env x s a y

variable {own : Homes} {o : Op} {env : Env} {x : Values} {s s' : State} {a : Answer}

/-- An entry that changes nothing. -/
private theorem entered_same (hR : Rests own x s) (hl : o.left s = s)
    (hn : a.passed = false ∧ (∃ e, o.next s = .error e) ∨ a.passed = true ∧ o.next s = .ok s)
    (hd : Detail o env x s a x) : Entered own o env x s a x := by
  have hX := (rests_iff.1 hR).1
  refine ⟨fun hp => ⟨rfl, ?_⟩, fun hp => ⟨s, _, ?_, hX.toStands⟩, ⟨_, _, hX.toStands⟩,
    hl.symm ▸ written_of_rest hX, rfl, hd⟩
  · exact hn.elim (·.2) fun h => Bool.noConfusion (h.1.symm.trans hp)
  · exact hn.elim (fun h => Bool.noConfusion (h.1.symm.trans hp)) (·.2)

theorem stands_of {x : CodeState} {B : WriteSet}
    (h : StateRepr x.I x.c x.w x.wc x.q x.l x.t x.ws B s)
    (hc : Caps.StateRepr x.T x.t x.ws B s.caps) : x.Stands B s :=
  ⟨(stateRepr_parts.1 h).1, (stateRepr_parts.1 h).2, hc⟩

/-- An entry that succeeds and writes copies alone. -/
private theorem entered_copies (hR : Rests own x s) (hl : o.left s = s) (hp : a.passed = true)
    (hn : o.next s = .ok s') {c : ipc.IpcCopies} {wc : waits.WaitCopies} {T : capabilities.Tables}
    {q : scheduler.RunQueues} {l : ledger.Ledger} {ws : objects.WriteSet} {B : WriteSet}
    (hS : StateRepr x.I c x.w wc q l x.t ws B s') (hC : Caps.StateRepr T x.t ws B s'.caps)
    (hF : Frame x.T T x.q q x.l l)
    (hd : Detail o env x s a { x with c, wc, T, q, l, ws }) :
    Entered own o env x s a { x with c, wc, T, q, l, ws } :=
  have h := stands_of (x := code { x with c, wc, T, q, l, ws }) hS hC
  ⟨fun hf => Bool.noConfusion (hf.symm.trans hp), fun _ => ⟨s', B, hn, h⟩, ⟨B, s', h⟩,
    hl.symm ▸ written_frame (written_of_rest (rests_iff.1 hR).1) hF, rfl, hd⟩

/-! ## The ends of a wait -/

private theorem endDelivered_caps {i : Nat} {r : Option Results}
    {p : Option Krepi.Spec.Capabilities.EntryRef} {b : Bool} {now : UInt64}
    (h : s.endDelivered i r p b now = .ok s') : s'.caps = s.caps := by
  obtain ⟨s₁, h1, rfl⟩ := endDelivered_ok h
  refine Eq.trans ?_ (withdrawChain_frame h1).1
  unfold endTail
  cases b <;> rfl

private theorem endReceive_caps (s : State) (i : Nat) (r : Option Results)
    (p : Option Krepi.Spec.Capabilities.EntryRef) (b : Bool) :
    (s.endReceive i r p b).caps = s.caps := by
  unfold State.endReceive
  cases b <;> rfl

/-- The end of a wait stages no entry of a capability table, so that the relation of
these tables, of which its statement does not speak, holds after it. -/
theorem ended_caps {I : ipc.Ipc} {c c' : ipc.IpcCopies} {w : waits.Waits}
    {wc wc' : waits.WaitCopies} {T : capabilities.Tables} {q q' : scheduler.RunQueues}
    {l l' : ledger.Ledger} {t : objects.ObjectTable} {ws ws' : objects.WriteSet} {B : WriteSet}
    {i j : Nat} {b : Bool} (hC : Caps.StateRepr T t ws B s.caps)
    (h : Ended I c c' w wc wc' q q' l l' t ws ws' s s' i (endKeys w wc s j b))
    (hs : s'.caps = s.caps) :
    ∃ B', StateRepr I c' w wc' q' l' t ws' B' s' ∧ Caps.StateRepr T t ws' B' s'.caps := by
  obtain ⟨⟨B', hB⟩, -, -, -, -, -, -, hk, near, -, hK⟩ := h
  have hb := (stateRepr_parts.1 hB).1.buffered
  refine ⟨B', hB, hs ▸ capsRepr_kept hC hb (hB.objects_eq.trans (congrArg (·.objects) hs)) hk
    fun k hm => ?_⟩
  rw [← hb.keysOf, hK, (Buffered.of_caps hC).keysOf] at hm
  rcases hm with h | h | ⟨n, -, rfl⟩
  · exact .inl h
  · exact .inr (plain_end w wc s j b [] k (List.mem_append_left _ h))
  · exact .inr True.intro

/-- One of the three entries that end a wait without the capability tables, when it does. -/
private theorem entered_end (hR : Rests own x s) (hl : o.left s = s) (hp : a.passed = true)
    (hn : o.next s = .ok s') {c : ipc.IpcCopies} {wc : waits.WaitCopies}
    {q : scheduler.RunQueues} {l : ledger.Ledger} {ws : objects.WriteSet} {i : Nat} {b z : Bool}
    (h : Ended x.I x.c c x.w x.wc wc x.q q x.l l x.t x.ws ws s s' i (endKeys x.w x.wc s i b))
    (hz : wc.completion.isSome = z) (hs : s'.caps = s.caps)
    (hd : HandsOver s s' i z wc.completion → Detail o env x s a { x with c, wc, q, l, ws }) :
    Entered own o env x s a { x with c, wc, q, l, ws } :=
  have ⟨_, hB, hC⟩ := ended_caps hR.2.1 h hs
  entered_copies hR hl hp hn (T := x.T) hB hC ⟨rfl, h.2.2.2.1⟩ (hd ⟨hz, h.2.2.1, h.2.1⟩)

private theorem enter_settle (hU : Usize64) (hC : WaitsComplete) (hE : SchedulerEnqueue)
    (hQ : SchedulerRequeue) {i : objects.ObjectRef} {v : ipc.SettleOutcome} {now : U64}
    (hR : Rests own x s) (hG : Given own (.settle i v now) env x s) :
    (Op.settle i v now).enter env x ⦃ a y => Entered own (.settle i v now) env x s a y ⦄ := by
  have ⟨hS, _, _, hs⟩ := hR
  have ⟨_, ⟨_, hl, _⟩, ⟨_, _, _, h1, _, h2, h3, _⟩, _, _, h4⟩ := hs
  obtain ⟨-, hO, hT, hN⟩ := hG
  obtain ⟨⟨r, c, wc, q, l, t, b, ws⟩, he, ⟨rfl, -⟩, h⟩ := spec_iff.1 (settle_spec hU hC hE hQ
    x.I x.c x.w x.wc x.q x.l x.t x.ws .empty s i v now hS (sameLive_of_rest hS _) hO hN hT h1 h2 h3
    hl.2.2.2 (receiveHeld_of_sound hs) (sourcesCurrent_of_sound hs) h4 fun _ _ => endKeys_room ..)
  refine spec_of_eq (a := (.settled r, { x with c, wc, q, l, ws }))
    (by simp only [Op.enter, he, bind_ok, uncurry_apply_pair]) ?_
  generalize hr : s.settle (refOf i) (outcomeOf v) (word64 now) = z at h
  have hn : (Op.settle i v now).next s = z.map (·.1) := congrArg (Except.map Prod.fst) hr
  rcases r with (_ | _) | e <;> rcases z with z | ⟨s', _ | _⟩ <;> try exact h.elim
  · refine entered_end hR rfl rfl hn h.1 h.2 ?_ fun hd => ⟨fun _ => rfl, by
      dsimp only; rw [hr]; exact hd⟩
    obtain ⟨_, -, ⟨-, rfl, -⟩ | ⟨-, h, -⟩ | ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩⟩ := settle_ok hr
    exacts [(endQueued_frame ..).1, endDelivered_caps h, endReceive_caps .., rfl]
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact entered_same hR rfl (.inr ⟨rfl, hn⟩) ⟨fun _ => rfl, by
      dsimp only; rw [hr]; exact ⟨rfl, rfl⟩⟩
  · obtain ⟨h, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact entered_same hR rfl (.inl ⟨rfl, _, hn⟩) ⟨fun _ => rfl, by dsimp only; rw [hr]; exact h⟩

private theorem enter_replyDeleted (hU : Usize64) (hC : WaitsComplete) (hE : SchedulerEnqueue)
    (hQ : SchedulerRequeue) {i : objects.ObjectRef} {g now : U64} (hR : Rests own x s)
    (hG : Given own (.replyDeleted i g now) env x s) : (Op.replyDeleted i g now).enter env x
      ⦃ a y => Entered own (.replyDeleted i g now) env x s a y ⦄ := by
  have ⟨hS, _, _, hs⟩ := hR
  have ⟨_, ⟨_, hl, _⟩, ⟨_, _, _, h1, _, h2, h3, _⟩, _, _, h4⟩ := hs
  obtain ⟨-, hO, hT, hN⟩ := hG
  obtain ⟨⟨r, c, wc, q, l, t, b, ws⟩, he, ⟨rfl, -⟩, h⟩ := spec_iff.1 (reply_deleted_spec hU hC hE hQ
    x.I x.c x.w x.wc x.q x.l x.t x.ws .empty s i g now hS (sameLive_of_rest hS _) hO hN hT h1 h2 h3
    hl.2.2.2 (sourcesCurrent_of_sound hs) h4 fun _ _ => endKeys_room ..)
  refine spec_of_eq (a := (.settled r, { x with c, wc, q, l, ws }))
    (by simp only [Op.enter, he, bind_ok, uncurry_apply_pair]) ?_
  generalize hr : s.replyDeleted (refOf i) (word64 g) (word64 now) = z at h
  have hn : (Op.replyDeleted i g now).next s = z.map (·.1) := congrArg (Except.map Prod.fst) hr
  rcases r with (_ | _) | e <;> rcases z with z | ⟨s', _ | _⟩ <;> try exact h.elim
  · refine entered_end hR rfl rfl hn h.1 h.2 ?_ fun hd => ⟨fun _ => rfl, by
      dsimp only; rw [hr]; exact hd⟩
    obtain ⟨rfl, -⟩ | ⟨_, -, -, -, h, -⟩ := replyDeleted_ok hr
    exacts [rfl, endDelivered_caps h]
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact entered_same hR rfl (.inr ⟨rfl, hn⟩) ⟨fun _ => rfl, by
      dsimp only; rw [hr]; exact ⟨rfl, rfl⟩⟩

private theorem enter_drainStep (hU : Usize64) (hC : WaitsComplete) (hE : SchedulerEnqueue)
    (hQ : SchedulerRequeue) {ep : objects.ObjectRef} {now : U64} (hR : Rests own x s)
    (hG : Given own (.drainStep ep now) env x s) :
    (Op.drainStep ep now).enter env x ⦃ a y => Entered own (.drainStep ep now) env x s a y ⦄ := by
  have ⟨hS, _, _, hs⟩ := hR
  have ⟨_, ⟨_, hl, _⟩, ⟨_, h0, _, h1, _, h2, h3, _⟩, _, _, h4⟩ := hs
  obtain ⟨-, hO, hT, hN⟩ := hG
  obtain ⟨⟨r, c, wc, q, l, t, b, ws⟩, he, ⟨rfl, -⟩, h⟩ := spec_iff.1 (drain_step_spec hU hC hE hQ
    x.I x.c x.w x.wc x.q x.l x.t x.ws .empty s ep now hS (sameLive_of_rest hS _)
    (sameLive_of_rest hS _) hO hN hT h0 h1 h2 h3 hl.2.2.2 (receiverWaits_of_sound hs)
    (sourcesCurrent_of_sound hs) h4 fun _ _ _ _ => endKeys_room ..)
  refine spec_of_eq (a := (.drained r, { x with c, wc, q, l, ws }))
    (by simp only [Op.enter, he, bind_ok, uncurry_apply_pair]) ?_
  generalize hr : s.drainStep (refOf ep) (word64 now) = z at h
  have hn : (Op.drainStep ep now).next s = z.map (·.1) := congrArg (Except.map Prod.fst) hr
  rcases r with (_ | _) | e <;> rcases z with z | ⟨s', _ | _⟩ <;> try exact h.elim
  · obtain ⟨i, hi, h, hz⟩ := h
    refine entered_end hR rfl rfl hn h hz ?_ fun hd => ⟨fun _ => rfl, by
      dsimp only; rw [hr]; exact ⟨i, hi, hd⟩⟩
    obtain ⟨_, -, ⟨_, -, rfl, -⟩ | ⟨_, -, -, rfl, -⟩ | ⟨_, -, -, -, h, -⟩ | ⟨-, -, -, rfl, -⟩⟩ :=
      drainStep_ok hr
    exacts [endReceive_caps .., (endQueued_frame ..).1, endDelivered_caps h, rfl]
  · obtain ⟨h, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact entered_same hR rfl (.inr ⟨rfl, hn⟩) ⟨fun _ => rfl, by
      dsimp only; rw [hr]; exact ⟨h, rfl, rfl⟩⟩
  · obtain ⟨h, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact entered_same hR rfl (.inl ⟨rfl, _, hn⟩) ⟨fun _ => rfl, by dsimp only; rw [hr]; exact h⟩

/-! ## The entries of a party -/

private theorem handsOver_of {i : Nat} {d : Option waits.Completion} (h : Completed s s' d)
    (hd : ∃ e, d = some e ∧ e.thread.slot.val = i) : HandsOver s s' i true d := by
  obtain ⟨e, rfl, hi⟩ := hd
  exact ⟨rfl, fun _ he => Option.some.inj he ▸ hi, h⟩

private theorem enter_reply (hU : Usize64) (hC : WaitsComplete) (hE : SchedulerEnqueue)
    (hQ : SchedulerRequeue) {p : ipc.Party} {k now : U64} {m : Std.Array U64 2#usize}
    (hR : Rests own x s) (hG : Given own (.reply p k m now) env x s) :
    (Op.reply p k m now).enter env x ⦃ a y => Entered own (.reply p k m now) env x s a y ⦄ := by
  have ⟨hS, hK, _, hs⟩ := hR
  have ⟨⟨_, hw, _⟩, ⟨hh, hl, _⟩, ⟨_, _, _, h1, _, _, h3, _⟩, _⟩ := hs
  obtain ⟨-, hO, hT, hP⟩ := hG
  obtain ⟨⟨r, c, wc, T, q, l, t, b, ws⟩, he, ⟨rfl, -⟩, h⟩ := spec_iff.1 (reply_spec hU hC hE hQ
    x.I x.c x.w x.wc x.T x.q x.l x.t x.ws .empty s p k m now hS hK (stored_of_empty hK)
    (runs_of_party hP) hO hT h1 h3 hl.2.2.2 hw hh.2.2.2.1 hh.2.2.2.2.2.2.2.2.1
    fun _ _ _ _ => replyKeys_room ..)
  refine spec_of_eq (a := (.returned r, { x with c, wc, T, q, l, ws }))
    (by simp only [Op.enter, he, bind_ok, uncurry_apply_pair]) ?_
  generalize hr : s.reply (partyOf p) (word64 k) (wordsOf m) (word64 now) = z at h
  have hn : (Op.reply p k m now).next s = z.map (·.1) := congrArg (Except.map Prod.fst) hr
  rcases r with (v | _) | e <;> rcases z with z | ⟨s', results⟩ <;> try exact h.elim
  · obtain ⟨hv, ⟨B, hB, hK'⟩, hF, -, -, -, h, -, f, hf, hd, -⟩ := h
    exact entered_copies hR rfl rfl hn hB hK' hF ⟨fun _ => rfl, by
      dsimp only; rw [hr]; exact ⟨hv, f, hf, handsOver_of h hd⟩⟩
  · obtain ⟨h, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact entered_same hR rfl (.inl ⟨rfl, _, hn⟩) ⟨fun _ => rfl, by dsimp only; rw [hr]; exact h⟩

private theorem enter_call (hU : Usize64) (hB : WaitsBegin) (hC : WaitsComplete)
    (hD : WaitsSourceReady) (hL : SchedulerBlock) (hE : SchedulerEnqueue) {p : ipc.Party}
    {k d now : U64} {m : Std.Array U64 2#usize} {y : Option ipc.Transfer} {sv : Bool}
    (hR : Rests own x s) (hG : Given own (.call p k m d y sv now) env x s) :
    (Op.call p k m d y sv now).enter env x
      ⦃ a z => Entered own (.call p k m d y sv now) env x s a z ⦄ := by
  have ⟨hS, hK, hA, hs⟩ := hR
  have ⟨⟨_, hw, ho, _⟩, ⟨hh, hl, _⟩, ⟨_, h0, _, h1, _, h2, h3, _⟩, _⟩ := hs
  obtain ⟨-, hO, hT, hP, hN, hY, hW, hV⟩ := hG
  obtain ⟨⟨r, c, wc, T, q, l, t, b, ws⟩, he, ⟨rfl, -⟩, h⟩ := spec_iff.1 (call_spec hU hB hC hD hL
    hE x.I x.c x.w x.wc x.T x.q x.l x.t x.ws .empty s p k m d y sv now hS hK (stored_of_empty hK)
    hA.2.2.2.2.2.2.2.1 (runs_of_party hP) hN hO hT h0 h1 h2 h3 hl.2.2.2 (receiverWaits_of_sound hs)
    (sourcesCurrent_of_sound hs) hW hV hw hh ho hY fun _ _ _ _ _ => callRoom_empty ..)
  refine spec_of_eq (a := (.returned r, { x with c, wc, T, q, l, ws }))
    (by simp only [Op.enter, he, bind_ok, uncurry_apply_pair]) ?_
  generalize hr : s.call (partyOf p) (word64 k) (wordsOf m) (word64 d) (y.map transferArgOf) sv
    (word64 now) = z at h
  have hn : (Op.call p k m d y sv now).next s = z.map (·.1) := congrArg (Except.map Prod.fst) hr
  rcases r with (v | _) | e <;> rcases z with z | ⟨s', _ | _⟩ <;> try exact h.elim
  · obtain ⟨h, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact entered_same hR rfl (.inr ⟨rfl, hn⟩) ⟨fun _ => rfl, by
      dsimp only; rw [hr]; exact ⟨h, rfl, rfl⟩⟩
  · obtain ⟨⟨B, hB, hK'⟩, hF, -, -, f, src, hf, h⟩ := h
    refine entered_copies hR rfl rfl hn hB hK' hF ⟨fun _ => rfl, ?_⟩
    dsimp only at h ⊢
    rw [hr]
    refine ⟨f, src, hf, ?_⟩
    cases hv : (s.endpointAt f.object.slot.toNat).receiver with
    | some v => rw [hv] at h; exact handsOver_of h.2.1 h.2.2.1
    | none =>
      rw [hv] at h
      refine ⟨h.1, ?_⟩
      have h := h.2.2
      by_cases hb : wokenBySet s f.object (s.endpointAt f.object.slot.toNat).bound = true
      · rw [ite_eq_left hb] at h ⊢; exact h.2.1
      · rw [ite_eq_right hb] at h ⊢; exact h.2.1
  · obtain ⟨h, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact entered_same hR rfl (.inl ⟨rfl, _, hn⟩) ⟨fun _ => rfl, by dsimp only; rw [hr]; exact h⟩

/-! ## The receive -/

theorem refusals_snd (s : State) (i n : Nat) : (refusals s i n).2 = s.afterRefusals i n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [refusals, State.afterRefusals]
    cases (s.endpointAt i).first with
    | none => rfl
    | some c =>
      dsimp only
      cases s.deliveryChecks c with
      | ok _ => rfl
      | error e => exact ih _

/-- Where the specification gives an error, a discard leaves the state before. -/
theorem left_of_error {e : IpcError} (h : o.next s = .error e) : o.left s = s := by
  cases o with
  | receive p k d rs ts sv now =>
    unfold Op.next at h
    dsimp only at h
    unfold Op.left State.left
    dsimp only
    generalize s.receive (partyOf p) (word64 k) (word64 d) (word64 rs) (word64 ts) sv
      (word64 now) = z at h ⊢
    cases z with
    | error _ => rfl
    | ok _ => cases h
  | _ => rfl

private theorem enter_receive (hU : Usize64) (hB : WaitsBegin) (hD : WaitsDeliver)
    (hC : WaitsComplete) (hL : SchedulerBlock) (hE : SchedulerEnqueue) (hQ : SchedulerRequeue)
    (hA : CompletionWriteReturns) {p : ipc.Party} {k d rs ts now : U64} {sv : Bool}
    (hR : Rests own x s) (hG : Given own (.receive p k d rs ts sv now) env x s) :
    (Op.receive p k d rs ts sv now).enter env x
      ⦃ a z => Entered own (.receive p k d rs ts sv now) env x s a z ⦄ := by
  have ⟨hS, hK, h₀, hs⟩ := hR
  have ⟨⟨_, hw, ho, _⟩, ⟨hh, hl, _⟩, ⟨_, h0, _, h1, _, h2, h3, _⟩, _⟩ := hs
  obtain ⟨hd, hO, hT, hP, hN, hY, hW⟩ := hG
  obtain ⟨⟨r, I, c, w, wc, T, q, l, t, b, ws, y, z⟩, he, -, rfl, -, h⟩ := spec_iff.1 (receive_spec
    hU hB hD hC hL hE hQ hA x.I x.c x.w x.wc x.T x.q x.l x.t x.ws s x.audit x.contexts env.bounds
    env.codes p k d rs ts sv now hS hK h₀ (runs_of_party hP) hN hO hT h0 h1 h2 h3 hl.2.2.2 hY hW
    hw hh ho hd)
  refine spec_of_eq (a := (.returned r, ⟨I, c, w, wc, T, q, l, t, ws, x.audit, z⟩))
    (by simp only [Op.enter, he, bind_ok, uncurry_apply_pair]) ?_
  generalize hr : s.receive (partyOf p) (word64 k) (word64 d) (word64 rs) (word64 ts) sv
    (word64 now) = v at h
  have hn : (Op.receive p k d rs ts sv now).next s = v.map (·.1) :=
    congrArg (Except.map Prod.fst) hr
  rcases r with r | e <;> rcases v with v | ⟨s', v⟩ <;> try exact h.elim
  swap
  · obtain ⟨h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact entered_same hR (left_of_error hn) (.inl ⟨rfl, _, hn⟩) ⟨fun _ => rfl, by
      dsimp only; rw [hr]; exact h⟩
  obtain ⟨hv, h⟩ := h
  by_cases hc : (passed (word64 d) (word64 now) || !sv) = true
  · rw [ite_eq_left hc] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    refine entered_same hR ?_ (.inr ⟨rfl, hn⟩) ⟨fun _ => rfl, by
      dsimp only; rw [hr]; exact ⟨hv, (ite_eq_left hc).mpr ⟨rfl, rfl⟩⟩⟩
    unfold Op.left State.left
    dsimp only
    rw [hr]
    split
    · exact ite_eq_left hc
    · rfl
  · rw [ite_eq_right hc] at h
    obtain ⟨f, hf, hW, -, -, -, hY, ⟨B, hB, hK⟩, hz, -⟩ := h
    have hX := stands_of (x := ⟨I, c, w, wc, T, q, l, t, ws, x.audit, z⟩) hB hK
    refine ⟨nofun, fun _ => ⟨s', B, hn, hX⟩, ⟨B, s', hX⟩, ?_, rfl, nofun, ?_⟩
    · rw [refusals_snd] at hW
      unfold Op.left State.left
      dsimp only
      rw [hr, hf]
      exact (congrArg (Written I w T q l t) (ite_eq_right hc)).mpr hW
    · dsimp only
      rw [hr]
      exact ⟨hv, (ite_eq_right hc).mpr ⟨hz, f, hf, hY⟩⟩

/-- Every entry, from values at rest, against the specification. -/
theorem enter_spec (hU : Usize64) (hB : FromWaits.WaitsBegin) (hD : FromWaits.WaitsDeliver)
    (hC : FromWaits.WaitsComplete) (hS : FromWaits.WaitsSourceReady)
    (hW : FromWaits.CompletionWriteReturns) (hL : SchedulerBlock) (hE : SchedulerEnqueue)
    (hQ : SchedulerRequeue) (hR : Rests own x s) (hG : Given own o env x s) :
    o.enter env x ⦃ a y => Entered own o env x s a y ⦄ := by
  replace hC := waitsComplete_of hC
  cases o with
  | call => exact enter_call hU (waitsBegin_of hB) hC (waitsSourceReady_of hS) hL hE hR hG
  | receive =>
    exact enter_receive hU (waitsBegin_of hB) (waitsDeliver_of hD) hC hL hE hQ
      (completionWriteReturns_of hW) hR hG
  | reply => exact enter_reply hU hC hE hQ hR hG
  | settle => exact enter_settle hU hC hE hQ hR hG
  | replyDeleted => exact enter_replyDeleted hU hC hE hQ hR hG
  | drainStep => exact enter_drainStep hU hC hE hQ hR hG

/-! ## What a transaction leaves -/

/-- What a transaction leaves, with the answer `a`, whether it is `done`, and the values
`x'`: these rest at the state that `After` names, and their contexts are those that the
entry left, with the results of the completion written into them when it is done. -/
def Closed (own : Homes) (o : Op) (env : Env) (keep : Bool) (point : objects.FaultPoint)
    (x : Values) (s : State) (a : Answer) (done : Bool) (x' : Values) : Prop :=
  ∃ y s', Entered own o env x s a y ∧ Rests own x' s' ∧ After o keep point s done s' ∧
    if done then ContextsWritten env.bounds env.codes y.wc.completion y.contexts x'.contexts
    else x'.contexts = y.contexts

variable {keep : Bool} {point : objects.FaultPoint} {y : Values}

/-- The write set of an entry that is kept, written back to the code `z`. -/
theorem closed_kept {next : State} {z : CodeState} (hE : Entered own o env x s a y)
    (hk : keep = true) (hp : point.armed = false) (h : z.RestsAt next)
    (hn : o.next s = .ok next) (hS : next.Sound own)
    (hc : ContextsWritten env.bounds env.codes y.wc.completion y.contexts z.y) :
    Closed own o env keep point x s a true (values z) := by
  refine ⟨y, next, hE, rests_iff.2 ⟨h, hS⟩, ?_, hc⟩
  unfold After
  rw [hn, hk, hp]
  exact ⟨rfl, rfl⟩

/-- The write set of an entry that fails, is not kept or meets an armed point, discarded. -/
theorem closed_dropped (hE : Entered own o env x s a y) (hS : (o.left s).Sound own)
    (h : (a.passed && keep) = false ∨ point.armed = true) :
    Closed own o env keep point x s a false (values (dropped (code y))) := by
  obtain ⟨_, _, hX⟩ := hE.shaped
  refine ⟨y, _, hE, rests_iff.2 ⟨(dropped_rests hX hE.written).1, hS⟩, ?_, rfl⟩
  unfold After
  cases ha : a.passed with
  | false =>
    obtain ⟨-, _, he⟩ := hE.failed ha
    rw [he]
    exact ⟨rfl, left_of_error he⟩
  | true =>
    obtain ⟨_, _, hn, -⟩ := hE.stands ha
    have hk : (keep && !point.armed) = false := by
      rw [ha, Bool.true_and] at h
      rcases h with h | h <;> rw [h] <;> simp
    rw [hn, hk]
    exact ⟨rfl, rfl⟩

end Krepi.Proofs.Ipc.Refinement.TransactEntryLemmas
