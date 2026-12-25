module

public import Krepi.Statements.Ipc.Premises
public import Krepi.Proofs.Ipc.Refinement.DeliveryChecksLemmas
public import Krepi.Proofs.Ipc.Refinement.PathSpecLemmas
public import Krepi.Proofs.Ipc.Refinement.WaitStepLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.Ipc.Refinement.CapsDeliverySpecLemmas
import Krepi.Proofs.Ipc.Refinement.ConclusionLemmas
import Krepi.Proofs.Ipc.Refinement.WaitCopiesLemmas
import Krepi.Proofs.Ipc.Refinement.WalkLemmas

/-!
# IPC: the checks of a call

`call_code_eq` gives `ipc.call` on every path: its checks in their order, whose errors write
nothing (`checkedThen`), and then `called`: the call ends at once, or writes its record and joins
the queue or delivers, whose errors it carries. For a live caller the checks are those of the
specification (`call_checked`, `callChecks`). `checked_of` is what the checks of a call that
blocks leave to know.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Ipc Krepi.Spec.Ipc Krepi.Statements Krepi.Statements.Ipc
open Krepi.Spec.BudgetLedger (MAX_LOAN_DEPTH)
open Krepi.Spec.Capabilities (Entry Found)
open Krepi.Spec.Objects (WriteSet)
open Krepi.Statements.Ipc.Caps (foundOf)
open Krepi.Statements.Ipc.Objects (InPlace refOf tableOf)
open Krepi.Proofs.BudgetLedger (exc_bind_ok)
open Krepi.Proofs.Objects.Refinement (spec_iff)
open Krepi.Proofs.Ipc.Refinement.CapsLemmas (SamePlace resolve_handleOf tables_lookup_spec)
open Krepi.Proofs.Ipc.Refinement.CopiesLemmas (waiting_eq)
open Krepi.Proofs.Ipc.Refinement.ObjectsLemmas (branch_ok branch_err from_residual_err exc_ok_bind
  exc_error_bind refOf_slot_toNat)
open Krepi.Proofs.Ipc.Refinement.RelationLemmas
open Krepi.Proofs.Ipc.Refinement.SpecLemmas

namespace Krepi.Proofs.Ipc.Refinement.EntryLemmas

variable {I : ipc.Ipc} {c : ipc.IpcCopies} {w : waits.Waits} {wc : waits.WaitCopies}
  {C : capabilities.Tables} {q : scheduler.RunQueues} {l : ledger.Ledger}
  {t : objects.ObjectTable} {ws : objects.WriteSet} {B : WriteSet} {s : State} {p : Party}

/-! ## The code on every path -/

/-- What `call` returns. -/
abbrev CallOut : Type := core.result.Result ipc.Returned ipc.IpcError × ipc.IpcCopies ×
  waits.WaitCopies × capabilities.Tables × scheduler.RunQueues × ledger.Ledger ×
  objects.ObjectTable × (objects.ObjectTable → objects.ObjectTable) × objects.WriteSet

/-- The reply record that a call of the thread `th` that blocks writes first. -/
def queuedReply (I : ipc.Ipc) (c : ipc.IpcCopies) (th : objects.ObjectRef) (b : U64)
    (m : Std.Array U64 2#usize) (o : Option ipc.QueuedTransfer) : ipc.Reply :=
  { replyFor I c th with call := .Queued, badge := b, message := m, transfer := o }

variable (I c w wc C q l t ws) in
/-- A call of `th` whose checks have passed, within the borrow `W` of the object table: the end
at once `a`, or the record of the call, and the queue or the delivery at once with its error. -/
def called
    (W : (objects.ObjectTable → objects.ObjectTable) → objects.ObjectTable → objects.ObjectTable)
    (th : objects.ObjectRef) (f : capabilities.Found) (o : Option ipc.QueuedTransfer)
    (m : Std.Array U64 2#usize) (dl : U64) (a : Option waits.Outcome) (now : U64) :
    Result CallOut :=
  match a with
  | some a => ok (.Ok (.Results a), c, wc, C, q, l, t, W id, ws)
  | none => do
    let c₁ ← ipc.copies.set_reply c (queuedReply I c th f.badge m o)
    match receiverFor I c (endpointFor I c f.object) none with
    | none => do
      let (r, c₂, wc, q, l, t₁, b, ws) ← ipc.waiting.queue_call c₁ w wc q l t ws
        (queuedReply I c th f.badge m o) (endpointFor I c f.object) f.entry dl now
      ok (mapResult (fun _ => .Blocked) id r, c₂, wc, C, q, l, t₁, W (reborrow t b), ws)
    | some v => do
      let (r, c₂, wc, C, q, l, t₁, b, ws) ← ipc.delivery.at_once I c₁ w wc C q l t ws th v
        (endpointFor I c f.object) f.entry dl now
      ok (mapResult (fun _ => .Blocked) id r, c₂, wc, C, q, l, t₁, W (reborrow t b), ws)

/-- The borrow `b` of the table `t` within the borrow `V`. -/
def within (V : (objects.ObjectTable → objects.ObjectTable) → objects.ObjectTable →
    objects.ObjectTable) (t : objects.ObjectTable) (b : objects.ObjectTable → objects.ObjectTable) :
    (objects.ObjectTable → objects.ObjectTable) → objects.ObjectTable → objects.ObjectTable :=
  fun g => V (reborrow t fun x => b (g x))

variable (c wc C q l ws) in
/-- After the check `r` of a call, with the table `t` within the borrow `V`: its error, with nothing
written, or the rest `k`. -/
def checkedThen {α : Type} (t : objects.ObjectTable)
    (V : (objects.ObjectTable → objects.ObjectTable) → objects.ObjectTable → objects.ObjectTable)
    (r : core.result.Result α ipc.IpcError) (k : α → Result CallOut) : Result CallOut :=
  match r with
  | .Err e => ok (.Err e, c, wc, C, q, l, t, V id, ws)
  | .Ok a => k a

/-- `call` on every path, by the results of its checks. -/
theorem call_code_eq (he : ShapedPlaces c.endpoint_places) (hr : ShapedPlaces c.reply_places)
    (hw : PlacesShaped wc.index wc.slots.val wc.len.val) (v : ipc.Party) (ep dl now : U64)
    (m : Std.Array U64 2#usize) (x : Option ipc.Transfer) (sv : Bool) :
    ipc.call I c w wc C q l t ws v ep m dl x sv now = (do
      let r ← ipc.checks.transfer_form ep x
      checkedThen c wc C q l ws t (reborrow t) r fun _ => do
      let z ← capabilities.Tables.lookup C t v.process ep .Endpoint capabilities.Rights.SEND
      let (y, t₁, b₁) ← ipc.transfers.source C t ws v.process x
      let V₁ := within (reborrow t) t b₁
      let r ← ipc.checks.call_lookups z y
      checkedThen c wc C q l ws t₁ V₁ r fun (f, o) => do
      let r := if (word64 (replyFor I c v.thread).generation).toNat == GENERATION_LIMIT then
        .Err .ReplyExhausted else .Ok ()
      checkedThen c wc C q l ws t₁ V₁ r fun _ => do
      let (r, t₂, b₂) ← ipc.walk.check I c w wc t₁ v.thread (endpointFor I c f.object).bound
      let V₂ := within V₁ t₁ b₂
      checkedThen c wc C q l ws t₂ V₂ r fun _ => do
      let r := if (endedAt dl now sv).isNone &&
        (word64 (waitFor w wc v.thread).generation).toNat == GENERATION_LIMIT then
        .Err .WaitGenerationExhausted else .Ok ()
      checkedThen c wc C q l ws t₂ V₂ r fun _ => do
      let (r, t₃, b₃) ← ipc.transfers.depth C t₂ ws o
      let V₃ := within V₂ t₂ b₃
      checkedThen c wc C q l ws t₃ V₃ r fun _ => do
      let (r, t₄, b₄) ← ipc.delivery.loan_depth l t₃ v.thread
        (receiverFor I c (endpointFor I c f.object) (endedAt dl now sv))
      let V₄ := within V₃ t₃ b₄
      checkedThen c wc C q l ws t₄ V₄ r fun _ =>
        called I c w wc C q l t₄ ws V₄ v.thread f o m dl (endedAt dl now sv) now) := by
  unfold ipc.call
  simp only [reply_of_eq hr, endpoint_of_eq he, receiver_of_eq hr, waiting_eq hw,
    reply_generation_eq, ended_at_once_eq, wait_generation_eq, bind_ok]
  congr 1; funext r
  cases r <;> simp only [checkedThen, branch_ok, branch_err, from_residual_err, bind_ok] <;>
    [skip; rfl]
  congr 1; funext z; congr 1; funext ⟨y, t₁, b₁⟩
  simp only [uncurry_apply_pair]
  congr 1; refine funext ?_; rintro (⟨f, o⟩ | _) <;> simp only [uncurry_apply_pair, branch_ok,
    branch_err, from_residual_err, bind_ok] <;> [skip; rfl]
  cases (word64 (replyFor I c v.thread).generation).toNat == GENERATION_LIMIT <;>
    simp only [Bool.false_eq_true, ↓reduceIte, branch_ok, branch_err, from_residual_err, bind_ok]
    <;> [skip; rfl]
  congr 1; refine funext ?_; rintro ⟨_ | _, t₂, b₂⟩ <;> simp only [uncurry_apply_pair, branch_ok,
    branch_err, from_residual_err, bind_ok] <;> [skip; rfl]
  cases (endedAt dl now sv).isNone &&
      (word64 (waitFor w wc v.thread).generation).toNat == GENERATION_LIMIT <;>
    simp only [Bool.false_eq_true, ↓reduceIte, branch_ok, branch_err, from_residual_err, bind_ok]
    <;> [skip; rfl]
  congr 1; refine funext ?_; rintro ⟨_ | _, t₃, b₃⟩ <;> simp only [uncurry_apply_pair, branch_ok,
    branch_err, from_residual_err, bind_ok] <;> [skip; rfl]
  congr 1; refine funext ?_; rintro ⟨_ | _, t₄, b₄⟩ <;> simp only [uncurry_apply_pair, branch_ok,
    branch_err, from_residual_err, bind_ok] <;> [skip; rfl]
  cases endedAt dl now sv <;> [skip; rfl]
  simp only [called]
  congr 1; funext c₁
  cases receiverFor I c (endpointFor I c f.object) none <;> dsimp only <;> congr 1 <;>
    refine funext ?_ <;> rintro ⟨_ | _, _⟩ <;>
    simp only [uncurry_apply_pair, branch_ok, branch_err, from_residual_err, bind_ok] <;> rfl

/-! ## The checks of a live caller -/

/-- The endpoint that the lookups of a call find is live. -/
private theorem call_endpoint {h : UInt64} {x : Option TransferArg} {f : Found}
    {y : Option (Nat × Entry)} (hl : s.lookupCall p h x = .ok (f, y)) :
    isOk (s.table.resolve f.object .endpoint) = true := by
  have hf : s.caps.lookupFor p.process h .call = .ok f := by
    unfold State.lookupCall at hl
    cases x <;> dsimp only at hl <;> split at hl <;> cases hl <;> assumption
  exact congrArg isOk (lookupFor_resolves hf).1.choose_spec

/-- One more borrow within `V`. -/
private theorem borrow_nest
    {V : (objects.ObjectTable → objects.ObjectTable) → objects.ObjectTable → objects.ObjectTable}
    {b : objects.ObjectTable → objects.ObjectTable}
    (hV : ∀ g, InPlace t (reborrow t g) → InPlace t (V g)) (hb : TableKept t t b) :
    ∀ g, InPlace t (reborrow t g) → InPlace t (within V t b g) := fun g hg =>
  hV _ fun x => by simp only [reborrow, hb.2 (g x)]; exact hg x

/-- `call` of a live thread: its checks are `callChecks`, with nothing written, then `called`. -/
theorem call_checked (hU : Usize64) (h : Parts I c w wc q l t ws B s)
    (hC : Caps.StateRepr C t ws B s.caps) (hS : Caps.Stored C t s.caps) (hf : s.caps.WellFormed)
    (ho : s.caps.objects.WellFormed) (hW : s.CallsWait) (hE : SourcesCurrent s)
    (hR : ReceiverWaits s) {v : ipc.Party} (hl : s.liveThread (refOf v.thread) = true)
    (ep dl now : U64) (m : Std.Array U64 2#usize) (x : Option ipc.Transfer) (sv : Bool) :
    ∃ r W, (∀ g, InPlace t (reborrow t g) → InPlace t (W g)) ∧
      Meets (fun a b => (foundOf a.1, a.2.map queuedTransferOf) = b) r
        (callChecks s (partyOf v) (word64 ep) (word64 dl) (x.map transferArgOf) sv (word64 now)) ∧
      ipc.call I c w wc C q l t ws v ep m dl x sv now = match r with
        | .Err e => ok (.Err e, c, wc, C, q, l, t, W id, ws)
        | .Ok (f, o) => called I c w wc C q l t ws W v.thread f o m dl (endedAt dl now sv) now := by
  have hT : tableOf t = s.table := hS.objects_eq
  have hv : (partyOf v).thread.slot.toNat = v.thread.slot.val := refOf_slot_toNat _
  have k0 : ∀ g, InPlace t (reborrow t g) → InPlace t (reborrow t g) := fun _ hg => hg
  obtain ⟨r, e0, m0⟩ := transfer_form_eq ep x
  obtain ⟨z, e1, m1⟩ := spec_iff.1 (tables_lookup_spec hU C t s.caps v.process ep .Endpoint
    capabilities.Rights.SEND hS)
  replace m1 : Agrees (foundOf · = ·) Caps.errorOf z
      (s.caps.lookupFor (partyOf v).process (word64 ep) .call) := by
    unfold capabilities.Rights.SEND at m1; exact m1
  rw [call_code_eq h.ipcHeld.endpoints h.ipcHeld.replies h.waitsHeld.shaped.1]
  unfold callChecks
  simp only [e0, bind_ok, hv]
  rcases meets_cases m0 with ⟨_, _, rfl, hx, -⟩ | ⟨e, y, rfl, hx, he⟩ <;>
    simp only [hx, exc_ok_bind, exc_error_bind, checkedThen]
  swap; · exact ⟨.Err e, _, k0, he, rfl⟩
  -- the two lookups
  obtain ⟨⟨y, t₁, b₁⟩, e2, k1, m2⟩ := spec_iff.1 (transfer_source_spec hU hC v.process x
    (transferForm_rights hx))
  obtain rfl : t = t₁ := k1.1.symm
  obtain ⟨u, e3, m3⟩ := spec_iff.1 (call_lookups_spec (p := partyOf v) m1 m2)
  simp only [e1, e2, e3, bind_ok, uncurry_apply_pair]
  have w1 := borrow_nest k0 k1
  rcases meets_cases m3 with ⟨⟨f, o⟩, ⟨f', src⟩, rfl, hy, hf', hq⟩ | ⟨e, y, rfl, hy, he⟩ <;>
    simp only [hy, exc_ok_bind, exc_error_bind]
  swap; · exact ⟨.Err e, _, w1, he, rfl⟩
  dsimp only at hf' hq
  subst hf'
  -- the records that the code reads are those of the state
  have hep : isOk (s.table.resolve (refOf f.object) .endpoint) = true := call_endpoint hy
  have hn : (foundOf f).object.slot.toNat = f.object.slot.val := refOf_slot_toNat _
  have he : endpointVal (endpointFor I c f.object) = s.endpointAt f.object.slot.val :=
    (h.endpoints.endpointFor hep).2
  have hb : (s.endpointAt f.object.slot.val).bound = refOf (endpointFor I c f.object).bound := by
    rw [← he]; rfl
  have g1 : word64 (replyFor I c v.thread).generation = (s.replyAt v.thread.slot.val).generation :=
    (replyVal_iff.1 (h.threads.at_ref hl).replyFor.2).1
  have g2 : word64 (waitFor w wc v.thread).generation = (s.waitAt v.thread.slot.val).generation :=
    (h.threads.at_ref hl).waitFor.2.2.2.1
  simp only [g1, hn]
  cases hg : ((s.replyAt v.thread.slot.val).generation.toNat == GENERATION_LIMIT) <;>
    simp only [Bool.false_eq_true, ↓reduceIte]
  swap; · exact ⟨.Err .ReplyExhausted, _, w1, rfl, rfl⟩
  -- the walk
  obtain ⟨⟨r, t₁, b₂⟩, e4, k2, m4⟩ := spec_iff.1 (check_checkCycle h.threads h.endpoints hW hE
    h.ipcHeld h.waitsHeld.shaped hT ho v.thread (endpointFor I c f.object).bound)
  obtain rfl : t = t₁ := k2.1.symm
  have w2 := borrow_nest w1 k2
  simp only [e4, hb, show (partyOf v).thread = refOf v.thread from rfl, bind_ok,
    uncurry_apply_pair]
  rcases meets_cases m4 with ⟨_, _, rfl, hy', -⟩ | ⟨e, y, rfl, hy', he⟩ <;>
    simp only [hy', exc_ok_bind, exc_error_bind]
  swap; · exact ⟨.Err e, _, w2, he, rfl⟩
  -- the generation of the wait
  simp only [endedAt_isNone, g2]
  cases hg' : ((!passed (word64 dl) (word64 now) && sv) &&
      (s.waitAt v.thread.slot.val).generation.toNat == GENERATION_LIMIT) <;>
    simp only [Bool.false_eq_true, ↓reduceIte]
  swap; · exact ⟨.Err .WaitGenerationExhausted, _, w2, rfl, rfl⟩
  -- the depths of the transfer and of the loan
  obtain ⟨⟨r, t₁, b₃⟩, e5, k3, m5⟩ := spec_iff.1 (transfer_depth_spec (p := partyOf v) hU hC hf hy
    hq)
  obtain rfl : t = t₁ := k3.1.symm
  have w3 := borrow_nest w2 k3
  simp only [e5, bind_ok, uncurry_apply_pair]
  rcases meets_cases m5 with ⟨_, y, rfl, hy', rfl⟩ | ⟨e, y, rfl, hy', he⟩ <;>
    simp only [hy', exc_ok_bind, exc_error_bind]
  swap; · exact ⟨.Err e, _, w3, he, rfl⟩
  have hrv : (receiverFor I c (endpointFor I c f.object) (endedAt dl now sv)).isSome =
      ((!passed (word64 dl) (word64 now) && sv) &&
        (s.endpointAt f.object.slot.val).receiver.isSome) := by
    rw [← endedAt_isNone]
    cases endedAt dl now sv with
    | some _ => rfl
    | none =>
      have hr := receiverFor_receiver h.threads hR (endpoint_reads hep).2.2.1 he
      cases hj : (s.endpointAt f.object.slot.val).receiver <;> rw [hj] at hr
      · rw [show receiverFor I c (endpointFor I c f.object) none = none from hr]; rfl
      · obtain ⟨_, hr, -⟩ := hr; rw [hr]; rfl
  obtain ⟨⟨r, t₁, b₄⟩, e6, k4, m6⟩ := spec_iff.1 (loan_depth_spec h.ledger (fun r => by rw [hT]) hl
    (receiverFor I c (endpointFor I c f.object) (endedAt dl now sv)))
  obtain rfl : t = t₁ := k4.1.symm
  replace m6 : r = _ := m6
  have w4 := borrow_nest w3 k4
  simp only [e6, bind_ok, uncurry_apply_pair]
  by_cases hd : (receiverFor I c (endpointFor I c f.object) (endedAt dl now sv)).isSome = true ∧
      MAX_LOAN_DEPTH < s.loanDepth v.thread.slot.val (refOf v.thread)
  · obtain rfl := m6.trans (ite_eq_left hd)
    rw [hrv] at hd
    simp only [hd.1, hd.2, decide_true, Bool.and_self, ↓reduceIte]
    exact ⟨.Err .LoanDepth, _, w4, rfl, rfl⟩
  · obtain rfl := m6.trans (ite_eq_right hd)
    rw [ite_eq_right fun h' => hd ⟨hrv.trans (Bool.and_eq_true_iff.1 h').1,
      of_decide_eq_true (Bool.and_eq_true_iff.1 h').2⟩]
    exact ⟨.Ok (f, o), _, w4, rfl, rfl⟩

/-! ## What the checks say -/

/-- What a call of `p` that blocks knows after its checks, of the endpoint and the entry `f` and of
the transfer `o` that it keeps, whose source resolves by the reference kept. -/
structure CheckedCall (s : State) (p : Party) (h : UInt64) (x : Option TransferArg) (f : Found)
    (o : Option QueuedTransfer) : Prop where
  looked : ∃ src, s.lookupCall p h x = .ok (f, src) ∧ heldTransfer s p src x = o
  live : isOk (s.table.resolve f.object .endpoint) = true
  generation : (s.waitAt p.thread.slot.toNat).generation.toNat < 2 ^ 64 - 1
  depth : (s.endpointAt f.object.slot.toNat).receiver.isSome = true →
    s.loanDepth p.thread.slot.toNat p.thread ≤ MAX_LOAN_DEPTH
  isSome : o.isSome = x.isSome
  source : ∀ y, o = some y → Krepi.Spec.Capabilities.Rights.wellFormed y.rights.toNat = true ∧
    ∃ i e z, s.caps.resolveHandle (s.processOf y.source) (handleOf y.source)
      (.source y.rights.toNat) = .ok (i, e) ∧ s.caps.newPath (s.processOf y.source) i e = .ok z

theorem checked_of {h dl now : UInt64} {x : Option TransferArg} {f : Found}
    {o : Option QueuedTransfer} (hw : s.caps.WellFormed) (hd : passed dl now = false)
    (hc : callChecks s p h dl x true now = .ok (f, o)) : CheckedCall s p h x f o := by
  unfold callChecks at hc
  obtain ⟨_, h1, hc⟩ := exc_bind_ok.1 hc
  obtain ⟨⟨_, src⟩, h2, hc⟩ := exc_bind_ok.1 hc
  dsimp only at hc
  split at hc; · cases hc
  obtain ⟨_, -, hc⟩ := exc_bind_ok.1 hc
  split at hc; · cases hc
  next hg =>
  obtain ⟨_, h3, hc⟩ := exc_bind_ok.1 hc
  split at hc; · cases hc
  next hp =>
  cases hc
  have hh : heldTransfer s p src x = o := by unfold heldTransfer; rw [h3]; cases o <;> rfl
  have h4 : (s.waitAt p.thread.slot.toNat).generation.toNat < 2 ^ 64 - 1 := by
    have := (s.waitAt p.thread.slot.toNat).generation.toNat_lt
    simp only [hd, Bool.not_false, Bool.true_and, beq_iff_eq, GENERATION_LIMIT] at hg
    omega
  have h5 : (s.endpointAt f.object.slot.toNat).receiver.isSome = true →
      s.loanDepth p.thread.slot.toNat p.thread ≤ MAX_LOAN_DEPTH := fun h =>
    Nat.not_lt.1 fun h' => hp (by simp [hd, h, h'])
  rcases x with _ | v
  · obtain rfl : none = o := by cases src <;> exact Except.ok.inj h3
    exact ⟨⟨src, h2, hh⟩, call_endpoint h2, h4, h5, rfl, nofun⟩
  obtain ⟨⟨i, e⟩, rfl, hr⟩ : ∃ y, src = some y ∧
      s.caps.resolveHandle p.process v.source (.source v.rights.toNat) = .ok y := by
    unfold State.lookupCall at h2
    dsimp only at h2
    split at h2 <;> cases h2
    exact ⟨_, rfl, ‹_›⟩
  simp only [State.transferOf] at h3
  cases hn : s.caps.newPath p.process i e with
  | error => rw [hn] at h3; cases h3
  | ok z =>
    obtain ⟨r, z⟩ := z
    obtain rfl : Krepi.Spec.Capabilities.refAt p.process i e.generation = r := by
      unfold Krepi.Spec.Capabilities.State.newPath at hn
      dsimp only at hn
      split at hn <;> cases hn
      rfl
    rw [hn] at h3
    cases h3
    have hp : SamePlace (s.processOf (Krepi.Spec.Capabilities.refAt p.process i e.generation))
      p.process := ⟨rfl, rfl⟩
    refine ⟨⟨_, h2, hh⟩, call_endpoint h2, h4, h5, rfl, fun y hy => ?_⟩
    cases hy
    exact ⟨transferForm_rights h1 _ rfl, i, e, _,
      by rw [hp.resolveHandle]; exact resolve_handleOf hw hr,
      (hp.eq (fun p => s.caps.newPath p i e) fun _ _ => rfl).trans hn⟩

end Krepi.Proofs.Ipc.Refinement.EntryLemmas
