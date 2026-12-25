module

public import Krepi.Statements.Ipc.Receive
public import Krepi.Proofs.Ipc.Refinement.TakeLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CloseLemmas
import Krepi.Proofs.Ipc.CallFrameLemmas
import Krepi.Proofs.Ipc.ReceiveFrameLemmas
import Krepi.Proofs.Ipc.Refinement.BlockReceiveLemmas
import Krepi.Proofs.Ipc.Refinement.CapsCountsLemmas
import Krepi.Proofs.Ipc.Refinement.CapsLookupLemmas
import Krepi.Proofs.Ipc.Refinement.CapsPlacingPlanLemmas
import Krepi.Proofs.Ipc.Refinement.ConclusionLemmas
import Krepi.Proofs.Ipc.Refinement.DeliveryChecksLemmas
import Krepi.Proofs.Ipc.Refinement.PathSpecLemmas
import Krepi.Proofs.Ipc.Refinement.ViewSpecLemmas
import Krepi.Proofs.Ipc.Refinement.WaitCopiesLemmas

/-!
# IPC: the entry of a receive

`ipc.receive` against `State.receive`. `receive_code_eq` gives it on every path: its
checks on the values that it reads (`entryChecks`), which are those of
`State.receiveChecks` (`entryChecks_meets`), then the last check of the generation of the
wait (`gated`) and the end at once, or the calls of the queue and the block (`received`).
`received_spec` is the last path; `receive_spec` is the theorem of the entry.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Ipc Krepi.Spec.Ipc Krepi.Statements Krepi.Statements.Ipc
open Krepi.Spec.Capabilities (Found)
open Krepi.Statements.Ipc.Caps (foundOf errorOf)
open Krepi.Statements.Ipc.Objects (InPlace refOf tableOf)
open Krepi.Proofs.Capabilities.Refinement (Occupied occupied_of_resolve)
open Krepi.Proofs.Ipc.ReceiveFrameLemmas (receiveChecks_ok lookup_facts)
open Krepi.Proofs.Objects.Refinement (spec_iff spec_of_eq word32_toNat word64_toNat)
open Krepi.Proofs.Ipc.Refinement.CapsLemmas (tables_check_slot_spec tables_lookup_spec
  stored_of_empty)
open Krepi.Proofs.Ipc.Refinement.CopiesLemmas (waiting_eq)
open Krepi.Proofs.Ipc.Refinement.ObjectsLemmas (branch_ok branch_err from_residual_err exc_ok_bind
  inPlace_comp)
open Krepi.Proofs.Ipc.Refinement.RelationLemmas Krepi.Proofs.Ipc.Refinement.SpecLemmas

namespace Krepi.Proofs.Ipc.Refinement.EntryLemmas

variable {bounds : context.Bounds} {codes : ipc.Codes} {s : State}

/-! ## The code on every path -/

/-- What `receive` returns. -/
abbrev Out : Type := core.result.Result ipc.Returned ipc.IpcError × ipc.Ipc × ipc.IpcCopies ×
  waits.Waits × waits.WaitCopies × capabilities.Tables × scheduler.RunQueues × ledger.Ledger ×
  objects.ObjectTable × (objects.ObjectTable → objects.ObjectTable) × objects.WriteSet ×
  objects.Audit × Slice context.Context

/-- The code `x` with the result `r` and the borrow `b`, as `receive` returns them. -/
def CodeState.out (x : CodeState) (r : core.result.Result ipc.Returned ipc.IpcError)
    (b : objects.ObjectTable → objects.ObjectTable) : Out :=
  (r, x.I, x.c, x.w, x.wc, x.T, x.q, x.l, x.t, b, x.ws, x.a, x.y)

/-- The checks of a receive of `v` from the results `x` and `y` of the checks of its two slots `rs`
and `ts`, and `z` of the lookup of the endpoint. -/
def entryChecks (I : ipc.Ipc) (c : ipc.IpcCopies) (v : ipc.Party) (rs ts : U64)
    (x y : core.result.Result Unit capabilities.CapabilityError)
    (z : core.result.Result capabilities.Found capabilities.CapabilityError) :
    core.result.Result capabilities.Found ipc.IpcError :=
  if beyond x || beyond y then .Err .InvalidSlot
  else if word64 rs == word64 ts then .Err .SameSlot
  else match z with
    | .Err e => .Err (capError e)
    | .Ok f =>
      if refOf (endpointFor I c f.object).bound = refOf v.thread then
        if (replyFor I c v.thread).serving.isSome then .Err .ReplyPending
        else match x with
          | .Err e => .Err (capError e)
          | .Ok _ => match y with
            | .Err e => .Err (capError e)
            | .Ok _ => .Ok f
      else .Err .NotReceiver

/-- A receive of `v` that does not end at once, from the code `x`: the calls that it takes and then
the block, each within the borrow `W` of the object table. -/
def received (x : CodeState) (W : (objects.ObjectTable → objects.ObjectTable) →
    objects.ObjectTable → objects.ObjectTable) (bounds : context.Bounds) (codes : ipc.Codes)
    (v : ipc.Receiver) (f : capabilities.Found) (dl now : U64) : Result Out := do
  let (r, I, c, w, wc, T, q, l, t, b, ws, a, y) ← ipc.delivery.take x.I x.c x.w x.wc x.T x.q x.l
    x.t x.ws x.a x.y bounds codes v f.object now
  match r with
  | .Err e => ok (.Err e, I, c, w, wc, T, q, l, t, W b, ws, a, y)
  | .Ok (some m) => ok (.Ok (.Results (.Success m)), I, c, w, wc, T, q, l, t, W b, ws, a, y)
  | .Ok none => do
    let (r, c, wc, q, l, t₁, b₁, ws) ← ipc.waiting.block_receive I c w wc q l t ws v f dl now
    ok (r, I, c, w, wc, T, q, l, t₁, W fun x => b (reborrow t b₁ x), ws, a, y)

/-- A receive whose checks have passed: the end at once with `o`, or the last check, that the wait
has a generation left, which reads the queue only when it has none, and the rest. -/
def gated (x : CodeState) (bounds : context.Bounds) (codes : ipc.Codes) (v : ipc.Receiver)
    (f : capabilities.Found) (o : Option waits.Outcome) (dl now : U64) : Result Out :=
  match o with
  | some o => ok (x.out (.Ok (.Results o)) (reborrow x.t id))
  | none =>
    if (word64 (waitFor x.w x.wc v.party.thread).generation).toNat == GENERATION_LIMIT then do
      let (b, t, b₁) ← ipc.delivery.any_passes x.I x.c x.w x.wc x.T x.l x.t x.ws f.object
        v.party.process
      if b then
        received { x with t := t } (fun g => reborrow x.t fun y => b₁ (reborrow t g y)) bounds codes
          v f dl now
      else ok (CodeState.out { x with t := t } (.Err .WaitGenerationExhausted) (reborrow x.t b₁))
    else received x (reborrow x.t) bounds codes v f dl now

/-- `receive` on every path, by the results of the two checks of slots and of the lookup. -/
theorem receive_code_eq {x : CodeState} (he : ShapedPlaces x.c.endpoint_places)
    (hr : ShapedPlaces x.c.reply_places)
    (hw : PlacesShaped x.wc.index x.wc.slots.val x.wc.len.val) {v : ipc.Party}
    {ep dl rs ts now : U64} {sv : Bool}
    {x₁ x₂ : core.result.Result Unit capabilities.CapabilityError}
    {z : core.result.Result capabilities.Found capabilities.CapabilityError}
    (h1 : capabilities.Tables.check_slot x.T x.t x.ws v.process rs = ok x₁)
    (h2 : capabilities.Tables.check_slot x.T x.t x.ws v.process ts = ok x₂)
    (h3 : capabilities.Tables.lookup x.T x.t v.process ep .Endpoint capabilities.Rights.RECEIVE =
      ok z) :
    ipc.receive x.I x.c x.w x.wc x.T x.q x.l x.t x.ws x.a x.y bounds codes v ep dl rs ts sv now =
      match entryChecks x.I x.c v rs ts x₁ x₂ z with
      | .Err e => ok (x.out (.Err e) (reborrow x.t id))
      | .Ok f => gated x bounds codes ⟨v, rs, ts⟩ f (endedAt dl now sv) dl now := by
  unfold ipc.receive entryChecks
  simp only [h1, h2, slot_numbers_eq, bind_ok]
  cases h4 : (beyond x₁ || beyond x₂)
  swap; · simp only [↓reduceIte, branch_err, from_residual_err, bind_ok]; rfl
  cases h5 : (word64 rs == word64 ts)
  swap
  · simp only [Bool.false_eq_true, ↓reduceIte, branch_err, from_residual_err, bind_ok]; rfl
  simp only [Bool.false_eq_true, ↓reduceIte, branch_ok, h3, found_eq, bind_ok]
  rcases z with f | e
  swap; · simp only [mapResult, branch_err, from_residual_err, bind_ok]; rfl
  simp only [mapResult, branch_ok, bind_ok, id, endpoint_of_eq he, binding_eq]
  by_cases h6 : refOf (endpointFor x.I x.c f.object).bound = refOf v.thread
  swap; · simp only [h6, ↓reduceIte, branch_err, from_residual_err, bind_ok]; rfl
  simp only [h6, ↓reduceIte, branch_ok, bind_ok, reply_of_eq hr, serves_none_eq]
  cases h7 : (replyFor x.I x.c v.thread).serving.isSome
  swap; · simp only [↓reduceIte, branch_err, from_residual_err, bind_ok]; rfl
  simp only [Bool.false_eq_true, ↓reduceIte, branch_ok, bind_ok, slot_eq]
  rcases x₁ with _ | e
  swap; · simp only [mapResult, branch_err, from_residual_err, bind_ok]; rfl
  rcases x₂ with _ | e
  swap; · simp only [mapResult, branch_ok, branch_err, from_residual_err, bind_ok]; rfl
  simp only [mapResult, branch_ok, bind_ok, ended_at_once_eq, waiting_eq hw, wait_generation_eq]
  cases endedAt dl now sv with
  | some _ => rfl
  | none =>
    simp only [gated, Option.isNone_none, Bool.true_and]
    cases (word64 (waitFor x.w x.wc v.thread).generation).toNat == GENERATION_LIMIT <;>
      simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [received]
      congr 1; funext ⟨r, _, _, _, _, _, _, _, _, _, _, _, _⟩
      rcases r with ⟨_ | _⟩ | _ <;>
        simp only [uncurry_apply_pair, branch_ok, branch_err, from_residual_err, bind_ok] <;> rfl
    · congr 1; funext ⟨b, _, _⟩
      cases b <;> simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
      · rfl
      simp only [received]
      congr 1; funext ⟨r, _, _, _, _, _, _, _, _, _, _, _, _⟩
      rcases r with ⟨_ | _⟩ | _ <;>
        simp only [uncurry_apply_pair, branch_ok, branch_err, from_residual_err, bind_ok] <;> rfl

/-! ## The checks -/

/-- The endpoint that a lookup finds is live, and so is the process of the caller. -/
private theorem lookup_live {p : Party} {h : UInt64} {f : Found} (hE : s.caps.EpochsMatch)
    (hf : s.caps.lookupFor p.process h .receive = .ok f) :
    isOk (s.table.resolve f.object .endpoint) = true ∧ Occupied s.caps p.process := by
  unfold Krepi.Spec.Capabilities.State.lookupFor Krepi.Spec.Capabilities.State.lookup at hf
  obtain ⟨⟨j, e⟩, h1, h2⟩ := Krepi.Proofs.Capabilities.CapTableLemmas.cap_bind_ok.1 hf
  rw [Krepi.Proofs.Capabilities.CapTableLemmas.cap_pure_ok] at h2
  subst h2
  obtain ⟨sl, hsl⟩ :=
    (Krepi.Proofs.Capabilities.CloseLemmas.resolveHandle_ok h1).2.2.2.2.2.2.2.2.1 rfl
  rw [Krepi.Proofs.Ipc.CallFrameLemmas.resolveHandle_kind h1 (k := .endpoint) rfl] at hsl
  refine ⟨?_, occupied_of_resolve hE h1⟩
  show isOk (s.caps.objects.resolve e.object .endpoint) = true
  rw [show s.caps.objects.resolve e.object .endpoint = .ok sl from hsl]; rfl

/-- The two slots of a receive whose checks pass. -/
private theorem checks_slots {p : Party} {h rs ts : UInt64} {f : Found}
    (hc : s.receiveChecks p h rs ts = .ok f) : rs ≠ ts ∧ ∀ x, x = rs ∨ x = ts →
      x.toNat < s.caps.slots ∧ s.caps.checkTarget p.process x.toNat = .ok () := by
  rw [receiveChecks_eq] at hc
  split at hc; · cases hc
  next h1 =>
  split at hc; · cases hc
  next h2 =>
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_le] at h1
  rcases h0 : s.caps.lookupFor p.process h .receive with _ | f' <;> rw [h0] at hc
  · cases hc
  simp only [Except.mapError, exc_ok_bind] at hc
  split at hc; · cases hc
  split at hc; · cases hc
  rcases h3 : s.caps.checkTarget p.process rs.toNat with _ | _ <;> rw [h3] at hc
  · cases hc
  rcases h4 : s.caps.checkTarget p.process ts.toNat with _ | _ <;> rw [h4] at hc
  · cases hc
  refine ⟨fun e => h2 (beq_iff_eq.2 e), ?_⟩
  rintro x (rfl | rfl)
  exacts [⟨h1.1, h3⟩, ⟨h1.2, h4⟩]

/-- The checks of the code are those of `State.receiveChecks`. -/
theorem entryChecks_meets {I : ipc.Ipc} {c : ipc.IpcCopies} {w : waits.Waits}
    {wc : waits.WaitCopies} {q : scheduler.RunQueues} {l : ledger.Ledger}
    {t : objects.ObjectTable} {ws : objects.WriteSet} {B : Krepi.Spec.Objects.WriteSet}
    (h : Parts I c w wc q l t ws B s) (hE : s.caps.EpochsMatch) {v : ipc.Party}
    (hl : s.liveThread (refOf v.thread) = true) {ep rs ts : U64}
    {x y : core.result.Result Unit capabilities.CapabilityError}
    {z : core.result.Result capabilities.Found capabilities.CapabilityError}
    (hx : Agrees (fun _ _ => True) errorOf x (if s.caps.slots ≤ (word64 rs).toNat then
      .error .invalidSlot else s.caps.checkTarget (partyOf v).process (word64 rs).toNat))
    (hy : Agrees (fun _ _ => True) errorOf y (if s.caps.slots ≤ (word64 ts).toNat then
      .error .invalidSlot else s.caps.checkTarget (partyOf v).process (word64 ts).toNat))
    (hz : Agrees (foundOf · = ·) errorOf z
      (s.caps.lookupFor (partyOf v).process (word64 ep) .receive)) :
    Meets (foundOf · = ·) (entryChecks I c v rs ts x y z)
      (s.receiveChecks (partyOf v) (word64 ep) (word64 rs) (word64 ts)) := by
  unfold entryChecks
  rw [receiveChecks_eq, beyond_of_agrees hx, beyond_of_agrees hy]
  by_cases h0 : (decide (s.caps.slots ≤ (word64 rs).toNat) ||
    decide (s.caps.slots ≤ (word64 ts).toNat)) = true
  · rw [ite_eq_left h0, ite_eq_left h0]; exact rfl
  rw [ite_eq_right h0, ite_eq_right h0]
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h0
  rw [ite_eq_right h0.1] at hx
  rw [ite_eq_right h0.2] at hy
  by_cases h1 : (word64 rs == word64 ts) = true
  · rw [ite_eq_left h1, ite_eq_left h1]; exact rfl
  rw [ite_eq_right h1, ite_eq_right h1]
  rcases hf : s.caps.lookupFor (partyOf v).process (word64 ep) .receive with y' | f' <;>
    rw [hf] at hz <;> rcases z with f | e
  · exact hz.elim
  · obtain rfl : errorOf e = y' := hz
    exact errRel_ofCapability e
  · obtain rfl : foundOf f = f' := hz
    simp only [Except.mapError, exc_ok_bind]
    obtain ⟨-, he⟩ := h.endpoints.endpointFor (r := f.object) (lookup_live hE hf).1
    have hb : (s.endpointAt (foundOf f).object.slot.toNat).bound =
        refOf (endpointFor I c f.object).bound := by
      rw [show (foundOf f).object.slot.toNat = f.object.slot.val from word32_toNat _, ← he]; rfl
    have hs : (s.replyAt (partyOf v).thread.slot.toNat).serving.isSome =
        (replyFor I c v.thread).serving.isSome := by
      rw [show (partyOf v).thread.slot.toNat = v.thread.slot.val from word32_toNat _]
      have hv := congrArg (·.serving) (h.threads.at_ref hl).replyFor.2
      refine (congrArg Option.isSome
        (a₂ := (replyFor I c v.thread).serving.map (·.val)) ?_).trans Option.isSome_map
      refine Eq.trans ?_ hv.symm
      unfold clear; split <;> rfl
    rw [hb, hs, show (partyOf v).thread = refOf v.thread from rfl]
    by_cases h2 : refOf (endpointFor I c f.object).bound = refOf v.thread
    swap
    · rw [ite_eq_right h2, ite_eq_left (bne_iff_ne.2 h2)]; exact rfl
    rw [ite_eq_left h2, ite_eq_right (fun h => bne_iff_ne.1 h h2)]
    split; · exact rfl
    generalize s.caps.checkTarget (partyOf v).process (word64 rs).toNat = X at hx ⊢
    generalize s.caps.checkTarget (partyOf v).process (word64 ts).toNat = Y at hy ⊢
    rcases x with _ | e <;> rcases X with _ | _
    · exact hx.elim
    · rcases y with _ | e <;> rcases Y with _ | _
      exacts [hy.elim, rfl, hy ▸ errRel_ofCapability e, hy.elim]
    · exact hx ▸ errRel_ofCapability e
    · exact hx.elim
  · exact hz.elim

/-! ## The calls and the block -/

/-- A receive that goes on after its checks takes what `State.takeCall` takes: the calls refused are
written back, and the last step delivers the first that is left, or blocks. -/
theorem received_spec (hU : Usize64) (hB : WaitsBegin) (hD : WaitsDeliver) (hC : WaitsComplete)
    (hS : SchedulerBlock) (hE : SchedulerEnqueue) (hA : SchedulerRequeue)
    (hW : CompletionWriteReturns) (hd : BoundsWellFormed bounds) {x₀ : CodeState}
    (h₀ : x₀.RestsAt s) {v : ipc.Receiver} {f : capabilities.Found} {dl now : U64}
    (hr : TakeReady s (partyOf v.party) f.object.slot.val (word64 v.reply, word64 v.transfer)
      now.val) (hn : NoPause s v.party.thread.slot.val)
    (hep : isOk (s.table.resolve (refOf f.object) .endpoint) = true)
    (h1 : (foundOf f).entry.process = (partyOf v.party).process.slot)
    (h2 : (foundOf f).entry.epoch = (partyOf v.party).process.generation)
    (hg : s.receiveBlocks f.object.slot.val = true →
      (s.waitAt v.party.thread.slot.val).generation.toNat < 2 ^ 64 - 1)
    (hdl : dl.val = 0 ∨ now.val < dl.val)
    {W : (objects.ObjectTable → objects.ObjectTable) → objects.ObjectTable → objects.ObjectTable}
    (hV : ∀ g, InPlace x₀.t g → InPlace x₀.t (W g)) :
    received x₀ W bounds codes v f dl now
      ⦃ r I' c' w' wc' T' q' l' t' back ws' a' y' => InPlace x₀.t back ∧
        ∃ (a : ipc.Returned) (b : ReceiveReturn) (s' : State), r = .Ok a ∧ Returned a b ∧
          s.takeCall (partyOf v.party) (foundOf f) (word64 dl) (word64 v.reply, word64 v.transfer)
            (word64 now) s.threadCapacity = .ok (s', b) ∧
          let X := refusals s f.object.slot.val s.threadCapacity
          ∃ x, AfterRefusals bounds codes s f.object.slot.val x₀ X.1 x X.2 ∧
            ChangedOnce s X.2 s' ∧
            LastStep x ⟨I', c', w', wc', T', q', l', t', ws', a', y'⟩ X.2 s'
              (match (X.2.endpointAt f.object.slot.val).first with
              | none => blockKeys X.2 v.party.thread.slot.val f.object.slot.val
                (deadlineKeys (rawWait w' wc' v.party.thread.slot.val).wait)
              | some j => takeKeys X.2 (partyOf v.party) j f.object.slot.val
                (word64 v.reply, word64 v.transfer)) ⦄ := by
  have hi := (endpoint_reads hep).2.2.1
  have hv : (partyOf v.party).thread.slot.toNat = v.party.thread.slot.val := word32_toNat _
  have ho : (foundOf f).object.slot.toNat = f.object.slot.val := word32_toNat _
  have hT := (refusals_rest s.threadCapacity (rest_refl hr.calls hi) (queue_length s _)).2.2.2
    (partyOf v.party) (foundOf f) (word64 dl) (word64 v.reply, word64 v.transfer) (word64 now) ho
  have hb₀ := receiveBlocks_of_refusals hr.calls hi
  obtain ⟨⟨r, I, c, w, wc, T, q, l, t, b, ws, a, y⟩, f1, hb, x, hx, hX⟩ :=
    spec_iff.1 (take_spec (f := foundOf f) (codes := codes) hU hC hE hD hA hW hd h₀ hr hep ho)
  generalize refusals s f.object.slot.val s.threadCapacity = X at *
  simp only [received, f1, bind_ok, uncurry_apply_pair]
  rcases hf : (X.2.endpointAt f.object.slot.val).first with _ | j <;>
    simp only [hf] at hX hT hb₀
  · -- the block
    obtain ⟨rfl, rfl⟩ := hX
    obtain ⟨hR, hk⟩ := hr.rest hx.calls
    have e : X.2.threadAt v.party.thread.slot.val = s.threadAt v.party.thread.slot.val := by
      rw [← hv]; exact hx.calls.others _ hk
    have a1 : X.2.table = s.table := congrArg (·.objects) hx.calls.caps
    have hP : Parts I c w wc q l t ws .empty X.2 := hx.parts
    obtain ⟨⟨_, c₂, wc₂, q₂, l₂, t₂, b₂, ws₂⟩, f2, rfl, ⟨ht, hb₂⟩, s', B, hs, hst, hP', hp', hc, h3,
      h4, h5, h6⟩ := spec_iff.1 (block_receive_spec (rc := v) (found := f) (dl := dl) hU hB hS hP
        hx.party (fun r => by rw [show tableOf t = X.2.table from hP.objects]) hR.owner hR.times
        hR.runs (by rw [NoPause, State.waitAt, e]; exact hn) (by rw [a1]; exact hep) h1 h2
        (by rw [State.waitAt, e]; exact hg (hb₀ trivial)) hdl (room_empty (by
          have := chargeItems_length X.2
          simp only [blockKeys, List.append_nil, List.length_cons]; split <;> omega)))
    obtain rfl : t = t₂ := ht.symm
    simp only [f2, bind_ok, uncurry_apply_pair]
    refine spec_of_eq rfl ⟨hV _ (inPlace_comp hb (tableKept_wrap ⟨rfl, hb₂⟩).2), .Blocked, .blocked,
      s', rfl, trivial, hT.trans hs, _, hx, changedOnce_of_rest hx.calls fun j hj => ?_, ?_⟩
    · obtain ⟨-, -, -, h7⟩ := blockReceive_view hs hv ho
        (by rw [hP.threads.len]; exact (liveThread_reads hR.runs.1).2.2.1)
        (by rw [hP.endpoints.len, a1]; exact hi) (hv ▸ hR.runs.2.1)
      refine (h7 j).trans (ite_eq_right fun hj' => hk ?_)
      rw [hx.calls.queue, hv, ← hj']; exact List.mem_append_left _ hj
    · exact
        { stands := ⟨B, hP', hp', hc ▸ hst.caps hx.caps fun k hk => by
            simp only [blockKeys, List.cons_append, List.mem_cons, List.mem_append] at hk
            rcases hk with rfl | rfl | hk | hk
            exacts [trivial, trivial, plain_charge _ _ hk, plain_deadline _ _ hk]⟩
          moved := h6, completion := h3, sources := h4, frame := ⟨rfl, h5⟩
          same := ⟨rfl, rfl, rfl, rfl, rfl⟩
          keys := hst.toGrown.exactKeys fun _ => Iff.rfl }
  · -- the delivery
    obtain ⟨m, s', res, rfl, hm, hs, hL, hO⟩ := hX
    refine spec_of_eq rfl ⟨hV _ hb, .Results (.Success m), .results res, s', rfl, hm, hT.trans hs,
      x, hx, hO, hL⟩

/-! ## The entry -/

/-- `receive`. -/
theorem receive_spec : Receive := by
  intro hU hB hD hC hS hE hA hW I c w wc T q l t ws s a y bounds codes v ep dl rs ts sv now
  dsimp only
  intro hP hK h₀ hr hn hO hN h1 h2 h3 h4 h5 hT hQ hF hH hG hd
  obtain ⟨hP, hp⟩ := stateRepr_parts.1 hP
  have hx₀ : (⟨I, c, w, wc, T, q, l, t, ws, a, y⟩ : CodeState).RestsAt s := ⟨⟨hP, hp, hK⟩, h₀⟩
  obtain ⟨x₁, e1, m1⟩ := spec_iff.1 (tables_check_slot_spec hU hK v.process rs)
  obtain ⟨x₂, e2, m2⟩ := spec_iff.1 (tables_check_slot_spec hU hK v.process ts)
  obtain ⟨z, e3, m3⟩ := spec_iff.1 (tables_lookup_spec hU T t s.caps v.process ep .Endpoint
    capabilities.Rights.RECEIVE (stored_of_empty hK))
  have hM := entryChecks_meets (ep := ep) hP hH.1 hr.1 m1 m2 (by
    unfold capabilities.Rights.RECEIVE at m3; exact m3)
  have hcode := receive_code_eq (x := ⟨I, c, w, wc, T, q, l, t, ws, a, y⟩) (bounds := bounds)
    (codes := codes) (dl := dl) (sv := sv) (now := now) hP.ipcHeld.endpoints hP.ipcHeld.replies
    hP.waitsHeld.shaped.1 e1 e2 e3
  dsimp only at hcode
  rw [hcode, receive_eq]
  rcases meets_cases hM with ⟨f, _, hf, hf', rfl⟩ | ⟨e, _, hf, hf', hE⟩ <;> rw [hf, hf']
  swap
  · exact spec_of_eq rfl ⟨(tableKept_refl t).2, rfl, rfl, hE, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl⟩
  obtain ⟨hl, -, hs⟩ := receiveChecks_ok hf'
  obtain ⟨hs1, hs2⟩ := checks_slots hf'
  obtain ⟨hep, hoc⟩ := lookup_live hH.1 hl
  obtain ⟨-, g1, g2⟩ := lookup_facts hl
  have hv : (partyOf v).thread.slot.toNat = v.thread.slot.val := word32_toNat _
  have ho : (foundOf f).object.slot.toNat = f.object.slot.val := word32_toNat _
  have hgen : word64 (waitFor w wc v.thread).generation = (s.waitAt v.thread.slot.val).generation :=
    (hP.threads.at_ref hr.1).waitFor.2.2.2.1
  simp only [exc_ok_bind, hv, ho] at hn ⊢
  obtain ⟨o, ho', hoN⟩ : ∃ o, endedAt dl now sv = o ∧
    o.isNone = (!passed (word64 dl) (word64 now) && sv) := ⟨_, rfl, endedAt_isNone ..⟩
  rw [ho', ← hoN]
  rcases o with _ | o
  swap
  · -- the end at once
    unfold endedAt at ho'
    cases hpd : passed (word64 dl) (word64 now) <;> cases sv <;>
      simp only [hpd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, reduceCtorEq] at ho' <;>
      subst ho' <;>
      simp only [gated, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        Bool.true_or, Bool.not_false, Bool.or_true] <;>
      exact spec_of_eq rfl ⟨(tableKept_refl t).2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl⟩
  -- the calls of the queue
  obtain ⟨hpd, rfl⟩ : passed (word64 dl) (word64 now) = false ∧ sv = true := by
    revert hoN; cases passed (word64 dl) (word64 now) <;> cases sv <;> simp
  simp only [hpd, Option.isNone_none, Bool.true_and, Bool.not_true, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte]
  have hdl : dl.val = 0 ∨ now.val < dl.val := by
    unfold passed at hpd
    simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, word64_toNat,
      Nat.not_le] at hpd
    exact hpd.imp_left fun h => (word64_toNat dl).symm.trans (congrArg (·.toNat) h)
  have hready : TakeReady s (partyOf v) f.object.slot.val (word64 rs, word64 ts) now.val :=
    { calls := ⟨sized_of_parts hP, h1, h2, h3, h4⟩, runs := hr
      idle := by
        rw [hv]; exact ((hP.threads.at_ref hr.1).running (by rw [← hv, hr.2.2]; nofun)).2.2.2
      serving := hs, owner := hO, times := hN, transfers := hT, loans := h5, formed := hF
      holds := hH, objects := hG, process := hoc, apart := hs1, slots := hs2
      quota := by rw [← ho]; exact hQ _ hf' }
  rcases show (∃ W, (∀ g, InPlace t g → InPlace t (W g)) ∧
      gated ⟨I, c, w, wc, T, q, l, t, ws, a, y⟩ bounds codes ⟨v, rs, ts⟩ f none dl now =
        received ⟨I, c, w, wc, T, q, l, t, ws, a, y⟩ W bounds codes ⟨v, rs, ts⟩ f dl now ∧
      (s.receiveBlocks f.object.slot.val &&
        (s.waitAt v.thread.slot.val).generation.toNat == GENERATION_LIMIT) = false) ∨
      (∃ b, InPlace t b ∧
        gated ⟨I, c, w, wc, T, q, l, t, ws, a, y⟩ bounds codes ⟨v, rs, ts⟩ f none dl now =
          ok (CodeState.out ⟨I, c, w, wc, T, q, l, t, ws, a, y⟩ (.Err .WaitGenerationExhausted) b) ∧
        (s.receiveBlocks f.object.slot.val &&
          (s.waitAt v.thread.slot.val).generation.toNat == GENERATION_LIMIT) = true) by
    simp only [gated, hgen]
    cases (s.waitAt v.thread.slot.val).generation.toNat == GENERATION_LIMIT
    · exact .inl ⟨reborrow t, fun g hg => (tableKept_wrap ⟨rfl, hg⟩).2, rfl, Bool.and_false _⟩
    obtain ⟨⟨_, t₁, b₁⟩, f1, ⟨rfl, k1⟩, rfl⟩ :=
      spec_iff.1 (any_passes_spec hU hP hP.objects hK hG hT h1 hep v.process)
    simp only [f1, bind_ok, uncurry_apply_pair, ↓reduceIte]
    cases s.receiveBlocks f.object.slot.val
    · exact .inl ⟨_, fun g hg => (tableKept_wrap (tableKept_comp ⟨rfl, k1⟩
        (tableKept_wrap ⟨rfl, hg⟩))).2, rfl, rfl⟩
    · exact .inr ⟨_, (tableKept_wrap ⟨rfl, k1⟩).2, rfl, rfl⟩
    with ⟨W, hV, hgd, hgn⟩ | ⟨b, hb, hgd, hgn⟩ <;> rw [hgd, hgn]
  swap
  · exact spec_of_eq rfl ⟨hb, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨⟨r, I', c', w', wc', T', q', l', t', back, ws', a', y'⟩, f1, hb, r', b, s', rfl, hR, hs',
    x, hx, hO, hL⟩ := spec_iff.1 (received_spec (codes := codes) (v := ⟨v, rs, ts⟩) hU hB hD hC hS
      hE hA hW hd hx₀ hready hn hep g1 g2 (fun hb => by
        rw [hb, Bool.true_and, beq_eq_false_iff_ne] at hgn
        have := (s.waitAt v.thread.slot.val).generation.toNat_lt
        show (s.waitAt v.thread.slot.val).generation.toNat < _
        simp only [GENERATION_LIMIT] at hgn; omega) hdl hV)
  refine spec_of_eq f1 ?_
  simp only [Bool.false_eq_true, ↓reduceIte, hs']
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ :
    I' = x.I ∧ w' = x.w ∧ t' = x.t ∧ a' = x.a ∧ y' = x.y := hL.same
  obtain ⟨B, hB⟩ := hL.stands
  obtain ⟨k1, k2⟩ := moved_iff.1 hL.moved
  obtain ⟨-, i1, i2, i3, -⟩ : Frame x.T T' x.q q' x.l l' := hL.frame
  obtain ⟨j1, j2⟩ := hx.tables hx₀
  obtain ⟨n1, n2, n3⟩ := hx.sources
  refine ⟨hb, hx.fixed.2.2, i1.trans hx.fixed.1, hR, foundOf f, rfl, ?_⟩
  rw [ho]
  refine ⟨written_frame ⟨x.c, x.wc, x.T, x.q.copies, x.l.copies, x.ws, rfl, hx.rest,
      stateRepr_parts.2 ⟨hx.parts, hx.party⟩, hx.caps⟩ hL.frame, j1, ?_, fun h => ?_, hx.contexts,
    ⟨B, stateRepr_parts.2 ⟨hB.parts, hB.party⟩, hB.caps⟩,
    hL.completion.trans hx.rest.2.2.2.2.2.2.2.1, runKept_trans hx.run k2 hO,
    recordsKept_trans hx.records k1 (congrArg (·.objects) hx.calls.caps) hO, n1, n2,
    ⟨hL.sources.1.trans n3.1, hL.sources.2.trans n3.2⟩, hL.keys⟩
  · have hq : ({ q' with copies := q.copies } : scheduler.RunQueues) =
      { x.q with copies := q.copies } := by simp only [i1, i2, i3]
    rw [hq]; exact j2
  · obtain rfl := hx.first h
    exact ⟨rfl, rfl, rfl, hL.frame⟩

end Krepi.Proofs.Ipc.Refinement.EntryLemmas
