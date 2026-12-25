module

public import Krepi.Statements.Ipc.Ends
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.CloseLemmas
import Krepi.Proofs.Ipc.CallFrameLemmas
import Krepi.Proofs.Ipc.Refinement.CapsLookupLemmas
import Krepi.Proofs.Ipc.Refinement.CapsPartLemmas
import Krepi.Proofs.Ipc.Refinement.CapsRemovalLemmas
import Krepi.Proofs.Ipc.Refinement.ConclusionLemmas
import Krepi.Proofs.Ipc.Refinement.EndDeliveredLemmas
import Krepi.Proofs.Ipc.Refinement.EndpointEntryLemmas

/-!
# IPC: the entries that end a wait

`settle`, `reply_deleted`, `drain_step` and `reply`, each in the form of its statement. The first
three find the live wait of a thread and end it by `ending_settle_spec`. `reply` closes the reply
capability first and ends the call on the state without it, which has the threads, the endpoints
and the withdrawal of the state before.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Ipc
open Krepi.Spec.Ipc
open Krepi.Spec.Capabilities (Found)
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Statements Krepi.Statements.Ipc
open Krepi.Statements.Ipc.Objects (refOf)
open Krepi.Statements.Ipc.Caps (foundOf)
open Krepi.Proofs.Capabilities.CapTableLemmas (cap_bind_ok cap_pure_ok)
open Krepi.Proofs.Capabilities.CloseLemmas (resolveHandle_ok)
open Krepi.Proofs.Capabilities.Refinement (Credited countAfter releasedAfter credited_emptied
  drop_none)
open Krepi.Proofs.Ipc.IpcEntryLemmas (replyTail)
open Krepi.Proofs.Ipc.IpcStateLemmas (resolveThread_ok)
open Krepi.Proofs.Objects.Refinement (spec_iff spec_of_eq)
open Krepi.Proofs.Ipc.Refinement.ObjectsLemmas (branch_ok branch_err from_residual_err exc_ok_bind
  refOf_slot_toNat)
open Krepi.Proofs.Ipc.Refinement.RelationLemmas
open Krepi.Proofs.Ipc.Refinement.SpecLemmas

namespace Krepi.Proofs.Ipc.Refinement.EntryLemmas

variable {s s' : State}

/-! ## The entries without the capability tables -/

theorem settle_spec : Settle := by
  intro hU hC hE hA I c w wc q l t ws B s thread outcome now i o keys result h hS hO hM hN hW hV
    hF hL hH hQ hD hR
  obtain ⟨hp, hP⟩ := stateRepr_parts.1 h
  have hr₀ : result = s.settle (refOf thread) o (word64 now) := rfl
  clear_value result
  obtain ⟨x, hx, ha⟩ := resolve_agrees (k := .Thread) hp.objects hS rfl thread
  obtain ⟨o1, o2, o3⟩ := outcomeIn_reads outcome
  rw [settle_eq] at hr₀
  rcases meets_cases (resolveThread_meets ha) with ⟨a, j, hr, hi, rfl⟩ | ⟨e, y, hr, hi, he⟩ <;>
    rw [hi] at hr₀
  · have hl := (resolveThread_ok hi).2.2.2
    rw [exc_ok_bind, refOf_slot_toNat] at hr₀
    have hlv := liveFor_spec (w := w) (wc := wc) (q := q) hp.threads hp.endpoints hW hl
    have hcode := live_of_eq (I := I) (w := w) hp.ipcHeld hp.waitsHeld.shaped thread
    generalize liveFor I c w wc thread = live at hlv hcode
    rcases live with _ | live
    · rw [ite_eq_left (show _ = CallState.none ∧ _ ≠ WaitKind.receive from hlv)] at hr₀
      subst hr₀
      exact spec_of_eq (a := (.Ok .None, c, wc, q, l, t, reborrow t (reborrow t id), ws)) (by
        simp only [ipc.settle, hx, bind_ok, resolution_eq, hr, branch_ok, hcode, outcome_of_eq,
          ipc.ending.settle, uncurry_apply_pair]
        rfl) ⟨tableKept_wrap (tableKept_refl t), rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [ite_eq_right (by
      rcases live with _ | _ | _ <;> intro h <;>
        first | exact h.2 hlv.2.1 | cases hlv.1.symm.trans h.1)] at hr₀
    obtain ⟨s', e1, hs⟩ := ending_settle_spec (now := now) hU hC hE hA hp hP
      ⟨hS, hO, hM, hN, hW, hV, hF, hL, hQ, hD⟩ hl hlv (hH _ (liveThread_reads hl).2.2.1)
      (outcomeIn outcome)
    simp only [o1, o2, o3] at e1 hs
    replace hr₀ : result = .ok (s', .settled) := hr₀.trans (by rw [e1]; rfl)
    subst hr₀
    obtain ⟨c', wc', q', l', t', b, ws', e2, hk, hend, hc⟩ := hs (hR s' rfl)
    exact spec_of_eq (a := (.Ok .Settled, c', wc', q', l', t', reborrow t b, ws')) (by
      simp only [ipc.settle, hx, bind_ok, resolution_eq, hr, branch_ok, hcode, outcome_of_eq, e2,
        uncurry_apply_pair]
      rfl) ⟨tableKept_wrap hk, hend, hc⟩
  · replace hr₀ : result = .error y := hr₀
    subst hr₀
    exact spec_of_eq (a := (.Err e, c, wc, q, l, t, _, ws)) (by
      simp only [ipc.settle, hx, bind_ok, resolution_eq, hr, branch_err, from_residual_err])
      ⟨tableKept_refl t, he, rfl, rfl, rfl, rfl, rfl⟩

theorem reply_deleted_spec : ReplyDeleted := by
  intro hU hC hE hA I c w wc q l t ws B s caller generation now i keys result h hS hO hM hN hW hV
    hF hL hQ hD hR
  obtain ⟨hp, hP⟩ := stateRepr_parts.1 h
  have hr₀ : result = s.replyDeleted (refOf caller) (word64 generation) (word64 now) := rfl
  clear_value result
  unfold State.replyDeleted at hr₀
  obtain ⟨x, hx, ha⟩ := resolve_agrees (k := .Thread) hp.objects hS rfl caller
  replace ha := resolveThread_meets ha
  have hn := answered_eq x (replyFor I c caller) (liveFor I c w wc caller) generation
  -- a call that is delivered at the generation, or nothing
  obtain ⟨live, hlive, key⟩ : ∃ live, ipc.ending.answered x (replyFor I c caller)
      (liveFor I c w wc caller) generation = ok live ∧ ((live = none ∧ result = .ok (s, .none)) ∨
        s.liveThread (refOf caller) = true ∧ (∃ v, live = some (.Delivered v)) ∧
        LiveAs s caller.slot.val live ∧ result = (endLive s caller.slot.val
          (some (.status .peerClosed)) none true (word64 now)).map (·, .settled)) := by
    cases hr : s.resolveThread (refOf caller) <;> rw [hr] at ha hr₀ <;> rcases x with _ | _ <;>
      try exact ha.elim
    · exact ⟨_, hn, .inl ⟨rfl, hr₀⟩⟩
    obtain ⟨rfl, -, -, hl⟩ := resolveThread_ok hr
    simp only [refOf_slot_toNat] at hr₀
    have hlv := liveFor_spec (w := w) (wc := wc) (q := q) hp.threads hp.endpoints hW hl
    rw [show word64 (replyFor I c caller).generation = (s.replyAt caller.slot.val).generation from
      (replyVal_iff.1 (hp.threads.at_ref hl).replyFor.2).1] at hn
    generalize liveFor I c w wc caller = live at hlv hn ⊢
    rcases live with _ | (_ | v | _) <;> rw [hlv.1] at hr₀ <;>
      try exact ⟨_, hn, .inl ⟨rfl, hr₀⟩⟩
    cases hb : (s.replyAt caller.slot.val).generation == word64 generation <;> rw [hb] at hn hr₀
    · exact ⟨_, hn, .inl ⟨rfl, hr₀⟩⟩
    · exact ⟨_, hn, .inr ⟨hl, ⟨v, rfl⟩, hlv, by simp only [endLive, hlv.1]; exact hr₀⟩⟩
  rcases key with ⟨rfl, rfl⟩ | ⟨hl, ⟨v, rfl⟩, hlv, hr₁⟩
  · exact spec_of_eq (a := (.Ok .None, c, wc, q, l, t, reborrow t (reborrow t id), ws)) (by
      simp only [ipc.reply_deleted, hx, bind_ok, reply_of_eq hp.ipcHeld.replies,
        live_of_eq hp.ipcHeld hp.waitsHeld.shaped, hlive, ipc.ending.settle, uncurry_apply_pair]
      rfl) ⟨tableKept_wrap (tableKept_refl t), rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨s', e1, hs⟩ := ending_settle_spec (now := now) hU hC hE hA hp hP
      ⟨hS, hO, hM, hN, hW, hV, hF, hL, hQ, hD⟩ hl hlv (fun hk => by
        cases hk.symm.trans ((hW _ (liveThread_reads hl).2.2.1).1.1 (by rw [hlv.1]; nofun)))
      .PeerClosed
    replace hr₁ : result = .ok (s', .settled) := hr₁.trans (congrArg (Except.map _) e1)
    subst hr₁
    obtain ⟨c', wc', q', l', t', b, ws', e2, hk, hend, hc⟩ := hs (hR s' rfl)
    exact spec_of_eq (a := (.Ok .Settled, c', wc', q', l', t', reborrow t b, ws')) (by
      simp only [ipc.reply_deleted, hx, bind_ok, reply_of_eq hp.ipcHeld.replies,
        live_of_eq hp.ipcHeld hp.waitsHeld.shaped, hlive, e2, uncurry_apply_pair]
      rfl) ⟨tableKept_wrap hk, hend, hc⟩

theorem drain_step_spec : DrainStep := by
  intro hU hC hE hA I c w wc q l t ws B s endpoint now result h hS hS' hO hM hN hQ hW hV hF hL hH
    hQ' hD hR
  obtain ⟨hp, hP⟩ := stateRepr_parts.1 h
  have hr₀ : result = s.drainStep (refOf endpoint) (word64 now) := rfl
  clear_value result
  obtain ⟨x, hx, ha⟩ := resolve_agrees (k := .Endpoint) hp.objects hS' rfl endpoint
  rcases meets_cases (resolveEndpoint_meets ha) with ⟨a, j, hr, hi, rfl⟩ | ⟨e, y, hr, hi, he⟩
  · have hres : isOk (s.table.resolve (refOf endpoint) .endpoint) = true := by
      cases hs : s.table.resolve (refOf endpoint) .endpoint with
      | ok _ => rfl
      | error _ => simp [State.resolveEndpoint, hs] at hi
    have hj : (refOf endpoint).slot.toNat < s.table.capacity .endpoint := by
      rw [refOf_slot_toNat]; exact (endpoint_reads hres).2.2.1
    have hle := (endpointFor_live hp.endpoints (r := endpoint) rfl).2 hres
    have ht := endpointFor_endpoint (I := I) (c := c) endpoint
    rw [drainStep_eq (fun r h => (receiver_waits hp.threads hW hH hj h).1)
      (fun c h => (first_queued hQ hj h).1), hi, exc_ok_bind] at hr₀
    have hcode := endpoint_of_eq (I := I) hp.ipcHeld.endpoints endpoint
    generalize endpointFor I c endpoint = e at hle ht hcode
    subst ht
    obtain ⟨z, hz, hz'⟩ := resolve_agrees (k := .Thread) hp.objects hS rfl e.bound
    have hf := firstFor_spec (w := w) (wc := wc) (q := q) hp.threads hW hQ hV hH hle hz'
    rcases hg : firstFor I c w wc e z with _ | ⟨r, live⟩ <;> rw [hg] at hf
    · rw [show drained? s (refOf e.endpoint) = none from hf] at hr₀
      rw [refOf_slot_toNat] at hr₀
      subst hr₀
      exact spec_of_eq (a := (.Ok (.Drained e.bound), c, wc, q, l, t, _, ws)) (by
        simp only [ipc.drain_step, hx, bind_ok, resolution_eq, hr, branch_ok, hcode, hz,
          first_of_eq hp.ipcHeld hp.waitsHeld.shaped, hg])
        ⟨tableKept_refl t, congrArg Endpoint.bound hle.2, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨hd, hl, hlv, hv⟩ := hf
      rw [hd] at hr₀
      obtain ⟨s', e1, hs⟩ := ending_settle_spec (now := now) hU hC hE hA hp hP
        ⟨hS, hO, hM, hN, hW, hV, hF, hL, hQ', hD⟩ hl hlv hv .PeerClosed
      replace hr₀ : result = .ok (s', .more) := hr₀.trans (congrArg (Except.map _) e1)
      subst hr₀
      obtain ⟨c', wc', q', l', t', b, ws', e2, hk, hend, hc⟩ := hs (hR s' _ rfl hd)
      exact spec_of_eq (a := (.Ok .More, c', wc', q', l', t', reborrow t b, ws')) (by
        simp only [ipc.drain_step, hx, bind_ok, resolution_eq, hr, branch_ok, hcode, hz,
          first_of_eq hp.ipcHeld hp.waitsHeld.shaped, hg, e2, uncurry_apply_pair]
        rfl) ⟨tableKept_wrap hk, _, hd, hend, hc⟩
  · replace hr₀ : result = .error y := by rw [hr₀, State.drainStep, hi]; rfl
    subst hr₀
    exact spec_of_eq (a := (.Err e, c, wc, q, l, t, _, ws)) (by
      simp only [ipc.drain_step, hx, bind_ok, resolution_eq, hr, branch_err, from_residual_err])
      ⟨tableKept_refl t, he, rfl, rfl, rfl, rfl, rfl⟩

/-! ## `reply` -/

/-- The object of a reply capability that the lookup finds is a live thread. -/
private theorem reply_live {p : ObjectRef} {hd : UInt64} {f : Found}
    (hf : s.caps.lookupFor p hd .reply = .ok f) : s.liveThread f.object = true := by
  unfold Krepi.Spec.Capabilities.State.lookupFor Krepi.Spec.Capabilities.State.lookup at hf
  obtain ⟨⟨i, e⟩, hz, h⟩ := cap_bind_ok.1 hf
  obtain rfl := cap_pure_ok.1 h
  obtain ⟨sl, hs⟩ := (resolveHandle_ok hz).2.2.2.2.2.2.2.2.1 rfl
  rw [CallFrameLemmas.resolveHandle_kind hz rfl] at hs
  unfold State.liveThread
  rw [show s.table.resolve e.object .thread = .ok sl from hs]

/-- The close of such a capability succeeds, and changes of the object table the record of a
process alone. -/
private theorem close_reply_fwd {a : Krepi.Spec.Capabilities.State} {p : ObjectRef} {hd : UInt64}
    {f : Found} (hw : a.WellFormed) (hl : a.LinksMatch) (hu : a.UsageCovers)
    (hf : a.lookupFor p hd .reply = .ok f) :
    ∃ u, a.close p hd = .ok u ∧ Credited a u p.slot.toNat := by
  obtain ⟨i, e, hz, hk⟩ := CapsLemmas.resolve_close_of_lookup hf
  obtain ⟨-, -, he, -, hst, -⟩ := resolveHandle_ok hz
  have hn : countAfter a e = none := by unfold countAfter; rw [hk]; rfl
  obtain ⟨s₁, -, -, hc, ho⟩ := CapsLemmas.quiet_order (s := a) (p := p.slot.toNat) (i := i) (e := e)
    { wf := hw, entry := he, filled := by rw [Krepi.Spec.Capabilities.Entry.filled, hst]
      links := hl, usage := hu
      quiet := by rw [releasedAfter, hn]; rfl
      refused := fun q hq => by rw [hk] at hq; cases hq }
  replace hc := credited_emptied hc i e
  exact ⟨_, by rw [Krepi.Spec.Capabilities.State.close, hz]; exact ho.trans (drop_none hc hn), hc⟩

private theorem live_pools (h : PoolsKept s.table s'.table) (r : ObjectRef) :
    s'.liveThread r = s.liveThread r := by
  unfold State.liveThread Krepi.Spec.Objects.ObjectTable.resolve
    Krepi.Spec.Objects.ObjectTable.numberNat
  simp only [Krepi.Spec.Objects.Kind.pool?, h.1, (h.2 _ (.inl rfl)).2]

theorem reply_spec : Reply := by
  intro hU hC hE hA I c w wc C q l t ws B s replier reply message now p h looked result hs hc hSt
    hrun hO hN hW hF hL h1 h2 h3 hR
  obtain ⟨hp, hP⟩ := stateRepr_parts.1 hs
  obtain ⟨hl₀, hr₀⟩ : looked = s.caps.lookupFor p.process h .reply ∧
    result = s.reply p h (wordsOf message) (word64 now) := ⟨rfl, rfl⟩
  clear_value looked result
  obtain ⟨y, hy, hv⟩ := spec_iff.1 (CapsLemmas.tables_lookup_spec hU C t s.caps replier.process
    reply .Reply capabilities.Rights.REPLY hSt)
  replace hv : Agrees (foundOf · = ·) Caps.errorOf y looked := by
    rw [hl₀]; unfold capabilities.Rights.REPLY at hv; exact hv
  rcases y with g | e <;> rcases looked with y | f <;> try exact hv.elim
  swap
  · cases hv
    replace hr₀ : result = .error (.ofCapability (Caps.errorOf e)) := by
      rw [hr₀]; unfold State.reply; rw [← hl₀]; rfl
    subst hr₀
    exact spec_of_eq (a := (.Err (capError e), c, wc, C, q, l, t, _, ws)) (by
      simp only [ipc.reply, hy, found_eq, mapResult, branch_err, from_residual_err, bind_ok])
      ⟨tableKept_refl t, errRel_ofCapability e, rfl, rfl, rfl, rfl, rfl, rfl⟩
  cases hv
  replace hl₀ := hl₀.symm
  have ha : s.liveThread (refOf g.object) = true := reply_live hl₀
  -- the state without the capability has the threads and the endpoints of the state before
  obtain ⟨u, hu, hcr⟩ := close_reply_fwd h1 h2 h3 hl₀
  have hk : PoolsKept s.table ({ s with caps := u } : State).table := PoolsKept.of_credited hcr
  obtain ⟨k1, -, k3, k4, k5, -⟩ := hk.reads
  have he := reply_eq hl₀ hu k1 (wordsOf message) (word64 now)
  obtain ⟨n1, n2⟩ : (foundOf g).object.slot.toNat = g.object.slot.val ∧
    p.thread.slot.toNat = replier.thread.slot.val := ⟨refOf_slot_toNat _, refOf_slot_toNat _⟩
  rw [n1, n2, ← hr₀] at he
  obtain ⟨x1, x2, -⟩ : word64 (replyFor I c g.object).generation =
      (s.replyAt g.object.slot.val).generation ∧ callOf (replyFor I c g.object).call =
      (s.replyAt g.object.slot.val).call ∧ _ := replyVal_iff.1 (hp.threads.at_ref ha).replyFor.2
  have hg := answers_eq (replyFor I c g.object) g.badge
  rw [x1, x2, show word64 g.badge = (foundOf g).badge from rfl] at hg
  cases hb : ((s.replyAt g.object.slot.val).call == .delivered &&
      (s.replyAt g.object.slot.val).generation == (foundOf g).badge) <;> rw [hb] at he hg
  · replace he : result = .error .replyGone := he
    subst he
    exact spec_of_eq (a := (.Err .ReplyGone, c, wc, C, q, l, t, _, ws)) (by
      simp only [ipc.reply, hy, found_eq, mapResult, id_eq, branch_ok, bind_ok,
        reply_of_eq hp.ipcHeld.replies, hg, Bool.false_eq_true, ↓reduceIte, branch_err,
        from_residual_err])
      ⟨tableKept_refl t, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hd : (s.replyAt g.object.slot.val).call = .delivered :=
    beq_iff_eq.1 (Bool.and_eq_true_iff.1 hb).1
  -- the replier runs: its withdrawal is the same in both states and ends at itself
  obtain ⟨hv, hd', hr'⟩ := hrun
  rw [n2] at hd' hr'
  replace hv : s.liveThread (refOf replier.thread) = true := hv
  obtain ⟨hw, -, pr, -⟩ := running_ready hp hL hF hW hv hr'
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, s.withdrawChain replier.thread.slot.val (word64 now) = .ok s₁ :=
    ⟨_, withdrawChain_fwd hw hp.ledger.pools hO _⟩
  have hs₀ := (withdrawChain_caps k1 replier.thread.slot.val (word64 now)).trans
    (congrArg (Except.map _) hs₁)
  rw [hs₀] at he
  replace he : result = .ok ((replyTail { s₁ with caps := u } g.object.slot.val
    replier.thread.slot.val (wordsOf message)).enqueue g.object.slot.val, .status .success) := he
  rw [replyTail_eq] at he
  have hroom := hR _ _ rfl he
  clear hR hr₀
  subst he
  -- the close
  obtain ⟨u', hu', -, hcl⟩ := CapsLemmas.tables_close_reply_spec (caller := replier.process)
    (handle := reply) hU hc (CapsLemmas.roomFor_of_room hp.buffered.repr (Room.mono hroom
      (fun k hk => .inr (List.mem_append_right _ hk)) (Nat.zero_le 1))) h1 h2 h3 hl₀
  obtain rfl : u = u' := Except.ok.inj (hu.symm.trans hu')
  obtain ⟨⟨_, C', ws₁⟩, e1, rfl, ⟨B₁, hc₁⟩, hkp, hks⟩ := spec_iff.1 hcl
  have g₁ : Grown t ws ws₁ B B₁ (capsKeys (s.caps.closeKeys p.process h))
    (capsKeys (s.caps.closeKeys p.process h)) := .of_caps hp.buffered hc₁ hkp hks
  have p₀ := hp.caps g₁ hc₁.objects_eq hk
  have hW₀ : ({ s with caps := u } : State).CallsWait := fun i hi => hW i (by rw [← k5]; exact hi)
  have hv₀ := (live_pools hk _).trans hv
  obtain ⟨hw₀, hn, pr₀, hz₀⟩ := running_ready p₀ hL (fun i hi => hF i (by rw [← k5]; exact hi)) hW₀
    hv₀ hr'
  have hkeys : replyKeys w wc s p h (foundOf g) = deliveredKeys w wc { s with caps := u }
      g.object.slot.val replier.thread.slot.val true ++ capsKeys (s.caps.closeKeys p.process h) :=
    by unfold replyKeys deliveredKeys; rw [n1, n2, pr, pr₀]; rfl
  -- the end of the call
  obtain ⟨⟨_, c', wc', q', l', t', b, ws'⟩, e2, rfl, hb', hend⟩ := spec_iff.1 (delivered_spec
    (a := g.object) hU hC hE hA p₀ (hP.links hk fun _ => ⟨_, _, rfl⟩)
    (hk.sameLive (fun r => by rw [hSt.objects_eq]; rfl) rfl (.inl rfl)) hN hW₀
    (fun d hd => (live_pools hk _).trans (hO d hd)) ((live_pools hk _).trans ha) hd hv₀ hw₀ hs₀
    (fun j hj hc => by
      rw [pr₀, List.mem_singleton] at hj; subst hj; cases hn.symm.trans hc)
    (fun j hj _ => by rw [pr₀, List.mem_singleton] at hj; subst hj; exact hd')
    (.Success (Array.make 5#usize [message.val.getD 0 0#u64, message.val.getD 1 0#u64, 0#u64,
      0#u64, 0#u64]))
    (by
      rw [hz₀]
      exact g₁.room (M := []) hroom (fun k hk => .inr (.inl (hkeys ▸ List.mem_append_right _ hk)))
        (fun k hk => .inr (.inl (hkeys ▸ List.mem_append_left _ hk))) (Nat.le_refl 1)))
  obtain ⟨B₂, near, p₂, g₂, hn₂⟩ := hend.parts
  obtain ⟨th, x, -, hth, -, hcp⟩ := hend.completion
  have own : ∀ {j r}, Own { s with caps := u } j r → Own s j r := fun h =>
    ⟨h.1.trans (congrFun k1 _), (live_pools hk _).symm.trans h.2⟩
  obtain ⟨hrec, hz⟩ := (moved_iff (s := s)).1 fun j =>
    ⟨(hend.moved j).endpoint.imp_right fun h => ⟨h.1.trans (congrFun k3 _),
      (congrFun k4 _).symm.trans h.2⟩, (hend.moved j).reply.imp_right own,
      (hend.moved j).wait.imp_right own, (hend.moved j).kind, (hend.moved j).run⟩
  have hgr := g₁.trans g₂.toGrown
  have m0 : Array.index_usize message 0#usize = ok (message.val.getD 0 0#u64) :=
    CopiesLemmas.read_getD message (by scalar_tac) 0#u64
  have m1 : Array.index_usize message 1#usize = ok (message.val.getD 1 0#u64) :=
    CopiesLemmas.read_getD message (by scalar_tac) 0#u64
  refine spec_of_eq (a := (.Ok (.Results (.Success (Array.repeat 5#usize 0#u64))), c', wc', C', q',
    l', t', reborrow t b, ws')) (by
      simp only [ipc.reply, hy, found_eq, mapResult, id_eq, branch_ok, bind_ok,
        reply_of_eq hp.ipcHeld.replies, hg, ↓reduceIte, e1, slot_eq,
        uncurry_apply_pair, m0, m1, e2]
      rfl)
    ⟨tableKept_wrap hb', rfl, ⟨B₂, stateRepr_parts.2 ⟨p₂, hend.party⟩, g₂.caps hc₁ ?_⟩,
      ⟨hc₁.slots_eq.trans hc.slots_eq.symm, hend.frame⟩, hz, hrec, hend.sources, ?_,
      by simpa only [List.append_nil] using hgr.kept, _, rfl, ⟨_, hcp, hth.trans n1.symm⟩,
      hgr.stages hp.buffered near (Nat.le_trans hn₂ (by rw [hz₀]; exact Nat.le_refl 1))
        fun k => ?_⟩
  · exact List.forall_mem_append.2 ⟨plain_delivered _ _ _ _ _ _, by simp [Plain]⟩
  · have h := hend.completed
    rw [hcp] at h ⊢
    obtain ⟨h1, h2, h3⟩ : _ ∧ _ ∧ _ := h
    exact show _ ∧ _ ∧ _ from ⟨h1, h2.trans (congrFun k1 _), h3⟩
  · rw [hkeys]
    simp only [List.mem_append, List.mem_map, @eq_comm _ k]
    tauto

end Krepi.Proofs.Ipc.Refinement.EntryLemmas
