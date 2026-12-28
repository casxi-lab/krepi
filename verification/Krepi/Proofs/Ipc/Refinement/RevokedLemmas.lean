module

public import Krepi.Proofs.Ipc.Refinement.LoanSpecLemmas
public import Krepi.Proofs.Ipc.Refinement.TransactEntryLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Ipc.EndSoundLemmas
import Krepi.Proofs.Ipc.Refinement.BudgetsLemmas
import Krepi.Proofs.Ipc.Refinement.EndFatesLemmas
import Krepi.Proofs.Ipc.Refinement.PartsLemmas
import Krepi.Proofs.Ipc.Refinement.StandsLemmas
import Krepi.Proofs.Ipc.Refinement.TransactPremiseLemmas

/-!
# IPC: a transaction and the waits through a subtree that is revoked

From values at rest the settlement of a call or of a receive that waits succeeds in the
specification (`settle_ok_of_rests`), a delivered call since its withdrawal does
(`endDelivered_ok_of_sound`). A settlement with `Revoked` that is done takes its thread
out of the subtree and leaves every other thread as it was (`revokedAt_of_settle`).
`rev_of_closed` joins them into the conclusion of the statement on revocation, with two
facts of the specification as premises: that no write entry puts a thread into the
subtree, and what a step of the revocation keeps.
-/

@[expose] public section

open KrepiGen.Ipc
open Krepi.Spec Krepi.Spec.Ipc
open Krepi.Spec.Capabilities (EntryRef)
open Krepi.SpecProperties.Ipc (NoNewThrough RevokeStepSound)
open Krepi.Statements Krepi.Statements.Ipc
open Krepi.Statements.Ipc.Caps (entryRefOf)
open Krepi.Statements.Ipc.Objects (refOf)
open Krepi.Proofs.Ipc.EndSoundLemmas (afterRefusals_through)
open Krepi.Proofs.Ipc.IpcStateLemmas (liveThread_iff lt_of_call lt_of_kind threadRef_slot)
open Krepi.Proofs.Ipc.Refinement.BudgetsLemmas Krepi.Proofs.Ipc.Refinement.EndFatesLemmas
open Krepi.Proofs.Ipc.Refinement.ObjectsLemmas (exc_ok_bind)
open Krepi.Proofs.Ipc.Refinement.RelationLemmas Krepi.Proofs.Ipc.Refinement.SpecLemmas
open Krepi.Proofs.Ipc.Refinement.TransactEntryLemmas
open Krepi.Proofs.Ipc.Refinement.TransactPremiseLemmas (sourcesCurrent_of_sound)

namespace Krepi.Proofs.Ipc.Refinement.RevokedLemmas

variable {own : Homes} {o : Op} {env : Env} {keep : Bool} {point : objects.FaultPoint}
  {x x' : Values} {s s' : State} {a : Answer} {done : Bool} {c : Nat} {r : EntryRef}

/-! ## The settlement succeeds -/

private theorem lt_of_flight (hs : s.Sound own) (hf : s.InFlight c) : c < s.threadCapacity :=
  lt_of_kind hs.1.1 (by rcases hf with h | h <;> rw [h] <;> nofun)

/-- What the lemmas on the loans read, in a sound state. -/
theorem loanFacts_of_sound (hs : s.Sound own) : LoanFacts s :=
  have ⟨⟨hw, _⟩, ⟨_, hh, hp, _⟩, ⟨_, _, _, _, _, _, hF, _⟩, _⟩ := hs
  ⟨⟨hw.2.2.1, hw.2.1, hw.2.2.2.2.2.1, hw.2.2.2.1, hp.2.1⟩, hp, hh.2.2.2, hF⟩

/-- The end of a delivered call succeeds: the withdrawal from its server does. -/
theorem endDelivered_ok_of_sound (hs : s.Sound own) (hO : DispatchOwnerLive s)
    (hd : (s.replyAt c).call = .delivered) (p : Option Results) (e : Option EntryRef) (wake : Bool)
    (now : UInt64) : ∃ s', s.endDelivered c p e wake now = .ok s' := by
  have hc : c < s.threadCapacity := lt_of_call hs.1.1 (by rw [hd]; nofun)
  have hF := loanFacts_of_sound hs
  have ⟨_, _, ⟨_, _, _, hC, _, hM, _⟩, _, _, hL⟩ := hs
  exact ⟨_, endDelivered_fwd (withdrawChain_fwd (withdrawReady hF (liveAt_of_ref (hL c hc hd)).1 hC
    fun _ => ⟨hM, hL, sourcesCurrent_of_sound hs⟩) hF.pools hO now) ((hM c hc).2 hd) p e wake⟩

/-- The settlement of a thread that waits in a call or in a receive succeeds: the thread is
live, since the relation reads a wait of no other. -/
theorem settle_ok_of_rests (hR : Rests own x s) (hO : DispatchOwnerLive s) (hf : s.InFlight c)
    (v : SettleOutcome) (now : UInt64) :
    ∃ s', s.settle (s.threadRef c) v now = .ok (s', .settled) := by
  have hs := hR.2.2.2
  have hk : (s.waitAt c).kind ≠ .none := by rcases hf with h | h <;> rw [h] <;> nofun
  have hc := lt_of_flight hs hf
  have hN := (resolve_reads (p := .endpoint) rfl (hs.2.2.2.1 c hc hf).1).2.2
  have hl : s.liveThread (s.threadRef c) = true := liveThread_threadRef
    (Nat.lt_trans (Nat.add_lt_add_left (by decide) _) hN)
    (((stateRepr_parts.1 hR.1).1.threads.slot c).waiting hk).1
  have hr := liveThread_iff.1 hl
  rw [threadRef_slot hc] at hr
  unfold State.settle
  rw [hr, exc_ok_bind]
  cases hq : (s.replyAt c).call with
  | queued => exact ⟨_, rfl⟩
  | delivered =>
    obtain ⟨s₁, h⟩ := endDelivered_ok_of_sound hs hO hq v.results v.pause v.wakes now
    exact ⟨s₁, by dsimp only; rw [h]; rfl⟩
  | none =>
    have hk := hf.resolve_left fun h => (hs.2.2.1.2.2.2.1 c hc).1.2 h hq
    exact ⟨_, by dsimp only; rw [hk]; rfl⟩

/-! ## What the settlement leaves -/

/-- A settlement with `Revoked` that is written back takes thread slot `c` out of the
subtree of `r`. -/
theorem revokedAt_of_settle (hs : s.Sound own) (hs' : s'.Sound own) (hm : s.Marked r)
    (ht : s.Through r c) {entry : capabilities.EntryRef} {now : UInt64}
    (h : s.settle (s.threadRef c) (.revoked (entryRefOf entry)) now = .ok (s', .settled))
    {d : Option waits.Completion} (hd : HandsOver s s' c true d)
    (hw : ContextsWritten env.bounds env.codes d x.contexts x'.contexts) :
    RevokedAt env x x' s s' r c entry := by
  have hc := lt_of_flight hs ht.1
  obtain ⟨-, hcaps, hE, hG⟩ := (settle_endsAt hs h).resolve_left fun h => nomatch h.1
  rw [threadRef_slot hc] at hE hG
  have hF := loanFacts_of_sound hs'
  obtain ⟨h1, h2, h3⟩ := hd
  obtain _ | ⟨t, v, f⟩ := d
  · cases h1
  obtain ⟨rfl, ht', hv⟩ := h3
  obtain rfl := h2 _ rfl
  obtain ⟨e, ps, rfl⟩ : ∃ e ps, v = .Revoked e ps := by
    have hv := ((hv _).trans (ite_eq_left rfl)).symm.trans hE.results
    cases v with
    | Revoked e ps => exact ⟨e, ps, rfl⟩
    | Refused e => cases e <;> cases hv
    | _ => cases hv
  refine ⟨⟨?_, fun i => ?_⟩, ⟨hE.kind, hE.call, hE.run.trans (hs.2.2.1.2.2.2.2.1 _ hc ht.1),
    hE.pause, lentAt_idle hF (by rw [hE.call]; nofun)⟩, ⟨ps, fun y hy => ?_⟩,
    fun hq => ⟨?_, (hG hq).2, ?_⟩, fun i hi => ⟨⟨?_, ?_⟩, (hE.other i hi).2.2.2.2.2⟩⟩
  · unfold State.Marked; rw [hcaps]; exact hm
  · by_cases hi : i = t.slot.val
    · exact ⟨fun h => absurd hE.kind (by
        rw [← hi]; rcases h.1 with h | h <;> rw [h] <;> nofun), fun h => absurd hi h.2⟩
    · obtain ⟨e1, -, e2, -⟩ := hE.other i hi
      unfold State.Through State.InFlight State.Below
      rw [hcaps, e1, e2]
      exact ⟨fun h => ⟨h, hi⟩, (·.1)⟩
  · have h := hw.2 _ y hy
    dsimp only at h
    rw [ite_eq_left rfl] at h
    obtain ⟨y', h4, h5⟩ := h
    exact ⟨t, y', ht', h4, h5⟩ -- the write reads no entry of a `Revoked`
  · have h1 := (hs.2.2.1.2.2.2.1 _ hc).2 (by rw [hq]; nofun)
    rw [(hG hq).1, UInt64.toNat_add]
    exact Nat.mod_eq_of_lt (Nat.succ_lt_succ h1)
  · refine Option.not_isSome_iff_eq_none.1 fun h => ?_
    obtain ⟨-, i, hl⟩ := lender_of_source hF h
    obtain ⟨hi, -, -, hdi, hv⟩ := loan_facts hF hl
    have h1 := (hs'.2.2.1.2.2.2.2.2.1 i hi).2 hdi
    rw [hv, (hG hq).2] at h1
    cases h1
  · unfold ticket
    rw [hE.refs, (hE.other i hi).1, (hE.other i hi).2.1]
  · cases hy : x.contexts.val[i]? with
    | none => rw [List.getElem?_eq_none_iff, hw.1, ← List.getElem?_eq_none_iff]; exact hy
    | some y => exact (ite_eq_right fun h => hi h.symm).mp (hw.2 i y hy)

/-! ## Any transaction -/

/-- The conclusion of the statement on revocation, of what a transaction leaves. -/
theorem rev_of_closed (hN : NoNewThrough) (hV : RevokeStepSound) (hR : Rests own x s)
    (hG : Given own o env x s) (hM : s.Marked r)
    (hc : Closed own o env keep point x s a done x') :
    ∃ s', Rests own x' s' ∧ After o keep point s done s' ∧
      (∀ c thread entry now, o = .settle thread (.Revoked entry) now →
        refOf thread = s.threadRef c → s.Through r c →
        (s.waitAt c).entries.find? (fun e => s.Below r e) = some (entryRefOf entry) →
        (keep = true → point.armed = false → done = true) ∧
          if done then RevokedAt env x x' s s' r c entry
          else s' = s ∧ x'.contexts = x.contexts) ∧
      (∀ i, s'.Through r i → s.Through r i) ∧
      (s'.Marked r → (∀ i, ¬ s'.Through r i) →
        ∀ caps' v, s'.caps.revokeStep r = .ok (caps', v) →
          ∀ i < s'.threadCapacity, s'.InFlight i →
            ∀ e ∈ (s'.waitAt i).entries, caps'.live e = true) := by
  obtain ⟨y, s', hE, hR', hA, hw⟩ := hc
  have hs := hR.2.2.2
  refine ⟨s', hR', hA, ?_, fun i ht => ?_, fun hm hn caps' v h =>
    (hV own s' r caps' v hR'.2.2.2 hm hn h).2.1⟩
  · rintro c thread entry now rfl hr ht -
    obtain ⟨s₁, h⟩ := settle_ok_of_rests hR hG.2.1 ht.1 (.revoked (entryRefOf entry)) (word64 now)
    have hn : (Op.settle thread (.Revoked entry) now).next s = .ok s₁ := by
      rw [← hr] at h; exact congrArg (Except.map Prod.fst) h
    have ⟨hx, hD⟩ := hE.detail
    have hx := hx rfl
    rcases after_cases hA with ⟨rfl, ho⟩ | ⟨rfl, rfl, ho⟩
    · obtain rfl := Except.ok.inj (hn.symm.trans ho)
      refine ⟨fun _ _ => rfl, (ite_eq_left rfl).mpr (revokedAt_of_settle hs hR'.2.2.2 hM ht h
        (d := y.wc.completion) ?_ (hx ▸ (ite_eq_left rfl).mp hw))⟩
      have hi : c = thread.slot.val := by
        rw [← threadRef_slot (lt_of_flight hs ht.1), ← hr]
        exact Krepi.Proofs.Objects.Refinement.word32_toNat _
      subst hi
      cases a with
      | settled b =>
        dsimp only at hD
        rw [show s.settle (refOf thread) (outcomeOf (.Revoked entry)) (word64 now) = _ from
          hr ▸ h] at hD
        rcases b with (_ | _) | _
        exacts [hD, hD.elim, hD.elim]
      | _ => exact hD.elim
    · refine ⟨fun hk hp => ?_, (ite_eq_right Bool.false_ne_true).mpr
        ⟨rfl, ((ite_eq_right Bool.false_ne_true).mp hw).trans hx⟩⟩
      have h := ho _ hn
      rw [hk, hp] at h
      cases h
  · rcases after_cases hA with ⟨-, ho⟩ | ⟨-, rfl, -⟩
    · obtain ⟨e, he⟩ := stepIn_of_next hG ho
      exact hN own e s s' r hs hM he i ht
    · rcases left_cases o s with h | ⟨_, _, h⟩ <;> rw [h] at ht
      exacts [ht, afterRefusals_through hs ht]

end Krepi.Proofs.Ipc.Refinement.RevokedLemmas
