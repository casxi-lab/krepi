module

public import Krepi.Proofs.Ipc.InFlightLemmas
public import Krepi.Proofs.Ipc.ReceiveFrameLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Ipc.CallAtOnceLemmas
import Krepi.Proofs.Ipc.CallFrameLemmas
import Krepi.Proofs.Ipc.CallQueueLemmas
import Krepi.Proofs.Ipc.CapsRevokeLemmas
import Krepi.Proofs.Ipc.EndSoundLemmas
import Krepi.Proofs.Ipc.InitEndpointLemmas
import Krepi.Proofs.Ipc.LedgerStepLemmas
import Krepi.Proofs.Ipc.PropStepLemmas
import Krepi.Proofs.Ipc.ReceiveLemmas
import Krepi.Proofs.Ipc.ReceiveStepLemmas
import Krepi.Proofs.Ipc.ReplyEntryLemmas
import Krepi.Proofs.Ipc.StepFrameLemmas
import Krepi.Proofs.Ipc.StepHomesLemmas

/-!
# IPC: a write entry and a step of a revocation keep a sound state

Each write entry from a sound state is an `Advance` (`stepIn_advance`): a call begins a
wait through the capabilities that its lookups found, and a delivery at once deletes the
source of a move, which is not the capability of the call; a receive ends the calls that it
refuses, then begins a wait or takes a call whose move deletes its source; a reply deletes
its reply capability; every other entry ends a wait at most. So the state after it is sound
(`step_sound`), and no thread waits below an entry marked for revocation that did not
before (`no_new_through`). A step of a revocation below which no thread waits keeps every
wait and its capabilities (`revoke_step_sound`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Ipc.StepSoundLemmas

open Krepi.Spec.Ipc
open Krepi.Spec.Capabilities (EntryRef Found Use RevokeResult)
open Krepi.Proofs.Ipc.IpcStateLemmas Krepi.Proofs.Ipc.HomesLemmas
open Krepi.Proofs.Ipc.IpcDeliverLemmas Krepi.Proofs.Ipc.IpcEntryLemmas
open Krepi.Proofs.Ipc.CapsKeptLemmas Krepi.Proofs.Ipc.InFlightLemmas
open Krepi.Proofs.Ipc.EndSoundLemmas Krepi.Proofs.Ipc.CallFrameLemmas
open Krepi.Proofs.Ipc.EndQueuedLemmas (waitAt_modifyWait replyAt_modifyReply unlink_waitAt)
open Krepi.Proofs.Ipc.ReceiveFrameLemmas (Ready)

variable {own : Homes} {s s' : State} {x : Nat}

/-! ## A new wait -/

/-- A new wait of the party `p` through the endpoint capability `f` that its lookup found,
with the entries `l` of its own table behind it. -/
theorem begun_of {p : Party} {hd : UInt64} {u : Use} {f : Found} {l : List EntryRef}
    (hs : s.Sound own) (hp : own x = some p.process) (hu : u.kind = .endpoint)
    (hf : s.caps.lookupFor p.process hd u = .ok f)
    (h1 : (s'.waitAt x).source = f.object) (h2 : (s'.waitAt x).entries = f.entry :: l)
    (hl : ∀ e ∈ l, s.caps.live e = true ∧
      s.caps.markedAncestor (s.caps.entryOf e).path = false ∧
      e.process = p.process.slot ∧ e.epoch = p.process.generation)
    (h3 : (s'.replyAt x).call = .queued → Listed s' x)
    (h4 : (s'.replyAt x).call = .delivered → ServerLive s' x) : Slot own s s' x := by
  obtain ⟨k1, k2, k3, k4, -, ⟨sl, k5⟩, k6, -⟩ := lookupFor_entry hs.1.2.1 hs.2.1.1.1 hf
  rw [hu] at k2 k5
  have hE : ∀ e ∈ (s'.waitAt x).entries, s.caps.live e = true ∧
      s.caps.markedAncestor (s.caps.entryOf e).path = false ∧
      e.process = p.process.slot ∧ e.epoch = p.process.generation := fun e he => by
    rw [h2] at he
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨k1, k4, congrArg EntryRef.process k6, congrArg EntryRef.epoch k6⟩
    · exact hl e he
  refine .begun ⟨?_, fun e he => ?_, ?_⟩ (fun e he => (hE e he).2.1) h3 h4
  · rw [h1, show s.caps.objects.resolve f.object .endpoint = .ok sl from k5]; rfl
  · obtain ⟨a, -, b, c⟩ := hE e he
    exact ⟨a, by rw [hp, b, c]; simp⟩
  · rw [h2, h1, List.head?_cons, Option.any_some, any_deref k1, k2, k3]; simp

theorem begin_waitAt {i : Nat} (hi : i < s.threads.length) (k o es d) :
    ((s.begin i k o es d).waitAt i).kind = k ∧ ((s.begin i k o es d).waitAt i).source = o ∧
      ((s.begin i k o es d).waitAt i).entries = es := by
  unfold State.begin; rw [waitAt_modifyWait, ite_eq_left ⟨rfl, hi⟩]; exact ⟨rfl, rfl, rfl⟩

/-! ## `call` -/

/-- What a call that queues does after it has begun its wait: a thread slot keeps its wait
and its call, but for the bound thread, whose wait on a wait set may end. -/
theorem queue_slot {i c b : Nat} {o now} (hc : c < s.threads.length)
    (hl : ∀ l, (s.endpointAt i).last = some l → l < s.threads.length)
    (h : ((s.pushQueue i c).sourceReady o b).block c now = .ok s') (x : Nat) :
    Same s s' x ∨ (∃ eps, (s.waitAt x).kind = .waitSet eps) ∧ (s'.waitAt x).kind = .none ∧
      (s'.replyAt x).call = (s.replyAt x).call := by
  obtain ⟨b1, b2, -⟩ := block_view h
  have h3 : Same s (s.pushQueue i c) x := by
    unfold Same
    rw [(CallQueueLemmas.pushQueue_frame s i c).2.2.2.2.2.1,
      CallQueueLemmas.pushQueue_waitAt hc hl]
    split
    · rename_i hx; rw [hx]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  generalize s.pushQueue i c = t at b1 b2 h3
  have h4 := sourceReady_threadAt t o b x
  by_cases ha : x = b ∧ acts t b o = true
  · obtain ⟨rfl, ha⟩ := ha
    obtain ⟨eps, he⟩ := acts_kind ha
    rw [ite_eq_left ⟨rfl, ha⟩] at h4
    refine .inr ⟨⟨eps, h3.1 ▸ he⟩, ?_, ?_⟩
    · rw [b2, State.waitAt, h4]
    · rw [b1, State.replyAt, h4]; exact h3.2.2.2.1
  · rw [ite_eq_right ha] at h4
    refine .inl (h3.trans ?_)
    unfold Same
    rw [b1, b2, State.replyAt, State.waitAt, h4]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem call_advance (hs : s.Sound own) (h : State.StepIn own .call s s') :
    ∃ gone, Advance own s s' gone := by
  obtain ⟨p, hd, w, d, y, sv, now, r, hp, h⟩ := h
  obtain ⟨f, src, t, hform, hlook, -, -, ht, hout⟩ := call_ok h
  obtain ⟨hc, -, hcall, -⟩ := party_facts (holdsFor_of_sound hs) hp
  have hf := (lookupCall_ok hlook).1
  have hq : ∀ q, t = some q → _ := fun q hq =>
    transferOf_entry hs.1.2.1 hs.2.1.1.1 hform hlook (hq ▸ ht)
  have hct : p.thread.slot.toNat < s.threads.length := hs.1.1.2.2.1 ▸ hc
  rcases hout with ⟨-, rfl⟩ | ⟨-, -, -, ⟨rv, hrv, -, h⟩ | ⟨-, h⟩⟩
  · exact ⟨_, .of_caps hs rfl fun x _ => .same ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  · obtain ⟨s1, res, h1, h2, -⟩ := deliverAtOnce_ok h
    obtain ⟨hi, hrvc, -, hkR, -, ⟨z, -, hz, -⟩, -, -, hcR⟩ :=
      CallAtOnceLemmas.receiver_facts hs.1.1 (holdsFor_of_sound hs) hrv
    have hrc : rv ≠ p.thread.slot.toNat := fun h =>
      (party_facts (holdsFor_of_sound hs) hp).2.2.2.2 (h ▸ hkR)
    obtain ⟨v, hcaps, -⟩ :=
      CallAtOnceLemmas.atOnce_ok h1 h2 rfl hct (hs.1.1.2.2.1 ▸ hrvc) hrc hi
    obtain ⟨caps', rh, th, ks, l, hD, -, e1, -⟩ := deliver_ok h1
    have hz' := ((hs.2.2.2.1 rv hrvc (.inr hkR)).2.1 z (List.mem_of_mem_head? hz)).1
    rw [hz] at hD
    obtain ⟨hG, hK⟩ := deliverCaps_step (good_of_sound hs)
      (occupied_of_live hs.2.1.1.1 hz' _) (fun q h => ⟨(hq q h).1, _, rfl⟩) hD
    rw [show caps' = s'.caps by rw [hcaps, e1]; rfl] at hG hK
    have hb := begin_waitAt (s := ((s1.modifyEndpoint f.object.slot.toNat fun e =>
      { e with receiver := none }).complete rv (some res) none).enqueue rv)
      (i := p.thread.slot.toNat)
      (by simpa [State.enqueue, State.modifyEndpoint, (deliver_frame h1).2.2.1] using hct)
      .call f.object [f.entry] d
    rw [← (block_view h2).2.1] at hb
    refine ⟨_, .of hs hG hK (fun x _ => ?_) hc ?_ fun _ e he => ?_⟩
    · by_cases hx : x = p.thread.slot.toNat
      · subst hx
        refine begun_of (l := []) hs hp.2.2.2 rfl hf hb.2.1 hb.2.2 (fun _ h => nomatch h)
          (fun h => by rw [v.replyC] at h; cases h) fun _ => ?_
        unfold ServerLive
        rw [hb.2.1, v.endpoint, ite_eq_left rfl,
          (reads_of_threadsKept (s := s) (s' := s') hK.threads).2.2.2.1]
        exact receiversLive_of_sound hs _ (hs.1.1.2.1 ▸ hi) (by rw [hrv]; simp)
      · by_cases hxr : x = rv
        · subst hxr
          exact .idle ⟨by rw [v.waitR], by rw [v.replyR]; exact hcR⟩
        · obtain ⟨e1, e2, -⟩ := v.other x hx hxr
          exact .same (by unfold Same; rw [e1, e2]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
    · rintro _ ⟨q, h, -, rfl⟩
      rw [hp.2.2.2, (hq q h).2.2.1]; simp
    · rintro ⟨q, h, hm, rfl⟩
      rw [hb.2.2] at he
      exact (hq q h).2.2.2.2 hm (List.mem_singleton.1 he)
  · obtain ⟨h1, -⟩ := queueCall_ok h
    generalize hs2 : State.begin _ _ _ _ _ _ = s2 at h1
    have hcaps : s'.caps = s.caps := by
      rw [(block_view h1).2.2.2.2.2.1, (sourceReady_frame ..).1,
        (CallQueueLemmas.pushQueue_frame ..).1, ← hs2]; rfl
    have hb := begin_waitAt (s := s.modifyReply p.thread.slot.toNat fun x =>
        { x with call := .queued, badge := f.badge, words := w, transfer := t })
      (by simpa using hct) .call f.object (f.entry :: (t.map (·.source)).toList) d
    have hr : (s2.replyAt p.thread.slot.toNat).call = .queued ∧
        (s2.replyAt p.thread.slot.toNat).transfer = t := by
      rw [← hs2, State.begin, modifyWait_replyAt, replyAt_modifyReply, ite_eq_left ⟨rfl, hct⟩]
      exact ⟨rfl, rfl⟩
    have hn : ∀ x, x ≠ p.thread.slot.toNat → Same s s2 x := fun x hx => by
      unfold Same
      rw [← hs2, State.begin, modifyWait_replyAt, replyAt_modifyReply, waitAt_modifyWait,
        ite_eq_right fun h => hx h.1, ite_eq_right fun h => hx h.1, modifyReply_waitAt]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    have hlen : s2.threads.length = s.threads.length := by rw [← hs2]; simp [State.begin]
    rw [hs2] at hb
    have hS := queue_slot (hlen ▸ hct) (fun l hl => by
      have := shaped_endpointAt hs.1.1 f.object.slot.toNat
      simp only [Endpoint.shaped, Bool.and_eq_true, Option.all_eq_true, decide_eq_true_eq] at this
      rw [hlen, hs.1.1.2.2.1]; rw [← hs2] at hl; exact this.1.2 l hl) h1
    refine ⟨_, .of_caps hs hcaps fun x hx => ?_⟩
    by_cases hxc : x = p.thread.slot.toNat
    · subst hxc
      rcases hS p.thread.slot.toNat with ⟨-, g2, g3, g4, g5⟩ | ⟨⟨eps, he⟩, -⟩
      · refine begun_of (l := (t.map (·.source)).toList) hs hp.2.2.2 rfl hf (g2.trans hb.2.1)
          (g3.trans hb.2.2) (fun e he => ?_) (fun _ => ?_) fun h => ?_
        · obtain ⟨q, h, rfl⟩ : ∃ q, t = some q ∧ q.source = e := by simpa using he
          obtain ⟨a1, a2, a3, a4, -⟩ := hq q h
          exact ⟨a1, a2, a3, a4⟩
        · unfold Listed
          rw [g5, g3, hb.2.2, hr.2]
          cases t with
          | none => rfl
          | some q =>
            simp only [Option.map_some, Option.toList_some, Option.all_some, List.head?_cons,
              Bool.and_eq_true, List.contains_iff_mem, Bool.or_eq_true, bne_iff_ne]
            refine ⟨.tail _ (.head _), ?_⟩
            by_cases hm : q.mode = .move
            · exact .inr fun h => (hq q rfl).2.2.2.2 hm (Option.some.inj h).symm
            · exact .inl hm
        · rw [g4, hr.1] at h; cases h
      · rw [hb.1] at he; cases he
    · rcases hS x with g | ⟨⟨eps, he⟩, g1, g2⟩
      · exact .same ((hn x hxc).trans g)
      · refine .idle ⟨g1, g2.trans ((hn x hxc).2.2.2.1.trans ?_)⟩
        rw [(hn x hxc).1] at he
        refine Decidable.byContradiction fun h => ?_
        rw [(hs.2.2.1.2.2.2.1 x hx).1.1 h] at he; cases he

/-! ## `receive` -/

theorem block_advance {p : Party} {f : Found} {hd d now : UInt64} {sl : UInt64 × UInt64} {ret}
    (hs : s.Sound own) (hR : Ready own s p f.object.slot.toNat)
    (hf : s.caps.lookupFor p.process hd .receive = .ok f)
    (h : s.blockReceive p f d sl now = .ok (s', ret)) : ∃ gone, Advance own s s' gone := by
  obtain ⟨hr, -, hcall, -⟩ := party_facts (holdsFor_of_sound hs) hR.runs
  have v := ReceiveStepLemmas.blocked_ok h (hs.1.1.2.2.1 ▸ hr) (hs.1.1.2.1 ▸ hR.lt)
  have hn : (s'.replyAt p.thread.slot.toNat).call = .none := v.reply.2.1.trans hcall
  refine ⟨_, .of_caps hs v.caps fun x _ => ?_⟩
  by_cases hx : x = p.thread.slot.toNat
  · subst hx
    exact begun_of (l := []) hs hR.runs.2.2.2 rfl hf v.wait.2.1 v.wait.2.2.1
      (fun _ h => nomatch h) (fun h => by rw [hn] at h; cases h) fun h => by
        rw [hn] at h; cases h
  · obtain ⟨e1, e2, -⟩ := v.other x hx
    exact .same (by unfold Same; rw [e1, e2]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)

/-- The delivery of the first queued call: its wait keeps its first entry, so a move
deletes an entry that no wait in flight has. -/
theorem deliverQueued_advance {p : Party} {f : Found} {c : Nat} {hd now : UInt64}
    {sl : UInt64 × UInt64} {ret} (hs : s.Sound own) (hR : Ready own s p f.object.slot.toNat)
    (hl : s.caps.lookupFor p.process hd .receive = .ok f)
    (hfst : (s.endpointAt f.object.slot.toNat).first = some c)
    (h : s.deliverQueued p f c sl now = .ok (s', ret)) : ∃ gone, Advance own s s' gone := by
  obtain ⟨-, hq, hk, hsrc⟩ := first_queued hs hfst
  have hc : c < s.threadCapacity := lt_of_call hs.1.1 (by rw [hq]; simp)
  obtain ⟨hr, -, hcall, -⟩ := party_facts (holdsFor_of_sound hs) hR.runs
  have hrc : p.thread.slot.toNat ≠ c := fun h => by rw [h, hq] at hcall; cases hcall
  obtain ⟨v, -⟩ := ReceiveStepLemmas.delivered_ok hs.1.1 h hc hr hrc
  obtain ⟨s1, res, h1, h2, -⟩ := deliverQueued_ok h
  obtain ⟨caps', rh, th, ks, l, hD, -, e1, -⟩ := deliver_ok h1
  obtain ⟨q1, -, q3, -⟩ := IpcLedgerLemmas.requeue_frame h2
  obtain ⟨u1, -, -, u4, -⟩ := EndQueuedLemmas.unlink_frame s f.object.slot.toNat c
  have hent : (s'.waitAt c).entries = (s.waitAt c).entries.take 1 := by
    have h3 : s'.waitAt c = (s1.deliverWait c).waitAt c := by
      unfold State.waitAt State.threadAt; rw [q3]
    have h4 : s1.waitAt c = (s.unlinkQueue f.object.slot.toNat c).waitAt c := by
      rw [e1, modifyReply_waitAt, modifyReply_waitAt]; rfl
    rw [h3, State.deliverWait, waitAt_modifyWait, ite_eq_left ⟨rfl, by
      rw [(deliver_frame h1).2.2.1, u4, hs.1.1.2.2.1]; exact hc⟩, h4, unlink_waitAt hs.1.1 _ hc,
      ite_eq_left rfl]
  obtain ⟨-, i2, -⟩ := hs.2.2.2.1 c hc (.inl hk)
  have ht : ∀ q, (s.replyAt c).transfer = some q → q.source ∈ (s.waitAt c).entries ∧
      (q.mode = .move → (s.waitAt c).entries.head? ≠ some q.source) := fun q h => by
    have hT := hs.2.2.2.2.1 c hc hq
    rw [h] at hT
    simp only [Option.all_some, Bool.and_eq_true, List.contains_iff_mem, Bool.or_eq_true,
      bne_iff_ne] at hT
    exact ⟨hT.1, fun hm => hT.2.resolve_left (· hm)⟩
  rw [u1] at hD
  obtain ⟨hG, hK⟩ := deliverCaps_step (good_of_sound hs)
    (lookupFor_entry hs.1.2.1 hs.2.1.1.1 hl).2.2.2.2.1
    (fun q h => ⟨(i2 _ (ht q h).1).1, _, rfl⟩) hD
  rw [show caps' = s'.caps by rw [q1, e1]; rfl] at hG hK
  refine ⟨_, .of hs hG hK (fun x _ => ?_) hc ?_ fun _ e he => ?_⟩
  · by_cases hx : x = c
    · subst hx
      refine .taken hk v.waitC.2.1 hent (by rw [v.replyC]) ?_
      unfold ServerLive
      rw [v.waitC.2.1, hsrc, v.endpoint, ((StepFrameLemmas.unlink_framed s _ x).2 _).1, hR.bound,
        (reads_of_threadsKept (s := s) (s' := s') hK.threads).2.2.2.1]
      exact hR.runs.1
    · refine .same ?_
      unfold Same
      rw [v.wait x hx, unlink_waitAt hs.1.1 _ hc, ite_eq_right hx]
      by_cases hxr : x = p.thread.slot.toNat
      · rw [hxr, v.replyR]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · rw [v.reply x hx hxr]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rintro _ ⟨q, h, -, rfl⟩
    have := (i2 _ (ht q h).1).2
    cases ho : own c with
    | none => rw [ho] at this; cases this
    | some o =>
      rw [ho, Option.any_some, Bool.and_eq_true] at this
      exact this.1
  · rintro ⟨q, h, hm, rfl⟩
    rw [hent] at he
    refine (ht q h).2 hm ?_
    cases hl : (s.waitAt c).entries with
    | nil => rw [hl] at he; cases he
    | cons a l => rw [hl] at he; rw [List.mem_singleton.1 he]; rfl

theorem takeCall_advance {p : Party} {f : Found} {hd d now : UInt64} {sl : UInt64 × UInt64}
    {ret} (n : Nat) : ∀ {s : State}, s.Sound own → Ready own s p f.object.slot.toNat →
      s.caps.lookupFor p.process hd .receive = .ok f →
      s.takeCall p f d sl now n = .ok (s', ret) → ∃ gone, Advance own s s' gone := by
  induction n with
  | zero => exact fun hs hR hf h => block_advance hs hR hf h
  | succ n ih =>
    intro s hs hR hf h
    rcases takeCall_ok h with ⟨-, h⟩ | ⟨m, c, hm, hfst, ⟨-, h⟩ | ⟨e, -, h⟩⟩
    · exact block_advance hs hR hf h
    · exact deliverQueued_advance hs hR hf hfst h
    · obtain rfl : n = m := by omega
      obtain ⟨-, hq, -⟩ := first_queued hs hfst
      have hc : c < s.threadCapacity := lt_of_call hs.1.1 (by rw [hq]; simp)
      have hcaps := (EndQueuedLemmas.endQueued_views hs.1.1 hc
        (some (.status (.refused e))) none true).1
      obtain ⟨gone, hA⟩ := ih (endQueued_sound hs hq _ _ _)
        (ReceiveLemmas.endQueued_ready hs.1.1 (holdsFor_of_sound hs) hR hfst _).1
        (by rw [hcaps]; exact hf) h
      exact ⟨gone, (endQueued_quiet hs.1.1 hc _ _ _).before hcaps hA⟩

/-! ## `reply` -/

theorem reply_advance (hs : s.Sound own) (h : State.StepIn own .reply s s') :
    ∃ gone, Advance own s s' gone := by
  obtain ⟨p, hd, w, now, r, hp, h⟩ := h
  obtain ⟨f, s1, caps', hf, hdl, hg, h1, h2, rfl, -⟩ := reply_ok h
  have hh := holdsFor_of_sound hs
  obtain ⟨hr, -, hcall, hr1, hr2⟩ := party_facts hh hp
  obtain ⟨f1, -, f3, -⟩ := IpcLedgerLemmas.withdrawChain_frame h1
  have hc : f.object.slot.toNat < s.threads.length :=
    PropStepLemmas.lt_length (.inl (by rw [hdl]; simp))
  have hsv := (hs.2.2.1.2.2.2.2.2.1 _ (hs.1.1.2.2.1 ▸ hc)).2 hdl
  rw [ReplyEntryLemmas.replyEntry_server hs.1.1 hh hp hf hdl hg] at hsv
  rw [show (replyTail s1 f.object.slot.toNat p.thread.slot.toNat w).caps = s.caps by
    simp [replyTail, State.complete, State.modifyReply, f1]] at h2
  obtain ⟨hG, hK⟩ := close_reply_step (good_of_sound hs) hf h2
  rw [ReplyEntryLemmas.replyEntry_eq w caps' (fun h => by rw [h, hcall] at hdl; cases hdl)
    (f3 ▸ hc) (by unfold State.replyAt State.threadAt; rw [f3]; exact hsv)]
  have hQ : Quiet s { endTail s1 f.object.slot.toNat p.thread.slot.toNat (some (.replied w)) none
      true with caps := caps' } := endTail_quiet f3 hc _ _ _ _
  refine ⟨_, .of hs hG hK (fun x _ => hQ.slot x) hr ?_ fun hF => ?_⟩
  · rintro _ rfl
    have := (lookupFor_entry hs.1.2.1 hs.2.1.1.1 hf).2.2.2.2.2.2.1
    rw [hp.2.2.2, Option.any_some, congrArg EntryRef.process this]
    exact beq_self_eq_true _
  · rcases hQ p.thread.slot.toNat with h | h
    · rcases hF with hF | hF <;> rw [h.1] at hF <;> cases hF
    · rw [State.InFlight, h.1] at hF; exact (hF.elim hr1 hr2).elim

/-! ## The write entries -/

/-- Each write entry from a sound state is an `Advance`. -/
theorem stepIn_advance {e : WriteEntry} (hs : s.Sound own) (h : State.StepIn own e s s') :
    ∃ gone, Advance own s s' gone := by
  have h0 : Quiet s s := fun x => .inr ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hD : ∀ {c r p wake now}, (s.replyAt c).call = .delivered →
      s.endDelivered c r p wake now = .ok s' → ∃ gone, Advance own s s' gone := fun hd h => by
    obtain ⟨h1, h2⟩ := endDelivered_quiet (PropStepLemmas.lt_length (.inl (by rw [hd]; simp))) h
    exact ⟨_, h1.advance hs h2⟩
  have hQ : ∀ {c} r p wake, (s.replyAt c).call = .queued →
      ∃ gone, Advance own s (s.endQueued c r p wake) gone := fun r p wake hq =>
    have hc := lt_of_call hs.1.1 (by rw [hq]; simp)
    ⟨_, (endQueued_quiet hs.1.1 hc r p wake).advance hs
      (EndQueuedLemmas.endQueued_views hs.1.1 hc r p wake).1⟩
  have hR : ∀ {c} r p wake, (s.waitAt c).kind = .receive → (s.replyAt c).call = .none →
      ∃ gone, Advance own s (s.endReceive c r p wake) gone := fun r p wake hk hn =>
    ⟨_, (endReceive_quiet (PropStepLemmas.lt_length (.inr (by rw [hk]; simp))) hn r p wake).advance
      hs (by cases wake <;> rfl)⟩
  cases e with
  | initEndpoint =>
    obtain ⟨_, _, -, h⟩ := h
    rw [(InitEndpointLemmas.initEndpoint_ok h).2]
    exact ⟨_, Quiet.advance (fun x => .inr ⟨rfl, rfl, rfl, rfl, rfl⟩) hs rfl⟩
  | call => exact call_advance hs h
  | receive =>
    obtain ⟨p, _, _, _, _, _, _, _, hp, h⟩ := h
    obtain ⟨f, hf, ⟨-, rfl⟩ | ⟨-, -, -, h⟩⟩ := receive_ok h
    · exact ⟨_, h0.advance hs rfl⟩
    · obtain ⟨hl, hb, hsv⟩ := ReceiveFrameLemmas.receiveChecks_ok hf
      exact takeCall_advance _ hs ⟨hp, hb, hsv, (ReceiveFrameLemmas.lookup_facts hl).1⟩ hl h
  | reply => exact reply_advance hs h
  | settle =>
    obtain ⟨_, _, _, _, h⟩ := h
    obtain ⟨i, -, ⟨hq, rfl, -⟩ | ⟨hd, h, -⟩ | ⟨hn, hk, rfl, -⟩ | ⟨-, -, rfl, -⟩⟩ := settle_ok h
    · exact hQ _ _ _ hq
    · exact hD hd h
    · exact hR _ _ _ hk hn
    · exact ⟨_, h0.advance hs rfl⟩
  | replyDeleted =>
    obtain ⟨_, _, _, _, h⟩ := h
    obtain ⟨rfl, -⟩ | ⟨i, -, hd, -, h, -⟩ := replyDeleted_ok h
    · exact ⟨_, h0.advance hs rfl⟩
    · exact hD hd h
  | drainStep =>
    obtain ⟨_, _, _, h⟩ := h
    obtain ⟨i, -, ⟨rv, hrv, rfl, -⟩ | ⟨c, -, hf, rfl, -⟩ | ⟨c, -, -, hsc, h, -⟩ |
      ⟨-, -, -, rfl, -⟩⟩ := drainStep_ok h
    · obtain ⟨-, -, -, hk, -, -, -, -, hn⟩ :=
        CallAtOnceLemmas.receiver_facts hs.1.1 (holdsFor_of_sound hs) hrv
      exact hR _ _ _ hk hn
    · exact hQ _ _ _ (first_queued hs hf).2.1
    · exact hD (PropStepLemmas.servedCall_some hsc) h
    · exact ⟨_, h0.advance hs rfl⟩

/-- Each write entry keeps the state sound. -/
theorem step_sound {e : WriteEntry} (hs : s.Sound own) (h : State.StepIn own e s s') :
    s'.Sound own := by
  obtain ⟨gone, hA⟩ := stepIn_advance hs h
  exact hA.sound hs (fun x hx hk => StepFrameLemmas.stepIn_boundKept h hx (.inl hk))
    (StepHomesLemmas.stepIn_keeps hs.1.1 (holdsFor_of_sound hs) h)
    (StepFrameLemmas.stepIn_receiversLive (receiversLive_of_sound hs) h)
    (LedgerStepLemmas.stepIn_ledger_sound hs h)

/-- No write entry makes a thread wait through the subtree of a marked entry. -/
theorem no_new_through {e : WriteEntry} {r : EntryRef} {i : Nat} (hs : s.Sound own)
    (hm : s.Marked r) (h : State.StepIn own e s s') (ht : s'.Through r i) : s.Through r i := by
  obtain ⟨gone, hA⟩ := stepIn_advance hs h
  exact hA.through hs (StepHomesLemmas.stepIn_keeps hs.1.1 (holdsFor_of_sound hs) h).1 hm ht

/-! ## A step of a revocation -/

/-- Other capabilities with the same thread pool, whose entries are entries of `s` but for
the mark, or deleted ones, keep the state of `ipc` well-formed and its invariants. -/
theorem holdsFor_withCaps {b : Krepi.Spec.Capabilities.State} (hs : s.Sound own)
    (hK : ThreadsKept s.caps.objects b.objects)
    (he : ∀ q j y, b.entry? q j = some y → (∃ x, s.caps.entry? q j = some x ∧
      Krepi.Proofs.Capabilities.RemoveLemmas.Keep x { y with revocation := x.revocation }) ∨
        (y.kind = .process ∧ y.reserved = false)) :
    ({ s with caps := b } : State).WellFormed ∧ HoldsFor own { s with caps := b } := by
  obtain ⟨hw, ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, -⟩, -⟩ :=
    ReplyEntryLemmas.replyEntry_withCaps (k := { s.caps with objects := b.objects }) hs.1.1
      (holdsFor_of_sound hs) hK fun q j y hy =>
        .inl ⟨y, hy, Krepi.Proofs.Capabilities.RemoveLemmas.keep_refl y⟩
  have hq : ∀ i, ({ s with caps := b } : State).queueLinked i =
      ({ s with caps := { s.caps with objects := b.objects } } : State).queueLinked i := fun i => by
    simp only [State.queueLinked, State.queue, queueFrom_congr (s' := { s with caps := b })
      (s := { s with caps := { s.caps with objects := b.objects } }) fun _ => rfl]
    rfl
  have ha : ∀ n t, ({ s with caps := b } : State).walkEnds n t =
      ({ s with caps := { s.caps with objects := b.objects } } : State).walkEnds n t :=
    walkEnds_congr fun _ => rfl
  refine ⟨hw, h0, h1, ⟨fun i hi => (hq i).trans (h2.1 i hi), h2.2⟩, h3, h4, h5, h6, h7,
    fun i hi => (ha _ _).trans (h8 i hi), fun q _ y hy => ?_⟩
  obtain ⟨j, hj⟩ := entry?_of_mem hy
  rcases he q j y hj with ⟨x, hx, kx⟩ | ⟨hk, -⟩
  · have hm := mem_of_entry? hx
    exact replyHeld_mono (s := s)
      ((replyHeld_keep s q kx).trans (hs.2.2.1.2.2.2.2.2.2.2.2 q hm.1 x hm.2))
      (reads_of_threadsKept (s := s) (s' := { s with caps := b }) hK).2.1 rfl fun hd => ⟨hd, rfl⟩
  · simp [State.replyHeldIn, hk]

/-- A step of the revocation of a live and marked entry `r` keeps the state sound when no
thread waits below `r`; every entry of a wait stays live, and nothing is left below `r` when
the revocation completes. -/
theorem revoke_step_sound {r : EntryRef} {caps' : Krepi.Spec.Capabilities.State} {v : RevokeResult}
    (hs : s.Sound own) (hm : s.Marked r) (hn : ∀ i, ¬ s.Through r i)
    (h : s.caps.revokeStep r = .ok (caps', v)) :
    ({ s with caps := caps' } : State).Sound own ∧
      (∀ i < s.threadCapacity, s.InFlight i → ∀ e ∈ (s.waitAt i).entries,
        caps'.live e = true) ∧
      (v = .complete → ∀ e, ¬ ({ s with caps := caps' } : State).Below r e) := by
  obtain ⟨hG, hK, hv⟩ := CapsRevokeLemmas.revokeStep_step (good_of_sound hs) hm.1 h
  have hL : ∀ i < s.threadCapacity, s.InFlight i → ∀ e ∈ (s.waitAt i).entries,
      s.caps.live e = true ∧ r ∉ (s.caps.entryOf e).path := fun i hi hf e he =>
    have hl := ((hs.2.2.2.1 i hi hf).2.1 e he).1
    ⟨hl, fun hp => hn i ⟨hf, e, he, below_iff.2 ⟨hl, hp⟩⟩⟩
  have hA : Advance own s { s with caps := caps' } fun y => r ∈ (s.caps.entryOf y).path :=
    ⟨hG, hK, fun _ _ => .same ⟨rfl, rfl, rfl, rfl, rfl⟩, fun i hi hf e he => (hL i hi hf e he).2⟩
  refine ⟨hA.sound hs (fun _ _ _ => rfl)
    (holdsFor_withCaps hs hK.threads (CapsRevokeLemmas.revokeStep_entries h))
    ((StepFrameLemmas.framed_of (s' := { s with caps := caps' }) hK.threads rfl).receiversLive
      (receiversLive_of_sound hs)) ⟨hs.1.2.2.2, hs.2.1.2.1, ?_⟩,
    fun i hi hf e he => hK.live e (hL i hi hf e he).1 (hL i hi hf e he).2, fun hc e hb => ?_⟩
  · obtain ⟨a1, a2, a3⟩ := hs.2.1.2.2.1
    obtain ⟨k1, k2, k3⟩ := hK.threads
    exact ⟨a1.trans k2.symm, a2.trans (congrArg (·.capacity .thread) k1.symm),
      fun i => (a3 i).trans (k3 i).symm⟩
  · obtain ⟨hl, hp⟩ := below_iff.1 hb
    exact hv hc e hl hp

end Krepi.Proofs.Ipc.StepSoundLemmas
