module

public import Krepi.SpecProperties.Ipc.Invariants
import Mathlib.Util.CountHeartbeats
public import Krepi.Proofs.Ipc.EndQueuedLemmas
public import Krepi.Proofs.Ipc.IpcEntryLemmas

/-!
# IPC: the end of a delivered call

The withdrawal of a chain keeps every invariant and forgets every loan to
the thread it starts from (`withdrawChain_keeps`, which `reply` uses too);
the writes after it (`IpcEntryLemmas.endTail`) keep them on a state where no
loan names the server (`endTail_keeps`); so the end of a delivered call,
which `settle`, `reply_deleted` and `drain_step` make, keeps them
(`endDelivered_keeps`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Ipc.EndDeliveredLemmas

open Krepi.Spec.Ipc
open Krepi.Spec.BudgetLedger (Composed)
open Krepi.Proofs.Ipc.IpcStateLemmas Krepi.Proofs.Ipc.HomesLemmas
open Krepi.Proofs.Ipc.IpcLedgerLemmas
open Krepi.Proofs.Ipc.QueueLemmas
open Krepi.Proofs.Ipc.EndQueuedLemmas
open Krepi.Proofs.Ipc.IpcEntryLemmas (endTail endDelivered_ok)

variable {own : Homes}

/-! ## The withdrawal -/

/-- The withdrawal from thread slot `v` keeps the well-formed state,
the invariants and every committed transfer, writes no slot of the component
and the capabilities, and leaves no loan to `v`. -/
theorem withdrawChain_keeps {s s1 : State} {v : Nat} {now : UInt64} (hw : s.WellFormed)
    (hh : HoldsFor own s) (hv : v < s.threadCapacity) (h : s.withdrawChain v now = .ok s1) :
    s1.WellFormed ∧ HoldsFor own s1 ∧ (s.TransfersCommitted → s1.TransfersCommitted) ∧
      s1.caps = s.caps ∧ s1.endpoints = s.endpoints ∧ s1.threads = s.threads ∧
      ∀ x, s1.ledger.lentAt x ≠ some v := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := withdrawChain_frame h
  have hnl : ∀ x, s1.ledger.lentAt x ≠ some v := by
    rcases withdrawChain_ok h with ⟨hn, hs⟩ | ⟨last, c, -, -, hf, hq⟩
    · intro x hx
      rw [hs] at hx
      simp only [State.holdsLoan, List.any_eq_false, beq_iff_eq] at hn
      rw [Composed.lentAt, List.getD_eq_getElem?_getD] at hx
      cases hg : s.ledger.lentTo[x]? with
      | none => simp [hg] at hx
      | some y =>
        simp only [hg, Option.getD_some] at hx
        exact hn _ (List.mem_of_getElem? hg) hx
    · intro x hx
      have hl := (requeue_frame hq).2.2.2.2.2.1
      have : s1.ledger.lentAt x = c.lentAt x := by simp only [Composed.lentAt, hl]
      rw [this, (ledgerFinish_ok hf).2.2.2.2.2.2.1 x, threadRef_slot hv] at hx
      split at hx
      · cases hx
      · split at hx
        · cases hx
        · contradiction
  have hs1 : s1 = { s with ledger := s1.ledger, dispatch := s1.dispatch } := by
    obtain ⟨c1, l1, e1, t1, d1⟩ := s1
    simp only at f1 f2 f3 ⊢
    subst f1 f2 f3; rfl
  have hd : s1.dispatch.all (·.thread < s.threadCapacity) = true := by
    rcases f4 with h4 | ⟨d, o, h4, h5⟩
    · rw [h4]; exact hw.2.2.2.2.2.2.2.2
    · rw [h5]; have := hw.2.2.2.2.2.2.2.2; rw [h4] at this; exact this
  have hwf : s1.WellFormed := wf_of hw f1 (by rw [f2]) (by rw [f3]) ⟨f7, by rw [f5], f6⟩ hd
    (fun j => by simp only [State.endpointAt, f2]; exact shaped_endpointAt hw j)
    (fun x => by simp only [State.replyAt, State.waitAt, State.threadAt, f3]; exact shaped_reads hw x)
  refine ⟨hwf, ?_, (caps_keep f1 hh.2.1).2, f1, f2, f3, hnl⟩
  obtain ⟨hR, hO, hQ, hRW, hC, hWB, hS, hL, hA, hRH⟩ := hh
  rw [hs1] at hwf ⊢
  generalize s1.ledger = l at f5 f6 f7 f8 f9 hwf ⊢
  generalize s1.dispatch = d at hwf ⊢
  refine ⟨by show l.state.ledger.rootAdmitted = true; rw [f8]; exact hR, hO,
    ⟨fun j hj => queueLinked_of_ok hwf (queueOk_congr (queueOk_of_linked (hQ.1 j hj)) rfl rfl rfl
      (fun _ _ => ⟨rfl, rfl⟩) fun _ _ h1 h2 => ⟨h1, h2⟩), hQ.2⟩, hRW, hC, hWB, hS,
    fun x hx => ?_, acyclic_of_calls (s := s) rfl (fun _ => rfl) (fun _ => rfl) (fun _ => Or.inr rfl) hA, hRH⟩
  rcases f9 x with h | h
  · simp only; rw [h]; rfl
  · simp only; rw [h]; exact hL x hx

/-! ## The writes after the withdrawal -/

/-- `endTail` as the reply records written, then `wakeTail`. -/
theorem endTail_eq (s : State) (c v : Nat) r p wake :
    endTail s c v r p wake = wakeTail ((s.modifyReply c fun x =>
      { x with generation := x.generation + 1, call := .none }).modifyReply v fun x =>
        if x.serving == some c then { x with serving := none } else x) c r p wake := rfl

/-- The reads of the state after `endTail` of the call of `c` served by
`v`. -/
theorem endTail_views {s s' : State} {c v : Nat} (hw : s.WellFormed) (hc : c < s.threadCapacity)
    (hv : v < s.threadCapacity) {r p wake} (h : s' = endTail s c v r p wake) :
    s'.caps = s.caps ∧ s'.ledger = s.ledger ∧ s'.dispatch = s.dispatch ∧
      s'.endpoints = s.endpoints ∧ s'.threads.length = s.threads.length ∧
      (∀ x, (s'.replyAt x).call = if x = c then .none else (s.replyAt x).call) ∧
      (∀ x, (s'.replyAt x).generation =
        if x = c then (s.replyAt c).generation + 1 else (s.replyAt x).generation) ∧
      (∀ x, (s'.replyAt x).serving =
        if x = v ∧ (s.replyAt x).serving = some c then none else (s.replyAt x).serving) ∧
      (∀ x, (s'.replyAt x).slots = (s.replyAt x).slots) ∧
      (∀ x, s'.waitAt x = if x = c then
        { s.waitAt c with kind := .none, pause := p, prev := none, next := none } else s.waitAt x) ∧
      ∀ x, x ≠ c → (s'.threadAt x).run = (s.threadAt x).run := by
  subst h
  rw [endTail_eq]
  have hl := hw.2.2.1
  obtain ⟨w1, w2, w3, w4, w5⟩ := wakeTail_frame ((s.modifyReply c fun x =>
      { x with generation := x.generation + 1, call := .none }).modifyReply v fun x =>
        if x.serving == some c then { x with serving := none } else x) c r p wake
  have hr := wakeTail_reads (c := c) (s := (s.modifyReply c fun x =>
      { x with generation := x.generation + 1, call := .none }).modifyReply v fun x =>
        if x.serving == some c then { x with serving := none } else x) (by simp [hl, hc]) r p wake
  refine ⟨w1.trans (by simp [State.modifyReply]), w2.trans (by simp [State.modifyReply]),
    w3.trans (by simp [State.modifyReply]), w4.trans (by simp [State.modifyReply]),
    w5.trans (by simp),
    fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x hx => ?_⟩
  all_goals first
    | (rw [(hr x).1]; simp only [replyAt_modifyReply, modifyReply_frame, hl, hc, hv, and_true]
       clear hr w1 w2 w3 w4 w5 hw
       by_cases hxc : x = c <;> by_cases hxv : x = v <;> (try subst_vars) <;> simp [*] <;>
         (repeat' split) <;> simp_all)
    | (rw [(hr x).2.1]; simp only [modifyReply_reads])
    | (rw [(hr x).2.2 hx]; simp only [modifyReply_reads])

/-- `endTail` of the delivered call of `c` on a state where no loan names its
server keeps the well-formed state, the invariants and every committed
transfer. -/
theorem endTail_keeps {s : State} {c : Nat} (hw : s.WellFormed) (hh : HoldsFor own s)
    (hd : (s.replyAt c).call = .delivered) (hnl : ∀ x, s.ledger.lentAt x ≠ some (s.serverOf c))
    r p wake :
    (endTail s c (s.serverOf c) r p wake).WellFormed ∧
      HoldsFor own (endTail s c (s.serverOf c) r p wake) ∧
      (s.TransfersCommitted → (endTail s c (s.serverOf c) r p wake).TransfersCommitted) := by
  obtain ⟨hR, hO, ⟨hQ, hQ2⟩, ⟨hRW, hRW2⟩, hC, hWB, hS, hL, hA, hRH⟩ := hh
  have hc : c < s.threadCapacity := lt_of_call hw (by rw [hd]; simp)
  have hsv := (hS c hc).2 hd
  have hv : s.serverOf c < s.threadCapacity := by
    rw [← hw.2.2.1]
    refine Nat.lt_of_not_le fun hle => ?_
    simp [State.replyAt, threadAt_of_le hle, ThreadSlot.fresh, ReplyRecord.fresh] at hsv
  have hg : ((s.replyAt c).generation + 1).toNat = (s.replyAt c).generation.toNat + 1 := by
    have := (hC c hc).2 (by rw [hd]; simp)
    simp only [GENERATION_LIMIT] at this
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
  have hkc : (s.waitAt c).kind = .call := (hC c hc).1.1 (by rw [hd]; simp)
  obtain ⟨e1, e2, e3, e4, e5, eC, eG, eS, eL, eW, eU⟩ := endTail_views hw hc hv (r := r) (p := p)
    (wake := wake) rfl
  generalize hvd : s.serverOf c = v at *
  generalize endTail s c v r p wake = s' at *
  have htab : s'.table = s.table := by simp [State.table, e1]
  have hcap : s'.threadCapacity = s.threadCapacity := by simp [State.threadCapacity, htab]
  have hE : ∀ j, s'.endpointAt j = s.endpointAt j := fun j => by simp only [State.endpointAt, e4]
  have hsrc : ∀ x, (s'.waitAt x).source = (s.waitAt x).source := fun x => by
    rw [eW]; split <;> simp_all
  have hsrv := serverOf_eq hsrc fun j => by rw [hE]
  have hWx : ∀ x, x ≠ c → s'.waitAt x = s.waitAt x := fun x hx => by rw [eW]; simp [hx]
  have hkc' : (s'.waitAt c).kind = .none := by simp [eW]
  have hcall : ∀ x, x ≠ c → (s'.replyAt x).call = (s.replyAt x).call := fun x hx => by
    rw [eC]; simp [hx]
  have hcc : (s'.replyAt c).call = .none := by simp [eC]
  have hsvn : ∀ x, (s.replyAt x).serving = none → (s'.replyAt x).serving = none := fun x h => by
    rw [eS]; simp [h]
  have hwf : s'.WellFormed := by
    refine wf_of hw e1 (by rw [e4]) e5 (by simp [e2]) (by rw [e3]; exact hw.2.2.2.2.2.2.2.2)
      (fun j => by rw [hE]; exact shaped_endpointAt hw j) (fun x => ?_)
    have hx' := shaped_reads hw x
    rw [eG, eS, eW]
    refine ⟨?_, ?_, ?_, ?_⟩
    · split
      · rw [hg]; omega
      · exact hx'.1
    · split
      · rfl
      · exact hx'.2.1
    · split
      · rfl
      · exact hx'.2.2.1
    · split
      · rfl
      · exact hx'.2.2.2
  refine ⟨hwf, ⟨by rw [State.RootBooted, e2]; exact hR, (caps_keep e1 hO).1,
    ⟨fun j hj => ?_, fun x hx h1 => ?_⟩, ⟨fun j hj => ?_, fun x hx hk => ?_⟩, fun x hx => ?_,
    fun x hx hk => ?_, fun x hx => ⟨?_, fun h1 => ?_⟩, fun x hx => ?_,
    acyclic_of_calls e1 hsrc (fun j => by rw [hE]) (fun x => by
      by_cases hxc : x = c
      · exact Or.inl (by rw [hxc, hcc])
      · exact Or.inr (hcall x hxc)) hA, fun p hp e he => ?_⟩, (caps_keep e1 hO).2⟩
  · rw [htab] at hj
    refine queueLinked_of_ok hwf (queueOk_congr (queueOk_of_linked (hQ j hj)) hcap
      (by rw [hE]) (by rw [hE]) (fun x hx => ?_) (fun x hx h1 h2 => ?_))
    · have hxc : x ≠ c := by
        rintro rfl; rw [((queueOk_of_linked (hQ j hj)).queued x hx).1] at hd; cases hd
      exact ⟨hWx x hxc, hcall x hxc⟩
    · have hxc : x ≠ c := by rintro rfl; rw [hcc] at h1; cases h1
      rw [hcall x hxc] at h1
      simp only [State.waitsOn, hsrc] at h2
      exact ⟨h1, h2⟩
  · have hxc : x ≠ c := by rintro rfl; rw [hcc] at h1; cases h1
    rw [hcall x hxc] at h1
    rw [htab, hsrc]; exact hQ2 x (hcap ▸ hx) h1
  · rw [htab] at hj
    have hrw := hRW j hj
    simp only [receiverWaitsFor] at hrw ⊢
    rw [hE]
    cases hrv : (s.endpointAt j).receiver with
    | none => rfl
    | some rv =>
      rw [hrv] at hrw
      simp only [Option.all_some, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hrw
      have hrc : rv ≠ c := by rintro rfl; rw [hkc] at hrw; exact absurd hrw.1.1.1.1.1.2 (by simp)
      simp only [Option.all_some, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
        State.waitsOn, hWx rv hrc, eL, hsvn rv hrw.1.2]
      simpa [State.waitsOn] using And.intro hrw.1.1 hrw.2
  · have hxc : x ≠ c := by rintro rfl; rw [hkc'] at hk; cases hk
    rw [hWx x hxc] at hk ⊢
    obtain ⟨h1, h2⟩ := hRW2 x (hcap ▸ hx) hk
    exact ⟨by rw [htab]; exact h1, by rw [hE]; exact h2⟩
  · by_cases hxc : x = c
    · subst hxc; simp [hcc, hkc']
    · rw [hcall x hxc, hWx x hxc, eG]; simp only [hxc, ↓reduceIte]; exact hC x (hcap ▸ hx)
  · have hxc : x ≠ c := by rintro rfl; rw [hkc'] at hk; simp at hk
    rw [hWx x hxc] at hk
    rw [eU x hxc]; exact hWB x (hcap ▸ hx) hk
  · rw [hcap] at hx
    have h0 := (hS x hx).1
    rw [eS, hsrv]
    by_cases hb : x = v ∧ (s.replyAt x).serving = some c
    · obtain ⟨h1, h2⟩ := hb; subst h1; simp [h2]
    · simp only [hb, ↓reduceIte]
      cases hsx : (s.replyAt x).serving with
      | none => rfl
      | some d =>
        rw [hsx] at h0
        simp only [Option.all_some, Bool.and_eq_true, beq_iff_eq] at h0 ⊢
        have hdc : d ≠ c := by
          rintro rfl; exact hb ⟨by rw [← h0.2, hvd], hsx⟩
        rw [hcall d hdc]; exact h0
  · have hxc : x ≠ c := by rintro rfl; rw [hcc] at h1; cases h1
    rw [hcall x hxc] at h1
    rw [hsrv, eS, (hS x (hcap ▸ hx)).2 h1]
    simp [hxc]
  · rw [hcap] at hx
    have h0 := hL x hx
    rw [e2]
    cases hlx : s.ledger.lentAt x with
    | none => rfl
    | some rr =>
      rw [hlx] at h0
      simp only [Option.all_some, Bool.and_eq_true, beq_iff_eq] at h0 ⊢
      have hxc : x ≠ c := fun h => hnl x (by rw [hlx, ← h0.2, h, hvd])
      rw [hcall x hxc, hsrv]; exact h0
  · rw [e1] at hp he
    have h0 := hRH p hp e he
    by_cases hoc : e.object.slot.toNat = c
    · have hgc : (s'.replyAt c).generation = (s.replyAt c).generation + 1 := by rw [eG]; simp
      simp only [State.replyHeldIn, hoc, hgc, hcc, threadRef_of_table htab, Bool.and_eq_true,
        Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq,
        reduceCtorEq, false_and, or_false] at h0 ⊢
      refine ⟨h0.1, ?_⟩
      rcases h0.2 with h | ⟨h1, -⟩
      · exact Or.inl h
      · refine Or.inr ⟨by rw [hg]; omega, fun h2 => ?_⟩
        have := congrArg UInt64.toNat h2; rw [hg] at this; omega
    · have : s'.replyHeldIn own p e = s.replyHeldIn own p e := by
        simp only [State.replyHeldIn, eG, eC, hoc, ↓reduceIte, hsrv, threadRef_of_table htab]
      rw [this]; exact h0

/-! ## The end of a delivered call -/

/-- The end of the delivered call of any thread slot `c`, with any results,
pause and wake, keeps the well-formed state, the invariants and every
committed transfer. -/
theorem endDelivered_keeps {s s' : State} {c : Nat} {r p wake now} (hw : s.WellFormed)
    (hh : HoldsFor own s) (hd : (s.replyAt c).call = .delivered)
    (h : s.endDelivered c r p wake now = .ok s') :
    s'.WellFormed ∧ HoldsFor own s' ∧ (s.TransfersCommitted → s'.TransfersCommitted) := by
  obtain ⟨s1, h1, rfl⟩ := endDelivered_ok h
  have hc : c < s.threadCapacity := lt_of_call hw (by rw [hd]; simp)
  have hv : s.serverOf c < s.threadCapacity := by
    have hsv := hh.2.2.2.2.2.2.1 c hc |>.2 hd
    rw [← hw.2.2.1]
    refine Nat.lt_of_not_le fun hle => ?_
    simp [State.replyAt, threadAt_of_le hle, ThreadSlot.fresh, ReplyRecord.fresh] at hsv
  obtain ⟨w1, w2, w3, -, f2, f3, f4⟩ := withdrawChain_keeps hw hh hv h1
  have hsv : s1.serverOf c = s.serverOf c := by
    simp only [State.serverOf, State.waitAt, State.threadAt, State.endpointAt, f2, f3]
  have hd1 : (s1.replyAt c).call = .delivered := by
    simp only [State.replyAt, State.threadAt, f3]; exact hd
  rw [← hsv] at f4 ⊢
  obtain ⟨k1, k2, k3⟩ := endTail_keeps w1 w2 hd1 f4 r p wake
  exact ⟨k1, k2, k3 ∘ w3⟩

end Krepi.Proofs.Ipc.EndDeliveredLemmas
