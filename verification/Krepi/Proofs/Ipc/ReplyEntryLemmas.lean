module

public import Krepi.SpecProperties.Ipc.Invariants
import Mathlib.Util.CountHeartbeats
public import Krepi.Proofs.Ipc.EndDeliveredLemmas
public import Krepi.Proofs.Ipc.CallFrameLemmas
import Krepi.Proofs.Ipc.IpcStateLemmas
import Krepi.Proofs.Ipc.IpcDeliverLemmas
import Krepi.Proofs.Ipc.StepFrameLemmas
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.CloseLemmas

/-!
# IPC: `reply`

The replier of a reply that passes its checks is the server of the call
that its reply capability names (`replyEntry_server`); after the
withdrawal, the writes of `reply` are those of `IpcEntryLemmas.endTail` with
the replied words and the capabilities after the close (`replyEntry_eq`);
the close of the reply capability keeps every invariant
(`replyEntry_withCaps`); so `reply` keeps the well-formed state, the invariants
over any processes of the threads and the committed transfers (`reply_keeps`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Ipc.ReplyEntryLemmas

open Krepi.Spec.Ipc
open Krepi.Spec.Capabilities (Entry Found)
open Krepi.Proofs.Ipc.IpcStateLemmas Krepi.Proofs.Ipc.HomesLemmas
open Krepi.Proofs.Ipc.IpcDeliverLemmas (ThreadsKept reads_of_threadsKept remove_entries
  replyHeld_keep replyHeld_mono entry?_of_mem mem_of_entry?)
open Krepi.Proofs.Capabilities.RemoveLemmas (Keep)
open Krepi.Proofs.Ipc.StepFrameLemmas (holds_of_keeps)

local notation "CState" => Krepi.Spec.Capabilities.State

variable {own : Homes}

/-- The replier of a reply whose lookup and check of the call pass is the
server of the call that the reply capability names. -/
theorem replyEntry_server {s : State} {p : Party} {hd : UInt64} {f : Found} (hw : s.WellFormed)
    (hh : HoldsFor own s) (hp : s.PartyRunsIn own p)
    (hf : s.caps.lookupFor p.process hd .reply = .ok f)
    (hdl : (s.replyAt f.object.slot.toNat).call = .delivered)
    (hg : (s.replyAt f.object.slot.toNat).generation = f.badge) :
    s.serverOf f.object.slot.toNat = p.thread.slot.toNat := by
  obtain ⟨hr, -⟩ := CallFrameLemmas.party_facts hh hp
  unfold Krepi.Spec.Capabilities.State.lookupFor Krepi.Spec.Capabilities.State.lookup at hf
  obtain ⟨⟨i, e⟩, h1, h2⟩ := Krepi.Proofs.Capabilities.CapTableLemmas.cap_bind_ok.1 hf
  rw [Krepi.Proofs.Capabilities.CapTableLemmas.cap_pure_ok] at h2
  subst h2
  dsimp only at hdl hg ⊢
  have hk := CallFrameLemmas.resolveHandle_kind h1 (k := .reply) rfl
  obtain ⟨-, -, he, -, hs, -, -, -, ho, -⟩ :=
    Krepi.Proofs.Capabilities.CloseLemmas.resolveHandle_ok h1
  obtain ⟨sl, hsl⟩ := ho rfl
  rw [hk] at hsl
  have hrt : s.resolveThread e.object = .ok e.object.slot.toNat := by
    simp only [State.resolveThread, State.table]
    rw [show Krepi.Spec.Capabilities.objectKind .reply = .thread from rfl] at hsl
    rw [hsl]
  obtain ⟨-, hc, href, -⟩ := resolveThread_ok hrt
  have hv : s.serverOf e.object.slot.toNat < s.threadCapacity := by
    have hsv := (hh.2.2.2.2.2.2.1 _ hc).2 hdl
    rw [← hw.2.2.1]
    refine Nat.lt_of_not_le fun hle => ?_
    simp [State.replyAt, threadAt_of_le hle, ThreadSlot.fresh, ReplyRecord.fresh] at hsv
  have hm := mem_of_entry? he
  have h0 := hh.2.2.2.2.2.2.2.2.2 _ hm.1 e hm.2
  cases hov : own (s.serverOf e.object.slot.toNat) with
  | none => simp [State.replyHeldIn, hk, hs, href, hg, hdl, hov] at h0
  | some o =>
    have ho2 : o.slot.toNat = p.process.slot.toNat := by
      simp [State.replyHeldIn, hk, hs, href, hg, hdl, hov] at h0
      exact h0.2.1
    exact hh.2.1 _ hv _ hr (by rw [hov]; simp) (by
      rw [hov, hp.2.2.2]; simp only [Option.map_some, Option.some.injEq]
      exact UInt32.toNat_inj.1 ho2)

/-! ## The close of the reply capability -/

/-- A state with its capabilities replaced by ones with the same thread pool,
whose every entry is an entry of the state kept or a deleted one, keeps the
well-formed state, the invariants and the committed transfers. -/
theorem replyEntry_withCaps {X : State} {k : CState} (hw : X.WellFormed)
    (hh : HoldsFor own X)
    (hK : ThreadsKept X.caps.objects k.objects)
    (he : ∀ q j y, k.entry? q j = some y →
      (∃ x, X.caps.entry? q j = some x ∧ Keep x y) ∨ (y.kind = .process ∧ y.reserved = false)) :
    ({ X with caps := k } : State).WellFormed ∧ HoldsFor own { X with caps := k } ∧
      (X.TransfersCommitted → ({ X with caps := k } : State).TransfersCommitted) := by
  obtain ⟨hcap, href, -, hlive, hcape, hslots⟩ :=
    reads_of_threadsKept (s := X) (s' := { X with caps := k }) hK
  obtain ⟨hR, hO, ⟨hQ, hQ2⟩, ⟨hRW, hRW2⟩, hC, hWB, hS, hL, hA, hRH⟩ := hh
  have hq : ∀ i, ({ X with caps := k } : State).queueLinked i = X.queueLinked i := fun i => by
    simp only [State.queueLinked, State.queue, hcap,
      queueFrom_congr (s := X) (s' := { X with caps := k }) (fun _ => rfl)]
    rfl
  refine ⟨⟨hslots ▸ hw.1, hcape ▸ hw.2.1, hcap ▸ hw.2.2.1, hcap ▸ hw.2.2.2.1,
    hcap ▸ hw.2.2.2.2.1, hcap ▸ hw.2.2.2.2.2.1, hcap ▸ hw.2.2.2.2.2.2.1,
    hcap ▸ hw.2.2.2.2.2.2.2.1, hcap ▸ hw.2.2.2.2.2.2.2.2⟩,
    ⟨hR, fun i hi j hj => hO i (hcap ▸ hi) j (hcap ▸ hj),
      ⟨fun i hi => by rw [hq]; exact hQ i (hcape ▸ hi),
        fun c hc h => by rw [hcape]; exact hQ2 c (hcap ▸ hc) h⟩,
      ⟨fun i hi => hRW i (hcape ▸ hi),
        fun c hc h => by rw [hcape]; exact hRW2 c (hcap ▸ hc) h⟩,
      fun c hc => hC c (hcap ▸ hc), fun c hc => hWB c (hcap ▸ hc), fun c hc => hS c (hcap ▸ hc),
      fun c hc => hL c (hcap ▸ hc),
      IpcWalkLemmas.acyclic_mono hcap href (fun t => Or.inr (by
        unfold State.walkStep State.edge? State.callEndpoint?; rw [hlive]; rfl)) hA,
      fun q _ y hy => ?_⟩, fun ht q _ y hy => ?_⟩
  · obtain ⟨j, hj⟩ := entry?_of_mem hy
    rcases he q j y hj with ⟨x, hx, kx⟩ | ⟨hk, -⟩
    · rw [replyHeld_keep _ _ kx]
      exact replyHeld_mono (hRH q (mem_of_entry? hx).1 x (mem_of_entry? hx).2) href rfl
        fun hd => ⟨hd, rfl⟩
    · simp [State.replyHeldIn, hk]
  · obtain ⟨j, hj⟩ := entry?_of_mem hy
    cases hres : y.reserved
    · rfl
    · rcases he q j y hj with ⟨x, hx, kx⟩ | ⟨-, hk⟩
      · rw [← hres, kx.reserved]; exact ht q (mem_of_entry? hx).1 x (mem_of_entry? hx).2
      · rw [hk] at hres; cases hres

/-! ## The writes of `reply` -/

/-- Two states with the same fields but the thread slots, whose thread slots
agree slot by slot, are equal. -/
theorem replyEntry_ext {a b : State} (h1 : a.caps = b.caps) (h2 : a.ledger = b.ledger)
    (h3 : a.endpoints = b.endpoints) (h4 : a.dispatch = b.dispatch)
    (h5 : a.threads.length = b.threads.length) (h6 : ∀ x, a.threadAt x = b.threadAt x) : a = b := by
  obtain ⟨c1, l1, e1, t1, d1⟩ := a
  obtain ⟨c2, l2, e2, t2, d2⟩ := b
  simp only at h1 h2 h3 h4 h5
  subst h1 h2 h3 h4
  simp only [State.mk.injEq, true_and, and_true]
  refine List.ext_getElem h5 fun i hi hi' => ?_
  have := h6 i
  simp only [State.threadAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hi', Option.getD_some] at this
  exact this

/-- After the withdrawal, the writes of a reply by `r` to the delivered call
of `c` that `r` serves are those of `endTail` with the replied words, with
the capabilities `k`. -/
theorem replyEntry_eq {s : State} {c r : Nat} (w : Words) (k : CState) (hcr : c ≠ r)
    (hc : c < s.threads.length) (hsr : (s.replyAt r).serving = some c) :
    ({ IpcEntryLemmas.replyTail s c r w with caps := k } : State).enqueue c =
      { IpcEntryLemmas.endTail s c r (some (.replied w)) none true with caps := k } := by
  refine replyEntry_ext rfl rfl rfl rfl (by
    simp [IpcEntryLemmas.replyTail, IpcEntryLemmas.endTail, State.enqueue, State.complete,
      State.modifyReply]) fun x => ?_
  show ((IpcEntryLemmas.replyTail s c r w).enqueue c).threadAt x =
    (IpcEntryLemmas.endTail s c r (some (.replied w)) none true).threadAt x
  simp only [State.replyAt] at hsr
  by_cases hxc : x = c
  · subst hxc
    simp [IpcEntryLemmas.replyTail, IpcEntryLemmas.endTail, State.enqueue, State.complete,
      State.modifyReply, threadAt_modifyThread, hc, hcr]
  · by_cases hxr : x = r
    · subst hxr
      simp [IpcEntryLemmas.replyTail, IpcEntryLemmas.endTail, State.enqueue, State.complete,
        State.modifyReply, threadAt_modifyThread, hxc, hsr]
    · simp [IpcEntryLemmas.replyTail, IpcEntryLemmas.endTail, State.enqueue, State.complete,
        State.modifyReply, threadAt_modifyThread, hxc, hxr]

/-! ## `reply` -/

/-- `reply` keeps the well-formed state, the invariants and the committed
transfers. -/
theorem reply_keeps {s s' : State} (hw : s.WellFormed) (hh : HoldsFor own s)
    (h : State.StepIn own .reply s s') :
    s'.WellFormed ∧ HoldsFor own s' ∧ (s.TransfersCommitted → s'.TransfersCommitted) := by
  obtain ⟨p, hd, w, now, r, hp, h⟩ := h
  obtain ⟨f, s1, caps', hf, hdl, hg, h1, h2, rfl, -⟩ := IpcEntryLemmas.reply_ok h
  have hsv := replyEntry_server hw hh hp hf hdl hg
  obtain ⟨hrr, -, hrn, -⟩ := CallFrameLemmas.party_facts hh hp
  generalize f.object.slot.toNat = c at hdl hsv h2 ⊢
  generalize p.thread.slot.toNat = v at hsv h1 h2 hrr hrn ⊢
  have hc : c < s.threadCapacity := lt_of_call hw (by rw [hdl]; simp)
  have hcv : c ≠ v := by rintro rfl; rw [hdl] at hrn; cases hrn
  have hsr := (hh.2.2.2.2.2.2.1 c hc).2 hdl
  rw [hsv] at hsr
  obtain ⟨w1, w2, w3, f1, f2, f3, f4⟩ := EndDeliveredLemmas.withdrawChain_keeps hw hh hrr h1
  have hsv1 : s1.serverOf c = v := by
    simp only [State.serverOf, State.waitAt, State.threadAt, State.endpointAt, f2, f3]; exact hsv
  have hd1 : (s1.replyAt c).call = .delivered := by
    simp only [State.replyAt, State.threadAt, f3]; exact hdl
  have hsr1 : (s1.replyAt v).serving = some c := by
    simp only [State.replyAt, State.threadAt, f3]; exact hsr
  have hc1 : c < s1.threads.length := by rw [f3, hw.2.2.1]; exact hc
  have hrc : (IpcEntryLemmas.replyTail s1 c v w).caps = s.caps := by
    simp [IpcEntryLemmas.replyTail, State.complete, State.modifyReply, f1]
  rw [hrc] at h2
  obtain ⟨_, _, -, hrm⟩ := Krepi.Proofs.Capabilities.CloseLemmas.close_ok h2
  obtain ⟨hK, he⟩ := remove_entries hrm
  rw [replyEntry_eq w caps' hcv hc1 hsr1]
  obtain ⟨k1, k2, k3⟩ := EndDeliveredLemmas.endTail_keeps w1 w2 hd1 (hsv1 ▸ f4)
    (some (.replied w)) none true
  rw [hsv1] at k1 k2 k3
  have hX : (IpcEntryLemmas.endTail s1 c v (some (.replied w)) none true).caps = s.caps := by
    simp [IpcEntryLemmas.endTail, State.complete, State.enqueue, State.modifyReply, f1]
  obtain ⟨m1, m2, m3⟩ := replyEntry_withCaps k1 k2 (by rw [hX]; exact hK) (by rw [hX]; exact he)
  exact ⟨m1, m2, m3 ∘ k3 ∘ w3⟩

theorem reply_wellFormed {s s' : State} (hw : s.WellFormed) (hh : s.Holds)
    (h : State.Step .reply s s') : s'.WellFormed := (reply_keeps hw hh h).1
theorem reply_holds {s s' : State} (hw : s.WellFormed) (hh : s.Holds)
    (h : State.Step .reply s s') : s'.Holds := (holds_of_keeps h (reply_keeps hw hh h)).2.1
theorem reply_transfersCommitted {s s' : State} (hw : s.WellFormed) (hh : s.Holds)
    (ht : s.TransfersCommitted) (h : State.Step .reply s s') : s'.TransfersCommitted :=
  (reply_keeps hw hh h).2.2 ht

end Krepi.Proofs.Ipc.ReplyEntryLemmas
