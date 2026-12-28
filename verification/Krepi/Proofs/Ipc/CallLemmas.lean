module

public import Krepi.Proofs.Ipc.HomesLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Ipc.IpcStateLemmas
import Krepi.Proofs.Ipc.IpcDeliverLemmas
import Krepi.Proofs.Ipc.IpcEntryLemmas
import Krepi.Proofs.Ipc.ComposedLemmas
import Krepi.Proofs.Ipc.QueueLemmas
import Krepi.Proofs.Ipc.CallFrameLemmas
import Krepi.Proofs.Ipc.CallAtOnceLemmas
import Krepi.Proofs.Ipc.CallQueuedLemmas
import Krepi.Proofs.Ipc.StepFrameLemmas

/-!
# IPC: `call` keeps the invariants

A call that succeeds ends at once without a write, delivers at once to the
receiver of its endpoint (`atOnce_all`), or joins the queue of its endpoint
(`queued_all`); in each case the state stays well-formed, the functional
invariants hold over any processes of the threads and every transfer stays
committed (`call_keeps`, and `call_all` over the owners).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Ipc.CallLemmas

open Krepi.Spec.Ipc
open Krepi.Spec.Capabilities (Found Entry)
open Krepi.Proofs.Ipc.IpcStateLemmas Krepi.Proofs.Ipc.HomesLemmas
open Krepi.Proofs.Ipc.IpcDeliverLemmas
open Krepi.Proofs.Ipc.CallFrameLemmas
open Krepi.Proofs.Ipc.StepFrameLemmas (holds_of_keeps)

variable {own : Homes}

/-- A call delivered at once keeps the invariants. -/
theorem atOnce_all {s s' : State} {p : Party} {f : Found} {rv : Nat} {w : Words}
    {t : Option QueuedTransfer} {d now : UInt64} {r : CallReturn}
    (hw : s.WellFormed) (hh : HoldsFor own s) (hp : s.PartyRunsIn own p)
    (hg : (s.replyAt p.thread.slot.toNat).generation.toNat ≠ GENERATION_LIMIT)
    (hcyc : s.checkCycle p.thread (s.endpointAt f.object.slot.toNat).bound = .ok ())
    (hrv : (s.endpointAt f.object.slot.toNat).receiver = some rv)
    (hshape : s'.ledger.creator = s.ledger.creator ∧
      s'.ledger.lentTo.length = s.ledger.lentTo.length ∧
      s'.ledger.state.records.length = s.ledger.state.records.length)
    (hroot : s'.RootBooted)
    (h : s.deliverAtOnce p f rv w t d now = .ok (s', r)) :
    s'.WellFormed ∧ HoldsFor own s' ∧ (s.TransfersCommitted → s'.TransfersCommitted) := by
  obtain ⟨hc, href, hcall, -, hkr⟩ := party_facts hh hp
  obtain ⟨s1, res, h1, h2, -⟩ := IpcEntryLemmas.deliverAtOnce_ok h
  generalize hci : p.thread.slot.toNat = c at hc href hcall hkr hg h1 h2
  generalize hii : f.object.slot.toNat = i at hcyc hrv h2
  obtain ⟨hi, hrvc, hrb, hkR, hsR, ⟨x, o, hx, ho, hox, hog⟩, hsvR, -, hcallR⟩ :=
    CallAtOnceLemmas.receiver_facts hw hh hrv
  have hrc : rv ≠ c := fun h => hkr (h ▸ hkR)
  have hct : c < s.threads.length := hw.2.2.1 ▸ hc
  have hrt : rv < s.threads.length := hw.2.2.1 ▸ hrvc
  obtain ⟨v, hcaps, hlent⟩ := CallAtOnceLemmas.atOnce_ok h1 h2 hii hct hrt hrc hi
  obtain ⟨caps', rh, th, ks, l, hDC, -, hs1, -⟩ := IpcEntryLemmas.deliver_ok h1
  have hcaps' : s'.caps = caps' := by rw [hcaps, hs1]; rfl
  have hK : ThreadsKept s.table s'.table := by
    have := (deliver_frame h1).2.2.2
    show ThreadsKept s.table s'.caps.objects
    rw [hcaps]; exact this
  obtain ⟨hcap, href', -⟩ := reads_of_threadsKept hK
  have hf := CallAtOnceLemmas.atOnce_frame v hK hcallR
  have hw' := CallAtOnceLemmas.atOnce_wellFormed v hK hw hshape hc
  obtain ⟨-, hO, hQ, hRW, hC, hWB, hS, hL, hA, hRH⟩ := hh
  have hsc : s'.serverOf c = rv := by rw [hf.serverOf_c, hrb]
  have hold : ∀ x, x ≠ c → (s.replyAt x).call = .delivered →
      (s'.replyAt x).call = .delivered ∧ s'.serverOf x = s.serverOf x := fun x hx hd =>
    ⟨by rw [hf.call x hx]; exact hd, hf.serverOf hx⟩
  have hd' : (s'.replyAt c).call = .delivered := by rw [v.replyC]
  have hnd : (s.replyAt c).call ≠ .delivered := by rw [hcall]; simp
  refine ⟨hw', ⟨hroot, hf.homesDistinct hO,
    CallAtOnceLemmas.atOnce_queuesLinked v hK hw' hQ hkR hcall,
    CallAtOnceLemmas.atOnce_receiversWait v hK hRW hkr hsR hrv, hf.callsWait hC hg,
    hf.waitsBlock hWB, ?_, ?_, hf.acyclic hA hp.1 hci hcall hcyc, ?_⟩, fun hTC => ?_⟩
  · refine deliver_servingMatches hS hcap (by rw [v.replyR]) (fun y hy => ?_) hsvR hnd hd' hsc
      fun y hy => ⟨by rw [hf.call y hy], fun _ => hf.serverOf hy⟩
    by_cases hyc : y = c
    · subst hyc; rw [v.replyC]
    · rw [(v.other y hyc hy).1]
  · refine deliver_loansFollowCalls hL hcap (fun y => ?_) hd' hsc hold
    rw [hlent, deliver_lentAt h1 hc hrvc href.symm hw.2.2.2.2.2.1]
  · refine deliver_repliesHeld hDC hw hRH hcaps' href' hf.gen hold hc href.symm rfl hnd hd'
      ⟨o, by rw [hsc]; exact ho, ?_, ?_⟩
    · simp [hx, State.processOf, hox]
    · simp [hx, State.processOf, hog]
  · exact deliver_transfersCommitted hDC hw hRH hTC hcaps'

/-- A call that joins the queue keeps the invariants. -/
theorem queued_all {s s' : State} {p : Party} {f : Found} {hd : UInt64}
    {x : Option TransferArg} {src : Option (Nat × Entry)} {w : Words}
    {t : Option QueuedTransfer} {d now : UInt64} {r : CallReturn}
    (hw : s.WellFormed) (hh : HoldsFor own s) (hp : s.PartyRunsIn own p)
    (hg : (s.replyAt p.thread.slot.toNat).generation.toNat ≠ GENERATION_LIMIT)
    (hcyc : s.checkCycle p.thread (s.endpointAt f.object.slot.toNat).bound = .ok ())
    (hrv : (s.endpointAt f.object.slot.toNat).receiver = none)
    (hlook : s.lookupCall p hd x = .ok (f, src))
    (hshape : s'.ledger.creator = s.ledger.creator ∧
      s'.ledger.lentTo.length = s.ledger.lentTo.length ∧
      s'.ledger.state.records.length = s.ledger.state.records.length)
    (hroot : s'.RootBooted)
    (h : s.queueCall p f w t d now = .ok (s', r)) :
    s'.WellFormed ∧ HoldsFor own s' ∧ (s.TransfersCommitted → s'.TransfersCommitted) := by
  obtain ⟨hc, -, hcall, -, hkr⟩ := party_facts hh hp
  have hie := lookupCall_lt hlook
  obtain ⟨h1, -⟩ := IpcEntryLemmas.queueCall_ok h
  generalize hci : p.thread.slot.toNat = c at hc hcall hkr hg h1
  generalize hii : f.object.slot.toNat = i at hcyc hrv hie h1
  have hi : i < s.endpoints.length := by rw [hw.2.1]; exact hie
  have hct : c < s.threads.length := hw.2.2.1 ▸ hc
  have h0 := QueueLemmas.queueOk_of_linked (hh.2.2.1.1 i hie)
  have hl : ∀ l, (s.endpointAt i).last = some l →
      l < s.threads.length ∧ (s.waitAt l).kind = .call ∧ l ≠ c := fun l hl' => by
    have hm' : l ∈ s.queue i := by rw [h0.last] at hl'; exact List.mem_of_getLast? hl'
    obtain ⟨e1, e2, -⟩ := h0.queued l hm'
    refine ⟨?_, e2, fun he => by rw [he, hcall] at e1; cases e1⟩
    rw [hw.2.2.1]; exact lt_of_call hw (by rw [e1]; simp)
  have v := CallQueuedLemmas.queued_ok h1 hii hct hi hl
  have hf := CallQueuedLemmas.queued_frame v hw hh.2.2.2.2.1
  have hw' := CallQueuedLemmas.queued_wellFormed v hw hshape hc
  obtain ⟨-, hO, hQ, hRW, hC, hWB, hS, hL, hA, hRH⟩ := hh
  have hsv : ∀ y, (s'.replyAt y).serving = (s.replyAt y).serving := fun y => by
    by_cases hyc : y = c
    · subst hyc; exact v.servingC
    · by_cases hyl : (s.endpointAt i).last = some y
      · rw [(v.last y hyl).1]
      · rw [(v.other y hyc hyl).1]
  refine ⟨hw', ⟨hroot, hf.homesDistinct hO,
    CallQueuedLemmas.queued_queuesLinked v hw' hQ hcall hie,
    CallQueuedLemmas.queued_receiversWait v hRW hkr hrv fun l h => (hl l h).2.1,
    hf.callsWait hC hg, hf.waitsBlock hWB,
    hf.servingMatches hS hsv hcall (by rw [v.callC]; simp),
    hf.loansFollowCalls hL v.lent hcall, hf.acyclic hA hp.1 hci hcall hcyc,
    hf.repliesHeld hRH v.caps hcall⟩, fun hTC q hq e he => ?_⟩
  rw [v.caps] at hq he
  exact hTC q hq e he

/-- `call` keeps the state well-formed, the functional invariants and every
transfer committed. -/
theorem call_keeps {s s' : State} (hw : s.WellFormed) (hh : HoldsFor own s)
    (h : State.StepIn own .call s s') :
    s'.WellFormed ∧ HoldsFor own s' ∧ (s.TransfersCommitted → s'.TransfersCommitted) := by
  obtain ⟨p, hd, w, d, x, sv, now, r, hp, hc⟩ := h
  have hm := ComposedLemmas.call_moves hc
  have hroot := (hm.projects hh.1).2
  obtain ⟨f, src, t, -, hlook, hg, hcyc, -, hout⟩ := IpcEntryLemmas.call_ok hc
  rcases hout with ⟨-, rfl⟩ | ⟨-, -, -, ⟨rv, hrv, -, hA⟩ | ⟨hrv, hB⟩⟩
  · exact ⟨hw, hh, id⟩
  · exact atOnce_all hw hh hp hg hcyc hrv hm.shape hroot hA
  · exact queued_all hw hh hp hg hcyc hrv hlook hm.shape hroot hB

/-- `call_keeps` over the owners of the thread slots. -/
theorem call_all {s s' : State} (hw : s.WellFormed) (hh : s.Holds) (h : State.Step .call s s') :
    s'.WellFormed ∧ s'.Holds ∧ (s.TransfersCommitted → s'.TransfersCommitted) :=
  holds_of_keeps h (call_keeps hw hh h)

end Krepi.Proofs.Ipc.CallLemmas
