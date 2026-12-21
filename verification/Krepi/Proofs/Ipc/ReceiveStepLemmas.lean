module

public import Krepi.SpecProperties.Ipc.Invariants
import Mathlib.Util.CountHeartbeats
public import Krepi.Proofs.Ipc.ReceiveFrameLemmas
import Krepi.Proofs.Ipc.IpcStateLemmas
import Krepi.Proofs.Ipc.IpcLedgerLemmas
import Krepi.Proofs.Ipc.IpcDeliverLemmas
import Krepi.Proofs.Ipc.IpcEntryLemmas
import Krepi.Proofs.Ipc.QueueLemmas
import Krepi.Proofs.Ipc.EndQueuedLemmas
import Krepi.Proofs.Ipc.CallFrameLemmas
import Krepi.Proofs.Ipc.CallAtOnceLemmas
import Krepi.Proofs.Ipc.ComposedLemmas

/-!
# IPC: the two ends of the loop of a receive

The block of a receive on an empty queue (`Blocked`, from `blocked_ok`;
`blockReceive_all`) and the delivery of the first queued call to the
receive (`Delivered`, from `delivered_ok`; `deliverQueued_all`): each keeps
the state well-formed, the functional invariants and every transfer
committed.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Ipc.ReceiveStepLemmas

open Krepi.Spec.Ipc
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.Capabilities (EntryRef Found)
open Krepi.Proofs.Ipc.IpcStateLemmas
open Krepi.Proofs.Ipc.IpcDeliverLemmas
open Krepi.Proofs.Ipc.QueueLemmas
open Krepi.Proofs.Ipc.ReceiveFrameLemmas
open Krepi.Proofs.Ipc.EndQueuedLemmas (waitAt_modifyWait replyAt_modifyReply)

/-! ## The block -/

/-- The state `s'` after the receive of thread slot `r` on endpoint slot `i`
blocks, with the endpoint `o` and the entry `x`. -/
structure Blocked (s s' : State) (r i : Nat) (o : ObjectRef) (x : EntryRef) : Prop where
  other : ∀ y, y ≠ r → s'.replyAt y = s.replyAt y ∧ s'.waitAt y = s.waitAt y ∧
    (s'.threadAt y).run = (s.threadAt y).run
  reply : (s'.replyAt r).serving = (s.replyAt r).serving ∧ (s'.replyAt r).call = (s.replyAt r).call ∧
    (s'.replyAt r).generation = (s.replyAt r).generation ∧ (s'.replyAt r).slots.isSome = true
  wait : (s'.waitAt r).kind = .receive ∧ (s'.waitAt r).source = o ∧ (s'.waitAt r).entries = [x] ∧
    (s'.waitAt r).prev = none ∧ (s'.waitAt r).next = none
  run : (s'.threadAt r).run = .blocked
  endpoint : ∀ j, s'.endpointAt j =
    if j = i then { s.endpointAt i with receiver := some r } else s.endpointAt j
  tlen : s'.threads.length = s.threads.length
  elen : s'.endpoints.length = s.endpoints.length
  caps : s'.caps = s.caps
  lent : ∀ y, s'.ledger.lentAt y = s.ledger.lentAt y
  dispatch : s'.dispatch = s.dispatch ∨ s'.dispatch = none

/-- The block of a receive that succeeds gives `Blocked`. -/
theorem blocked_ok {s s' : State} {p : Party} {f : Found} {d now : UInt64}
    {sl : UInt64 × UInt64} {ret : ReceiveReturn} (h : s.blockReceive p f d sl now = .ok (s', ret))
    (hr : p.thread.slot.toNat < s.threads.length) (hi : f.object.slot.toNat < s.endpoints.length) :
    Blocked s s' p.thread.slot.toNat f.object.slot.toNat f.object f.entry := by
  obtain ⟨bR, bW, bRun, bT, bE, bC, bL, bD⟩ :=
    CallFrameLemmas.block_view (IpcEntryLemmas.blockReceive_ok h).1
  generalize p.thread.slot.toNat = r at *
  generalize f.object.slot.toNat = i at *
  have eR : ∀ y, s'.replyAt y = if y = r then { s.replyAt r with slots := some sl }
      else s.replyAt y := fun y => by
    rw [bR]
    simp only [State.begin, modifyWait_replyAt, replyAt_modifyReply, State.modifyEndpoint,
      setEndpoint_replyAt, setEndpoint_threads, hr, and_true]
  have eW : ∀ y, y ≠ r → s'.waitAt y = s.waitAt y := fun y hy => by
    rw [bW]
    simp [State.begin, waitAt_modifyWait, State.modifyEndpoint, hy]
  have eRun : ∀ y, (s'.threadAt y).run = if y = r then .blocked else (s.threadAt y).run :=
    fun y => by
      rw [bRun]
      simp [State.begin, State.modifyEndpoint, hr]
  refine ⟨fun y hy => ⟨by rw [eR]; simp [hy], eW y hy, by rw [eRun]; simp [hy]⟩,
    by rw [eR]; simp, ?_, by rw [eRun]; simp, fun j => ?_, by rw [bT]; simp [State.begin,
      State.modifyEndpoint], by rw [bE]; simp [State.begin, State.modifyWait, State.modifyReply,
      State.modifyEndpoint], by rw [bC]; simp [State.begin, State.modifyWait, State.modifyReply,
      State.modifyEndpoint], bL, ?_⟩
  · rw [bW]
    simp [State.begin, waitAt_modifyWait, State.modifyEndpoint, hr]
  · have : s'.endpointAt j = (s.setEndpoint i { s.endpointAt i with receiver := some r }).endpointAt j := by
      simp only [State.endpointAt, bE]; rfl
    rw [this, endpointAt_setEndpoint]
    simp [hi]
  · rcases bD with h | h
    · left; rw [h]; simp [State.begin, State.modifyWait, State.modifyReply, State.modifyEndpoint]
    · exact Or.inr h

/-- The block of a receive on an empty queue keeps the invariants. -/
theorem blockReceive_all {s s' : State} {p : Party} {f : Found} {d now : UInt64}
    {sl : UInt64 × UInt64} {ret : ReceiveReturn} (hw : s.WellFormed) (hh : s.Holds)
    (hR : Ready s p f.object.slot.toNat)
    (hx : f.entry.process = p.process.slot ∧ f.entry.epoch = p.process.generation)
    (hfst : (s.endpointAt f.object.slot.toNat).first = none)
    (h : s.blockReceive p f d sl now = .ok (s', ret)) :
    s'.WellFormed ∧ s'.Holds ∧ (s.TransfersCommitted → s'.TransfersCommitted) := by
  have hm := ComposedLemmas.blockReceive_moves h
  obtain ⟨hr, -, hcall, -, hkr⟩ := CallFrameLemmas.party_facts hh hR.runs
  have hown := hR.runs.2.2.2
  have hsv := hR.serving
  have hlt := hR.lt
  have hbr : (s.endpointAt f.object.slot.toNat).bound.slot.toNat = p.thread.slot.toNat := by
    rw [hR.bound]
  have v := blocked_ok h (hw.2.2.1 ▸ hr) (hw.2.1 ▸ hR.lt)
  generalize p.thread.slot.toNat = r at *
  generalize hio : f.object.slot.toNat = i at *
  have htab : s'.table = s.table := by simp [State.table, v.caps]
  have hcap : s'.threadCapacity = s.threadCapacity := by simp [State.threadCapacity, htab]
  have hcape : s'.table.capacity .endpoint = s.table.capacity .endpoint := by rw [htab]
  have hbd : ∀ j, (s'.endpointAt j).bound = (s.endpointAt j).bound := fun j => by
    rw [v.endpoint]; split <;> simp_all
  have hc' : ∀ y, (s'.replyAt y).call = (s.replyAt y).call := fun y => by
    by_cases hy : y = r
    · subst hy; exact v.reply.2.1
    · rw [(v.other y hy).1]
  have hw' : s'.WellFormed := by
    obtain ⟨g1, g2, g3⟩ := hm.shape
    refine EndQueuedLemmas.wf_of hw v.caps v.elen v.tlen ⟨g3, by rw [g1], g2⟩ ?_ (fun j => ?_)
      (fun y => ?_)
    · rcases v.dispatch with h | h <;> rw [h]
      · exact hw.2.2.2.2.2.2.2.2
      · rfl
    · rw [v.endpoint]
      split
      · have := shaped_endpointAt hw i
        simp only [Endpoint.shaped, Bool.and_eq_true] at this ⊢
        exact ⟨this.1, by simpa using hr⟩
      · exact shaped_endpointAt hw j
    · have := EndQueuedLemmas.shaped_reads hw y
      by_cases hy : y = r
      · subst hy
        rw [v.reply.2.2.1, v.reply.1, v.wait.2.2.2.1, v.wait.2.2.2.2]
        exact ⟨this.1, this.2.1, rfl, rfl⟩
      · rw [(v.other y hy).1, (v.other y hy).2.1]; exact this
  obtain ⟨hR0, hO, hQ, hRW, hC, hWB, hS, hL, hA, hRH⟩ := hh
  have hrr : ∀ y, (s'.replyAt y).serving = (s.replyAt y).serving ∧
      (s'.replyAt y).call = (s.replyAt y).call ∧
      (s'.replyAt y).generation = (s.replyAt y).generation := fun y => by
    by_cases hy : y = r
    · subst hy; exact ⟨v.reply.1, v.reply.2.1, v.reply.2.2.1⟩
    · rw [(v.other y hy).1]; exact ⟨rfl, rfl, rfl⟩
  have hsrv : ∀ y, (s.replyAt y).call = .delivered → s'.serverOf y = s.serverOf y := fun y hd => by
    have hy : y ≠ r := fun h => by rw [h, hcall] at hd; cases hd
    simp only [State.serverOf, (v.other y hy).2.1, hbd]
  obtain ⟨hS', hL', hRH'⟩ := served_keep v.caps hrr hsrv v.lent hS hL hRH
  obtain ⟨hC', hWB'⟩ := waits_keep hcap hC hWB (a := r)
    (fun y hy => ⟨hc' y, by rw [(v.other y hy).1], by rw [(v.other y hy).2.1],
      (v.other y hy).2.2⟩) ⟨by rw [hc', hcall, v.wait.1]; simp, fun h => absurd (hc' r ▸ hcall) h,
      v.run⟩
  refine ⟨hw', ⟨(hm.projects hR0).2, (EndQueuedLemmas.caps_keep v.caps hO).1,
    queues_of hw' hQ hcap hcape (fun j => ?_) (fun y hy => ⟨(v.other y hy).2.1, hc' y⟩)
      (by rw [hc', hcall]; simp) (by rw [hcall]; simp), ⟨fun j hj => ?_, fun y hy hk => ?_⟩,
    hC', hWB', hS', hL', edges_keep (by rw [htab]; exact threadsKept_refl _) hbd
      (fun y => ⟨by rw [hc'], fun hn => ?_⟩) hA, hRH'⟩, (EndQueuedLemmas.caps_keep v.caps hO).2⟩
  · rw [v.endpoint]; split
    · rename_i hj; subst hj; exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  · rw [hcape] at hj
    by_cases hji : j = i
    · subst hji
      simp [State.receiverWaits, State.waitsOn, v.endpoint, v.wait.1, v.wait.2.1, v.wait.2.2.1,
        v.reply.1, v.reply.2.2.2, hsv, hfst, hbr, hio, ownerOf_of_table htab, hown, hx]
    · have hE : s'.endpointAt j = s.endpointAt j := by rw [v.endpoint]; simp [hji]
      have := hRW.1 j hj
      simp only [State.receiverWaits, hE] at this ⊢
      cases hrv : (s.endpointAt j).receiver with
      | none => rfl
      | some rv =>
        rw [hrv] at this
        simp only [Option.all_some, Bool.and_eq_true, beq_iff_eq, State.waitsOn] at this ⊢
        have hrr : rv ≠ r := fun h => by rw [h] at this; exact hkr this.1.1.1.1.1.2
        obtain ⟨e1, e2, -⟩ := v.other rv hrr
        rw [e1, e2, ownerOf_of_table htab]; exact this
  · rw [hcap] at hy
    by_cases hyr : y = r
    · subst hyr
      rw [v.wait.2.1, hio, hcape, v.endpoint]
      exact ⟨hlt, by simp⟩
    · obtain ⟨-, e2, -⟩ := v.other y hyr
      rw [e2] at hk ⊢
      obtain ⟨h1, h2⟩ := hRW.2 y hy hk
      refine ⟨hcape ▸ h1, ?_⟩
      rw [v.endpoint]
      split
      · rename_i hj
        rw [hj] at h2
        exact absurd ((CallAtOnceLemmas.receiver_facts hw ⟨hR0, hO, hQ, hRW, hC, hWB, hS, hL, hA,
          hRH⟩ h2).2.2.1.trans hbr) hyr
      · exact h2
  · have hy : y ≠ r := fun h => by rw [h] at hn; exact hn hcall
    rw [(v.other y hy).2.1]

/-! ## The delivery of a queued call -/

/-- The state `s'` after the delivery of the first queued call of thread slot
`c` on endpoint slot `i` to the receive of thread slot `r`. -/
structure Delivered (s s' : State) (c r i : Nat) : Prop where
  replyC : s'.replyAt c =
    { s.replyAt c with call := .delivered, badge := 0, words := ⟨0, 0⟩, transfer := none }
  replyR : s'.replyAt r = { s.replyAt r with serving := some c, slots := none }
  reply : ∀ y, y ≠ c → y ≠ r → s'.replyAt y = s.replyAt y
  waitC : (s'.waitAt c).kind = (s.waitAt c).kind ∧ (s'.waitAt c).source = (s.waitAt c).source ∧
    (s'.waitAt c).prev = none ∧ (s'.waitAt c).next = none
  wait : ∀ y, y ≠ c → s'.waitAt y = (s.unlinkQueue i c).waitAt y
  run : ∀ y, (s'.threadAt y).run = (s.threadAt y).run
  endpoint : ∀ j, s'.endpointAt j = (s.unlinkQueue i c).endpointAt j
  tlen : s'.threads.length = s.threads.length
  elen : s'.endpoints.length = s.endpoints.length
  dispatch : ∀ d', s'.dispatch = some d' → ∃ d, s.dispatch = some d ∧ d'.thread = d.thread

/-- The delivery of a queued call that succeeds gives `Delivered`, with the
thread pool kept, the new loan and the capability side of the delivery. -/
theorem delivered_ok {s s' : State} {p : Party} {f : Found} {c : Nat} {sl : UInt64 × UInt64}
    {now : UInt64} {ret : ReceiveReturn} (hw : s.WellFormed)
    (h : s.deliverQueued p f c sl now = .ok (s', ret)) (hc : c < s.threadCapacity)
    (hr : p.thread.slot.toNat < s.threadCapacity) (hrc : p.thread.slot.toNat ≠ c) :
    Delivered s s' c p.thread.slot.toNat f.object.slot.toNat ∧ ThreadsKept s.table s'.table ∧
      (∀ y, s'.ledger.lentAt y = if y = c then some p.thread.slot.toNat else s.ledger.lentAt y) ∧
      ∃ procOf rh th ks, deliverCaps s.caps procOf p.process (s.threadRef c) sl
        (s.replyAt c).generation (s.replyAt c).transfer = .ok (s'.caps, rh, th, ks) := by
  obtain ⟨s1, res, h1, h2, -⟩ := IpcEntryLemmas.deliverQueued_ok h
  generalize p.thread.slot.toNat = r at *
  generalize f.object.slot.toNat = i at *
  obtain ⟨u1, u2, u3, u4, u5, u6⟩ := EndQueuedLemmas.unlink_frame s i c
  have htab : (s.unlinkQueue i c).table = s.table := by simp [State.table, u1]
  have hcap : (s.unlinkQueue i c).threadCapacity = s.threadCapacity := by
    simp [State.threadCapacity, htab]
  have hct : c < (s.unlinkQueue i c).threads.length := by rw [u4, hw.2.2.1]; exact hc
  have hrt : r < (s.unlinkQueue i c).threads.length := by rw [u4, hw.2.2.1]; exact hr
  have hT := deliver_threadAt h1 hct hrt hrc
  obtain ⟨hE1, hD1, hL1, hK1⟩ := deliver_frame h1
  obtain ⟨q1, q2, q3, q4, -, q6, -, -⟩ := IpcLedgerLemmas.requeue_frame h2
  have hl1 := deliver_lentAt h1 (hcap ▸ hc) (hcap ▸ hr) (by rw [threadRef_of_table htab])
    (by rw [u2, hcap]; exact hw.2.2.2.2.2.1)
  obtain ⟨caps', rh, th, ks, l, hDC, -, hs1, -⟩ := IpcEntryLemmas.deliver_ok h1
  have hR0 : ∀ y, ((s.unlinkQueue i c).threadAt y).reply = (s.threadAt y).reply := fun y => (u6 y).1
  have eT : ∀ y, s'.threadAt y = (s1.deliverWait c).threadAt y := fun y => by
    simp only [State.threadAt, q3]
  have hcaps : s'.caps = caps' := by rw [q1, hs1]; rfl
  have hc1 : c < s1.threads.length := by rw [hL1]; exact hct
  refine ⟨⟨?_, ?_, fun y hy hyr => ?_, ?_, fun y hy => ?_, fun y => ?_, fun j => ?_, ?_, ?_, ?_⟩,
    ?_, fun y => ?_, State.processOf (s.unlinkQueue i c), rh, th, ks, ?_⟩
  · rw [State.replyAt, eT, State.deliverWait, State.modifyWait, threadAt_modifyThread]
    simp [hT, State.replyAt, hR0, hc1]
  · rw [State.replyAt, eT, State.deliverWait, State.modifyWait, threadAt_modifyThread]
    simp [hT, State.replyAt, hR0, hrc, hc1]
  · rw [State.replyAt, eT, State.deliverWait, State.modifyWait, threadAt_modifyThread]
    simp [hT, State.replyAt, hR0, hy, hyr, hc1]
  · rw [State.waitAt, eT, State.deliverWait, State.modifyWait, threadAt_modifyThread]
    have hu := EndQueuedLemmas.unlink_waitAt hw i hc c
    simp only [State.waitAt] at hu
    simp [hT, hc1, hu, State.waitAt]
  · rw [State.waitAt, eT, State.deliverWait, State.modifyWait, threadAt_modifyThread]
    by_cases hyr : y = r <;> simp [hT, hy, hyr, hrc, State.waitAt]
  · rw [eT, State.deliverWait, State.modifyWait, threadAt_modifyThread]
    by_cases hyc : y = c
    · rw [hyc]; simp [hT, hc1, (u6 c).2]
    · by_cases hyr : y = r
      · rw [hyr]; simp [hT, hrc, (u6 r).2]
      · simp [hT, hyc, hyr, (u6 y).2]
  · simp only [State.endpointAt, q2, State.deliverWait, State.modifyWait, modifyThread_endpoints,
      hE1]
  · rw [q3]; simp [State.deliverWait, State.modifyWait, hL1, u4]
  · rw [q2]; simp [State.deliverWait, State.modifyWait, hE1, u5]
  · intro d' hd'
    have h0 : (s1.deliverWait c).dispatch = s.dispatch := by
      simp [State.deliverWait, State.modifyWait, hD1, u3]
    rcases q4 with h | ⟨d, o, h, h'⟩
    · exact ⟨d', by rw [← h0, ← h, hd'], rfl⟩
    · rw [hd'] at h'
      exact ⟨d, by rw [← h0, h], by rw [Option.some.inj h']⟩
  · have : s'.table = s1.table := by
      simp [State.table, q1, State.deliverWait, State.modifyWait]
    rw [this, ← htab]; exact hK1
  · rw [← u2, ← hl1 y]
    simp only [Krepi.Spec.BudgetLedger.Composed.lentAt, q6, State.deliverWait, State.modifyWait,
      modifyThread_ledger]
  · rw [hcaps]
    have hg : ((s.unlinkQueue i c).replyAt c).generation = (s.replyAt c).generation := by
      simp only [State.replyAt, hR0]
    rw [← hg, ← u1]; exact hDC

/-- The delivery of the first queued call to a receive keeps the invariants. -/
theorem deliverQueued_all {s s' : State} {p : Party} {f : Found} {c : Nat} {sl : UInt64 × UInt64}
    {now : UInt64} {ret : ReceiveReturn} (hw : s.WellFormed) (hh : s.Holds)
    (hR : Ready s p f.object.slot.toNat) (hfst : (s.endpointAt f.object.slot.toNat).first = some c)
    (h : s.deliverQueued p f c sl now = .ok (s', ret)) :
    s'.WellFormed ∧ s'.Holds ∧ (s.TransfersCommitted → s'.TransfersCommitted) := by
  have hm := ComposedLemmas.deliverQueued_moves h
  obtain ⟨hr, -, hcall, -, hkr⟩ := CallFrameLemmas.party_facts hh hR.runs
  have hqi := queueOk_of_linked (hh.2.2.1.1 _ hR.lt)
  have hcq : c ∈ s.queue f.object.slot.toNat :=
    List.mem_of_mem_head? (by rw [← hqi.first]; exact hfst)
  obtain ⟨hqc, hkC, hwc⟩ := hqi.queued c hcq
  have hc : c < s.threadCapacity := lt_of_call hw (by rw [hqc]; simp)
  have hrc : p.thread.slot.toNat ≠ c := fun h => by rw [h, hqc] at hcall; cases hcall
  obtain ⟨v, hK, hlent, procOf, rh, th, ks, hDC⟩ := delivered_ok hw h hc hr hrc
  have hbr : (s.endpointAt f.object.slot.toNat).bound.slot.toNat = p.thread.slot.toNat := by
    rw [hR.bound]
  have hown := hR.runs.2.2.2
  have hsv := hR.serving
  have hil : f.object.slot.toNat < s.endpoints.length := hw.2.1 ▸ hR.lt
  have hsi : (s.waitAt c).source.slot.toNat = f.object.slot.toNat := by
    simpa [State.waitsOn] using hwc
  have hek := EndQueuedLemmas.endQueued_keeps hw hh hqc none none false
  obtain ⟨e1, -, -, -, e5, e6, e7, -⟩ := EndQueuedLemmas.endQueued_views hw hc none none false
  generalize p.thread.slot.toNat = r at *
  generalize f.object.slot.toNat = i at *
  rw [hsi] at e5 e7
  generalize s.endQueued c none none false = e at *
  obtain ⟨hcap, href, hown', -, hcape, hslots⟩ := reads_of_threadsKept hK
  have htabe : e.table = s.table := by simp [State.table, e1]
  have hce : e.threadCapacity = s.threadCapacity := by simp [State.threadCapacity, htabe]
  have hcap' : s'.threadCapacity = e.threadCapacity := hcap.trans hce.symm
  have hu := EndQueuedLemmas.unlink_waitAt hw i hc
  have hue := EndQueuedLemmas.unlink_endpointAt hil c
  have hWs : ∀ y, y ≠ c → (s'.waitAt y).kind = (s.waitAt y).kind ∧
      (s'.waitAt y).source = (s.waitAt y).source := fun y hy => by rw [v.wait y hy, hu]; simp [hy]
  have hWe : ∀ y, y ≠ c → s'.waitAt y = e.waitAt y := fun y hy => by rw [v.wait y hy, e7]; simp [hy]
  have hE : ∀ j, s'.endpointAt j = e.endpointAt j := fun j => by
    rw [v.endpoint]; simp only [State.endpointAt, e5]
  have hsrc : ∀ y, (s'.waitAt y).source = (s.waitAt y).source := fun y => by
    by_cases hy : y = c
    · subst hy; exact v.waitC.2.1
    · exact (hWs y hy).2
  have hbd : ∀ j, (s'.endpointAt j).bound = (s.endpointAt j).bound := fun j => by
    rw [v.endpoint, hue]; split
    · rename_i hj; rw [hj]
    · rfl
  have hsrv := EndQueuedLemmas.serverOf_eq hsrc hbd
  have hsc : s'.serverOf c = r := by rw [hsrv]; simp only [State.serverOf, hsi, hbr]
  have hRy : ∀ y, y ≠ c → (s'.replyAt y).call = (s.replyAt y).call ∧
      (s'.replyAt y).generation = (s.replyAt y).generation := fun y hy => by
    by_cases hyr : y = r
    · subst hyr; rw [v.replyR]; exact ⟨rfl, rfl⟩
    · rw [v.reply y hy hyr]; exact ⟨rfl, rfl⟩
  have hgen : ∀ y, (s'.replyAt y).generation = (s.replyAt y).generation := fun y => by
    by_cases hy : y = c
    · subst hy; rw [v.replyC]
    · exact (hRy y hy).2
  have hd : (s'.replyAt c).call = .delivered := by rw [v.replyC]
  have hnd : (s.replyAt c).call ≠ .delivered := by rw [hqc]; simp
  have hold : ∀ y, y ≠ c → (s.replyAt y).call = .delivered →
      (s'.replyAt y).call = .delivered ∧ s'.serverOf y = s.serverOf y := fun y hy hdy =>
    ⟨by rw [(hRy y hy).1]; exact hdy, by rw [hsrv]⟩
  have hw' : s'.WellFormed := by
    obtain ⟨h1, h2, h3, h4, h5, h6, -, -, h9⟩ := id hw
    obtain ⟨g1, g2, g3⟩ := hm.shape
    refine ⟨hslots ▸ h1, by rw [v.elen, hcape, h2], by rw [v.tlen, hcap, h3],
      by rw [g3, hcap, h4], by rw [g1, hcap, h5], by rw [g2, hcap, h6],
      CallFrameLemmas.endpoints_shaped fun j _ => ?_, CallFrameLemmas.threads_shaped fun y _ => ?_,
      ?_⟩
    · rw [hE, hcap']; exact shaped_endpointAt hek.1 j
    · rw [CallFrameLemmas.shaped_iff, hcap]
      change 1 ≤ (s'.replyAt y).generation.toNat ∧ (s'.replyAt y).serving.all _ = true ∧
        (s'.waitAt y).prev.all _ = true ∧ (s'.waitAt y).next.all _ = true
      have ht := EndQueuedLemmas.shaped_reads hw y
      have hte := EndQueuedLemmas.shaped_reads hek.1 y
      rw [hce] at hte
      by_cases hy : y = c
      · subst hy; rw [v.replyC, v.waitC.2.2.1, v.waitC.2.2.2]; exact ⟨ht.1, ht.2.1, rfl, rfl⟩
      · rw [hWe y hy, hgen]
        refine ⟨ht.1, ?_, hte.2.2.1, hte.2.2.2⟩
        by_cases hyr : y = r
        · subst hyr; rw [v.replyR]; simpa using hc
        · rw [v.reply y hy hyr]; exact ht.2.1
    · rw [hcap]
      cases hd' : s'.dispatch with
      | none => rfl
      | some d' =>
        obtain ⟨d, hd0, hdt⟩ := v.dispatch d' hd'
        have := h9; rw [hd0] at this
        simpa [hdt] using this
  obtain ⟨hR0, hO, hQ, hRW, hC, hWB, hS, hL, hA, hRH⟩ := hh
  obtain ⟨-, -, hQe, hRWe, -⟩ := hek.2.1
  obtain ⟨hC', hWB'⟩ := waits_keep hcap hC hWB (a := c)
    (fun y hy => ⟨(hRy y hy).1, (hRy y hy).2, (hWs y hy).1, v.run y⟩)
    ⟨by rw [hd, v.waitC.1, hkC]; simp, fun _ => by rw [hgen]; exact (hC c hc).2 (by rw [hqc]; simp),
      by rw [v.run]; exact hWB c hc (Or.inl hkC)⟩
  refine ⟨hw', ⟨(hm.projects hR0).2, fun a ha b hb => by rw [hown']; exact hO a (hcap ▸ ha) b (hcap ▸ hb),
    queues_of hw' hQe hcap' (by rw [hcape, htabe]) (fun j => by rw [hE]; exact ⟨rfl, rfl⟩)
      (fun y hy => ⟨hWe y hy, by rw [(hRy y hy).1, e6]; simp [hy]⟩) (by rw [hd]; simp)
      (by rw [e6]; simp),
    receivers_of hRWe hcap' (by rw [hcape, htabe]) (by rw [hown', ownerOf_of_table htabe]) hE
      (fun y hk => ?_), hC', hWB',
    deliver_servingMatches hS hcap (by rw [v.replyR]) (fun y hy => ?_) hsv hnd hd hsc
      (fun y hy => ⟨by rw [(hRy y hy).1], fun _ => by rw [hsrv]⟩),
    deliver_loansFollowCalls hL hcap hlent hd hsc hold,
    edges_keep hK hbd (fun y => ⟨?_, fun _ => hsrc y⟩) hA,
    deliver_repliesHeld hDC hw hRH rfl href hown' hgen hold hc rfl rfl hnd hd
      ⟨p.process, by rw [hsc, hown']; exact hown, rfl, rfl⟩⟩,
    fun hT => deliver_transfersCommitted hDC hw hRH hT rfl⟩
  · have hyc : y ≠ c := fun hyc => by
      rw [hyc] at hk
      rcases hk with hk | hk
      · rw [e7] at hk; simp at hk
      · rw [v.waitC.1, hkC] at hk; cases hk
    have hyr : y ≠ r := fun hyr => by
      rw [hyr] at hk hyc
      rcases hk with hk | hk
      · rw [← hWe r hyc, (hWs r hyc).1] at hk; exact hkr hk
      · rw [(hWs r hyc).1] at hk; exact hkr hk
    exact ⟨hWe y hyc, by rw [v.reply y hyc hyr, e6]; simp [hyc]⟩
  · by_cases hyc : y = c
    · subst hyc; rw [v.replyC]
    · rw [v.reply y hyc hy]
  · by_cases hy : y = c
    · subst hy; rw [hd, hqc]; simp
    · rw [(hRy y hy).1]

end Krepi.Proofs.Ipc.ReceiveStepLemmas
