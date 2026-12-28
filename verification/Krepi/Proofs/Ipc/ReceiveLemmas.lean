module

public import Krepi.SpecProperties.Ipc.Invariants
import Mathlib.Util.CountHeartbeats
public import Krepi.Proofs.Ipc.ReceiveFrameLemmas
import Krepi.Proofs.Ipc.IpcStateLemmas
import Krepi.Proofs.Ipc.IpcEntryLemmas
import Krepi.Proofs.Ipc.QueueLemmas
import Krepi.Proofs.Ipc.EndQueuedLemmas
import Krepi.Proofs.Ipc.CallFrameLemmas
import Krepi.Proofs.Ipc.ReceiveStepLemmas
import Krepi.Proofs.Ipc.StepFrameLemmas

/-!
# IPC: `receive` keeps the invariants

A receive that succeeds ends at once without a write, or takes the calls of
its queue in a loop (`takeCall_all`, by induction on its fuel): each refused
call ends as a queued call does (`endQueued_ready`), which shortens the queue
by one, so the loop delivers a call or blocks on an empty queue before its
fuel, the thread capacity, runs out. In each case the state stays
well-formed, the functional invariants hold over any processes of the threads
and every transfer stays committed (`receive_keeps`, and `receive_all` over the
owners).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Ipc.ReceiveLemmas

open Krepi.Spec.Ipc
open Krepi.Spec.Capabilities (Found)
open Krepi.Proofs.Ipc.IpcStateLemmas Krepi.Proofs.Ipc.HomesLemmas
open Krepi.Proofs.Ipc.QueueLemmas
open Krepi.Proofs.Ipc.ReceiveFrameLemmas
open Krepi.Proofs.Ipc.StepFrameLemmas (holds_of_keeps)

variable {own : Homes}

/-- The end of the first queued call of endpoint slot `i`, refused while a
receive takes calls, keeps what the receive needs and shortens the queue by
one. -/
theorem endQueued_ready {s : State} {p : Party} {i c : Nat} (hw : s.WellFormed)
    (hh : HoldsFor own s) (hR : Ready own s p i) (hfst : (s.endpointAt i).first = some c)
    (res : Option Results) :
    Ready own (s.endQueued c res none true) p i ∧
      ((s.endQueued c res none true).queue i).length + 1 = (s.queue i).length := by
  obtain ⟨-, -, hcall, -, -⟩ := CallFrameLemmas.party_facts hh hR.runs
  have hqi := queueOk_of_linked (hh.2.2.1.1 _ hR.lt)
  have hcq : c ∈ s.queue i := List.mem_of_mem_head? (by rw [← hqi.first]; exact hfst)
  obtain ⟨hqc, -, hwc⟩ := hqi.queued c hcq
  have hc : c < s.threadCapacity := lt_of_call hw (by rw [hqc]; simp)
  have hrc : p.thread.slot.toNat ≠ c := fun h => by rw [h, hqc] at hcall; cases hcall
  have hsi : (s.waitAt c).source.slot.toNat = i := by simpa [State.waitsOn] using hwc
  have hk := EndQueuedLemmas.endQueued_keepsFor hw hh hqc res none true
  obtain ⟨e1, -, e3, -, e5, e6, e7, e8⟩ := EndQueuedLemmas.endQueued_views hw hc res none true
  rw [hsi] at e5 e7
  generalize s.endQueued c res none true = e at *
  have htab : e.table = s.table := by simp [State.table, e1]
  have hue := EndQueuedLemmas.unlink_endpointAt (hw.2.1 ▸ hR.lt) c
  have hE : ∀ j, e.endpointAt j = (s.unlinkQueue i c).endpointAt j := fun j => by
    simp only [State.endpointAt, e5]
  have hq : QueueOk e i ((s.queue i).erase c) := EndQueuedLemmas.unlink_queueOk hqi hcq
    (by simp [State.threadCapacity, htab]) (by rw [hE, hue]; simp) (by rw [hE, hue]; simp)
    (fun x hx => by rw [e7, EndQueuedLemmas.unlink_waitAt hw i hc]; simp [hx])
    (fun x hx => by rw [e6]; simp [hx]) (by rw [e6]; simp)
  obtain ⟨hl, hd, hrun, ho⟩ := hR.runs
  refine ⟨⟨by unfold State.PartyRunsIn; exact ⟨by rw [liveThread_of_table htab]; exact hl,
      by rw [e3]; exact hd, by rw [e8 _ hrc]; exact hrun, ho⟩,
    by rw [hE, hue]; split <;> simp [hR.bound], by rw [e6]; simp [hrc, hR.serving],
    by rw [htab]; exact hR.lt⟩, ?_⟩
  rw [queue_eq_of_ok hk.1 hq, List.length_erase_of_mem hcq]
  have := List.length_pos_of_mem hcq
  omega

/-- The loop of a receive with fuel `n`, at least the length of the queue,
keeps the invariants. -/
theorem takeCall_all {p : Party} {f : Found} {d now : UInt64} {sl : UInt64 × UInt64}
    (hx : f.entry.process = p.process.slot ∧ f.entry.epoch = p.process.generation) (n : Nat) :
    ∀ {s s' : State} {ret : ReceiveReturn}, s.WellFormed → HoldsFor own s →
      Ready own s p f.object.slot.toNat → (s.queue f.object.slot.toNat).length ≤ n →
      s.takeCall p f d sl now n = .ok (s', ret) →
      s'.WellFormed ∧ HoldsFor own s' ∧ (s.TransfersCommitted → s'.TransfersCommitted) := by
  induction n with
  | zero =>
    intro s s' ret hw hh hR hn h
    rcases IpcEntryLemmas.takeCall_ok h with ⟨-, hb⟩ | ⟨m, c, hm, -⟩
    · refine ReceiveStepLemmas.blockReceive_all hw hh hR hx ?_ hb
      rw [(queueOk_of_linked (hh.2.2.1.1 _ hR.lt)).first,
        List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hn)]
      rfl
    · exact absurd hm (by omega)
  | succ n ih =>
    intro s s' ret hw hh hR hn h
    rcases IpcEntryLemmas.takeCall_ok h with ⟨h0, hb⟩ | ⟨m, c, hm, hfst, ⟨-, hd⟩ | ⟨e, -, ht⟩⟩
    · exact ReceiveStepLemmas.blockReceive_all hw hh hR hx (h0.resolve_left (by omega)) hb
    · exact ReceiveStepLemmas.deliverQueued_all hw hh hR hfst hd
    · obtain rfl : n = m := by omega
      have hqi := queueOk_of_linked (hh.2.2.1.1 _ hR.lt)
      have hqc := (hqi.queued c (List.mem_of_mem_head? (by rw [← hqi.first]; exact hfst))).1
      obtain ⟨hw1, hh1, ht1⟩ :=
        EndQueuedLemmas.endQueued_keepsFor hw hh hqc (some (.status (.refused e))) none true
      obtain ⟨hR1, hl1⟩ := endQueued_ready hw hh hR hfst (some (.status (.refused e)))
      obtain ⟨w2, h2, t2⟩ := ih hw1 hh1 hR1 (by omega) ht
      exact ⟨w2, h2, fun hT => t2 (ht1 hT)⟩

/-- `receive` keeps the state well-formed, the functional invariants and
every transfer committed. -/
theorem receive_keeps {s s' : State} (hw : s.WellFormed) (hh : HoldsFor own s)
    (h : State.StepIn own .receive s s') :
    s'.WellFormed ∧ HoldsFor own s' ∧ (s.TransfersCommitted → s'.TransfersCommitted) := by
  obtain ⟨p, hd, d, rs, ts, sv, now, r, hp, h⟩ := h
  obtain ⟨f, hf, ⟨-, rfl⟩ | ⟨-, -, -, ht⟩⟩ := IpcEntryLemmas.receive_ok h
  · exact ⟨hw, hh, id⟩
  obtain ⟨hl, hb, hsv⟩ := receiveChecks_ok hf
  obtain ⟨hi, hx⟩ := lookup_facts hl
  have hqi := queueOk_of_linked (hh.2.2.1.1 _ hi)
  refine takeCall_all hx _ hw hh ⟨hp, hb, hsv, hi⟩ ?_ ht
  simpa using List.Nodup.length_le_of_subset hqi.nodup fun c hc =>
    List.mem_range.2 (lt_of_call hw (by rw [(hqi.queued c hc).1]; simp))

/-- `receive_keeps` over the owners of the thread slots. -/
theorem receive_all {s s' : State} (hw : s.WellFormed) (hh : s.Holds)
    (h : State.Step .receive s s') :
    s'.WellFormed ∧ s'.Holds ∧ (s.TransfersCommitted → s'.TransfersCommitted) :=
  holds_of_keeps h (receive_keeps hw hh h)

end Krepi.Proofs.Ipc.ReceiveLemmas
