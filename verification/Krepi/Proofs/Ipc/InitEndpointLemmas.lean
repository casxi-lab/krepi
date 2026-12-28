module

public import Krepi.Proofs.Ipc.HomesLemmas
import Mathlib.Util.CountHeartbeats
public import Krepi.Proofs.Ipc.IpcStateLemmas
import Krepi.Proofs.BudgetLedger.StateLemmas

/-!
# IPC: `init_endpoint`

`init_endpoint` that succeeds writes the slot of the endpoint alone
(`initEndpoint_ok`). On a slot that no thread uses, which its premise
`State.EndpointUnused` gives, no call, receive or walk reads that slot, so
the entry keeps the state well-formed, every functional invariant over any
processes of the threads and every committed transfer (`initEndpoint_wellFormed`,
`initEndpoint_keepsFor`, `initEndpoint_transfersCommitted`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Ipc.InitEndpointLemmas

open Krepi.Spec.Ipc
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Proofs.Ipc.IpcStateLemmas Krepi.Proofs.Ipc.HomesLemmas

variable {own : Homes}

/-- `init_endpoint` that succeeds: the thread resolves, and the slot of the
endpoint holds the thread with an empty queue and no receiver. -/
theorem initEndpoint_ok {s s' : State} {ep t : ObjectRef} (h : s.initEndpoint ep t = .ok s') :
    (∃ i, s.resolveThread t = .ok i) ∧ s' = s.setEndpoint ep.slot.toNat ⟨t, none, none, none⟩ := by
  unfold State.initEndpoint at h
  obtain ⟨i, hi, h⟩ := Krepi.Proofs.BudgetLedger.exc_bind_ok.1 h
  exact ⟨⟨i, hi⟩, (Krepi.Proofs.BudgetLedger.exc_pure_ok.1 h).symm⟩

/-- The slot that `init_endpoint` writes is read by no live call. -/
theorem initEndpoint_serverOf {s : State} {i : Nat} (e : Endpoint) (hu : s.EndpointUnused i)
    {c : Nat} (hc : c < s.threadCapacity) (hl : (s.replyAt c).call ≠ .none) :
    (s.setEndpoint i e).serverOf c = s.serverOf c := by
  have hn : (s.waitAt c).source.slot.toNat ≠ i := fun he =>
    hl (hu c hc (by simp [State.waitsOn, he])).1
  simp only [State.serverOf, setEndpoint_waitAt, endpointAt_setEndpoint_ne _ _ hn]

theorem initEndpoint_wellFormed {s s' : State} (hw : s.WellFormed)
    (h : State.Step .initEndpoint s s') : s'.WellFormed := by
  obtain ⟨ep, t, -, h⟩ := h
  obtain ⟨-, rfl⟩ := initEndpoint_ok h
  refine ⟨hw.1, by simp [hw.2.1], hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
    fun e he => ?_, hw.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2⟩
  rcases List.mem_or_eq_of_mem_set he with he | rfl
  · exact hw.2.2.2.2.2.2.1 e he
  · rfl

theorem initEndpoint_keepsFor {s s' : State} (hw : s.WellFormed) (hh : HoldsFor own s)
    (h : State.Step .initEndpoint s s') : HoldsFor own s' := by
  obtain ⟨ep, t, hu, h⟩ := h
  obtain ⟨-, rfl⟩ := initEndpoint_ok h
  obtain ⟨hR, hO, ⟨hQ, hQ2⟩, ⟨hRW, hRW2⟩, hC, hWB, hS, hL, hA, hRH⟩ := hh
  generalize ep.slot.toNat = i at hu ⊢
  have hsrv := fun {c} hc hl => initEndpoint_serverOf ⟨t, none, none, none⟩ hu (c := c) hc hl
  refine ⟨hR, hO, ⟨fun j hj => ?_, hQ2⟩, ⟨fun j hj => ?_, fun r hr hk => ?_⟩, hC, hWB,
    fun c hc => ⟨?_, fun hd => ?_⟩, fun c hc => ?_, fun j hj => ?_, fun p hp e he => ?_⟩
  · by_cases hji : j = i ∧ i < s.endpoints.length
    · obtain ⟨rfl, hl⟩ := hji
      have he' := endpointAt_setEndpoint_self (⟨t, none, none, none⟩ : Endpoint) hl
      have hq : (s.setEndpoint j ⟨t, none, none, none⟩).queue j = [] := by
        simp only [State.queue, he', queueFrom_none]
      have hno : ∀ c < s.threadCapacity, (s.replyAt c).call = .queued → s.waitsOn c j = false :=
        fun c hc h1 => by
          cases h2 : s.waitsOn c j
          · rfl
          · rw [(hu c hc h2).1] at h1; cases h1
      simp only [State.queueLinked, hq, he', setEndpoint_replyAt, setEndpoint_threadCapacity,
        State.waitsOn, setEndpoint_waitAt]
      simp only [State.waitsOn] at hno
      simp only [List.nodup_nil, decide_true, List.head?_nil, beq_self_eq_true, List.getLast?_nil,
        Option.bind_none, Option.isNone_none, Bool.and_self, List.map_nil, List.zip_nil_left,
        List.all_nil, List.contains_nil, Bool.or_false, Bool.true_and, List.all_eq_true,
        List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
      intro c hc
      by_cases h1 : (s.replyAt c).call = .queued
      · exact Or.inr (by simpa using hno c hc h1)
      · exact Or.inl h1
    · have hj' : (s.setEndpoint i ⟨t, none, none, none⟩).endpointAt j = s.endpointAt j := by
        simp [endpointAt_setEndpoint, hji]
      have := hQ j hj
      simp only [State.queueLinked, State.queue, State.waitsOn, setEndpoint_waitAt,
        setEndpoint_replyAt, setEndpoint_threadCapacity, hj',
        queueFrom_congr (s := s) (s' := s.setEndpoint i ⟨t, none, none, none⟩) (fun _ => rfl)]
        at this ⊢
      exact this
  · by_cases hji : j = i ∧ i < s.endpoints.length
    · obtain ⟨rfl, hl⟩ := hji
      simp [receiverWaitsFor, endpointAt_setEndpoint_self _ hl]
    · have hj' : (s.setEndpoint i ⟨t, none, none, none⟩).endpointAt j = s.endpointAt j := by
        simp [endpointAt_setEndpoint, hji]
      have := hRW j hj
      simp only [receiverWaitsFor, State.waitsOn, setEndpoint_waitAt, setEndpoint_replyAt, hj']
        at this ⊢
      exact this
  · obtain ⟨h1, h2⟩ := hRW2 r hr hk
    have hn : (s.waitAt r).source.slot.toNat ≠ i := fun he =>
      (hu r hr (by simp [State.waitsOn, he])).2 hk
    exact ⟨h1, by simp only [setEndpoint_waitAt, endpointAt_setEndpoint_ne _ _ hn]; exact h2⟩
  · have := (hS c hc).1
    simp only [setEndpoint_replyAt]
    cases hv : (s.replyAt c).serving with
    | none => rfl
    | some d =>
      rw [hv] at this
      simp only [Option.all_some, Bool.and_eq_true, beq_iff_eq] at this ⊢
      have hd := serving_lt hw hv
      rw [hsrv hd (by rw [this.1]; simp)]
      exact this
  · simp only [setEndpoint_replyAt] at hd
    have hl : (s.replyAt c).call ≠ .none := by rw [hd]; simp
    rw [hsrv hc hl]
    exact (hS c hc).2 hd
  · have := hL c hc
    simp only [setEndpoint_replyAt, setEndpoint_ledger]
    cases hv : s.ledger.lentAt c with
    | none => rfl
    | some r =>
      rw [hv] at this
      simp only [Option.all_some, Bool.and_eq_true, beq_iff_eq] at this ⊢
      rw [hsrv hc (by rw [this.1]; simp)]
      exact this
  · have hst : ∀ u, (s.setEndpoint i ⟨t, none, none, none⟩).walkStep u = s.walkStep u := fun u => by
      unfold State.walkStep
      rw [setEndpoint_liveThread]
      by_cases hlv : s.liveThread u = true
      · simp only [hlv, ↓reduceIte]
        have hu' := lt_of_liveThread hlv
        unfold State.edge? State.callEndpoint?
        simp only [setEndpoint_replyAt, setEndpoint_waitAt]
        by_cases hn : (s.replyAt u.slot.toNat).call = .none
        · simp [hn]
        · have hne : (s.waitAt u.slot.toNat).source.slot.toNat ≠ i := fun he =>
            hn (hu _ hu' (by simp [State.waitsOn, he])).1
          simp [hn, endpointAt_setEndpoint_ne s (⟨t, none, none, none⟩ : Endpoint) hne]
      · simp [hlv]
    rw [setEndpoint_threadCapacity, walkEnds_congr hst]
    exact hA j hj
  · have heq : (s.setEndpoint i ⟨t, none, none, none⟩).replyHeldIn own p e =
        s.replyHeldIn own p e := by
      simp only [State.replyHeldIn, setEndpoint_replyAt, setEndpoint_threadRef]
      by_cases hd : (s.replyAt e.object.slot.toNat).call = .delivered
      · rw [hsrv (lt_of_call hw (by rw [hd]; simp)) (by rw [hd]; simp)]
        rfl
      · rw [show ((s.replyAt e.object.slot.toNat).call == .delivered) = false by simpa using hd]
        simp only [Bool.false_and]
        rfl
    rw [heq]
    exact hRH p hp e he

/-- `initEndpoint_keepsFor` over the owners of the thread slots. -/
theorem initEndpoint_holds {s s' : State} (hw : s.WellFormed) (hh : s.Holds)
    (h : State.Step .initEndpoint s s') : s'.Holds := by
  refine holds_of_for ?_ (initEndpoint_keepsFor hw hh h)
  obtain ⟨_, _, -, h⟩ := h
  rw [(initEndpoint_ok h).2, setEndpoint_ownerOf]

theorem initEndpoint_transfersCommitted {s s' : State} (ht : s.TransfersCommitted)
    (h : State.Step .initEndpoint s s') : s'.TransfersCommitted := by
  obtain ⟨ep, t, -, h⟩ := h
  obtain ⟨-, rfl⟩ := initEndpoint_ok h
  exact ht

end Krepi.Proofs.Ipc.InitEndpointLemmas
