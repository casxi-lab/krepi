module

public import Krepi.SpecProperties.Ipc.Invariants
import Mathlib.Util.CountHeartbeats
public import Krepi.Proofs.Ipc.EndQueuedLemmas

/-!
# IPC: the end of a receive

The end of the receive of a thread clears the receiver of its endpoint and
its slots and completes its wait; on a well-formed state where the
invariants hold it keeps them (`endReceive_keeps`), for `settle` and
`drain_step`.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Ipc.EndReceiveLemmas

open Krepi.Spec.Ipc
open Krepi.Proofs.Ipc.IpcStateLemmas Krepi.Proofs.Ipc.HomesLemmas
open Krepi.Proofs.Ipc.QueueLemmas
open Krepi.Proofs.Ipc.EndQueuedLemmas

variable {own : Homes}

/-- The end of a receive: the receiver cleared, the slots cleared, then
`wakeTail`. -/
theorem endReceive_eq (s : State) (r : Nat) res p wake :
    s.endReceive r res p wake = wakeTail ((s.modifyEndpoint (s.waitAt r).source.slot.toNat
      fun e => if e.receiver == some r then { e with receiver := none } else e).modifyReply r
        fun x => { x with slots := none }) r res p wake := rfl

/-- The end of the receive of any thread slot `r` that waits in one, with
any results, pause and wake, keeps the well-formed state, the invariants and
every committed transfer. -/
theorem endReceive_keeps {s : State} {r : Nat} (hw : s.WellFormed) (hh : HoldsFor own s)
    (hk : (s.waitAt r).kind = .receive) res p wake :
    (s.endReceive r res p wake).WellFormed ∧ HoldsFor own (s.endReceive r res p wake) ∧
      (s.TransfersCommitted → (s.endReceive r res p wake).TransfersCommitted) := by
  obtain ⟨hR, hO, ⟨hQ, hQ2⟩, ⟨hRW, hRW2⟩, hC, hWB, hS, hL, hA, hRH⟩ := hh
  have hr : r < s.threadCapacity := lt_of_kind hw (by rw [hk]; simp)
  have hl : r < s.threads.length := hw.2.2.1 ▸ hr
  obtain ⟨hj0, hrv⟩ := hRW2 r hr hk
  have hj0l : (s.waitAt r).source.slot.toNat < s.endpoints.length := hw.2.1 ▸ hj0
  have hcr : (s.replyAt r).call = .none := by
    cases h : (s.replyAt r).call with
    | none => rfl
    | _ => have := (hC r hr).1.1 (by rw [h]; simp); rw [hk] at this; cases this
  rw [endReceive_eq]
  generalize hjr : (s.waitAt r).source.slot.toNat = j0 at hj0 hrv hj0l ⊢
  have hE0 : ∀ j, ((s.modifyEndpoint j0 fun e =>
      if e.receiver == some r then { e with receiver := none } else e).modifyReply r
        fun x => { x with slots := none }).endpointAt j =
      if j = j0 then { s.endpointAt j0 with receiver := none } else s.endpointAt j := fun j => by
    by_cases hjj : j = j0 <;>
      simp [hjj, State.modifyReply, State.modifyEndpoint, endpointAt_setEndpoint, hj0l, hrv]
  obtain ⟨w1, w2, w3, w4, w5⟩ := wakeTail_frame ((s.modifyEndpoint j0 fun e =>
      if e.receiver == some r then { e with receiver := none } else e).modifyReply r
        fun x => { x with slots := none }) r res p wake
  have hrd := wakeTail_reads (c := r) (s := (s.modifyEndpoint j0 fun e =>
      if e.receiver == some r then { e with receiver := none } else e).modifyReply r
        fun x => { x with slots := none }) (by simp [State.modifyEndpoint, hl]) res p wake
  have hRp : ∀ x, ((s.modifyEndpoint j0 fun e =>
      if e.receiver == some r then { e with receiver := none } else e).modifyReply r
        fun x => { x with slots := none }).replyAt x =
      if x = r then { s.replyAt r with slots := none } else s.replyAt x := fun x => by
    rw [replyAt_modifyReply]; by_cases hx : x = r <;> simp [hx, State.modifyEndpoint, hl, State.replyAt]
  have c1 : ((s.modifyEndpoint j0 fun e =>
      if e.receiver == some r then { e with receiver := none } else e).modifyReply r
        fun x => { x with slots := none }).caps = s.caps ∧ ((s.modifyEndpoint j0 fun e =>
      if e.receiver == some r then { e with receiver := none } else e).modifyReply r
        fun x => { x with slots := none }).ledger = s.ledger ∧
      ((s.modifyEndpoint j0 fun e =>
      if e.receiver == some r then { e with receiver := none } else e).modifyReply r
        fun x => { x with slots := none }).dispatch = s.dispatch ∧
      ((s.modifyEndpoint j0 fun e =>
      if e.receiver == some r then { e with receiver := none } else e).modifyReply r
        fun x => { x with slots := none }).endpoints.length = s.endpoints.length ∧
      ((s.modifyEndpoint j0 fun e =>
      if e.receiver == some r then { e with receiver := none } else e).modifyReply r
        fun x => { x with slots := none }).threads.length = s.threads.length ∧
      ∀ x, ((s.modifyEndpoint j0 fun e =>
      if e.receiver == some r then { e with receiver := none } else e).modifyReply r
        fun x => { x with slots := none }).waitAt x = s.waitAt x ∧
        (((s.modifyEndpoint j0 fun e =>
      if e.receiver == some r then { e with receiver := none } else e).modifyReply r
        fun x => { x with slots := none }).threadAt x).run = (s.threadAt x).run := by
    simp [State.modifyEndpoint]
  generalize ((s.modifyEndpoint j0 fun e =>
      if e.receiver == some r then { e with receiver := none } else e).modifyReply r
        fun x => { x with slots := none }) = s2 at hE0 w1 w2 w3 w4 w5 hrd hRp c1 ⊢
  generalize wakeTail s2 r res p wake = s' at w1 w2 w3 w4 w5 hrd
  obtain ⟨c1, cl, cd, c2, ct, c3⟩ := c1
  have hcaps : s'.caps = s.caps := w1.trans c1
  have htab : s'.table = s.table := by simp [State.table, hcaps]
  have hcap : s'.threadCapacity = s.threadCapacity := by simp [State.threadCapacity, htab]
  have hE : ∀ j, s'.endpointAt j =
      if j = j0 then { s.endpointAt j0 with receiver := none } else s.endpointAt j := fun j => by
    rw [← hE0]; simp only [State.endpointAt, w4]
  have hbd : ∀ j, (s'.endpointAt j).bound = (s.endpointAt j).bound ∧
      (s'.endpointAt j).first = (s.endpointAt j).first ∧
      (s'.endpointAt j).last = (s.endpointAt j).last := fun j => by
    rw [hE]; split <;> simp_all
  have hRx : ∀ x, s'.replyAt x = if x = r then { s.replyAt r with slots := none } else s.replyAt x :=
    fun x => by rw [(hrd x).1, hRp]
  have hcall : ∀ x, (s'.replyAt x).call = (s.replyAt x).call := fun x => by
    rw [hRx]; split <;> simp_all
  have hW : ∀ x, s'.waitAt x = if x = r then
      { s.waitAt r with kind := .none, pause := p, prev := none, next := none } else s.waitAt x :=
    fun x => by rw [(hrd x).2.1, (c3 x).1, (c3 r).1]
  have hWx : ∀ x, x ≠ r → s'.waitAt x = s.waitAt x := fun x hx => by rw [hW]; simp [hx]
  have hkr : (s'.waitAt r).kind = .none := by simp [hW]
  have hsrc : ∀ x, (s'.waitAt x).source = (s.waitAt x).source := fun x => by
    rw [hW]; split <;> simp_all
  have hwf : s'.WellFormed := by
    refine wf_of hw hcaps (by rw [w4, c2]) (w5.trans ct) (by rw [w2, cl]; exact ⟨rfl, rfl, rfl⟩)
      (by rw [w3, cd]; exact hw.2.2.2.2.2.2.2.2) (fun j => ?_) (fun x => ?_)
    · rw [hE]; split
      · have he := shaped_endpointAt hw j0
        simp only [Endpoint.shaped, Bool.and_eq_true] at he ⊢
        exact ⟨he.1, rfl⟩
      · exact shaped_endpointAt hw j
    · have hx' := shaped_reads hw x
      rw [hRx, hW]; split
      · rename_i h; rw [h] at hx'; exact ⟨hx'.1, hx'.2.1, rfl, rfl⟩
      · exact hx'
  have hsrv := serverOf_eq hsrc fun j => (hbd j).1
  obtain ⟨hS', hL', hRH'⟩ := calls_keep hcaps hsrv (fun x => by
      rw [hRx]; split <;> simp_all) (fun x => Or.inr (by rw [w2, cl])) hS hL hRH
  refine ⟨hwf, ⟨by rw [State.RootBooted, w2, cl]; exact hR, (caps_keep hcaps hO).1, ⟨fun j hj => ?_, fun x hx h1 => ?_⟩,
    ⟨fun j hj => ?_, fun x hx hk' => ?_⟩, fun x hx => ?_, fun x hx hk' => ?_, hS', hL',
    acyclic_of_calls hcaps hsrc (fun j => (hbd j).1) (fun x => Or.inr (hcall x)) hA, hRH'⟩,
    (caps_keep hcaps hO).2⟩
  · rw [htab] at hj
    refine queueLinked_of_ok hwf (queueOk_congr (queueOk_of_linked (hQ j hj)) hcap (hbd j).2.1
      (hbd j).2.2 (fun x hx => ?_) (fun x hx h1 h2 => ?_))
    · have hxr : x ≠ r := by
        rintro rfl; rw [((queueOk_of_linked (hQ j hj)).queued x hx).1] at hcr; cases hcr
      exact ⟨hWx x hxr, hcall x⟩
    · rw [hcall] at h1; simp only [State.waitsOn, hsrc] at h2; exact ⟨h1, h2⟩
  · rw [hcall] at h1; rw [htab, hsrc]; exact hQ2 x (hcap ▸ hx) h1
  · rw [htab] at hj
    have hrw := hRW j hj
    simp only [receiverWaitsFor] at hrw ⊢
    rw [hE]
    by_cases hjj : j = j0
    · simp [hjj]
    · simp only [hjj, ↓reduceIte]
      cases hrv' : (s.endpointAt j).receiver with
      | none => rfl
      | some rv =>
        rw [hrv'] at hrw
        have hrr : rv ≠ r := by
          rintro rfl
          simp only [Option.all_some, Bool.and_eq_true, beq_iff_eq, State.waitsOn] at hrw
          exact hjj (hrw.1.1.1.1.2.symm.trans hjr)
        simp only [Option.all_some, State.waitsOn, hWx rv hrr, hRx, hrr, ↓reduceIte]
        simpa [State.waitsOn] using hrw
  · have hxr : x ≠ r := by rintro rfl; rw [hkr] at hk'; cases hk'
    rw [hWx x hxr] at hk' ⊢
    obtain ⟨h1, h2⟩ := hRW2 x (hcap ▸ hx) hk'
    refine ⟨by rw [htab]; exact h1, ?_⟩
    rw [hE]; split
    · rename_i h3; rw [h3, hrv] at h2; cases h2; exact absurd rfl hxr
    · exact h2
  · by_cases hxr : x = r
    · subst hxr; simp [hcall, hcr, hkr]
    · rw [hcall, hWx x hxr, hRx]; simp only [hxr, ↓reduceIte]; exact hC x (hcap ▸ hx)
  · have hxr : x ≠ r := by rintro rfl; rw [hkr] at hk'; simp at hk'
    rw [hWx x hxr] at hk'
    rw [(hrd x).2.2 hxr, (c3 x).2]; exact hWB x (hcap ▸ hx) hk'

end Krepi.Proofs.Ipc.EndReceiveLemmas
