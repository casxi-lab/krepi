module

public import Krepi.Proofs.Lifecycle.MeasureLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: the measure of a destruction and the steps of other components

`other_stepsLeft`: while neither a process nor one of its descendants is alive, a step of another
component does not make the steps left of its destruction more. Such a process gets no endpoint, no
notification, no page and no descendant of a pending revocation; an endpoint that is not served gets
no wait; and an endpoint that binds its thread bound it before. An endpoint that the process owned
can go on with another owner, and then it is drained in phase 3 instead of phase 2.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.BoundLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Objects (ObjectTable Pool)
open Krepi.SpecProperties.Lifecycle
open Krepi.Proofs.Lifecycle.FrameLemmas Krepi.Proofs.Lifecycle.OwnerLemmas
open Krepi.Proofs.Lifecycle.MeasureLemmas

variable {s s' : State} {i j k : Nat}

private theorem steps_le {a b : Option Nat} (h : a.all (fun n => b.any (n ≤ ·)) = true) :
    (a.map fun n => max 1 (batches 4 n)).getD 0 ≤ (b.map fun n => max 1 (batches 4 n)).getD 0 := by
  cases a with
  | none => exact Nat.zero_le _
  | some n =>
    cases b with
    | none => cases h
    | some m =>
      have h : n ≤ m := of_decide_eq_true h
      simp only [Option.map_some, Option.getD_some, batches]
      omega

private theorem refAt_eq (h : s.KeepsProcesses s') {q : Pool} {x : Nat}
    (hg : s'.generationAt q x = s.generationAt q x) : s'.refAt q x = s.refAt q x := by
  have hg : ((s'.table.slot? q x).map (·.generation)).getD 0 =
    ((s.table.slot? q x).map (·.generation)).getD 0 := hg
  unfold State.refAt
  rw [hg]
  simp only [ObjectTable.number, ObjectTable.numberNat, h.2.2.2.2.2.1]

/-- An endpoint that is not served after the step has no more waits than before. -/
private theorem waiters_unserved (h : s.OtherStep s') (hl : s.threads.length =
    s.table.capacity .thread) (hu : s'.served (s'.refAt .endpoint k) = false)
    (hr : s'.refAt .endpoint k = s.refAt .endpoint k) : waitersAt s' k ≤ waitersAt s k := by
  obtain ⟨K, -, U, -⟩ := h
  rw [waitersAt_eq, waitersAt_eq, show s'.table.capacity .thread = s.table.capacity .thread from
    congrArg (fun c : Objects.Capacities => c.capacity .thread) K.2.2.2.2.1]
  refine (countP_le fun t ht g => ?_).1
  unfold waitsAt at g ⊢
  rw [Bool.and_eq_true, beq_iff_eq] at g
  obtain ⟨g1, -, g2, -⟩ := U.2 t (Nat.lt_of_lt_of_eq (List.mem_range.1 ht) hl.symm) g.1
    (by rw [g.2]; exact hu)
  rw [← g2, g.1, ← g1, g.2, hr]
  exact beq_self_eq_true _

/-- No term of the steps of a process that is not alive grows with a step of another component. -/
theorem falls_other (hs : s.Holds) (h : s.OtherStep s') (ho : s.occupied .process j = true)
    (ha : (s.recordAt j).state ≠ .alive) : Falls s s' j := by
  obtain ⟨K, L, -, B, -⟩ := id h
  obtain ⟨hw, -, -, -, -, -, hsw, -, -, -, hp, hl⟩ := hs
  have hj := occupied_lt ho
  have hc : ∀ q, s'.table.capacity q = s.table.capacity q := fun q =>
    congrArg (fun c : Objects.Capacities => c.capacity q) K.2.2.2.2.1
  have er : s'.recordAt j = s.recordAt j := by unfold State.recordAt; rw [K.1]
  have ep : s'.processRef j = s.processRef j :=
    refAt_eq K (K.2.2.2.2.2.2.2.1 .process (by simp) j hj).1
  have hpj : (s.processRef j).slot.toNat = j := refAt_slot hj
  have ha' : s'.alive (s.processRef j) = false := by
    unfold State.alive
    rw [hpj, er, beq_eq_false_iff_ne.2 ha, Bool.and_false]
  obtain ⟨N, P, -, C, -⟩ := L j hj (by
    unfold State.aliveAt
    rw [alive_processRef hl.2.1.1.1 ho, beq_eq_false_iff_ne.2 ha])
  refine ⟨K.2.2.2.2.1, by rw [er]; exact .refl _ _, fun k hk hd => ?_, fun k hk hn => ?_, ?_,
    by rw [C]; exact Nat.le_refl _⟩
  · have hk' : (s'.refAt .endpoint k).slot.toNat = k := refAt_slot (by rw [hc]; exact hk)
    unfold due at hd
    rw [er, ep, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hd
    unfold due
    rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨g1, g2⟩ := N .endpoint (by simp) k hk h1
      refine ⟨?_, waiters_unserved h hw.1.2.2.2.2.2.2.1 ?_ (refAt_eq K g2)⟩
      · rw [show s.owns (s.processRef j) .endpoint k = true from g1, h2]; rfl
      · have h1 : s'.ownerAt .endpoint k = some (.process (s.processRef j)) := beq_iff_eq.1 h1
        simp only [State.served, hk', h1, ha', Bool.and_false, Bool.false_and]
    · unfold bindsFor at h1
      simp only [Bool.and_eq_true, ep] at h1
      obtain ⟨⟨h1, -⟩, h3⟩ := h1
      obtain ⟨t, ht, hb⟩ := (Option.any_eq_true _ _).1 h3
      have hb := beq_iff_eq.1 hb
      have ht : s.threadOf (s.processRef j) = some t := by
        unfold State.threadOf at ht ⊢; rwa [K.2.1] at ht
      have hh := (threadOf_some ht).2
      have htl := homeAt_lt hw hh
      have hts : (s'.threadRef t).slot.toNat = t :=
        refAt_slot (q := .thread) (by rw [hc]; exact htl)
      have etr : s'.threadRef t = s.threadRef t :=
        refAt_eq (q := .thread) K (K.2.2.2.2.2.2.2.1 .thread (by simp) t htl).1
      have hns : s'.schedulable (s'.ipc.endpointAt k).bound.slot.toNat = false := by
        have hh' : s'.homeAt t = some (s.processRef j) := by
          unfold State.homeAt at hh ⊢; rwa [K.2.1]
        rw [hb, hts]
        simp only [State.schedulable, hh', Option.any_some, ha']
      have hB : ¬(s.ownerAt .endpoint k = none ∨
          s'.generationAt .endpoint k ≠ s.generationAt .endpoint k ∨
          (s'.ipc.endpointAt k).bound ≠ (s.ipc.endpointAt k).bound) := fun e =>
        absurd ((B k (Nat.lt_of_lt_of_eq hk hw.1.2.2.2.2.2.2.2.2.1.symm) h1 e).2.symm.trans hns)
          (by simp)
      simp only [not_or, ne_eq, Decidable.not_not] at hB
      obtain ⟨b1, b2, b3⟩ := hB
      refine ⟨?_, waiters_unserved h hw.1.2.2.2.2.2.2.1 ?_ (refAt_eq K b2)⟩
      · cases hx : s.owns (s.processRef j) .endpoint k with
        | true =>
          have : (s.recordAt j).passed 2 k = false := Bool.eq_false_iff.2 fun e =>
            absurd (((hsw j hj ho).1.1 k hk e).symm.trans hx) (by simp)
          simp only [this, Bool.not_false, Bool.and_self, Bool.true_or]
        | false =>
          have : s.occupied .endpoint k = true := Option.isSome_iff_ne_none.2 b1
          unfold bindsFor
          simp only [this, hx, ht, ← b3, hb, etr, h2, Option.any_some, beq_self_eq_true,
            Bool.not_false, Bool.and_self, Bool.or_true]
      · simp only [State.served, hk', hns, Bool.and_false]
  · rw [ep] at hn
    exact (N .notification (by simp) k hk hn).1
  · unfold pendingSteps
    rw [show s'.caps.state.slots = s.caps.state.slots from
      congrArg (fun c : Objects.Capacities => c.record.capabilitySlots.toNat) K.2.2.2.2.1]
    exact (sum_map_le fun x hx => steps_le (P x (List.mem_range.1 hx)).2).1

/-- **A step of another component does not make the steps left more**, while the process is dying
and none of its descendants is alive. -/
theorem other_stepsLeft (hs : s.Holds) (h : s.OtherStepSound s')
    (ho : s.occupied .process i = true) (hd : (s.recordAt i).state = .dying)
    (hn : ∀ j ∈ descendants s i, (s.recordAt j).state ≠ .alive) :
    stepsLeft s' i ≤ stepsLeft s i := by
  obtain ⟨h, -⟩ := h
  have hr : s'.recordAt = s.recordAt := by funext j; unfold State.recordAt; rw [h.1.1]
  refine (stepsLeft_le (descendants_congr
    (congrArg (fun c : Objects.Capacities => c.capacity .process) h.1.2.2.2.2.1)
    (congrFun (childrenAt_congr h.1.2.2.2.2.1 fun j => by rw [hr]; exact ⟨rfl, rfl⟩)) i)
    fun j hj => ?_).1
  rcases List.mem_cons.1 hj with rfl | hj
  · exact (falls_other hs h ho (by rw [hd]; decide)).le
  · exact (falls_other hs h (descendants_occupied hs.1 hs.2.2.2.1 hj).2 (hn j hj)).le

end Krepi.Proofs.Lifecycle.BoundLemmas
