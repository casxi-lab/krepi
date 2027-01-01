module

public import Krepi.Proofs.Lifecycle.AcknowledgeLemmas
public import Krepi.SpecProperties.Lifecycle.Align
import Krepi.Proofs.Objects.HoldsLemmas
import Krepi.Proofs.Vm.AcknowledgeLemmas
import Krepi.Proofs.Vm.OtherLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: the phases 6 and 8 of a destruction

- `late_holds`: a step of 6a to 6d keeps the twelve invariants; `dead_holds`: so does phase 8, and
  nine of them without the premise on the IPC and waits components.
- `acknowledge_kernel` and `vm_keeps`: what an acknowledgement, a step of the revocation and the
  reset of the tables do to the state of the objects component.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.ResetLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Objects (ObjectRef)
open Krepi.SpecProperties.Lifecycle (kernelAfter)
open Krepi.Proofs.Objects (except_bind_ok apply_count_ok)
open Krepi.Proofs.Lifecycle.RelationLemmas Krepi.Proofs.Lifecycle.KernelLemmas
open Krepi.Proofs.Lifecycle.FrameLemmas Krepi.Proofs.Lifecycle.ActsLemmas
open Krepi.Proofs.Lifecycle.DescentLemmas Krepi.Proofs.Lifecycle.EntryLemmas
open Krepi.Proofs.Lifecycle.LayerLemmas Krepi.Proofs.Lifecycle.AcknowledgeLemmas

variable {s s' : State} {i : Nat} {x : Step}

/-! ## The sub-steps 6a to 6d -/

private theorem asid_ne (h : s.SpacesMatch)
    (hl : s.addressSpaces.length = s.table.capacity .process) {j k : Nat} {x y : AddressSpace}
    (hj : s.addressSpaces.getD j none = some x) (hk : s.addressSpaces.getD k none = some y)
    (e : j ≠ k) : x.asid ≠ y.asid := by
  have get : ∀ {j : Nat} {x : AddressSpace}, s.addressSpaces.getD j none = some x →
      s.addressSpaces[j]? = some (some x) := fun {j x} h => by
    rw [List.getD_eq_getElem?_getD] at h
    cases hx : s.addressSpaces[j]? <;> simp_all
  have key : ∀ {j k : Nat} {x y : AddressSpace}, s.addressSpaces.getD j none = some x →
      s.addressSpaces.getD k none = some y → j < k → x.asid ≠ y.asid := fun {j k x y} hj hk e => by
    have m := h.1 k (Nat.lt_of_lt_of_eq (List.getElem?_eq_some_iff.1 (get hk)).1 hl)
    simp only [State.spaceMatched, hk, Bool.and_eq_true, List.all_eq_true] at m
    have hm := m.2 (some x) (List.mem_of_getElem? ((List.getElem?_take_of_lt e).trans (get hj)))
    simpa using hm
  rcases Nat.lt_or_gt_of_ne e with e | e
  · exact key hj hk e
  · exact (key hk hj e).symm

/-- **The address spaces match after the release of the ASID** of the process of slot `i`, whose
stage is then that of phase 7. -/
theorem release_spaces {x : AddressSpace} (h : Acts s s' i) (hs : s.SpacesMatch)
    (hl : s.addressSpaces.length = s.table.capacity .process)
    (hi : i < s.table.capacity .process) (hx : s.addressSpaces.getD i none = some x)
    (ha : s'.asids = s.asids.modify (x.asid - 1) ({ · with held := false }))
    (hp : s'.addressSpaces = s.addressSpaces.set i none)
    (stage : 10 ≤ (s'.recordAt i).stage) : s'.SpacesMatch := by
  obtain ⟨hc, -, -, -, -, -, -, -, -, -, hv, -⟩ := SameRoles.reads h.roles
  have mi := hs.1 i hi
  simp only [State.spaceMatched, hx, Bool.and_eq_true, decide_eq_true_eq] at mi
  have sp : ∀ j, s'.addressSpaces.getD j none =
      if j = i then none else s.addressSpaces.getD j none := fun j => by
    simp only [hp, List.getD_eq_getElem?_getD, List.getElem?_set]
    by_cases e : i = j
    · subst e; simp [hl, hi]
    · simp [e, Ne.symm e]
  refine ⟨fun j hj => ?_, fun a hb hh => ?_⟩
  · have m := hs.1 j (by rwa [hc] at hj)
    unfold State.spaceMatched at m ⊢
    rw [sp j, hv]
    by_cases e : j = i
    · subst e
      simp [stage]
    · rw [ite_eq_right e, h.records j e]
      cases hy : s.addressSpaces.getD j none with
      | none => rw [hy] at m; exact m
      | some y =>
        rw [hy] at m
        have ne := asid_ne hs hl hx hy (Ne.symm e)
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at m ⊢
        refine ⟨⟨m.1.1, ?_⟩, fun z hz => ?_⟩
        · rw [ha, List.getElem?_modify_ne _ _ (by omega)]; exact m.1.2
        · rw [hp, List.take_set] at hz
          rcases List.mem_or_eq_of_mem_set hz with hz | rfl
          · exact m.2 z hz
          · rfl
  · rw [ha, List.getElem?_modify] at hh
    rw [ha, List.length_modify] at hb
    by_cases e : x.asid - 1 = a
    · rw [e] at hh; cases hz : s.asids[a]? <;> simp [hz] at hh
    · obtain ⟨j, hj, g⟩ := hs.2 a hb (by simpa [e] using hh)
      refine ⟨j, by rwa [hc], ?_⟩
      rw [sp j, ite_eq_right fun ej => ?_]
      · exact g
      · rw [ej, hx] at g
        simp only [Option.any_some, beq_iff_eq] at g
        omega

/-- **A step of the sub-steps 6a to 6d keeps the twelve invariants.** -/
theorem late_holds {target : Nat} {now : UInt64} {q : Progress} (hs : s.Holds)
    (ho : s.occupied .process i = true) (hq : (s.recordAt i).progress = some q)
    (h6 : 6 ≤ q.stage) (h10 : q.stage < 10) (h : Advanced s target i now q s' x) : s'.Holds := by
  have hi := occupied_lt ho
  have hn : (s.processRef i).slot.toNat = i := refAt_slot hi
  obtain ⟨k1, k2, -, -, -, -, k7, -, k9, k10, -, k12⟩ := id hs
  have hd := dying_of_progress k2 ho hq
  obtain ⟨p1, p2, p3⟩ := plansAt k10 ho hd hq
  have revoke : ∀ {v y}, q = .frames → s.vm.revokeStep (s.processRef i) = .ok (v, y) →
      (s.putVm v).LayersHold := fun {v y} hf e => by
    obtain ⟨_, hr, -⟩ := Vm.OperationLemmas.revokeStep_iff.1 e
    exact (layers_revoke k12 ⟨by rw [hr]; rfl, by rw [hn]; subst hf; exact p1⟩ e).1
  cases h with
  | asid => exact holds_of_progress hs ho hq (by simp [Progress.stage]) (by decide) (by simp) rfl
  | tables => exact holds_of_progress hs ho hq (by simp [Progress.stage]) (by decide) (by simp) rfl
  | frame e =>
    have hy := revoke rfl e
    obtain ⟨-, -, -, ⟨-, -, e⟩ | ⟨_, _, -, rfl, -⟩⟩ :=
      Vm.OperationLemmas.revokeStep_ok k12.2.2.2.1 e
    · exact absurd e (by simp)
    · rw [hn] at hy ⊢
      rw [← setProgress_self (s := s.putVm _) (Nat.lt_of_lt_of_eq hi k1.1.1.symm) hq]
      exact holds_of_space hs ho hq (by decide) (by decide) ⟨p1, p2, fun _ => rfl⟩
        (fun e => absurd e (by decide)) hy
  | framesDone e =>
    have hy := revoke rfl e
    obtain ⟨-, -, -, ⟨hc, rfl, -⟩ | ⟨_, _, -, -, e⟩⟩ :=
      Vm.OperationLemmas.revokeStep_ok k12.2.2.2.1 e
    · rw [hn] at hc hy ⊢
      exact holds_of_space hs ho hq (by decide) (by decide)
        ⟨p1, p2, fun e => absurd (show Vm.Regions.new.inFlight = true from e) (by decide)⟩
        (fun _ => ⟨hc, rfl⟩) hy
    · exact absurd e (by simp)
  | release hx =>
    exact holds_of_late (u := { s with asids := _, addressSpaces := _ }) hs ho hq (by decide)
      (by decide) rfl (Sheds.refl _) (released_of_marks fun _ _ => rfl)
      ⟨rfl, List.length_modify .., List.length_set⟩ (fun _ _ => ⟨rfl, rfl⟩)
      (.inr fun h g => release_spaces h k9 k1.1.2.2.2.1 hi (heldSpace_inv hx).1 rfl rfl
        (Nat.le_of_eq g.symm)) ⟨p1, p2, fun e => absurd (p3 e) (by simp)⟩
      (fun _ => (k7 i hi ho).2.2.1 (by rw [stage_eq hd hq]; decide)) k12
  | dead => exact absurd h10 (by decide)
  | _ => exact absurd h6 (by simp [Progress.stage])

/-! ## Phase 8 -/

/-- The thread of a process without a child has created no thread. -/
theorem creator_ne (hs : s.Holds) (ho : s.occupied .process i = true)
    (hf : (s.recordAt i).firstChild = none) {t u : Nat} (ht : s.homeAt t = some (s.processRef i))
    (hu : u < s.table.capacity .thread) : s.ledger.creatorAt u ≠ some t := by
  obtain ⟨-, -, -, k4, -, -, -, -, -, -, k11, k12⟩ := hs
  intro e
  have hp := k11.1 u hu
  unfold State.paired at hp
  cases hh : s.homeAt u with
  | none =>
    rw [hh] at hp
    have ha : s.ledger.allocatedAt u = false := by
      unfold BudgetLedger.Composed.allocatedAt
      rw [k11.2.2.2.2 u hu]
      unfold State.occupied State.ownerAt at hp
      cases hz : s.table.slot? .thread u <;> simp_all
    exact absurd (e.symm.trans (k12.2.2.1.2.2.1 u (Nat.lt_of_lt_of_eq hu k11.2.2.2.1.symm) ha).2.1)
      (by simp)
  | some p =>
    simp only [hh, Bool.and_eq_true, beq_iff_eq, e] at hp
    obtain ⟨⟨⟨⟨-, hv⟩, -⟩, -⟩, hc⟩ := hp
    split at hc
    · next o hw =>
      have hr := Option.some.inj ((threadOf_some hc.symm).2.symm.trans ht)
      have hz := childless k4 ho hf _ (processRef_of_live hv).2.1
      simp [State.owns, hw, hr] at hz
    all_goals exact absurd hc (by simp)

/-- **Phase 8 keeps the invariants**: the nine that read no wait, and the other three for a process
without a child, from a state that satisfies `State.PartsHold`. -/
theorem dead_holds (hs : s.Holds) (ho : s.occupied .process i = true)
    (hq : (s.recordAt i).progress = some .children) :
    let u := s.stepDead i
    (u.ReasonMatches ∧ u.WatchesDistinct ∧ u.ChildrenLinked ∧ u.OwnersAcyclic ∧ u.RootAlive ∧
      u.SpacesMatch ∧ u.PlansSettled ∧ u.ThreadsPaired ∧ u.LayersHold) ∧
    (s.PartsHold → (s.recordAt i).firstChild = none → u.Holds) := by
  intro u
  obtain ⟨k1, k2, -, -, -, k6, k7, k8, k9, k10, k11, k12⟩ := id hs
  have hi := occupied_lt ho
  have hl : i < s.processes.length := Nat.lt_of_lt_of_eq hi k1.1.1.symm
  have hd := dying_of_progress k2 ho hq
  obtain ⟨p1, p2, p3⟩ := plansAt k10 ho hd hq
  have g := stage_eq hd hq
  have h : Acts s u i := acts_modifyRecord s i fun _ => ⟨rfl, rfl, rfl, rfl⟩
  have hp : u.recordAt i = { s.recordAt i with state := .dead, progress := none } :=
    (recordAt_modifyRecord hl _ i).trans (ite_eq_left rfl)
  have g' : (u.recordAt i).stage = 11 := by rw [hp]; rfl
  have n := Acts.nine h hs (fun _ => by
      have hm := k2 i hi ho
      rw [hp]
      simp only [Record.matched, hd, Bool.and_eq_true] at hm ⊢
      exact ⟨⟨⟨⟨hm.1.1.1.1, rfl⟩, hm.1.1.2⟩, hm.1.2⟩, hm.2⟩)
    (fun e => absurd (congrArg Record.watches hp) e)
    (fun e => absurd (hd.symm.trans (k8 i hi e)) (by simp))
    (Acts.spacesMatch h k9 rfl rfl fun _ => by rw [g', g]; decide) (fun _ _ => rfl)
    (fun _ => ⟨by rw [g']; exact p1, fun _ => ⟨p2, fun e => absurd (p3 e) (by simp)⟩⟩) k12
  refine ⟨n, fun parts hc => ?_⟩
  obtain ⟨n2, n3, n4, n5, n8, n9, n10, n11, n12⟩ := n
  have hf : Fades s u := fades_of_sheds h (Sheds.refl _) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩
    (fun _ => .inl rfl) fun e => absurd ((congrArg Record.state hp).symm.trans e) (by simp)
  have shaped : s.recordShaped (u.recordAt i) = true := by
    have hm := k1.2.1 _ (mem_records.2 ⟨i, hl, rfl⟩)
    rw [hp]
    simp_all [State.recordShaped]
  refine ⟨Acts.wellFormed h hf k1 ⟨rfl, rfl, rfl⟩ (.inr ⟨ho, shaped⟩) k1.2.2.2.1, n2, n3, n4, n5,
    Acts.threadsRemoved h hf k1 k6 fun e => absurd (hd.symm.trans e) (by simp),
    Acts.swept h hf k7 n8 n4 n10 n12 (fun _ _ => id) (fun _ _ => ⟨rfl, rfl⟩) fun _ => ?_, n8, n9,
    n10, n11, n12⟩
  obtain ⟨g1, g6, g9, -⟩ := k7 i hi ho
  rw [g] at g6 g9
  refine Fades.sweptAt hf g1 ho n8 n4 n10 n12 (fun _ _ => id)
    (fun n k hn _ => .inl (passed_of_lt (by rw [g]; exact Nat.lt_of_le_of_lt hn (by decide))))
    (fun _ => g6 (by decide)) (fun _ => g9 (by decide)) fun _ =>
      ⟨(congrArg Record.firstChild hp).trans hc, fun t hm => ?_⟩
  have hh := (threadOf_some hm).2
  have ht := homeAt_lt k1 hh
  refine ⟨?_, fun w hw => creator_ne hs ho hc hh hw⟩
  have hr := k6 t ht _ hh (by simp [State.alive, refAt_slot hi, State.processRef, hd])
  have loan := parts.1.2.2.2.2.2.2.2.1 t ht
  simp only [State.removed, Bool.and_eq_true, beq_iff_eq] at hr
  change (s.ledger.lentAt t).all _ = true at loan
  show s.ledger.lentAt t = none
  cases e : s.ledger.lentAt t with
  | none => rfl
  | some r => simp [e, hr.1.2] at loan

/-! ## The steps on the objects -/

/-- **The steps of an acknowledgement on the objects**, for the process of slot `i`. -/
theorem acknowledge_kernel (hs : s.Holds) (ho : s.occupied .process i = true)
    (h : Acknowledged s i s' x) : kernelAfter s.caps.kernel
      (if (s.recordAt i).progress = some .frames then
        (s.pool.chainAt i).head?.toList.map fun f => .count (s.processRef i)
          (match f.kind with | .loaded => .loadedPages | .committed => .committedPages) 1 .credit
            false
      else []) = some s'.caps.kernel := by
  have k12 := hs.2.2.2.2.2.2.2.2.2.2.2
  cases h with
  | asid hp => rw [hp, ite_eq_right (by simp)]; rfl
  | tables hp e =>
    rw [hp, ite_eq_right (by simp)]
    exact congrArg some (layers_reset k12 e).2.symm
  | @frame v _ _ hp e _ =>
    obtain ⟨_, k, _, _, hc, -, hk, -⟩ := frame_ok hs ho hp e
    rw [ite_eq_left hp, hc]
    have hk := apply_count_ok.2 ⟨k12.2.2.2.2.1, hk⟩
    cases k <;> exact (congrArg (fun r => match r with
      | some (Except.ok k') => kernelAfter k' []
      | _ => none) hk :)

/-- **What the VM component leaves of the state of the objects**: all of it by a step of the
revocation and by the reset of the tables, and all but one credit by the return of a frame. -/
theorem vm_keeps (v v' : Vm.State) (p : ObjectRef) :
    (∀ step, v.revokeStep p = .ok (v', step) → v'.kernel = v.kernel) ∧
      (v.other (.reset p) = some v' → v'.kernel = v.kernel) ∧
      ∀ frame left step, (v.spaceAt p.slot.toNat).head.cursor = some (.revoke frame left) →
        v.kernel.booted = true → v.acknowledge p = .ok (v', step) →
          ∃ kind, v.pool.kindOf p.slot.toNat frame = some kind ∧
            v.kernel.apply (.count p (match kind with
              | .loaded => .loadedPages
              | .committed => .committedPages) 1 .credit false) = some (.ok v'.kernel) := by
  refine ⟨fun step h => ?_, fun h => ?_, fun f left step hc hb h => ?_⟩
  · obtain ⟨_, -, -, ⟨-, h⟩ | ⟨_, _, -, h⟩⟩ := Vm.OperationLemmas.revokeStep_iff.1 h <;>
      exact (congrArg (fun g => g.1.kernel) h).symm
  · exact (congrArg (fun u : Vm.State => u.kernel) (Vm.OtherLemmas.other_reset h).2 :)
  · unfold Vm.State.acknowledge at h
    obtain ⟨j, hj, h⟩ := except_bind_ok.1 h
    obtain rfl : p.slot.toNat = j := by
      unfold Vm.State.resolve at hj
      split at hj <;> simp_all
    simp only [hc] at h
    obtain ⟨w, hw, h⟩ := except_bind_ok.1 h
    have hv : v'.kernel = w.kernel := by
      split at h <;> exact (congrArg (fun g => g.1.kernel) (Except.ok.inj h)).symm
    unfold Vm.State.returnFrame at hw
    cases hk : v.pool.kindOf p.slot.toNat f with
    | none => simp [hk] at hw
    | some kind =>
      simp only [hk] at hw
      obtain ⟨z, hz, hw⟩ := except_bind_ok.1 hw
      have hwz : w.kernel = z.kernel :=
        (congrArg (fun u : Vm.State => u.kernel) (Except.ok.inj hw)).symm
      unfold Vm.State.count at hz
      split at hz
      · next kernel hc =>
        obtain rfl := Except.ok.inj hz
        rw [hv, hwz]
        exact ⟨kind, rfl, by cases kind <;> exact apply_count_ok.2 ⟨hb, hc⟩⟩
      · exact absurd hz (by simp)

end Krepi.Proofs.Lifecycle.ResetLemmas
