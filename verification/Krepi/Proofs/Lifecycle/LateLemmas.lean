module

public import Krepi.Proofs.Lifecycle.ProgressLemmas
import Krepi.Proofs.Lifecycle.ResetLemmas
import Krepi.Proofs.Vm.AcknowledgeLemmas
import Krepi.Proofs.Vm.OperationLemmas
import Krepi.Proofs.Vm.OtherLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: a step of a destruction with the acknowledgements of its plans

- `Site s p t w a`: the target `p` of a step and the process of slot `w` that the descent from it
  finds. The acknowledgements that follow the step find the same process (`Site.next`).
- `Completes s p now`: the step for `p` succeeds, and so do the acknowledgements of its plans; then
  no plan is in flight and the steps left of the target are fewer. `Site.completes` gives it from
  what the step has run on the process of slot `w`.
- `late_completes`: a step from sub-step 6a on completes.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.LateLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Objects (ObjectRef)
open Krepi.SpecProperties.Lifecycle
open Krepi.Proofs.Lifecycle.RelationLemmas Krepi.Proofs.Lifecycle.FrameLemmas
open Krepi.Proofs.Lifecycle.DescentLemmas Krepi.Proofs.Lifecycle.EntryLemmas
open Krepi.Proofs.Lifecycle.KernelLemmas Krepi.Proofs.Lifecycle.AcknowledgeLemmas
open Krepi.Proofs.Lifecycle.MeasureLemmas Krepi.Proofs.Lifecycle.ProgressLemmas
open Krepi.Proofs.Vm.FitsLemmas (withCursor)
open Krepi.Proofs.Vm.ReturnLemmas (revokeNext)

variable {s u : State} {t w : Nat} {p : ObjectRef} {a : Option Nat} {now : UInt64}

/-! ## The target and the process that a step works on -/

/-- In a state where the twelve invariants hold, the target `p` of a step is dying in slot `t`, and
the descent from it ends at the process of slot `w`, which is dying too; the process before it on
the path, if any, is that of slot `a`. -/
structure Site (s : State) (p : ObjectRef) (t w : Nat) (a : Option Nat) : Prop where
  holds : s.Holds
  target : s.dying p = .ok t
  descent : s.descend t = .ok ⟨w, a⟩
  occupied : s.occupied .process w = true
  dying : (s.recordAt w).state = .dying

/-- The site of a step for a dying target whose worker is dying. -/
theorem site_of (hs : s.Holds) (hn : named s .process p = true)
    (hd : (s.recordAt p.slot.toNat).state = .dying)
    (hw : (s.recordAt (s.workerOf p)).state = .dying) :
    ∃ a, Site s p p.slot.toNat (s.workerOf p) a := by
  have ht := dying_eq ((live_eq_named p).trans hn) hd
  obtain ⟨⟨r, hr⟩, h⟩ := dying_descend hs ht
  obtain ⟨h1, h2, -⟩ := h r hr
  exact ⟨r.above, hs, ht, by rw [← h2]; exact hr, by rw [← h2]; exact h1.occupied, hw⟩

/-- What the descent of the step has found. -/
theorem Site.descended (h : Site s p t w a) : Descended s t ⟨w, a⟩ := by
  obtain ⟨rfl, h1, -⟩ := dying_ok h.target
  exact DescentLemmas.descended h.holds (processRef_of_live h1).2.2 h.descent

/-- The record of the process that a step works on is one of the list. -/
theorem Site.lt (h : Site s p t w a) : w < s.processes.length :=
  Nat.lt_of_lt_of_eq (occupied_lt h.occupied) h.holds.1.1.1.symm

/-- The next step of the same destruction finds the same process, while that is dying and not in
phase 7. -/
theorem Site.next (h : Site s p t w a) (g : Acts s u w)
    (hu : u.Holds) (hd : (u.recordAt w).state = .dying)
    (hc : (u.recordAt w).progress ≠ some .children) : Site u p t w a := by
  obtain ⟨hcap, -, -, hl, -, -, -, -, -, -, ho, -⟩ := SameRoles.reads g.roles
  have hb : u.below = s.below := funext fun j => by
    by_cases e : j = w
    · rw [e, show s.below w = none from h.descended.below]
      simp [State.below, hc]
    · unfold State.below; rw [g.records j e]
  have hf : ∀ n i a, u.descendFrom n i a = s.descendFrom n i a := fun n => by
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih =>
      intro i a
      unfold State.descendFrom
      rw [hb]
      cases s.below i with
      | none => rfl
      | some c => exact ih c (some i)
  obtain ⟨rfl, h1, h2⟩ := dying_ok h.target
  refine ⟨hu, dying_eq (by rw [hl]; exact h1) ?_, ?_, by rw [ho]; exact h.occupied, hd⟩
  · by_cases e : p.slot.toNat = w
    · rw [e]; exact hd
    · rw [g.records _ e]; exact h2
  · unfold State.descend
    rw [hf, hcap]
    exact h.descent

/-- Without a plan in flight the step is one on the process that the descent has found. -/
theorem Site.destroyStep (h : Site s p t w a) (hQ : s.Quiet) :
    s.destroyStep p now false = s.advance t w now false := by
  simp only [State.destroyStep, h.target, h.descent, bind, Except.bind, inFlight_false hQ w,
    h.dying, Bool.false_eq_true, ↓reduceIte]

/-- What is asked of a step of a destruction with the acknowledgements of its plans: they succeed,
no plan is left, and the steps left of the target are fewer. -/
def Completes (s : State) (p : ObjectRef) (now : UInt64) : Prop :=
  ∃ x y, s.destroyStep p now false = .ok x ∧ afterPlans p 64 x = .ok y ∧
    (∀ plan, y.2 ≠ .plan plan) ∧ y.1.Quiet ∧
      stepsLeft y.1 p.slot.toNat < stepsLeft s p.slot.toNat

/-- **A step completes** from what it has run on the process that the descent has found. -/
theorem Site.completes (h : Site s p t w a) (hQ : s.Quiet) {z : State × Step} {y : Step}
    (hz : s.advance t w now false = .ok z) (hy : afterPlans p 64 z = .ok (u, y))
    (hn : ∀ plan, y ≠ .plan plan) (hu : u.Quiet) (g : Stepped s u w)
    (hl : ownSteps u w < ownSteps s w) : Completes s p now := by
  have hm := h.descended.member
  obtain ⟨rfl, -⟩ := dying_ok h.target
  exact ⟨z, (u, y), (h.destroyStep hQ).trans hz, hy, hn, hu, g.left_lt hm hl⟩

/-- A step that gives no plan is not continued. -/
theorem afterPlans_done {n : Nat} {y : Step} (h : ∀ plan, y ≠ .plan plan) :
    afterPlans p n (s, y) = .ok (s, y) := by
  cases n with
  | zero => rfl
  | succ n => cases y with
    | plan q => exact absurd rfl (h q)
    | _ => rfl

/-- A step that gives a plan goes on with its acknowledgement. -/
theorem afterPlans_next {n : Nat} {plan : Plan} {z : State × Step} (h : s.acknowledge p = .ok z) :
    afterPlans p (n + 1) (s, .plan plan) = afterPlans p n z := by
  change (s.acknowledge p >>= afterPlans p n) = _
  rw [h]; rfl

/-- The acknowledgement of a plan of the process that the descent has found, by its progress. -/
theorem Site.acknowledge (h : Site s p t w a) (hf : s.inFlight w = true) :
    (∀ b, (s.recordAt w).progress = some (.asid b) →
      s.acknowledge p = .ok (s.setProgress w (.tables false), .again)) ∧
    (∀ b v, (s.recordAt w).progress = some (.tables b) →
      s.vm.other (.reset (s.processRef w)) = some v →
        s.acknowledge p = .ok ((s.putVm v).setProgress w .frames, .again)) ∧
    ((s.recordAt w).progress = some .frames → s.acknowledge p = s.acknowledgeFrame w) := by
  refine ⟨fun b hp => ?_, fun b v hp hv => ?_, fun hp => ?_⟩ <;>
    simp only [State.acknowledge, h.target, h.descent, bind, Except.bind, hf, hp, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, pure, Except.pure]
  rw [hv]

private theorem record_progress (h : w < s.processes.length) (p : Progress) :
    (s.setProgress w p).recordAt w = { s.recordAt w with progress := some p } :=
  (recordAt_setProgress h p w).trans (ite_eq_left rfl)

/-- No plan is in flight after a step on the process of slot `w` that leaves none for it. -/
theorem quiet_of (hQ : s.Quiet) (hr : ∀ j, j ≠ w → u.recordAt j = s.recordAt j)
    (hw : (u.recordAt w).progress.any (·.inFlight) = false)
    (hx : ∀ j, j ≠ w → u.spaceAt j = s.spaceAt j)
    (hy : (u.spaceAt w).head.inFlight = false ∧ (u.spaceAt w).untaken = 0) : u.Quiet := by
  constructor
  · intro r h
    obtain ⟨j, -, rfl⟩ := mem_records.1 h
    by_cases e : j = w
    · rw [e]; exact hw
    · rw [hr j e]; exact (Bool.or_eq_false_iff.1 (inFlight_false hQ j)).1
  · intro x h
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
    have e : u.spaces[j] = u.spaceAt j := by
      simp only [State.spaceAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
        Option.getD_some]
    rw [e]
    by_cases e : j = w
    · rw [e]; exact hy
    · rw [hx j e]
      refine ⟨(Bool.or_eq_false_iff.1 (inFlight_false hQ j)).2, ?_⟩
      unfold State.spaceAt
      rw [List.getD_eq_getElem?_getD]
      cases hz : s.spaces[j]? with
      | none => rfl
      | some z => exact (hQ.2 z (List.mem_of_getElem? hz)).2

/-! ## The sub-steps 6a to 6d and phase 8 -/

private theorem vm_resolve (hs : s.Holds) (ho : s.occupied .process w = true) :
    s.vm.resolve (s.processRef w) = .ok w := by
  have h : Waits.isOk (s.table.resolve (s.processRef w) .process) = true :=
    live_processRef hs.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1 ho
  unfold Vm.State.resolve
  cases hx : s.table.resolve (s.processRef w) .process with
  | error e => rw [hx] at h; cases h
  | ok x =>
    rw [show s.vm.kernel.table.resolve (s.processRef w) .process = .ok x from hx]
    exact congrArg Except.ok (refAt_slot (occupied_lt ho))

/-- A change of the space of slot `w`. -/
private theorem space_run (h : w < s.spaces.length) (f : Vm.Space → Vm.Space) :
    Stepped s (s.putVm (s.vm.changeSpace w f)) w ∧
      (∀ j, j ≠ w → (s.vm.changeSpace w f).spaceAt j = s.spaceAt j) ∧
        (s.vm.changeSpace w f).spaceAt w = f (s.spaceAt w) :=
  ⟨stepped_vm (Sheds.refl _) (fun _ => Nat.le_refl _) w, fun j hj =>
    (Vm.SlotLemmas.spaceAt_changeSpace s.vm w f j).trans (ite_eq_right fun e => hj e.1),
    Vm.OperationLemmas.spaceAt_self (s := s.vm) h f⟩

/-- **The zero plans of a step of 6c**, acknowledged one after the other: the chain of the process
loses as many frames as the cursor still counts, and no plan is left. -/
private theorem frames_run : ∀ (n left : Nat) {u : State} {f : Nat}, left < n → Site u p t w a →
    (u.recordAt w).progress = some .frames →
      (u.spaceAt w).head.cursor = some (.revoke f (left + 1)) →
        ∃ v, afterPlans p n (u, .plan (.zero f)) = .ok (v, .again) ∧ Stepped u v w ∧
          v.processes = u.processes ∧ v.pool.chainAt w = (u.pool.chainAt w).drop (left + 1) ∧
          ((v.spaceAt w).head.inFlight = false ∧
            (v.spaceAt w).untaken = (u.spaceAt w).untaken) ∧
          ∀ j, j ≠ w → v.spaceAt j = u.spaceAt j
  | 0, _, _, _, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, left, u, f, hn, h, hp, hc => by
    have hs := h.holds
    obtain ⟨v, y, e, -⟩ := Vm.AcknowledgeLemmas.acknowledge_ok
      hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (vm_resolve hs h.occupied) hc
    obtain ⟨f', kd, rest, left', hch, hc', hk, hy, -, hv, hx, ho⟩ := frame_ok hs h.occupied hp e
    obtain ⟨rfl, rfl⟩ : f = f' ∧ left + 1 = left' := by simpa using hc.symm.trans hc'
    have g : Stepped u (u.putVm v) w := stepped_vm (count_sheds hk) (fun j => by
      by_cases e : j = w
      · subst e; rw [hv, hch]; exact Nat.le_succ _
      · rw [(ho j e).2]; exact Nat.le_refl _) w
    have hack := (h.acknowledge (by
      unfold State.inFlight Vm.Regions.inFlight
      rw [hc, Option.isSome_some, Bool.or_true])).2.2 hp
    unfold State.acknowledgeFrame at hack
    rw [e] at hack
    by_cases hr : revokeNext rest (left + 1) = none
    · rw [hr] at hy hx
      obtain rfl : y = .again := hy
      refine ⟨u.putVm v, (afterPlans_next hack).trans (afterPlans_done nofun), g, rfl, ?_,
        ⟨congrArg (fun z : Vm.Space => z.head.inFlight) hx,
          (congrArg (fun z : Vm.Space => z.untaken) hx :)⟩, fun j hj => (ho j hj).1⟩
      refine hv.trans ?_
      rw [hch, List.drop_succ_cons]
      cases rest with
      | nil => rw [List.drop_nil]
      | cons b rest =>
        obtain rfl : left = 0 := by
          refine Nat.eq_zero_of_not_pos fun h => ?_
          have h2 : 2 ≤ left + 1 := Nat.succ_le_succ h
          unfold revokeNext at hr
          rw [ite_eq_left h2] at hr
          exact absurd hr nofun
        rfl
    · obtain ⟨m, b, rest, rfl, rfl⟩ : ∃ m b r, left = m + 1 ∧ rest = b :: r := by
        unfold revokeNext at hr
        split at hr
        · cases rest with
          | nil => exact absurd rfl hr
          | cons b r => exact ⟨left - 1, b, r, by omega, rfl⟩
        · exact absurd rfl hr
      have h2 : 2 ≤ m + 1 + 1 := Nat.le_add_left ..
      unfold revokeNext at hy hx
      rw [ite_eq_left h2] at hy hx
      obtain rfl : y = .plan (.zero b.frame) := hy
      obtain ⟨z, z1, z2, z3, z4, z5, z6⟩ := frames_run n m (by omega) (h.next g.acts
        (Acknowledged.holds hs h.occupied (.frame hp e (.inr ⟨_, rfl, rfl⟩))) h.dying
        (by rw [show ((u.putVm v).recordAt w).progress = some .frames from hp]; exact nofun)) hp
        (congrArg (fun z : Vm.Space => z.head.cursor) hx)
      refine ⟨z, (afterPlans_next hack).trans z1, g.trans z2, z3, ?_,
        ⟨z5.1, z5.2.trans (congrArg (fun z : Vm.Space => z.untaken) hx :)⟩,
        fun j hj => (z6 j hj).trans (ho j hj).1⟩
      rw [z4, show (u.putVm v).pool.chainAt w = b :: rest from hv, hch]; rfl

/-- **From sub-step 6a on a step of a destruction completes.** -/
theorem late_completes (hs : s.Holds) (hQ : s.Quiet) (hn : named s .process p = true)
    (hd : (s.recordAt p.slot.toNat).state = .dying)
    (hw : (s.recordAt (s.workerOf p)).state = .dying)
    (h6 : 6 ≤ (s.recordAt (s.workerOf p)).stage) (now : UInt64) : Completes s p now := by
  obtain ⟨a, h⟩ := site_of hs hn hd hw
  generalize s.workerOf p = w at h h6 hw
  generalize p.slot.toNat = t at h
  have hl := h.lt
  have ho := h.occupied
  obtain ⟨k1, -, -, -, -, k6, -, -, k9, k10, -, k12⟩ := id hs
  have hls : w < s.spaces.length := Nat.lt_of_lt_of_eq (occupied_lt ho) k1.1.2.1.symm
  have hi : (s.processRef w).slot.toNat = w := refAt_slot (occupied_lt ho)
  have hf : (s.recordAt w).progress.any (·.inFlight) = false ∧
    (s.spaceAt w).head.inFlight = false := Bool.or_eq_false_iff.1 (inFlight_false hQ w)
  cases hq : (s.recordAt w).progress with
  | none => simp [Record.stage, hw, hq] at h6
  | some q =>
  have hg := stage_eq hw hq
  rw [hg] at h6
  rw [hq] at hf
  obtain ⟨p1, p2, -⟩ := plansAt k10 ho hw hq
  have late : ∀ {u x}, q.stage < 10 → Advanced s t w now q u x → u.Holds := fun h h' =>
    ResetLemmas.late_holds hs ho hq h6 h h'
  have fin : ∀ {u : State} {q' : Progress} {z : State × Step},
      s.advance t w now false = .ok z → afterPlans p 64 z = .ok (u, .again) → Stepped s u w →
      Next s q q' → u.recordAt w = { s.recordAt w with progress := some q' } →
      q'.inFlight = false → (∀ j, j ≠ w → u.spaceAt j = s.spaceAt j) →
      (u.spaceAt w).head.inFlight = false ∧ (u.spaceAt w).untaken = 0 → Completes s p now :=
    fun hz hy g hN e1 e2 e3 e4 => h.completes hQ hz hy nofun
      (quiet_of hQ g.acts.records (by rw [e1]; exact e2) e3 e4) g (g.next hw hq hN e1)
  have still : ∀ {x y : Vm.Space}, x = y → y.head.inFlight = false ∧ y.untaken = 0 →
      x.head.inFlight = false ∧ x.untaken = 0 := fun h => h ▸ id
  cases q with
  | asid b =>
    obtain rfl : b = false := hf.1
    obtain ⟨x, hx⟩ := heldSpace_ok k9 ho (by rw [hg]; decide)
    have hlo := loaded_false k1 k6 (p := s.processRef w)
      (by rw [alive_processRef k12.2.1.1.1 ho, hw]; rfl)
    have g := stepped_progress hl (.asid true)
    have e := record_progress hl (.asid true)
    have site := h.next g.acts (late (by decide) (.asid hx hlo)) (by rw [e]; exact hw)
      (by rw [e]; exact nofun)
    refine fin (z := (s.setProgress w (.asid true), .plan (.release x.asid))) ?_
      ((afterPlans_next ((site.acknowledge ?_).1 true (by rw [e]))).trans (afterPlans_done nofun))
      (g.trans (stepped_progress site.lt (.tables false))) .asid
      ((record_progress site.lt _).trans (congrArg (fun r : Record =>
        { r with progress := some (.tables false) }) e)) rfl (fun _ _ => rfl) ⟨hf.2, p2⟩
    · simp only [State.advance, hq, injected_false, State.stepAsid, hx, hlo]; rfl
    · unfold State.inFlight; rw [e]; rfl
  | tables b =>
    obtain rfl : b = false := hf.1
    have g := stepped_progress hl (.tables true)
    have e := record_progress hl (.tables true)
    have site := h.next g.acts (late (by decide) .tables) (by rw [e]; exact hw)
      (by rw [e]; exact nofun)
    obtain ⟨v, hv⟩ : ∃ v, s.vm.other (.reset (s.processRef w)) = some v :=
      ⟨_, ite_eq_left ⟨⟨by rw [vm_resolve hs ho]; rfl, by rw [hi]; exact p1⟩, by
        rw [hi]; exact hf.2⟩⟩
    obtain ⟨-, rfl⟩ := Vm.OtherLemmas.other_reset hv
    rw [hi] at hv
    obtain ⟨g1, g2, g3⟩ := space_run (s := s.setProgress w (.tables true)) hls
      fun x => { x with leaves := [], tables := 1, reset := true }
    refine fin (z := (s.setProgress w (.tables true), .plan (.reset (s.spaceAt w).tables))) ?_
      ((afterPlans_next ((site.acknowledge ?_).2.1 true _ (by rw [e]) hv)).trans
        (afterPlans_done nofun)) ((g.trans g1).trans (stepped_progress (by exact site.lt) .frames))
      .tables
      ((record_progress site.lt _).trans (congrArg (fun r : Record =>
        { r with progress := some .frames }) e)) rfl g2 (still g3 ⟨hf.2, p2⟩)
    · simp only [State.advance, hq, injected_false]; rfl
    · unfold State.inFlight; rw [e]; rfl
  | frames =>
    obtain ⟨⟨v, y⟩, hv⟩ := Vm.OperationLemmas.revokeStep_total k12.2.2.2.1
      (p := s.processRef w) (by rw [vm_resolve hs ho]; rfl)
      (by
        have h7 : (s.vm.spaceAt w).head.inFlight = false := hf.2
        rw [hi]; simpa [Vm.Regions.inFlight] using h7)
    obtain ⟨-, -, -, ⟨-, rfl, rfl⟩ | ⟨b, rest, hch, rfl, rfl⟩⟩ :=
      Vm.OperationLemmas.revokeStep_ok k12.2.2.2.1 hv <;>
    rw [hi] at hv
    · obtain ⟨g1, g2, g3⟩ := space_run hls fun x => { x with head := .new }
      refine fin (z := (_, .again)) ?_ (afterPlans_done nofun)
        (g1.trans (stepped_progress (by exact hl) .release)) .frames (record_progress hl _) rfl g2
        (still g3 ⟨rfl, p2⟩)
      simp only [State.advance, hq, State.stepFrames, hv]
    · obtain ⟨g1, g2, g3⟩ := space_run hls
        (withCursor · (some (.revoke b.frame Vm.RELEASE_BATCH)))
      rw [hi] at hch
      replace hch : s.pool.chainAt w = b :: rest := hch
      obtain ⟨z, z1, z2, z3, z4, z5, z6⟩ := frames_run 64 63 (by decide) (h.next g1.acts
        (late (by decide) (.frame hv)) hw (by
          rw [show ((s.putVm _).recordAt w).progress = some .frames from hq]; exact nofun)) hq
        (congrArg (fun z : Vm.Space => z.head.cursor) g3)
      have er : z.recordAt w = s.recordAt w := by unfold State.recordAt; rw [z3]; rfl
      have g := g1.trans z2
      refine h.completes hQ ?_ z1 nofun (quiet_of hQ g.acts.records (by rw [er, hq]; rfl)
        (fun j hj => (z6 j hj).trans (g2 j hj))
        ⟨z5.1, z5.2.trans ((congrArg (fun z : Vm.Space => z.untaken) g3 :).trans p2)⟩) g
        (g.lt (stage_ne hw) (er ▸ .refl _ _)
          (.inr (.inr (.inr (.inr (.inr ⟨by rw [er, hg]; decide, ?_⟩))))))
      · simp only [State.advance, hq, State.stepFrames, hv]
      · rw [z4, List.length_drop, show (s.putVm (s.vm.changeSpace w _)).pool = s.pool from rfl,
          hch, List.length_cons]
        unfold batches; omega
  | release =>
    obtain ⟨x, hx⟩ := heldSpace_ok k9 ho (by rw [hg]; decide)
    have hA : Acts s { s with
        asids := s.asids.modify (x.asid - 1) ({ · with held := false })
        addressSpaces := s.addressSpaces.set w none } w := by
      apply acts_of_processes <;> rfl
    refine fin (z := (_, .again)) ?_ (afterPlans_done nofun) (Stepped.trans ⟨hA,
      fades_of_sheds hA (Sheds.refl _) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (fun _ => .inl rfl) id,
      fun _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩ (stepped_progress (by exact hl)
      .children)) .release
      (record_progress hl _) rfl (fun _ _ => rfl) ⟨hf.2, p2⟩
    simp only [State.advance, hq, injected_false, State.stepRelease, hx]; rfl
  | children =>
    have er : (s.stepDead w).recordAt w = { s.recordAt w with state := .dead, progress := none } :=
      (recordAt_modifyRecord hl _ w).trans (ite_eq_left rfl)
    have g : Stepped s (s.stepDead w) w := stepped_record s w (fun _ => ⟨rfl, rfl, rfl, rfl⟩)
      fun e => absurd ((congrArg Record.state er).symm.trans e) (by simp)
    have g11 : ((s.stepDead w).recordAt w).stage = 11 := by rw [er]; rfl
    have hy : ∀ plan, (if w = t then Step.done else .again) ≠ .plan plan := fun _ => by
      split <;> exact nofun
    refine h.completes hQ (z := (s.stepDead w, _)) ?_ (afterPlans_done hy) hy
      (quiet_of hQ g.acts.records (by rw [er]; rfl) (fun _ _ => rfl) ⟨hf.2, p2⟩) g
      (g.lt (stage_ne hw) ⟨by rw [g11, hg]; decide, ?_, fun n k e => ?_⟩ (.inl g11))
    · simp only [State.advance, hq, injected_false]
    · rw [er]; simp [scanSteps, scansLeft, Record.stage, hw, hq, Progress.stage]
    · simp only [Record.passed, g11, hg, Progress.stage, Progress.beyond, hq, Option.any_some,
        Bool.and_false, Bool.or_false, decide_eq_true_eq] at e ⊢
      simp only [show n < 11 by omega, decide_true, Bool.true_or]
  | _ => exact absurd h6 (by simp [Progress.stage])

end Krepi.Proofs.Lifecycle.LateLemmas
