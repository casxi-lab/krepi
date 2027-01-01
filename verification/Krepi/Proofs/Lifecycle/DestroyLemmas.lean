module

public import Krepi.Proofs.Lifecycle.ReleaseLemmas
public import Krepi.Proofs.Lifecycle.TableLemmas
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.Ipc.IpcStateLemmas
import Krepi.Proofs.Lifecycle.DrainLemmas
import Krepi.Proofs.Lifecycle.LeaveLemmas
import Krepi.Proofs.Lifecycle.ResetLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: a step of a destruction as a whole

- `destroyStep_worked`, `kill_worked`: a successful `destroy_step` or `kill` has done one of the
  things of `Worked` on the process that the descent reaches, by the state of that process; `kill`
  of the root or of a dead target has done nothing.
- `kill_holds`, `destroyStep_holds`: both entries keep the invariants (`Keeps`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.DestroyLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Objects (ObjectRef)
open Krepi.SpecProperties.Lifecycle (objectOf)
open Krepi.Proofs.BudgetLedger (exc_bind_ok exc_pure_ok)
open Krepi.Proofs.Ipc.IpcStateLemmas (ipc_map_ok)
open Krepi.Proofs.Lifecycle.FrameLemmas Krepi.Proofs.Lifecycle.DescentLemmas
open Krepi.Proofs.Lifecycle.EntryLemmas Krepi.Proofs.Lifecycle.ReapLemmas
open Krepi.Proofs.Lifecycle.FadesLemmas

variable {s s' : State} {w : Nat} {p : ObjectRef} {now : UInt64} {x : Step}

/-! ## The process that a step works on -/

/-- What a successful step of a destruction has done on the process of slot `w`, by the state of
that process: its end by a kill, one step of its phase, or its release by its owner. -/
inductive Worked (s s' : State) (w : Nat) (now : UInt64) (x : Step) : Prop
  | leave : (s.recordAt w).state = .alive → s.ownerAt .process w ≠ some .kernel →
      s.leave w .kill now false = .ok s' → Worked s s' w now x
  | advance {t : Nat} {q : Progress} : (s.recordAt w).state = .dying →
      (s.recordAt w).progress = some q → Advanced s t w now q s' x → Worked s s' w now x
  | release {t u : Nat} {o : ObjectRef} : (s.recordAt w).state = .dead →
      Reaped s s' w t u o now → Worked s s' w now x

/-- **What a successful `destroy_step` has done**, on the process that the statements name. -/
theorem destroyStep_worked (hs : s.Holds) (hq : s.Quiet)
    (h : s.destroyStep p now false = .ok (s', x)) :
    s.occupied .process (s.workerOf p) = true ∧ s.below (s.workerOf p) = none ∧
      Worked s s' (s.workerOf p) now x := by
  unfold State.destroyStep at h
  obtain ⟨t, ht, h⟩ := exc_bind_ok.1 h
  obtain ⟨r, hr, h⟩ := exc_bind_ok.1 h
  obtain ⟨hd, hw, hk, htop⟩ := (dying_descend hs ht).2 r hr
  have hf := inFlight_false hq r.process
  rw [← hw]
  refine ⟨hd.occupied, hd.below, ?_⟩
  cases hst : (s.recordAt r.process).state with
  | dying =>
    simp only [hf, hst, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, hp, ha⟩ := advance_ok h
    exact .advance hst hp ha
  | alive =>
    cases ha : r.above with
    | none => exact absurd (hst.symm.trans (htop ha)) (by simp)
    | some o =>
      simp only [hf, hst, ha, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, -, hl, -⟩ := killed_ok.1 h
      exact .leave hst hk hl
  | dead =>
    cases ha : r.above with
    | none => exact absurd (hst.symm.trans (htop ha)) (by simp)
    | some o =>
      simp only [hf, hst, ha, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨ho, -, hw⟩ := hd.above o ha
      obtain ⟨_, h', e⟩ := ipc_map_ok.1 (injected_ok.1 h).2
      cases e
      have hn : (s.processRef o).slot.toNat = o := refAt_slot (occupied_lt ho)
      obtain ⟨t, u, R⟩ := ReleaseLemmas.reaped_of_release hs hst hw (by rw [hn]; exact h')
      exact .release hst R

/-- **What a successful `kill` has done**: nothing for the root and for a dead target, and
otherwise one of the things of `Worked` on the process that the statements name. -/
theorem kill_worked (hs : s.Holds) (hq : s.Quiet) {c : Ipc.Party} {hd : UInt64}
    (h : s.kill c hd now false = .ok (s', x)) (hp : objectOf s c.process hd = p) :
    (s.isRoot p = true ∨ (s.recordAt p.slot.toNat).state = .dead) ∧ s' = s ∨
      (s.isRoot p = false ∧ (s.recordAt p.slot.toNat).state ≠ .dead) ∧
        s.occupied .process (s.workerOf p) = true ∧ s.below (s.workerOf p) = none ∧
          Worked s s' (s.workerOf p) now x := by
  unfold State.kill at h
  obtain ⟨_, hl, h⟩ := exc_bind_ok.1 h
  obtain rfl := hp.symm.trans (LeaveLemmas.objectOf_lookup hl)
  have hv : s.live p = true := (live_eq_named p).trans (lookup_ok hl rfl)
  cases hr : s.isRoot p with
  | true =>
    simp only [hr, ↓reduceIte] at h
    exact .inl ⟨.inl rfl, (Prod.mk.inj (exc_pure_ok.1 h)).1.symm⟩
  | false =>
    cases hst : (s.recordAt p.slot.toNat).state with
    | alive =>
      simp only [hr, hst, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, -, hl, -⟩ := killed_ok.1 h
      have ho := (processRef_of_live hv).2.2
      have hw : s.workerOf p = p.slot.toNat := by
        have hn : (s.recordAt p.slot.toNat).progress = none := by
          cases e : (s.recordAt p.slot.toNat).progress with
          | none => rfl
          | some q => exact absurd (hst.symm.trans (dying_of_progress hs.2.1 ho e)) (by decide)
        unfold State.workerOf
        cases s.table.capacity .process with
        | zero => rfl
        | succ n => simp only [State.workerFrom, hn]
      rw [hw]
      refine .inr ⟨⟨rfl, by decide⟩, ho, by simp [State.below, hst], .leave hst (fun e => ?_) hl⟩
      simp only [State.isRoot, hv, e, beq_self_eq_true, Bool.and_self] at hr
      cases hr
    | dying =>
      simp only [hr, hst, Bool.false_eq_true, ↓reduceIte] at h
      exact .inr ⟨⟨rfl, by decide⟩, destroyStep_worked hs hq h⟩
    | dead =>
      simp only [hr, hst, Bool.false_eq_true, ↓reduceIte] at h
      exact .inl ⟨.inr rfl, (Prod.mk.inj (exc_pure_ok.1 h)).1.symm⟩

/-! ## The invariants -/

/-- **A step on one process of a destruction keeps the invariants.** -/
theorem Worked.keeps (hs : s.Holds) (hq : s.Quiet) (ho : s.occupied .process w = true)
    (hb : s.below w = none) (h : Worked s s' w now x) : Keeps s s' := by
  have all : s'.Holds → Keeps s s' := fun h => ⟨(Keeps.same h).1, fun _ => h⟩
  cases h with
  | leave ha hk h => exact LeaveLemmas.leave_holds hs hq ho ha hk h
  | release _ R => exact all (ReleaseLemmas.release_holds hs R)
  | @advance t q hd hp h =>
    have early := fun h4 => DrainLemmas.drains_holds hs ho hp h4 h
    have late := fun h6 h10 => all (ResetLemmas.late_holds hs ho hp h6 h10 h)
    cases q with
    | devices | endpoints _ | bindings _ | notifications _ =>
      exact early (by simp [Progress.stage])
    | asid _ | tables _ | frames | release =>
      exact late (by simp [Progress.stage]) (by simp [Progress.stage])
    | table _ => exact TableLemmas.table_holds hs ho hp h
    | children =>
      cases h
      have hc : (s.recordAt w).firstChild = none := by
        simpa only [State.below, hd, hp, beq_self_eq_true, Bool.and_self, ↓reduceIte] using hb
      have K := ResetLemmas.dead_holds hs ho hp
      exact ⟨K.1, fun parts => K.2 parts hc⟩

/-- **`kill` keeps the invariants**: nine of the twelve, and all of them from a state that
satisfies `State.PartsHold`. -/
theorem kill_holds (hs : s.Holds) (h : State.StepBy .kill s s') : Keeps s s' := by
  obtain ⟨c, hc, hp, h⟩ := h
  cases c with
  | kill c hd now =>
    obtain ⟨⟨_, x⟩, h', rfl⟩ := ipc_map_ok.1 h
    rcases kill_worked hs hp.2 h' rfl with ⟨-, rfl⟩ | ⟨-, ho, hb, W⟩
    · exact .same hs
    · exact W.keeps hs hp.2 ho hb
  | _ => cases hc

/-- **`destroy_step` keeps the invariants**: nine of the twelve, and all of them from a state that
satisfies `State.PartsHold`. -/
theorem destroyStep_holds (hs : s.Holds) (h : State.StepBy .destroyStep s s') : Keeps s s' := by
  obtain ⟨c, hc, hp, h⟩ := h
  cases c with
  | destroyStep p now =>
    obtain ⟨⟨_, x⟩, h', rfl⟩ := ipc_map_ok.1 h
    obtain ⟨ho, hb, W⟩ := destroyStep_worked hs hp h'
    exact W.keeps hs hp ho hb
  | _ => cases hc

end Krepi.Proofs.Lifecycle.DestroyLemmas
