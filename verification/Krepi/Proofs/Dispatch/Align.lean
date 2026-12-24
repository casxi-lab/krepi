module

public import Krepi.SpecProperties.Dispatch.Align
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Dispatch.StopsLemmas

/-!
# Dispatch: proofs of the alignment with the budget ledger

One theorem for each statement of `Krepi.SpecProperties.Dispatch.Align`,
whose type is exactly that statement, in the order of that module: a stop is
one charge of the composed layer of the budget ledger, nothing is charged
without a stop, and the ledger stays reachable.

Every theorem here is proved, by the cases of the CPU, with or without a
dispatch, and of that dispatch, due or not, from the lemmas of
`Krepi.Proofs.Dispatch.StopsLemmas`: what a stop and a return give in each
case, and that on a reachable state the layer admits the step of a charge
that the ledger accepts; the parts about `choose` and about a refused charge
follow from the definitions. No proof module imports this one; lemmas that
several proof modules share go into modules of their own that hold no
registered theorem. Mathlib is imported so that the gate counts the
heartbeats of each theorem. No feature document covers the component, so the
theorems name no feature ID.
-/

namespace Krepi.Proofs.Dispatch.Align

open Krepi.SpecProperties.Dispatch
open Krepi.Spec.Dispatch
open Krepi.Spec.BudgetLedger (Composed)

/-- Proves `StopProjects`. -/
public theorem stopProjects : StopProjects := by
  intro c d now hr hc
  refine ⟨fun k hk => ?_, stopOrContinue_due hc⟩
  rw [stop_running hc hk]
  refine ⟨fun c' => ?_, fun e he => ?_⟩
  · rw [endDispatch_ok, apply_charge_ok hr]
  · simp [Cpu.endDispatch, he]

/-- Proves `ContinueProjects`. -/
public theorem continueProjects : ContinueProjects := by
  intro c now
  refine ⟨fun hc => ⟨stopOrContinue_idle hc, stop_idle hc⟩,
    fun d hc hd => ⟨stopOrContinue_notDue hc hd, preempt_notDue hc hd⟩,
    fun thread owner deadline => ⟨fun hc => ?_, fun hc => ?_⟩⟩
  · simp [Cpu.choose, hc]
  · obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 hc
    simp [Cpu.choose, hd]

/-- Proves `StopReachable`. -/
public theorem stopReachable : StopReachable := by
  intro c now hr
  have hs : ∀ (k : Stop) (c' : Cpu), c.stop k now = .ok c' → Composed.Reachable c'.ledger := by
    intro k c' h
    cases hc : c.current with
    | none => exact absurd h (by simp [stop_idle hc])
    | some d =>
      by_cases hk : k = .preempt → Due c d now
      · rw [stop_running hc hk, endDispatch_ok, ← apply_charge_ok hr] at h
        exact .step hr ⟨_, h.1⟩
      · obtain ⟨rfl, hd⟩ := Classical.not_imp.1 hk
        exact absurd h (by simp [preempt_notDue hc hd])
  refine ⟨hs, fun c' h => ?_, fun thread owner deadline c' h => ?_⟩
  · cases hc : c.current with
    | none =>
      obtain rfl := Except.ok.inj ((stopOrContinue_idle hc).symm.trans h)
      exact hr
    | some d =>
      by_cases hd : Due c d now
      · exact hs _ _ ((stopOrContinue_due hc hd).symm.trans h)
      · obtain rfl := Except.ok.inj ((stopOrContinue_notDue hc hd).symm.trans h)
        exact hr
  · cases hc : c.current with
    | none =>
      simp only [Cpu.choose, hc, Except.ok.injEq] at h
      subst h
      exact hr
    | some d => simp [Cpu.choose, hc] at h

end Krepi.Proofs.Dispatch.Align
