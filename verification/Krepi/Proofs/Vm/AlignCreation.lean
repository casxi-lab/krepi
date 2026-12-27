module

public import Krepi.SpecProperties.Vm.AlignCreation
import Krepi.Proofs.Vm.CreationLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: proofs of the alignment with the creation of a process

One theorem for each statement of `Krepi.SpecProperties.Vm.AlignCreation`,
whose type is exactly that statement, in the order of that module: the takes
of a creation succeed and leave as many free frames as the creation counts;
and the chain of the child gives the frames of its private pages in the order
of its plans.

Every theorem here is proved, from `CreationLemmas`. No proof module imports
this one; lemmas that several proof modules share are in modules of their own
that hold no registered theorem. Mathlib is imported so that the gate counts
the heartbeats of each theorem. No feature document covers the component, so
the theorems name no feature ID.
-/

namespace Krepi.Proofs.Vm.AlignCreation

open Krepi.SpecProperties.Vm
open Krepi.Proofs.Vm.CreationLemmas

/-- Proves `TakesMatchCreation`. -/
public theorem takesMatchCreation : TakesMatchCreation := by
  refine ⟨fun _ _ _ _ _ _ h e => spawn_awaits h e, fun c c' _ _ _ _ _ _ e => ?_⟩
  obtain ⟨staged, hs, hn, hc⟩ := commit_counts e
  refine ⟨staged, hs, fun s child h hf ⟨hr, hi, hl, hu⟩ => ?_⟩
  have hn := hf.symm ▸ hn
  obtain ⟨r, e1, e2, e3, e4, e5, e6, e7⟩ := takes_ok h hr hi hu hn
  rw [hl, List.append_nil] at e4
  refine ⟨r, e1, List.length_take_of_le hn, e2, e3, e4, e5, e6, e7, ?_⟩
  rw [hc, ← hf]
  exact (congrArg List.length e3).trans List.length_drop

/-- Proves `PrivatePagesInOrder`. -/
public theorem privatePagesInOrder : PrivatePagesInOrder := by
  refine fun s h => ⟨fun _ _ _ _ hq => next_of_chain h hq, fun _ hn => next_eq_none hn,
    fun i plan limits hl => commitPlans_named (fun k => ?_) plan limits hl⟩
  rw [List.getElem?_map, List.getElem?_map]
  cases e : (s.pool.chainAt i)[k]? with
  | none =>
    rw [List.getElem?_eq_none (Nat.le_succ_of_le (List.getElem?_eq_none_iff.1 e))]
    rfl
  | some q => exact next_of_chain h e

end Krepi.Proofs.Vm.AlignCreation
