module

public import Krepi.SpecProperties.Capabilities.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.ComposedKernelLemmas
import Krepi.Proofs.Capabilities.ComposedEntryLemmas

/-!
# Capabilities: the reachable states of the composed layer

By induction on `Composed.Reachable`, every reachable state is well-formed and
holds the invariants of the composed layer (`reachable_inv`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Capabilities.ComposedReachableLemmas

open Krepi.Spec.Capabilities

/-- Every reachable state is well-formed and holds the invariants of the composed layer. -/
theorem reachable_inv {c : Composed} (h : Composed.Reachable c) : c.WellFormed ∧ c.Holds := by
  induction h with
  | init ht hc =>
    exact ⟨ComposedKernelLemmas.composedInit_wellFormed ht hc,
      ComposedKernelLemmas.composedInit_holds ht hc⟩
  | step _ hs ih =>
    obtain ⟨_, hs⟩ := hs
    exact ComposedEntryLemmas.apply_keeps ih.1 ih.2 hs

theorem reachable_wellFormed {c : Composed} (h : Composed.Reachable c) : c.WellFormed :=
  (reachable_inv h).1

theorem reachable_holds {c : Composed} (h : Composed.Reachable c) : c.Holds :=
  (reachable_inv h).2

end Krepi.Proofs.Capabilities.ComposedReachableLemmas
