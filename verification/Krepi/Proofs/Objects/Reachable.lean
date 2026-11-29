module

public import Krepi.SpecProperties.Objects.Invariants
import Mathlib.Util.CountHeartbeats

/-!
# Objects: proofs of the derived invariant and of the invariants on the reachable states

One theorem for each registered statement of `Krepi.SpecProperties.Objects`
about the derived invariant and the reachable states of the composed layer,
whose type is exactly that statement: the owners that are live leave no
dangling reference on a well-formed state, and every reachable state is
well-formed, keeps the three statements of Conservation and holds no
dangling reference, with no premise but reachability.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Objects.Reachable

open Krepi.SpecProperties.Objects

/-- Proves `NoDanglingOfOwnersLive`. -/
public theorem noDanglingOfOwnersLive : NoDanglingOfOwnersLive := by
  sorry

/-- Proves `ReachableWellFormed`. -/
public theorem reachableWellFormed : ReachableWellFormed := by
  sorry

/-- Proves `ReachableUsagesOwned`. -/
public theorem reachableUsagesOwned : ReachableUsagesOwned := by
  sorry

/-- Proves `ReachableUsagesAllocated`. -/
public theorem reachableUsagesAllocated : ReachableUsagesAllocated := by
  sorry

/-- Proves `ReachableLimitsConserved`. -/
public theorem reachableLimitsConserved : ReachableLimitsConserved := by
  sorry

/-- Proves `ReachableNoDangling`. -/
public theorem reachableNoDangling : ReachableNoDangling := by
  sorry

end Krepi.Proofs.Objects.Reachable
