module

public import Krepi.SpecProperties.Objects.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.ReachableLemmas

/-!
# Objects: proofs of the derived invariant and of the invariants on the reachable states

One theorem for each registered statement of `Krepi.SpecProperties.Objects`
about the derived invariant and the reachable states of the composed layer,
whose type is exactly that statement: the owners that are live leave no
dangling reference on a well-formed state, and every reachable state is
well-formed, keeps the three statements of Conservation and holds no
dangling reference, with no premise but reachability.

Every theorem here is proved, as a restatement of a lemma of
`Krepi.Proofs.Objects.ReachableLemmas`: an induction over the reachable
states from the state after `ObjectTable::new` and the lemma of each
transition. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Objects.Reachable

open Krepi.SpecProperties.Objects

/-- Proves `NoDanglingOfOwnersLive`. -/
public theorem noDanglingOfOwnersLive : NoDanglingOfOwnersLive :=
  fun _ hs ho => reachable_noDangling hs ho

/-- Proves `ReachableWellFormed`. -/
public theorem reachableWellFormed : ReachableWellFormed :=
  fun _ h => (reachable_holds h).1

/-- Proves `ReachableUsagesOwned`. -/
public theorem reachableUsagesOwned : ReachableUsagesOwned :=
  fun _ h => ⟨(reachable_holds h).2.1, (reachable_holds h).2.2.2.2.2.2.1⟩

/-- Proves `ReachableUsagesAllocated`. -/
public theorem reachableUsagesAllocated : ReachableUsagesAllocated :=
  fun _ h => (reachable_holds h).2.2.2.2.2.2.2.1

/-- Proves `ReachableLimitsConserved`. -/
public theorem reachableLimitsConserved : ReachableLimitsConserved :=
  fun _ h => (reachable_holds h).2.2.2.2.2.2.2.2

/-- Proves `ReachableNoDangling`. -/
public theorem reachableNoDangling : ReachableNoDangling :=
  fun _ h => reachable_noDangling (reachable_holds h).1 (reachable_holds h).2.1

end Krepi.Proofs.Objects.Reachable
