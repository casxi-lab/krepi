module

public import Krepi.SpecProperties.BudgetLedger.Invariants
import Mathlib.Util.CountHeartbeats

/-!
# Budget ledger: proofs about the composed layer

One theorem for each registered statement of
`Krepi.SpecProperties.BudgetLedger.Invariants` about the composed layer,
whose type is exactly that statement, in the order of that module: the
establishment of its invariants by the state after `ObjectTable::new` and
`Ledger::new`; for each of the boot of the root, `spawn`, `reap`,
`deliver`, `finish` and `account`, that it keeps the state well-formed and
that it keeps Conservation, the holdings by class and the three rules of
the composition; and the invariants on every reachable state. This module
does not import the proofs of the invariants of the entries.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.BudgetLedger.Composed

open Krepi.SpecProperties.BudgetLedger

/-- Proves `ComposedInitWellFormed`. -/
public theorem composedInitWellFormed : ComposedInitWellFormed := by
  sorry

/-- Proves `ComposedInitFreeCleared`. -/
public theorem composedInitFreeCleared : ComposedInitFreeCleared := by
  sorry

/-- Proves `ComposedInitCreatorsLive`. -/
public theorem composedInitCreatorsLive : ComposedInitCreatorsLive := by
  sorry

/-- Proves `ComposedInitLoansMatch`. -/
public theorem composedInitLoansMatch : ComposedInitLoansMatch := by
  sorry

/-- Proves `BootRootWellFormed`. -/
public theorem bootRootWellFormed : BootRootWellFormed := by
  sorry

/-- Proves `BootRootConserved`. -/
public theorem bootRootConserved : BootRootConserved := by
  sorry

/-- Proves `BootRootHoldingsByClass`. -/
public theorem bootRootHoldingsByClass : BootRootHoldingsByClass := by
  sorry

/-- Proves `BootRootFreeCleared`. -/
public theorem bootRootFreeCleared : BootRootFreeCleared := by
  sorry

/-- Proves `BootRootCreatorsLive`. -/
public theorem bootRootCreatorsLive : BootRootCreatorsLive := by
  sorry

/-- Proves `BootRootLoansMatch`. -/
public theorem bootRootLoansMatch : BootRootLoansMatch := by
  sorry

/-- Proves `SpawnWellFormed`. -/
public theorem spawnWellFormed : SpawnWellFormed := by
  sorry

/-- Proves `SpawnConserved`. -/
public theorem spawnConserved : SpawnConserved := by
  sorry

/-- Proves `SpawnHoldingsByClass`. -/
public theorem spawnHoldingsByClass : SpawnHoldingsByClass := by
  sorry

/-- Proves `SpawnFreeCleared`. -/
public theorem spawnFreeCleared : SpawnFreeCleared := by
  sorry

/-- Proves `SpawnCreatorsLive`. -/
public theorem spawnCreatorsLive : SpawnCreatorsLive := by
  sorry

/-- Proves `SpawnLoansMatch`. -/
public theorem spawnLoansMatch : SpawnLoansMatch := by
  sorry

/-- Proves `ReapWellFormed`. -/
public theorem reapWellFormed : ReapWellFormed := by
  sorry

/-- Proves `ReapConserved`. -/
public theorem reapConserved : ReapConserved := by
  sorry

/-- Proves `ReapHoldingsByClass`. -/
public theorem reapHoldingsByClass : ReapHoldingsByClass := by
  sorry

/-- Proves `ReapFreeCleared`. -/
public theorem reapFreeCleared : ReapFreeCleared := by
  sorry

/-- Proves `ReapCreatorsLive`. -/
public theorem reapCreatorsLive : ReapCreatorsLive := by
  sorry

/-- Proves `ReapLoansMatch`. -/
public theorem reapLoansMatch : ReapLoansMatch := by
  sorry

/-- Proves `DeliverWellFormed`. -/
public theorem deliverWellFormed : DeliverWellFormed := by
  sorry

/-- Proves `DeliverConserved`. -/
public theorem deliverConserved : DeliverConserved := by
  sorry

/-- Proves `DeliverHoldingsByClass`. -/
public theorem deliverHoldingsByClass : DeliverHoldingsByClass := by
  sorry

/-- Proves `DeliverFreeCleared`. -/
public theorem deliverFreeCleared : DeliverFreeCleared := by
  sorry

/-- Proves `DeliverCreatorsLive`. -/
public theorem deliverCreatorsLive : DeliverCreatorsLive := by
  sorry

/-- Proves `DeliverLoansMatch`. -/
public theorem deliverLoansMatch : DeliverLoansMatch := by
  sorry

/-- Proves `FinishWellFormed`. -/
public theorem finishWellFormed : FinishWellFormed := by
  sorry

/-- Proves `FinishConserved`. -/
public theorem finishConserved : FinishConserved := by
  sorry

/-- Proves `FinishHoldingsByClass`. -/
public theorem finishHoldingsByClass : FinishHoldingsByClass := by
  sorry

/-- Proves `FinishFreeCleared`. -/
public theorem finishFreeCleared : FinishFreeCleared := by
  sorry

/-- Proves `FinishCreatorsLive`. -/
public theorem finishCreatorsLive : FinishCreatorsLive := by
  sorry

/-- Proves `FinishLoansMatch`. -/
public theorem finishLoansMatch : FinishLoansMatch := by
  sorry

/-- Proves `AccountWellFormed`. -/
public theorem accountWellFormed : AccountWellFormed := by
  sorry

/-- Proves `AccountConserved`. -/
public theorem accountConserved : AccountConserved := by
  sorry

/-- Proves `AccountHoldingsByClass`. -/
public theorem accountHoldingsByClass : AccountHoldingsByClass := by
  sorry

/-- Proves `AccountFreeCleared`. -/
public theorem accountFreeCleared : AccountFreeCleared := by
  sorry

/-- Proves `AccountCreatorsLive`. -/
public theorem accountCreatorsLive : AccountCreatorsLive := by
  sorry

/-- Proves `AccountLoansMatch`. -/
public theorem accountLoansMatch : AccountLoansMatch := by
  sorry

/-- Proves `ReachableWellFormed`. -/
public theorem reachableWellFormed : ReachableWellFormed := by
  sorry

/-- Proves `ReachableConserved`. -/
public theorem reachableConserved : ReachableConserved := by
  sorry

/-- Proves `ReachableHoldingsByClass`. -/
public theorem reachableHoldingsByClass : ReachableHoldingsByClass := by
  sorry

/-- Proves `ReachableLoansMatch`. -/
public theorem reachableLoansMatch : ReachableLoansMatch := by
  sorry

end Krepi.Proofs.BudgetLedger.Composed
