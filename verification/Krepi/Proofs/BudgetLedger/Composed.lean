module

public import Krepi.SpecProperties.BudgetLedger.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.BudgetLedger.ComposedInitLemmas
import Krepi.Proofs.BudgetLedger.ComposedBootLemmas
import Krepi.Proofs.BudgetLedger.ComposedSpawnLemmas
import Krepi.Proofs.BudgetLedger.ComposedReapLemmas
import Krepi.Proofs.BudgetLedger.DeliverLemmas
import Krepi.Proofs.BudgetLedger.FinishLemmas
import Krepi.Proofs.BudgetLedger.AccountLemmas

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
public theorem composedInitWellFormed : ComposedInitWellFormed :=
  fun _ _ _ _ _ _ _ _ ht hl => (composedInit_keeps ht hl).1

/-- Proves `ComposedInitFreeCleared`. -/
public theorem composedInitFreeCleared : ComposedInitFreeCleared :=
  fun _ _ _ _ _ _ _ _ ht hl => (composedInit_keeps ht hl).2.2.1

/-- Proves `ComposedInitCreatorsLive`. -/
public theorem composedInitCreatorsLive : ComposedInitCreatorsLive :=
  fun _ _ _ _ _ _ _ _ ht hl => (composedInit_keeps ht hl).2.2.2.1

/-- Proves `ComposedInitLoansMatch`. -/
public theorem composedInitLoansMatch : ComposedInitLoansMatch :=
  fun _ _ _ _ _ _ _ _ ht hl => (composedInit_keeps ht hl).2.2.2.2

/-- Proves `BootRootWellFormed`. -/
public theorem bootRootWellFormed : BootRootWellFormed :=
  fun _ _ hw h => bootRoot_stepBy_wellFormed hw h

/-- Proves `BootRootConserved`. -/
public theorem bootRootConserved : BootRootConserved :=
  fun _ _ hw hh h => (bootRoot_stepBy_keeps hw hh h).2.1.1

/-- Proves `BootRootHoldingsByClass`. -/
public theorem bootRootHoldingsByClass : BootRootHoldingsByClass :=
  fun _ _ hw hh h => (bootRoot_stepBy_keeps hw hh h).2.1.2.1

/-- Proves `BootRootFreeCleared`. -/
public theorem bootRootFreeCleared : BootRootFreeCleared :=
  fun _ _ hw hh h => (bootRoot_stepBy_keeps hw hh h).2.2.1

/-- Proves `BootRootCreatorsLive`. -/
public theorem bootRootCreatorsLive : BootRootCreatorsLive :=
  fun _ _ hw hh h => (bootRoot_stepBy_keeps hw hh h).2.2.2.1

/-- Proves `BootRootLoansMatch`. -/
public theorem bootRootLoansMatch : BootRootLoansMatch :=
  fun _ _ hw hh h => (bootRoot_stepBy_keeps hw hh h).2.2.2.2

/-- Proves `SpawnWellFormed`. -/
public theorem spawnWellFormed : SpawnWellFormed :=
  fun _ _ hw h => spawn_stepBy_wellFormed hw h

/-- Proves `SpawnConserved`. -/
public theorem spawnConserved : SpawnConserved :=
  fun _ _ hw hh h => (spawn_stepBy_keeps hw hh h).2.1.1

/-- Proves `SpawnHoldingsByClass`. -/
public theorem spawnHoldingsByClass : SpawnHoldingsByClass :=
  fun _ _ hw hh h => (spawn_stepBy_keeps hw hh h).2.1.2.1

/-- Proves `SpawnFreeCleared`. -/
public theorem spawnFreeCleared : SpawnFreeCleared :=
  fun _ _ hw hh h => (spawn_stepBy_keeps hw hh h).2.2.1

/-- Proves `SpawnCreatorsLive`. -/
public theorem spawnCreatorsLive : SpawnCreatorsLive :=
  fun _ _ hw hh h => (spawn_stepBy_keeps hw hh h).2.2.2.1

/-- Proves `SpawnLoansMatch`. -/
public theorem spawnLoansMatch : SpawnLoansMatch :=
  fun _ _ hw hh h => (spawn_stepBy_keeps hw hh h).2.2.2.2

/-- Proves `ReapWellFormed`. -/
public theorem reapWellFormed : ReapWellFormed :=
  fun _ _ hw h => reap_stepBy_wellFormed hw h

/-- Proves `ReapConserved`. -/
public theorem reapConserved : ReapConserved :=
  fun _ _ hw hh h => (reap_stepBy_keeps hw hh h).2.1.1

/-- Proves `ReapHoldingsByClass`. -/
public theorem reapHoldingsByClass : ReapHoldingsByClass :=
  fun _ _ hw hh h => (reap_stepBy_keeps hw hh h).2.1.2.1

/-- Proves `ReapFreeCleared`. -/
public theorem reapFreeCleared : ReapFreeCleared :=
  fun _ _ hw hh h => (reap_stepBy_keeps hw hh h).2.2.1

/-- Proves `ReapCreatorsLive`. -/
public theorem reapCreatorsLive : ReapCreatorsLive :=
  fun _ _ hw hh h => (reap_stepBy_keeps hw hh h).2.2.2.1

/-- Proves `ReapLoansMatch`. -/
public theorem reapLoansMatch : ReapLoansMatch :=
  fun _ _ hw hh h => (reap_stepBy_keeps hw hh h).2.2.2.2

/-- Proves `DeliverWellFormed`. -/
public theorem deliverWellFormed : DeliverWellFormed := fun _ _ hw hs =>
  deliver_stepBy_wellFormed hw hs

/-- Proves `DeliverConserved`. -/
public theorem deliverConserved : DeliverConserved := fun _ _ hw hh hs =>
  (deliver_stepBy_keeps hw hh hs).2.1.1

/-- Proves `DeliverHoldingsByClass`. -/
public theorem deliverHoldingsByClass : DeliverHoldingsByClass := fun _ _ hw hh hs =>
  (deliver_stepBy_keeps hw hh hs).2.1.2.1

/-- Proves `DeliverFreeCleared`. -/
public theorem deliverFreeCleared : DeliverFreeCleared := fun _ _ hw hh hs =>
  (deliver_stepBy_keeps hw hh hs).2.2.1

/-- Proves `DeliverCreatorsLive`. -/
public theorem deliverCreatorsLive : DeliverCreatorsLive := fun _ _ hw hh hs =>
  (deliver_stepBy_keeps hw hh hs).2.2.2.1

/-- Proves `DeliverLoansMatch`. -/
public theorem deliverLoansMatch : DeliverLoansMatch := fun _ _ hw hh hs =>
  (deliver_stepBy_keeps hw hh hs).2.2.2.2

/-- Proves `FinishWellFormed`. -/
public theorem finishWellFormed : FinishWellFormed := fun _ _ hw hs =>
  finish_stepBy_wellFormed hw hs

/-- Proves `FinishConserved`. -/
public theorem finishConserved : FinishConserved := fun _ _ hw hh hs =>
  (finish_stepBy_keeps hw hh hs).2.1.1

/-- Proves `FinishHoldingsByClass`. -/
public theorem finishHoldingsByClass : FinishHoldingsByClass := fun _ _ hw hh hs =>
  (finish_stepBy_keeps hw hh hs).2.1.2.1

/-- Proves `FinishFreeCleared`. -/
public theorem finishFreeCleared : FinishFreeCleared := fun _ _ hw hh hs =>
  (finish_stepBy_keeps hw hh hs).2.2.1

/-- Proves `FinishCreatorsLive`. -/
public theorem finishCreatorsLive : FinishCreatorsLive := fun _ _ hw hh hs =>
  (finish_stepBy_keeps hw hh hs).2.2.2.1

/-- Proves `FinishLoansMatch`. -/
public theorem finishLoansMatch : FinishLoansMatch := fun _ _ hw hh hs =>
  (finish_stepBy_keeps hw hh hs).2.2.2.2

/-- Proves `AccountWellFormed`. -/
public theorem accountWellFormed : AccountWellFormed := fun _ _ hw hs =>
  account_stepBy_wellFormed hw hs

/-- Proves `AccountConserved`. -/
public theorem accountConserved : AccountConserved := fun _ _ hw hh hs =>
  (account_stepBy_keeps hw hh hs).2.1.1

/-- Proves `AccountHoldingsByClass`. -/
public theorem accountHoldingsByClass : AccountHoldingsByClass := fun _ _ hw hh hs =>
  (account_stepBy_keeps hw hh hs).2.1.2.1

/-- Proves `AccountFreeCleared`. -/
public theorem accountFreeCleared : AccountFreeCleared := fun _ _ hw hh hs =>
  (account_stepBy_keeps hw hh hs).2.2.1

/-- Proves `AccountCreatorsLive`. -/
public theorem accountCreatorsLive : AccountCreatorsLive := fun _ _ hw hh hs =>
  (account_stepBy_keeps hw hh hs).2.2.2.1

/-- Proves `AccountLoansMatch`. -/
public theorem accountLoansMatch : AccountLoansMatch := fun _ _ hw hh hs =>
  (account_stepBy_keeps hw hh hs).2.2.2.2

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
