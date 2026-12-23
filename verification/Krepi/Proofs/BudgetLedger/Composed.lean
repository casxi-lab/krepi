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
import Krepi.Proofs.BudgetLedger.ComposedReachableLemmas

/-!
# Budget ledger: proofs about the composed layer

One theorem for each registered statement of
`Krepi.SpecProperties.BudgetLedger.Invariants` about the composed layer,
whose type is exactly that statement, in the order of that module: the
establishment of its invariants by the state after `ObjectTable::new` and
`Ledger::new`; for each of the boot of the root, `spawn`, `reap`,
`deliver`, `finish` and `account`, that it keeps the state well-formed and
that it keeps Conservation, the holdings by class and the three rules of
the composition; and the invariants on every reachable state.

Every theorem here is proved, as a restatement of lemmas of the helper
modules below `Krepi.Proofs.BudgetLedger`, which hold no registered theorem:
the initial state (`ComposedInitLemmas`), one module for each transition
(`ComposedBootLemmas`, `ComposedSpawnLemmas`, `ComposedReapLemmas`,
`DeliverLemmas`, `FinishLemmas` and `AccountLemmas`), each a conjunction of
the state well-formed and every invariant of the composed layer, and the
reachable states (`ComposedReachableLemmas`), an induction over
`Composed.Reachable` from the initial state and the lemma of each
transition. This module imports no other registered module: the lemmas about
the entries that the transitions use come from helper modules. No proof
module imports this one; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem.
-/

namespace Krepi.Proofs.BudgetLedger.Composed

open Krepi.SpecProperties.BudgetLedger

/-- Proves `ComposedInitWellFormed`. Feature: `krepi.kernel.scheduling`. -/
public theorem composedInitWellFormed : ComposedInitWellFormed :=
  fun _ _ _ _ _ _ _ _ ht hl => (composedInit_keeps ht hl).1

/-- Proves `ComposedInitFreeCleared`. Feature: `krepi.kernel.scheduling`. -/
public theorem composedInitFreeCleared : ComposedInitFreeCleared :=
  fun _ _ _ _ _ _ _ _ ht hl => (composedInit_keeps ht hl).2.2.1

/-- Proves `ComposedInitCreatorsLive`. Feature: `krepi.kernel.scheduling`. -/
public theorem composedInitCreatorsLive : ComposedInitCreatorsLive :=
  fun _ _ _ _ _ _ _ _ ht hl => (composedInit_keeps ht hl).2.2.2.1

/-- Proves `ComposedInitLoansMatch`. Feature: `krepi.kernel.scheduling`. -/
public theorem composedInitLoansMatch : ComposedInitLoansMatch :=
  fun _ _ _ _ _ _ _ _ ht hl => (composedInit_keeps ht hl).2.2.2.2

/-- Proves `BootRootWellFormed`. Feature: `krepi.kernel.scheduling`. -/
public theorem bootRootWellFormed : BootRootWellFormed :=
  fun _ _ hw h => bootRoot_stepBy_wellFormed hw h

/-- Proves `BootRootConserved`. Feature: `krepi.kernel.scheduling`. -/
public theorem bootRootConserved : BootRootConserved :=
  fun _ _ hw hh h => (bootRoot_stepBy_keeps hw hh h).2.1.1

/-- Proves `BootRootHoldingsByClass`. Feature: `krepi.kernel.scheduling`. -/
public theorem bootRootHoldingsByClass : BootRootHoldingsByClass :=
  fun _ _ hw hh h => (bootRoot_stepBy_keeps hw hh h).2.1.2.1

/-- Proves `BootRootFreeCleared`. Feature: `krepi.kernel.scheduling`. -/
public theorem bootRootFreeCleared : BootRootFreeCleared :=
  fun _ _ hw hh h => (bootRoot_stepBy_keeps hw hh h).2.2.1

/-- Proves `BootRootCreatorsLive`. Feature: `krepi.kernel.scheduling`. -/
public theorem bootRootCreatorsLive : BootRootCreatorsLive :=
  fun _ _ hw hh h => (bootRoot_stepBy_keeps hw hh h).2.2.2.1

/-- Proves `BootRootLoansMatch`. Feature: `krepi.kernel.scheduling`. -/
public theorem bootRootLoansMatch : BootRootLoansMatch :=
  fun _ _ hw hh h => (bootRoot_stepBy_keeps hw hh h).2.2.2.2

/-- Proves `SpawnWellFormed`. Feature: `krepi.kernel.scheduling`. -/
public theorem spawnWellFormed : SpawnWellFormed :=
  fun _ _ hw h => spawn_stepBy_wellFormed hw h

/-- Proves `SpawnConserved`. Feature: `krepi.kernel.scheduling`. -/
public theorem spawnConserved : SpawnConserved :=
  fun _ _ hw hh h => (spawn_stepBy_keeps hw hh h).2.1.1

/-- Proves `SpawnHoldingsByClass`. Feature: `krepi.kernel.scheduling`. -/
public theorem spawnHoldingsByClass : SpawnHoldingsByClass :=
  fun _ _ hw hh h => (spawn_stepBy_keeps hw hh h).2.1.2.1

/-- Proves `SpawnFreeCleared`. Feature: `krepi.kernel.scheduling`. -/
public theorem spawnFreeCleared : SpawnFreeCleared :=
  fun _ _ hw hh h => (spawn_stepBy_keeps hw hh h).2.2.1

/-- Proves `SpawnCreatorsLive`. Feature: `krepi.kernel.scheduling`. -/
public theorem spawnCreatorsLive : SpawnCreatorsLive :=
  fun _ _ hw hh h => (spawn_stepBy_keeps hw hh h).2.2.2.1

/-- Proves `SpawnLoansMatch`. Feature: `krepi.kernel.scheduling`. -/
public theorem spawnLoansMatch : SpawnLoansMatch :=
  fun _ _ hw hh h => (spawn_stepBy_keeps hw hh h).2.2.2.2

/-- Proves `ReapWellFormed`. Feature: `krepi.kernel.scheduling`. -/
public theorem reapWellFormed : ReapWellFormed :=
  fun _ _ hw h => reap_stepBy_wellFormed hw h

/-- Proves `ReapConserved`. Feature: `krepi.kernel.scheduling`. -/
public theorem reapConserved : ReapConserved :=
  fun _ _ hw hh h => (reap_stepBy_keeps hw hh h).2.1.1

/-- Proves `ReapHoldingsByClass`. Feature: `krepi.kernel.scheduling`. -/
public theorem reapHoldingsByClass : ReapHoldingsByClass :=
  fun _ _ hw hh h => (reap_stepBy_keeps hw hh h).2.1.2.1

/-- Proves `ReapFreeCleared`. Feature: `krepi.kernel.scheduling`. -/
public theorem reapFreeCleared : ReapFreeCleared :=
  fun _ _ hw hh h => (reap_stepBy_keeps hw hh h).2.2.1

/-- Proves `ReapCreatorsLive`. Feature: `krepi.kernel.scheduling`. -/
public theorem reapCreatorsLive : ReapCreatorsLive :=
  fun _ _ hw hh h => (reap_stepBy_keeps hw hh h).2.2.2.1

/-- Proves `ReapLoansMatch`. Feature: `krepi.kernel.scheduling`. -/
public theorem reapLoansMatch : ReapLoansMatch :=
  fun _ _ hw hh h => (reap_stepBy_keeps hw hh h).2.2.2.2

/-- Proves `DeliverWellFormed`. Feature: `krepi.kernel.scheduling`. -/
public theorem deliverWellFormed : DeliverWellFormed := fun _ _ hw hs =>
  deliver_stepBy_wellFormed hw hs

/-- Proves `DeliverConserved`. Feature: `krepi.kernel.scheduling`. -/
public theorem deliverConserved : DeliverConserved := fun _ _ hw hh hs =>
  (deliver_stepBy_keeps hw hh hs).2.1.1

/-- Proves `DeliverHoldingsByClass`. Feature: `krepi.kernel.scheduling`. -/
public theorem deliverHoldingsByClass : DeliverHoldingsByClass := fun _ _ hw hh hs =>
  (deliver_stepBy_keeps hw hh hs).2.1.2.1

/-- Proves `DeliverFreeCleared`. Feature: `krepi.kernel.scheduling`. -/
public theorem deliverFreeCleared : DeliverFreeCleared := fun _ _ hw hh hs =>
  (deliver_stepBy_keeps hw hh hs).2.2.1

/-- Proves `DeliverCreatorsLive`. Feature: `krepi.kernel.scheduling`. -/
public theorem deliverCreatorsLive : DeliverCreatorsLive := fun _ _ hw hh hs =>
  (deliver_stepBy_keeps hw hh hs).2.2.2.1

/-- Proves `DeliverLoansMatch`. Feature: `krepi.kernel.scheduling`. -/
public theorem deliverLoansMatch : DeliverLoansMatch := fun _ _ hw hh hs =>
  (deliver_stepBy_keeps hw hh hs).2.2.2.2

/-- Proves `FinishWellFormed`. Feature: `krepi.kernel.scheduling`. -/
public theorem finishWellFormed : FinishWellFormed := fun _ _ hw hs =>
  finish_stepBy_wellFormed hw hs

/-- Proves `FinishConserved`. Feature: `krepi.kernel.scheduling`. -/
public theorem finishConserved : FinishConserved := fun _ _ hw hh hs =>
  (finish_stepBy_keeps hw hh hs).2.1.1

/-- Proves `FinishHoldingsByClass`. Feature: `krepi.kernel.scheduling`. -/
public theorem finishHoldingsByClass : FinishHoldingsByClass := fun _ _ hw hh hs =>
  (finish_stepBy_keeps hw hh hs).2.1.2.1

/-- Proves `FinishFreeCleared`. Feature: `krepi.kernel.scheduling`. -/
public theorem finishFreeCleared : FinishFreeCleared := fun _ _ hw hh hs =>
  (finish_stepBy_keeps hw hh hs).2.2.1

/-- Proves `FinishCreatorsLive`. Feature: `krepi.kernel.scheduling`. -/
public theorem finishCreatorsLive : FinishCreatorsLive := fun _ _ hw hh hs =>
  (finish_stepBy_keeps hw hh hs).2.2.2.1

/-- Proves `FinishLoansMatch`. Feature: `krepi.kernel.scheduling`. -/
public theorem finishLoansMatch : FinishLoansMatch := fun _ _ hw hh hs =>
  (finish_stepBy_keeps hw hh hs).2.2.2.2

/-- Proves `AccountWellFormed`. Feature: `krepi.kernel.scheduling`. -/
public theorem accountWellFormed : AccountWellFormed := fun _ _ hw hs =>
  account_stepBy_wellFormed hw hs

/-- Proves `AccountConserved`. Feature: `krepi.kernel.scheduling`. -/
public theorem accountConserved : AccountConserved := fun _ _ hw hh hs =>
  (account_stepBy_keeps hw hh hs).2.1.1

/-- Proves `AccountHoldingsByClass`. Feature: `krepi.kernel.scheduling`. -/
public theorem accountHoldingsByClass : AccountHoldingsByClass := fun _ _ hw hh hs =>
  (account_stepBy_keeps hw hh hs).2.1.2.1

/-- Proves `AccountFreeCleared`. Feature: `krepi.kernel.scheduling`. -/
public theorem accountFreeCleared : AccountFreeCleared := fun _ _ hw hh hs =>
  (account_stepBy_keeps hw hh hs).2.2.1

/-- Proves `AccountCreatorsLive`. Feature: `krepi.kernel.scheduling`. -/
public theorem accountCreatorsLive : AccountCreatorsLive := fun _ _ hw hh hs =>
  (account_stepBy_keeps hw hh hs).2.2.2.1

/-- Proves `AccountLoansMatch`. Feature: `krepi.kernel.scheduling`. -/
public theorem accountLoansMatch : AccountLoansMatch := fun _ _ hw hh hs =>
  (account_stepBy_keeps hw hh hs).2.2.2.2

/-- Proves `ReachableWellFormed`. Feature: `krepi.kernel.scheduling`. -/
public theorem reachableWellFormed : ReachableWellFormed :=
  fun _ h => (composedReachable_keeps h).1

/-- Proves `ReachableConserved`. Feature: `krepi.kernel.scheduling`. -/
public theorem reachableConserved : ReachableConserved :=
  fun _ h => (composedReachable_keeps h).2.1.1

/-- Proves `ReachableHoldingsByClass`. Feature: `krepi.kernel.scheduling`. -/
public theorem reachableHoldingsByClass : ReachableHoldingsByClass :=
  fun _ h => (composedReachable_keeps h).2.1.2.1

/-- Proves `ReachableLoansMatch`. Feature: `krepi.kernel.scheduling`. -/
public theorem reachableLoansMatch : ReachableLoansMatch :=
  fun _ h => (composedReachable_keeps h).2.2.2.2

end Krepi.Proofs.BudgetLedger.Composed
