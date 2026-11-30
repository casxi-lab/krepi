module

public import Krepi.SpecProperties.Objects.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.BootRootLemmas
import Krepi.Proofs.Objects.CreateLemmas
import Krepi.Proofs.Objects.SpawnLemmas

/-!
# Objects: proofs about the transitions of the composed layer

One theorem for each registered statement of `Krepi.SpecProperties.Objects`
about the transitions of the composed layer, whose type is exactly that
statement: for each of the boot of the root, `create`, `spawn`,
`releaseObject`, `reap` and `count`, that it keeps the state well-formed and,
one theorem for each, that it keeps each of the eight functional invariants,
Conservation among them. The eight theorems of one transition may share one
proof of their conjunction, in a module of lemmas.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Objects.Kernel

open Krepi.SpecProperties.Objects

/-- Proves `BootRootWellFormed`. -/
public theorem bootRootWellFormed : BootRootWellFormed :=
  fun _ _ _ _ _ _ _ => bootRoot_wellFormed

/-- Proves `BootRootOwnersLive`. -/
public theorem bootRootOwnersLive : BootRootOwnersLive :=
  fun _ _ _ _ _ _ _ hs hh h => (bootRoot_holds hs hh h).2.1

/-- Proves `BootRootThreadsMatchProcesses`. -/
public theorem bootRootThreadsMatchProcesses : BootRootThreadsMatchProcesses :=
  fun _ _ _ _ _ _ _ hs hh h => (bootRoot_holds hs hh h).2.2.1

/-- Proves `BootRootHeldOnlyLive`. -/
public theorem bootRootHeldOnlyLive : BootRootHeldOnlyLive :=
  fun _ _ _ _ _ _ _ hs hh h => (bootRoot_holds hs hh h).2.2.2.1

/-- Proves `BootRootGrantsFree`. -/
public theorem bootRootGrantsFree : BootRootGrantsFree :=
  fun _ _ _ _ _ _ _ hs hh h => (bootRoot_holds hs hh h).2.2.2.2.1

/-- Proves `BootRootRecordsWithinLimits`. -/
public theorem bootRootRecordsWithinLimits : BootRootRecordsWithinLimits :=
  fun _ _ _ _ _ _ _ hs hh h => (bootRoot_holds hs hh h).2.2.2.2.2.1

/-- Proves `BootRootUsagesOwned`. -/
public theorem bootRootUsagesOwned : BootRootUsagesOwned :=
  fun _ _ _ _ _ _ _ hs hh h => (bootRoot_holds hs hh h).2.2.2.2.2.2.1

/-- Proves `BootRootUsagesAllocated`. -/
public theorem bootRootUsagesAllocated : BootRootUsagesAllocated :=
  fun _ _ _ _ _ _ _ hs hh h => (bootRoot_holds hs hh h).2.2.2.2.2.2.2.1

/-- Proves `BootRootLimitsConserved`. -/
public theorem bootRootLimitsConserved : BootRootLimitsConserved :=
  fun _ _ _ _ _ _ _ hs hh h => (bootRoot_holds hs hh h).2.2.2.2.2.2.2.2

/-- Proves `CreateWellFormed`. -/
public theorem createWellFormed : CreateWellFormed :=
  fun _ _ _ _ _ _ => create_wellFormed

/-- Proves `CreateOwnersLive`. -/
public theorem createOwnersLive : CreateOwnersLive :=
  fun _ _ _ _ _ _ hs hh h => (create_holds hs hh h).2.1

/-- Proves `CreateThreadsMatchProcesses`. -/
public theorem createThreadsMatchProcesses : CreateThreadsMatchProcesses :=
  fun _ _ _ _ _ _ hs hh h => (create_holds hs hh h).2.2.1

/-- Proves `CreateHeldOnlyLive`. -/
public theorem createHeldOnlyLive : CreateHeldOnlyLive :=
  fun _ _ _ _ _ _ hs hh h => (create_holds hs hh h).2.2.2.1

/-- Proves `CreateGrantsFree`. -/
public theorem createGrantsFree : CreateGrantsFree :=
  fun _ _ _ _ _ _ hs hh h => (create_holds hs hh h).2.2.2.2.1

/-- Proves `CreateRecordsWithinLimits`. -/
public theorem createRecordsWithinLimits : CreateRecordsWithinLimits :=
  fun _ _ _ _ _ _ hs hh h => (create_holds hs hh h).2.2.2.2.2.1

/-- Proves `CreateUsagesOwned`. -/
public theorem createUsagesOwned : CreateUsagesOwned :=
  fun _ _ _ _ _ _ hs hh h => (create_holds hs hh h).2.2.2.2.2.2.1

/-- Proves `CreateUsagesAllocated`. -/
public theorem createUsagesAllocated : CreateUsagesAllocated :=
  fun _ _ _ _ _ _ hs hh h => (create_holds hs hh h).2.2.2.2.2.2.2.1

/-- Proves `CreateLimitsConserved`. -/
public theorem createLimitsConserved : CreateLimitsConserved :=
  fun _ _ _ _ _ _ hs hh h => (create_holds hs hh h).2.2.2.2.2.2.2.2

/-- Proves `SpawnWellFormed`. -/
public theorem spawnWellFormed : SpawnWellFormed :=
  fun _ _ _ _ _ _ _ => spawn_wellFormed

/-- Proves `SpawnOwnersLive`. -/
public theorem spawnOwnersLive : SpawnOwnersLive :=
  fun _ _ _ _ _ _ _ hs hh h => (spawn_holds hs hh h).2.1

/-- Proves `SpawnThreadsMatchProcesses`. -/
public theorem spawnThreadsMatchProcesses : SpawnThreadsMatchProcesses :=
  fun _ _ _ _ _ _ _ hs hh h => (spawn_holds hs hh h).2.2.1

/-- Proves `SpawnHeldOnlyLive`. -/
public theorem spawnHeldOnlyLive : SpawnHeldOnlyLive :=
  fun _ _ _ _ _ _ _ hs hh h => (spawn_holds hs hh h).2.2.2.1

/-- Proves `SpawnGrantsFree`. -/
public theorem spawnGrantsFree : SpawnGrantsFree :=
  fun _ _ _ _ _ _ _ hs hh h => (spawn_holds hs hh h).2.2.2.2.1

/-- Proves `SpawnRecordsWithinLimits`. -/
public theorem spawnRecordsWithinLimits : SpawnRecordsWithinLimits :=
  fun _ _ _ _ _ _ _ hs hh h => (spawn_holds hs hh h).2.2.2.2.2.1

/-- Proves `SpawnUsagesOwned`. -/
public theorem spawnUsagesOwned : SpawnUsagesOwned :=
  fun _ _ _ _ _ _ _ hs hh h => (spawn_holds hs hh h).2.2.2.2.2.2.1

/-- Proves `SpawnUsagesAllocated`. -/
public theorem spawnUsagesAllocated : SpawnUsagesAllocated :=
  fun _ _ _ _ _ _ _ hs hh h => (spawn_holds hs hh h).2.2.2.2.2.2.2.1

/-- Proves `SpawnLimitsConserved`. -/
public theorem spawnLimitsConserved : SpawnLimitsConserved :=
  fun _ _ _ _ _ _ _ hs hh h => (spawn_holds hs hh h).2.2.2.2.2.2.2.2

/-- Proves `ReleaseObjectWellFormed`. -/
public theorem releaseObjectWellFormed : ReleaseObjectWellFormed := by
  sorry

/-- Proves `ReleaseObjectOwnersLive`. -/
public theorem releaseObjectOwnersLive : ReleaseObjectOwnersLive := by
  sorry

/-- Proves `ReleaseObjectThreadsMatchProcesses`. -/
public theorem releaseObjectThreadsMatchProcesses : ReleaseObjectThreadsMatchProcesses := by
  sorry

/-- Proves `ReleaseObjectHeldOnlyLive`. -/
public theorem releaseObjectHeldOnlyLive : ReleaseObjectHeldOnlyLive := by
  sorry

/-- Proves `ReleaseObjectGrantsFree`. -/
public theorem releaseObjectGrantsFree : ReleaseObjectGrantsFree := by
  sorry

/-- Proves `ReleaseObjectRecordsWithinLimits`. -/
public theorem releaseObjectRecordsWithinLimits : ReleaseObjectRecordsWithinLimits := by
  sorry

/-- Proves `ReleaseObjectUsagesOwned`. -/
public theorem releaseObjectUsagesOwned : ReleaseObjectUsagesOwned := by
  sorry

/-- Proves `ReleaseObjectUsagesAllocated`. -/
public theorem releaseObjectUsagesAllocated : ReleaseObjectUsagesAllocated := by
  sorry

/-- Proves `ReleaseObjectLimitsConserved`. -/
public theorem releaseObjectLimitsConserved : ReleaseObjectLimitsConserved := by
  sorry

/-- Proves `ReapWellFormed`. -/
public theorem reapWellFormed : ReapWellFormed := by
  sorry

/-- Proves `ReapOwnersLive`. -/
public theorem reapOwnersLive : ReapOwnersLive := by
  sorry

/-- Proves `ReapThreadsMatchProcesses`. -/
public theorem reapThreadsMatchProcesses : ReapThreadsMatchProcesses := by
  sorry

/-- Proves `ReapHeldOnlyLive`. -/
public theorem reapHeldOnlyLive : ReapHeldOnlyLive := by
  sorry

/-- Proves `ReapGrantsFree`. -/
public theorem reapGrantsFree : ReapGrantsFree := by
  sorry

/-- Proves `ReapRecordsWithinLimits`. -/
public theorem reapRecordsWithinLimits : ReapRecordsWithinLimits := by
  sorry

/-- Proves `ReapUsagesOwned`. -/
public theorem reapUsagesOwned : ReapUsagesOwned := by
  sorry

/-- Proves `ReapUsagesAllocated`. -/
public theorem reapUsagesAllocated : ReapUsagesAllocated := by
  sorry

/-- Proves `ReapLimitsConserved`. -/
public theorem reapLimitsConserved : ReapLimitsConserved := by
  sorry

/-- Proves `CountWellFormed`. -/
public theorem countWellFormed : CountWellFormed := by
  sorry

/-- Proves `CountOwnersLive`. -/
public theorem countOwnersLive : CountOwnersLive := by
  sorry

/-- Proves `CountThreadsMatchProcesses`. -/
public theorem countThreadsMatchProcesses : CountThreadsMatchProcesses := by
  sorry

/-- Proves `CountHeldOnlyLive`. -/
public theorem countHeldOnlyLive : CountHeldOnlyLive := by
  sorry

/-- Proves `CountGrantsFree`. -/
public theorem countGrantsFree : CountGrantsFree := by
  sorry

/-- Proves `CountRecordsWithinLimits`. -/
public theorem countRecordsWithinLimits : CountRecordsWithinLimits := by
  sorry

/-- Proves `CountUsagesOwned`. -/
public theorem countUsagesOwned : CountUsagesOwned := by
  sorry

/-- Proves `CountUsagesAllocated`. -/
public theorem countUsagesAllocated : CountUsagesAllocated := by
  sorry

/-- Proves `CountLimitsConserved`. -/
public theorem countLimitsConserved : CountLimitsConserved := by
  sorry

end Krepi.Proofs.Objects.Kernel
