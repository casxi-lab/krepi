module

public import Krepi.SpecProperties.Objects.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.BootRootLemmas
import Krepi.Proofs.Objects.CreateLemmas
import Krepi.Proofs.Objects.SpawnLemmas
import Krepi.Proofs.Objects.CountLemmas
import Krepi.Proofs.Objects.ReleaseObjectLemmas
import Krepi.Proofs.Objects.ReapLemmas

/-!
# Objects: proofs about the transitions of the composed layer

One theorem for each registered statement of `Krepi.SpecProperties.Objects`
about the transitions of the composed layer, whose type is exactly that
statement: for each of the boot of the root, `create`, `spawn`,
`releaseObject`, `reap` and `count`, that it keeps the state well-formed and,
one theorem for each, that it keeps each of the eight functional invariants,
Conservation among them. The eight theorems of one transition may share one
proof of their conjunction, in a module of lemmas.

Every theorem here is proved, as a restatement of a lemma of the module of
lemmas of its transition: `Krepi.Proofs.Objects.BootRootLemmas`,
`CreateLemmas`, `SpawnLemmas`, `ReleaseObjectLemmas`, `ReapLemmas` or
`CountLemmas`. No proof module imports this one, so that a proved module
never imports a planned theorem; lemmas that several proof modules share go
into modules of their own that hold no registered theorem. Mathlib is
imported so that the gate counts the heartbeats of each theorem. No feature
document covers the component, so the theorems name no feature ID.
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
public theorem releaseObjectWellFormed : ReleaseObjectWellFormed :=
  fun _ _ _ _ _ _ _ hs h => releaseObject_wellFormed hs h

/-- Proves `ReleaseObjectOwnersLive`. -/
public theorem releaseObjectOwnersLive : ReleaseObjectOwnersLive :=
  fun _ _ _ _ _ _ _ hs hh h => (releaseObject_holds hs hh h).2.1

/-- Proves `ReleaseObjectThreadsMatchProcesses`. -/
public theorem releaseObjectThreadsMatchProcesses : ReleaseObjectThreadsMatchProcesses :=
  fun _ _ _ _ _ _ _ hs hh h => (releaseObject_holds hs hh h).2.2.1

/-- Proves `ReleaseObjectHeldOnlyLive`. -/
public theorem releaseObjectHeldOnlyLive : ReleaseObjectHeldOnlyLive :=
  fun _ _ _ _ _ _ _ hs hh h => (releaseObject_holds hs hh h).2.2.2.1

/-- Proves `ReleaseObjectGrantsFree`. -/
public theorem releaseObjectGrantsFree : ReleaseObjectGrantsFree :=
  fun _ _ _ _ _ _ _ hs hh h => (releaseObject_holds hs hh h).2.2.2.2.1

/-- Proves `ReleaseObjectRecordsWithinLimits`. -/
public theorem releaseObjectRecordsWithinLimits : ReleaseObjectRecordsWithinLimits :=
  fun _ _ _ _ _ _ _ hs hh h => (releaseObject_holds hs hh h).2.2.2.2.2.1

/-- Proves `ReleaseObjectUsagesOwned`. -/
public theorem releaseObjectUsagesOwned : ReleaseObjectUsagesOwned :=
  fun _ _ _ _ _ _ _ hs hh h => (releaseObject_holds hs hh h).2.2.2.2.2.2.1

/-- Proves `ReleaseObjectUsagesAllocated`. -/
public theorem releaseObjectUsagesAllocated : ReleaseObjectUsagesAllocated :=
  fun _ _ _ _ _ _ _ hs hh h => (releaseObject_holds hs hh h).2.2.2.2.2.2.2.1

/-- Proves `ReleaseObjectLimitsConserved`. -/
public theorem releaseObjectLimitsConserved : ReleaseObjectLimitsConserved :=
  fun _ _ _ _ _ _ _ hs hh h => (releaseObject_holds hs hh h).2.2.2.2.2.2.2.2

/-- Proves `ReapWellFormed`. -/
public theorem reapWellFormed : ReapWellFormed :=
  fun _ _ _ _ _ _ hs h => reap_wellFormed hs h

/-- Proves `ReapOwnersLive`. -/
public theorem reapOwnersLive : ReapOwnersLive :=
  fun _ _ _ _ _ _ hs hh h => (reap_holds hs hh h).2.1

/-- Proves `ReapThreadsMatchProcesses`. -/
public theorem reapThreadsMatchProcesses : ReapThreadsMatchProcesses :=
  fun _ _ _ _ _ _ hs hh h => (reap_holds hs hh h).2.2.1

/-- Proves `ReapHeldOnlyLive`. -/
public theorem reapHeldOnlyLive : ReapHeldOnlyLive :=
  fun _ _ _ _ _ _ hs hh h => (reap_holds hs hh h).2.2.2.1

/-- Proves `ReapGrantsFree`. -/
public theorem reapGrantsFree : ReapGrantsFree :=
  fun _ _ _ _ _ _ hs hh h => (reap_holds hs hh h).2.2.2.2.1

/-- Proves `ReapRecordsWithinLimits`. -/
public theorem reapRecordsWithinLimits : ReapRecordsWithinLimits :=
  fun _ _ _ _ _ _ hs hh h => (reap_holds hs hh h).2.2.2.2.2.1

/-- Proves `ReapUsagesOwned`. -/
public theorem reapUsagesOwned : ReapUsagesOwned :=
  fun _ _ _ _ _ _ hs hh h => (reap_holds hs hh h).2.2.2.2.2.2.1

/-- Proves `ReapUsagesAllocated`. -/
public theorem reapUsagesAllocated : ReapUsagesAllocated :=
  fun _ _ _ _ _ _ hs hh h => (reap_holds hs hh h).2.2.2.2.2.2.2.1

/-- Proves `ReapLimitsConserved`. -/
public theorem reapLimitsConserved : ReapLimitsConserved :=
  fun _ _ _ _ _ _ hs hh h => (reap_holds hs hh h).2.2.2.2.2.2.2.2

/-- Proves `CountWellFormed`. -/
public theorem countWellFormed : CountWellFormed :=
  fun _ _ _ _ _ _ _ hs h => count_wellFormed hs h

/-- Proves `CountOwnersLive`. -/
public theorem countOwnersLive : CountOwnersLive :=
  fun _ _ _ _ _ _ _ hs hh h => (count_holds hs hh h).2.1

/-- Proves `CountThreadsMatchProcesses`. -/
public theorem countThreadsMatchProcesses : CountThreadsMatchProcesses :=
  fun _ _ _ _ _ _ _ hs hh h => (count_holds hs hh h).2.2.1

/-- Proves `CountHeldOnlyLive`. -/
public theorem countHeldOnlyLive : CountHeldOnlyLive :=
  fun _ _ _ _ _ _ _ hs hh h => (count_holds hs hh h).2.2.2.1

/-- Proves `CountGrantsFree`. -/
public theorem countGrantsFree : CountGrantsFree :=
  fun _ _ _ _ _ _ _ hs hh h => (count_holds hs hh h).2.2.2.2.1

/-- Proves `CountRecordsWithinLimits`. -/
public theorem countRecordsWithinLimits : CountRecordsWithinLimits :=
  fun _ _ _ _ _ _ _ hs hh h => (count_holds hs hh h).2.2.2.2.2.1

/-- Proves `CountUsagesOwned`. -/
public theorem countUsagesOwned : CountUsagesOwned :=
  fun _ _ _ _ _ _ _ hs hh h => (count_holds hs hh h).2.2.2.2.2.2.1

/-- Proves `CountUsagesAllocated`. -/
public theorem countUsagesAllocated : CountUsagesAllocated :=
  fun _ _ _ _ _ _ _ hs hh h => (count_holds hs hh h).2.2.2.2.2.2.2.1

/-- Proves `CountLimitsConserved`. -/
public theorem countLimitsConserved : CountLimitsConserved :=
  fun _ _ _ _ _ _ _ hs hh h => (count_holds hs hh h).2.2.2.2.2.2.2.2

end Krepi.Proofs.Objects.Kernel
