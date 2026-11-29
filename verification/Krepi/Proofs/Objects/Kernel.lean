module

public import Krepi.SpecProperties.Objects.Invariants
import Mathlib.Util.CountHeartbeats

/-!
# Objects: proofs about the transitions of the composed layer

One theorem for each registered statement of `Krepi.SpecProperties.Objects`
about the transitions of the composed layer, whose type is exactly that
statement: for each of the boot of the root, `create`, `spawn`,
`releaseObject`, `reap` and `count`, that it keeps the state well-formed and
that it keeps the functional invariants, Conservation among them.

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
public theorem bootRootWellFormed : BootRootWellFormed := by
  sorry

/-- Proves `BootRootHolds`. -/
public theorem bootRootHolds : BootRootHolds := by
  sorry

/-- Proves `CreateWellFormed`. -/
public theorem createWellFormed : CreateWellFormed := by
  sorry

/-- Proves `CreateHolds`. -/
public theorem createHolds : CreateHolds := by
  sorry

/-- Proves `SpawnWellFormed`. -/
public theorem spawnWellFormed : SpawnWellFormed := by
  sorry

/-- Proves `SpawnHolds`. -/
public theorem spawnHolds : SpawnHolds := by
  sorry

/-- Proves `ReleaseObjectWellFormed`. -/
public theorem releaseObjectWellFormed : ReleaseObjectWellFormed := by
  sorry

/-- Proves `ReleaseObjectHolds`. -/
public theorem releaseObjectHolds : ReleaseObjectHolds := by
  sorry

/-- Proves `ReapWellFormed`. -/
public theorem reapWellFormed : ReapWellFormed := by
  sorry

/-- Proves `ReapHolds`. -/
public theorem reapHolds : ReapHolds := by
  sorry

/-- Proves `CountWellFormed`. -/
public theorem countWellFormed : CountWellFormed := by
  sorry

/-- Proves `CountHolds`. -/
public theorem countHolds : CountHolds := by
  sorry

end Krepi.Proofs.Objects.Kernel
