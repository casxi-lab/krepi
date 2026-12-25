module

public import Krepi.SpecProperties.Creation.Align
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Creation.StagingLemmas

/-!
# Creation: proofs of the alignment with two composed layers

One theorem for each statement of `Krepi.SpecProperties.Creation.Align`, whose
type is exactly that statement, in the order of that module: each entry
projects to an exact sequence of steps of the composed layer of the objects
component, and to one of that of the budget-ledger component.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Creation.Align

open Krepi.SpecProperties.Creation
open Krepi.Proofs.Creation.StagingLemmas

/-- Proves `CreateEndpointProjects`. -/
public theorem createEndpointProjects : CreateEndpointProjects := by
  sorry

/-- Proves `CreateNotificationProjects`. -/
public theorem createNotificationProjects : CreateNotificationProjects := by
  sorry

/-- Proves `SpawnCommitProjects`. -/
public theorem spawnCommitProjects : SpawnCommitProjects := by
  sorry

/-- Proves `BootRootProjects`. -/
public theorem bootRootProjects : BootRootProjects := by
  sorry

/-- Proves `OthersProject`. -/
public theorem othersProject : OthersProject :=
  others_project

/-- Proves `SpawnCommitProjectsLedger`. -/
public theorem spawnCommitProjectsLedger : SpawnCommitProjectsLedger := by
  sorry

/-- Proves `BootRootProjectsLedger`. -/
public theorem bootRootProjectsLedger : BootRootProjectsLedger := by
  sorry

/-- Proves `OthersProjectLedger`. -/
public theorem othersProjectLedger : OthersProjectLedger :=
  others_projectLedger

end Krepi.Proofs.Creation.Align
