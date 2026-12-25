module

public import Krepi.SpecProperties.Creation.Align
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Creation.BootLemmas
import Krepi.Proofs.Creation.CommitStateLemmas
import Krepi.Proofs.Creation.CreateLemmas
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
open Krepi.Proofs.Creation.BootLemmas
open Krepi.Proofs.Creation.CommitStateLemmas
open Krepi.Proofs.Creation.CreateLemmas
open Krepi.Proofs.Creation.StagingLemmas

/-- Proves `CreateEndpointProjects`. -/
public theorem createEndpointProjects : CreateEndpointProjects :=
  createEndpoint_projects

/-- Proves `CreateNotificationProjects`. -/
public theorem createNotificationProjects : CreateNotificationProjects :=
  createNotification_projects

/-- Proves `SpawnCommitProjects`. -/
public theorem spawnCommitProjects : SpawnCommitProjects :=
  spawnCommit_projects

/-- Proves `BootRootProjects`. -/
public theorem bootRootProjects : BootRootProjects :=
  bootRoot_projects

/-- Proves `OthersProject`. -/
public theorem othersProject : OthersProject :=
  others_project

/-- Proves `SpawnCommitProjectsLedger`. -/
public theorem spawnCommitProjectsLedger : SpawnCommitProjectsLedger :=
  spawnCommit_projectsLedger

/-- Proves `BootRootProjectsLedger`. -/
public theorem bootRootProjectsLedger : BootRootProjectsLedger :=
  bootRoot_projectsLedger

/-- Proves `OthersProjectLedger`. -/
public theorem othersProjectLedger : OthersProjectLedger :=
  others_projectLedger

end Krepi.Proofs.Creation.Align
