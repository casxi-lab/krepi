module

public import Krepi.SpecProperties.Creation.Properties
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Creation.BootLemmas
import Krepi.Proofs.Creation.ChildLemmas
import Krepi.Proofs.Creation.CommitStateLemmas
import Krepi.Proofs.Creation.CommitWriteLemmas
import Krepi.Proofs.Creation.CreateLemmas
import Krepi.Proofs.Creation.PlanLemmas
import Krepi.Proofs.Creation.RefusalLemmas
import Krepi.Proofs.Creation.StagingLemmas

/-!
# Creation: proofs of the properties

One theorem for each property of `Krepi.SpecProperties.Creation.Properties`,
whose type is exactly that property, in the order of that module: the creation
right, the initial capabilities of a child, the charges, the conditions of a
commit, the refusals, the write sets and the plans.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Creation.Properties

open Krepi.SpecProperties.Creation
open Krepi.Proofs.Creation.BootLemmas
open Krepi.Proofs.Creation.ChildLemmas
open Krepi.Proofs.Creation.CommitStateLemmas
open Krepi.Proofs.Creation.CommitWriteLemmas
open Krepi.Proofs.Creation.CreateLemmas
open Krepi.Proofs.Creation.PlanLemmas
open Krepi.Proofs.Creation.RefusalLemmas
open Krepi.Proofs.Creation.StagingLemmas

/-- Proves `CreationNeedsOwnRight`. -/
public theorem creationNeedsOwnRight : CreationNeedsOwnRight := by
  sorry

/-- Proves `ChildStartsWithGiven`. -/
public theorem childStartsWithGiven : ChildStartsWithGiven :=
  child_starts_with_given

/-- Proves `CreationCharged`. -/
public theorem creationCharged : CreationCharged :=
  CommitWriteLemmas.creationCharged

/-- Proves `CommitRechecks`. -/
public theorem commitRechecks : CommitRechecks := by
  sorry

/-- Proves `RefusalChangesNothing`. -/
public theorem refusalChangesNothing : RefusalChangesNothing :=
  refusals_change_nothing

/-- Proves `WritesWithinKeys`. -/
public theorem writesWithinKeys : WritesWithinKeys :=
  fun s s' hf hs =>
  ⟨createEndpoint_writes s s', createNotification_writes s s',
    fun _ _ _ _ _ _ e => (spawnBegin_ok e).imp fun _ h => ⟨h.1, h.2.1⟩,
    fun _ _ e => (spawnSegment_ok e).imp fun _ h => ⟨h.1, h.2.1⟩,
    fun _ _ _ _ e => (spawnGrant_ok e).imp fun _ h => ⟨h.1, h.2.1⟩,
    fun _ e => (spawnAbort_ok e).1, spawnCommit_writes s s' hf hs,
    fun _ _ e => acknowledge_writes hs e, fun _ _ _ _ e => bootRoot_writes hf hs e⟩

/-- Proves `PlansInOrder`. -/
public theorem plansInOrder : PlansInOrder :=
  plansInOrder_of (fun _ hf hs => spawnCommit_plans hf hs)
    fun _ hf hs _ _ _ _ _ e => bootRoot_plans hf hs e

end Krepi.Proofs.Creation.Properties
