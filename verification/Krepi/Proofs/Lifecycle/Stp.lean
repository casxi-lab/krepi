module

public import Krepi.SpecTests.Lifecycle.Stp
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: proofs of the specification tests

One theorem for each specification test of `Krepi.SpecTests.Lifecycle.Stp`,
whose type is exactly that test, in the order of that module: for each
requirement, LIFE-R01 to LIFE-R11, the inputs that the specification accepts
and those that it rejects.

Every theorem here is proved: each test is a closed proposition, which one
kernel decision evaluates, with the instance of the witnesses of the
specification that decides the equality of two `Except` values. No proof module
imports this one; lemmas that several proof modules share are in modules of
their own that hold no registered theorem. Mathlib is imported so that the gate
counts the heartbeats of each theorem. No feature document covers the component,
so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Lifecycle.Stp

open Krepi.SpecTests.Lifecycle
open Krepi.Spec.Lifecycle.Witnesses

/-- Proves `CausesAccepted`. -/
public theorem causesAccepted : CausesAccepted := by
  unfold CausesAccepted; decide +kernel

/-- Proves `CausesRejected`. -/
public theorem causesRejected : CausesRejected := by
  unfold CausesRejected; decide +kernel

/-- Proves `ExitsAccepted`. -/
public theorem exitsAccepted : ExitsAccepted := by
  unfold ExitsAccepted; decide +kernel

/-- Proves `ExitsRejected`. -/
public theorem exitsRejected : ExitsRejected := by
  unfold ExitsRejected; decide +kernel

/-- Proves `FaultsAccepted`. -/
public theorem faultsAccepted : FaultsAccepted := by
  unfold FaultsAccepted; decide +kernel

/-- Proves `FaultsRejected`. -/
public theorem faultsRejected : FaultsRejected := by
  unfold FaultsRejected; decide +kernel

/-- Proves `KillsAccepted`. -/
public theorem killsAccepted : KillsAccepted := by
  unfold KillsAccepted; decide +kernel

/-- Proves `KillsRejected`. -/
public theorem killsRejected : KillsRejected := by
  unfold KillsRejected; decide +kernel

/-- Proves `DestructionAccepted`. -/
public theorem destructionAccepted : DestructionAccepted := by
  unfold DestructionAccepted; decide +kernel

/-- Proves `DestructionRejected`. -/
public theorem destructionRejected : DestructionRejected := by
  unfold DestructionRejected; decide +kernel

/-- Proves `ChildrenAccepted`. -/
public theorem childrenAccepted : ChildrenAccepted := by
  unfold ChildrenAccepted; decide +kernel

/-- Proves `ChildrenRejected`. -/
public theorem childrenRejected : ChildrenRejected := by
  unfold ChildrenRejected; decide +kernel

/-- Proves `ReapsAccepted`. -/
public theorem reapsAccepted : ReapsAccepted := by
  unfold ReapsAccepted; decide +kernel

/-- Proves `ReapsRejected`. -/
public theorem reapsRejected : ReapsRejected := by
  unfold ReapsRejected; decide +kernel

/-- Proves `QueriesAccepted`. -/
public theorem queriesAccepted : QueriesAccepted := by
  unfold QueriesAccepted; decide +kernel

/-- Proves `QueriesRejected`. -/
public theorem queriesRejected : QueriesRejected := by
  unfold QueriesRejected; decide +kernel

/-- Proves `WatchesAccepted`. -/
public theorem watchesAccepted : WatchesAccepted := by
  unfold WatchesAccepted; decide +kernel

/-- Proves `WatchesRejected`. -/
public theorem watchesRejected : WatchesRejected := by
  unfold WatchesRejected; decide +kernel

/-- Proves `RootAccepted`. -/
public theorem rootAccepted : RootAccepted := by
  unfold RootAccepted; decide +kernel

/-- Proves `RootRejected`. -/
public theorem rootRejected : RootRejected := by
  unfold RootRejected; decide +kernel

/-- Proves `RefusalsAccepted`. -/
public theorem refusalsAccepted : RefusalsAccepted := by
  unfold RefusalsAccepted; decide +kernel

/-- Proves `RefusalsRejected`. -/
public theorem refusalsRejected : RefusalsRejected := by
  unfold RefusalsRejected; decide +kernel

end Krepi.Proofs.Lifecycle.Stp
