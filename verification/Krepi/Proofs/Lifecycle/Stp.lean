module

public import Krepi.SpecTests.Lifecycle.Stp
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: proofs of the specification tests

One theorem for each specification test of `Krepi.SpecTests.Lifecycle.Stp`,
whose type is exactly that test, in the order of that module: for each
requirement, LIFE-R01 to LIFE-R11, the inputs that the specification accepts
and those that it rejects.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Lifecycle.Stp

open Krepi.SpecTests.Lifecycle

/-- Proves `CausesAccepted`. -/
public theorem causesAccepted : CausesAccepted := by
  sorry

/-- Proves `CausesRejected`. -/
public theorem causesRejected : CausesRejected := by
  sorry

/-- Proves `ExitsAccepted`. -/
public theorem exitsAccepted : ExitsAccepted := by
  sorry

/-- Proves `ExitsRejected`. -/
public theorem exitsRejected : ExitsRejected := by
  sorry

/-- Proves `FaultsAccepted`. -/
public theorem faultsAccepted : FaultsAccepted := by
  sorry

/-- Proves `FaultsRejected`. -/
public theorem faultsRejected : FaultsRejected := by
  sorry

/-- Proves `KillsAccepted`. -/
public theorem killsAccepted : KillsAccepted := by
  sorry

/-- Proves `KillsRejected`. -/
public theorem killsRejected : KillsRejected := by
  sorry

/-- Proves `DestructionAccepted`. -/
public theorem destructionAccepted : DestructionAccepted := by
  sorry

/-- Proves `DestructionRejected`. -/
public theorem destructionRejected : DestructionRejected := by
  sorry

/-- Proves `ChildrenAccepted`. -/
public theorem childrenAccepted : ChildrenAccepted := by
  sorry

/-- Proves `ChildrenRejected`. -/
public theorem childrenRejected : ChildrenRejected := by
  sorry

/-- Proves `ReapsAccepted`. -/
public theorem reapsAccepted : ReapsAccepted := by
  sorry

/-- Proves `ReapsRejected`. -/
public theorem reapsRejected : ReapsRejected := by
  sorry

/-- Proves `QueriesAccepted`. -/
public theorem queriesAccepted : QueriesAccepted := by
  sorry

/-- Proves `QueriesRejected`. -/
public theorem queriesRejected : QueriesRejected := by
  sorry

/-- Proves `WatchesAccepted`. -/
public theorem watchesAccepted : WatchesAccepted := by
  sorry

/-- Proves `WatchesRejected`. -/
public theorem watchesRejected : WatchesRejected := by
  sorry

/-- Proves `RootAccepted`. -/
public theorem rootAccepted : RootAccepted := by
  sorry

/-- Proves `RootRejected`. -/
public theorem rootRejected : RootRejected := by
  sorry

/-- Proves `RefusalsAccepted`. -/
public theorem refusalsAccepted : RefusalsAccepted := by
  sorry

/-- Proves `RefusalsRejected`. -/
public theorem refusalsRejected : RefusalsRejected := by
  sorry

end Krepi.Proofs.Lifecycle.Stp
