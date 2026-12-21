module

public import Krepi.SpecProperties.Ipc.Properties
import Mathlib.Util.CountHeartbeats

/-!
# IPC: proofs of the properties

One theorem for each property of `Krepi.SpecProperties.Ipc.Properties`,
whose type is exactly that property, in the order of that module.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Ipc.Properties

open Krepi.SpecProperties.Ipc

/-- Proves `LoansKeepBudgets`. -/
public theorem loansKeepBudgets : LoansKeepBudgets := by
  sorry

/-- Proves `WalkBounded`. -/
public theorem walkBounded : WalkBounded := by
  sorry

/-- Proves `DrainTerminates`. -/
public theorem drainTerminates : DrainTerminates := by
  sorry

/-- Proves `WritesWithinKeys`. -/
public theorem writesWithinKeys : WritesWithinKeys := by
  sorry

/-- Proves `OutcomesFinal`. -/
public theorem outcomesFinal : OutcomesFinal := by
  sorry

/-- Proves `RepliesOneShot`. -/
public theorem repliesOneShot : RepliesOneShot := by
  sorry

/-- Proves `BadgesFromCapability`. -/
public theorem badgesFromCapability : BadgesFromCapability := by
  sorry

end Krepi.Proofs.Ipc.Properties
