module

public import Krepi.SpecProperties.Lifecycle.Align
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: proofs of the alignment with the layers of the objects and of the ledger

One theorem for each statement of `Krepi.SpecProperties.Lifecycle.Align`,
whose type is exactly that statement, in the order of that module: each entry
is a sequence of steps of the composed layers of the objects component and of
the budget ledger, or none.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Lifecycle.Align

open Krepi.SpecProperties.Lifecycle

/-- Proves `ReapProjects`. -/
public theorem reapProjects : ReapProjects := by
  sorry

/-- Proves `DestroyStepProjects`. -/
public theorem destroyStepProjects : DestroyStepProjects := by
  sorry

/-- Proves `AcknowledgeProjects`. -/
public theorem acknowledgeProjects : AcknowledgeProjects := by
  sorry

/-- Proves `OthersProject`. -/
public theorem othersProject : OthersProject := by
  sorry

/-- Proves `ReapProjectsLedger`. -/
public theorem reapProjectsLedger : ReapProjectsLedger := by
  sorry

/-- Proves `LeaveProjectsLedger`. -/
public theorem leaveProjectsLedger : LeaveProjectsLedger := by
  sorry

/-- Proves `DestroyStepProjectsLedger`. -/
public theorem destroyStepProjectsLedger : DestroyStepProjectsLedger := by
  sorry

end Krepi.Proofs.Lifecycle.Align
