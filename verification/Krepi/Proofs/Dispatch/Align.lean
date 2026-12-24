module

public import Krepi.SpecProperties.Dispatch.Align
import Mathlib.Util.CountHeartbeats

/-!
# Dispatch: proofs of the alignment with the budget ledger

One theorem for each statement of `Krepi.SpecProperties.Dispatch.Align`,
whose type is exactly that statement, in the order of that module: a stop is
one charge of the composed layer of the budget ledger, nothing is charged
without a stop, and the ledger stays reachable.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Dispatch.Align

open Krepi.SpecProperties.Dispatch

/-- Proves `StopProjects`. -/
public theorem stopProjects : StopProjects := by
  sorry

/-- Proves `ContinueProjects`. -/
public theorem continueProjects : ContinueProjects := by
  sorry

/-- Proves `StopReachable`. -/
public theorem stopReachable : StopReachable := by
  sorry

end Krepi.Proofs.Dispatch.Align
