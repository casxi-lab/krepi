module

public import Krepi.SpecProperties.Ipc.Invariants
import Mathlib.Util.CountHeartbeats

/-!
# IPC: proofs about the composed layer of the budget ledger

One theorem for each registered statement of
`Krepi.SpecProperties.Ipc.Invariants` about the composed layer of the
budget-ledger component, whose type is exactly that statement, in the order
of that module: for each of the seven write entries, that its transaction
projects to steps `deliver`, `finish` and `account` of that layer; that such
a projection keeps the state of that layer reachable; and that the boot
leaves it reachable. This module does not import the proofs of the
invariants of the entries.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Ipc.Composed

open Krepi.SpecProperties.Ipc

/-- Proves `InitEndpointProjects`. -/
public theorem initEndpointProjects : InitEndpointProjects := by
  sorry

/-- Proves `CallProjects`. -/
public theorem callProjects : CallProjects := by
  sorry

/-- Proves `ReceiveProjects`. -/
public theorem receiveProjects : ReceiveProjects := by
  sorry

/-- Proves `ReplyProjects`. -/
public theorem replyProjects : ReplyProjects := by
  sorry

/-- Proves `SettleProjects`. -/
public theorem settleProjects : SettleProjects := by
  sorry

/-- Proves `ReplyDeletedProjects`. -/
public theorem replyDeletedProjects : ReplyDeletedProjects := by
  sorry

/-- Proves `DrainStepProjects`. -/
public theorem drainStepProjects : DrainStepProjects := by
  sorry

/-- Proves `ProjectsReachable`. -/
public theorem projectsReachable : ProjectsReachable := by
  sorry

/-- Proves `BootLedgerReachable`. -/
public theorem bootLedgerReachable : BootLedgerReachable := by
  sorry

end Krepi.Proofs.Ipc.Composed
