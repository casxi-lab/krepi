module

public import Krepi.SpecProperties.Ipc.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Ipc.ComposedLemmas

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

Every theorem here is proved, from the lemmas of
`Krepi.Proofs.Ipc.ComposedLemmas`: each write entry changes that layer by a
sequence of its moves, which from a booted root is a projection. No proof
module imports this one; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem.
-/

namespace Krepi.Proofs.Ipc.Composed

open Krepi.SpecProperties.Ipc Krepi.Proofs.Ipc.ComposedLemmas

/-- Proves `InitEndpointProjects`. Feature: `krepi.kernel.ipc`. -/
public theorem initEndpointProjects : InitEndpointProjects :=
  fun _ _ _ hh h => ((step_moves h).projects hh.1).1

/-- Proves `CallProjects`. Feature: `krepi.kernel.ipc`. -/
public theorem callProjects : CallProjects :=
  fun _ _ _ hh h => ((step_moves h).projects hh.1).1

/-- Proves `ReceiveProjects`. Feature: `krepi.kernel.ipc`. -/
public theorem receiveProjects : ReceiveProjects :=
  fun _ _ _ hh h => ((step_moves h).projects hh.1).1

/-- Proves `ReplyProjects`. Feature: `krepi.kernel.ipc`. -/
public theorem replyProjects : ReplyProjects :=
  fun _ _ _ hh h => ((step_moves h).projects hh.1).1

/-- Proves `SettleProjects`. Feature: `krepi.kernel.ipc`. -/
public theorem settleProjects : SettleProjects :=
  fun _ _ _ hh h => ((step_moves h).projects hh.1).1

/-- Proves `ReplyDeletedProjects`. Feature: `krepi.kernel.ipc`. -/
public theorem replyDeletedProjects : ReplyDeletedProjects :=
  fun _ _ _ hh h => ((step_moves h).projects hh.1).1

/-- Proves `DrainStepProjects`. Feature: `krepi.kernel.ipc`. -/
public theorem drainStepProjects : DrainStepProjects :=
  fun _ _ _ hh h => ((step_moves h).projects hh.1).1

/-- Proves `ProjectsReachable`. Feature: `krepi.kernel.ipc`. -/
public theorem projectsReachable : ProjectsReachable :=
  fun _ _ h hr => loanSteps_reachable h hr

/-- Proves `BootLedgerReachable`. Feature: `krepi.kernel.ipc`. -/
public theorem bootLedgerReachable : BootLedgerReachable :=
  fun _ h => boot_reachable h

end Krepi.Proofs.Ipc.Composed
