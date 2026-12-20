module

public import Krepi.SpecTests.Ipc.Stp
import Mathlib.Util.CountHeartbeats

/-!
# IPC: proofs of the specification tests

One theorem for each specification test of `Krepi.SpecTests.Ipc.Stp`,
whose type is exactly that test, in the order of that module: for each
requirement, IPC-R01 to IPC-R11, the input that the specification accepts and
the input that it rejects.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Ipc.Stp

open Krepi.SpecTests.Ipc

/-- Proves `EndpointsAccepted`. -/
public theorem endpointsAccepted : EndpointsAccepted := by
  sorry

/-- Proves `EndpointsRejected`. -/
public theorem endpointsRejected : EndpointsRejected := by
  sorry

/-- Proves `CallsAccepted`. -/
public theorem callsAccepted : CallsAccepted := by
  sorry

/-- Proves `CallsRejected`. -/
public theorem callsRejected : CallsRejected := by
  sorry

/-- Proves `CyclesAccepted`. -/
public theorem cyclesAccepted : CyclesAccepted := by
  sorry

/-- Proves `CyclesRejected`. -/
public theorem cyclesRejected : CyclesRejected := by
  sorry

/-- Proves `RepliesAccepted`. -/
public theorem repliesAccepted : RepliesAccepted := by
  sorry

/-- Proves `RepliesRejected`. -/
public theorem repliesRejected : RepliesRejected := by
  sorry

/-- Proves `BadgesAccepted`. -/
public theorem badgesAccepted : BadgesAccepted := by
  sorry

/-- Proves `BadgesRejected`. -/
public theorem badgesRejected : BadgesRejected := by
  sorry

/-- Proves `TransferAccepted`. -/
public theorem transferAccepted : TransferAccepted := by
  sorry

/-- Proves `TransferRejected`. -/
public theorem transferRejected : TransferRejected := by
  sorry

/-- Proves `LendingAccepted`. -/
public theorem lendingAccepted : LendingAccepted := by
  sorry

/-- Proves `LendingRejected`. -/
public theorem lendingRejected : LendingRejected := by
  sorry

/-- Proves `DeadlinesAccepted`. -/
public theorem deadlinesAccepted : DeadlinesAccepted := by
  sorry

/-- Proves `DeadlinesRejected`. -/
public theorem deadlinesRejected : DeadlinesRejected := by
  sorry

/-- Proves `ClosureAccepted`. -/
public theorem closureAccepted : ClosureAccepted := by
  sorry

/-- Proves `ClosureRejected`. -/
public theorem closureRejected : ClosureRejected := by
  sorry

/-- Proves `RevocationAccepted`. -/
public theorem revocationAccepted : RevocationAccepted := by
  sorry

/-- Proves `RevocationRejected`. -/
public theorem revocationRejected : RevocationRejected := by
  sorry

/-- Proves `NoChangeAccepted`. -/
public theorem noChangeAccepted : NoChangeAccepted := by
  sorry

/-- Proves `NoChangeRejected`. -/
public theorem noChangeRejected : NoChangeRejected := by
  sorry

end Krepi.Proofs.Ipc.Stp
