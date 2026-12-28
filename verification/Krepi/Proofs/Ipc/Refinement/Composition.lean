module

public import Krepi.Statements.Ipc.Composition
import Mathlib.Util.CountHeartbeats

/-!
# IPC: what a transaction keeps

One theorem for each statement of `Krepi.Statements.Ipc.Composition`, whose
type is exactly that statement, in the order of that module.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem. Mathlib is imported so that the gate counts the
heartbeats of each theorem.
-/

namespace Krepi.Proofs.Ipc.Refinement.Composition

open Krepi.Statements.Ipc

/-- Proves `LendingKeepsBudgets`. Feature: `krepi.kernel.ipc`. -/
public theorem lendingKeepsBudgets : LendingKeepsBudgets := by
  sorry

/-- Proves `OneOutcome`. Feature: `krepi.kernel.ipc`. -/
public theorem oneOutcome : OneOutcome := by
  sorry

/-- Proves `RevocationSettles`. Feature: `krepi.kernel.ipc`. -/
public theorem revocationSettles : RevocationSettles := by
  sorry

end Krepi.Proofs.Ipc.Refinement.Composition
