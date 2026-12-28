module

public import Krepi.SpecProperties.Ipc.Composition
import Mathlib.Util.CountHeartbeats

/-!
# IPC: proofs of the properties for a composition

One theorem for each statement of `Krepi.SpecProperties.Ipc.Composition`,
whose type is exactly that statement, in the order of that module.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem.
-/

namespace Krepi.Proofs.Ipc.Composition

open Krepi.SpecProperties.Ipc

/-- Proves `BootSound`. Feature: `krepi.kernel.ipc`. -/
public theorem bootSound : BootSound := by
  sorry

/-- Proves `StepSound`. Feature: `krepi.kernel.ipc`. -/
public theorem stepSound : StepSound := by
  sorry

/-- Proves `RevokeStepSound`. Feature: `krepi.kernel.ipc`. -/
public theorem revokeStepSound : RevokeStepSound := by
  sorry

/-- Proves `NoNewThrough`. Feature: `krepi.kernel.ipc`. -/
public theorem noNewThrough : NoNewThrough := by
  sorry

/-- Proves `SoundOneUser`. Feature: `krepi.kernel.ipc`. -/
public theorem soundOneUser : SoundOneUser := by
  sorry

/-- Proves `PeriodKeepsTotals`. Feature: `krepi.kernel.ipc`. -/
public theorem periodKeepsTotals : PeriodKeepsTotals := by
  sorry

end Krepi.Proofs.Ipc.Composition
