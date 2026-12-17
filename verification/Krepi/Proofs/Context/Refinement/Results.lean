module

public import Krepi.Statements.Context.Results
import Mathlib.Util.CountHeartbeats

/-!
# Context: refinement of the results of a call

One theorem for each statement of `Krepi.Statements.Context.Results`,
whose type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. Mathlib is imported so that the gate counts the heartbeats of
each theorem.
-/

namespace Krepi.Proofs.Context.Refinement.Results

open Krepi.Statements.Context

/-- Proves `ContextSetReturnValues`. Feature: `krepi.kernel.context`. -/
public theorem contextSetReturnValues : ContextSetReturnValues := by
  sorry

/-- Proves `ContextSetReturnRegisters`. Feature: `krepi.kernel.context`. -/
public theorem contextSetReturnRegisters : ContextSetReturnRegisters := by
  sorry

end Krepi.Proofs.Context.Refinement.Results
