module

public import Krepi.Statements.Context.Validate
import Mathlib.Util.CountHeartbeats

/-!
# Context: refinement of the initial context, the bounds and the validation

One theorem for each statement of `Krepi.Statements.Context.Validate`,
whose type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. Mathlib is imported so that the gate counts the heartbeats of
each theorem.
-/

namespace Krepi.Proofs.Context.Refinement.Validate

open Krepi.Statements.Context

/-- Proves `ContextNew`. Feature: `krepi.kernel.context`. -/
public theorem contextNew : ContextNew := by
  sorry

/-- Proves `BoundsNew`. Feature: `krepi.kernel.context`. -/
public theorem boundsNew : BoundsNew := by
  sorry

/-- Proves `ContextValidate`. Feature: `krepi.kernel.context`. -/
public theorem contextValidate : ContextValidate := by
  sorry

end Krepi.Proofs.Context.Refinement.Validate
