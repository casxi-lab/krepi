module

public import Krepi.Statements.Context.Validate
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Context.Refinement.ValidateLemmas

/-!
# Context: refinement of the initial context, the bounds and the validation

One theorem for each statement of `Krepi.Statements.Context.Validate`,
whose type is exactly that statement.

Every theorem here is proved, each a restatement of a lemma of the helper
module `ValidateLemmas` (below `Krepi.Proofs.Context.Refinement`), and
`verification/statements.json` registers it as `proved`. Mathlib is
imported so that the gate counts the heartbeats of each theorem.
-/

namespace Krepi.Proofs.Context.Refinement.Validate

open Krepi.Statements.Context Krepi.Proofs.Context.Refinement

/-- Proves `ContextNew`. Feature: `krepi.kernel.context`. -/
public theorem contextNew : ContextNew := contextNew_refines

/-- Proves `BoundsNew`. Feature: `krepi.kernel.context`. -/
public theorem boundsNew : BoundsNew := boundsNew_refines

/-- Proves `ContextValidate`. Feature: `krepi.kernel.context`. -/
public theorem contextValidate : ContextValidate := validate_refines

end Krepi.Proofs.Context.Refinement.Validate
