module

public import Krepi.Statements.Context.Results
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Context.Refinement.ValidateLemmas
import Krepi.Proofs.Context.Refinement.ResultsLemmas

/-!
# Context: refinement of the results of a call

One theorem for each statement of `Krepi.Statements.Context.Results`,
whose type is exactly that statement.

Every theorem here is proved, each a lemma of the helper module
`ResultsLemmas` applied to the refinement of `validate` of the helper
module `ValidateLemmas` (both below `Krepi.Proofs.Context.Refinement`),
and `verification/statements.json` registers it as `proved`. Mathlib is
imported so that the gate counts the heartbeats of each theorem.
-/

namespace Krepi.Proofs.Context.Refinement.Results

open Krepi.Statements.Context Krepi.Proofs.Context.Refinement

/-- Proves `ContextSetReturnValues`. Feature: `krepi.kernel.context`. -/
public theorem contextSetReturnValues : ContextSetReturnValues :=
  setReturnValues_refines validate_refines

/-- Proves `ContextSetReturnRegisters`. Feature: `krepi.kernel.context`. -/
public theorem contextSetReturnRegisters : ContextSetReturnRegisters :=
  setReturnRegisters_refines validate_refines

end Krepi.Proofs.Context.Refinement.Results
