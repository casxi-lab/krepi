module

public import Krepi.Statements.Waits.Results
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Waits.Refinement.ContextResultsLemmas

/-!
# Waits: refinement of the write of a completion

The theorem of the statement of `Krepi.Statements.Waits.Results`, whose type is
exactly that statement. Its proof is `completion_write_spec` of
`Krepi.Proofs.Waits.Refinement.ContextResultsLemmas`, which needs no premise on
the width of `usize`. Mathlib is imported so that the gate counts the heartbeats
of the theorem.
-/

namespace Krepi.Proofs.Waits.Refinement.Results

open Krepi.Statements.Waits

/-- Proves `CompletionWrite`. Feature: `krepi.kernel.waits`. -/
public theorem completionWrite : CompletionWrite :=
  fun _ => ContextLemmas.completion_write_spec

end Krepi.Proofs.Waits.Refinement.Results
