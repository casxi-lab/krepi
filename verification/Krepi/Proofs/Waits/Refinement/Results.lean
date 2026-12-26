module

public import Krepi.Statements.Waits.Results
import Mathlib.Util.CountHeartbeats

/-!
# Waits: refinement of the write of a completion

The theorem of the statement of `Krepi.Statements.Waits.Results`, whose type is
exactly that statement.

The theorem is planned: its proof is `sorry` until a proof pull request
proves it, and `verification/statements.json` registers it as `planned`.
Mathlib is imported so that the gate counts the heartbeats of the theorem.
-/

namespace Krepi.Proofs.Waits.Refinement.Results

open Krepi.Statements.Waits

/-- Proves `CompletionWrite`. Feature: `krepi.kernel.waits`. -/
public theorem completionWrite : CompletionWrite := by
  sorry

end Krepi.Proofs.Waits.Refinement.Results
