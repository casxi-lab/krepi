module

public import Krepi.Statements.Vm.Steps
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Vm.Refinement.AcknowledgeLemmas
import Krepi.Proofs.Vm.Refinement.RevokeLemmas

/-!
# VM: refinement of the acknowledgement and of the revocation

One theorem for each statement of `Krepi.Statements.Vm.Steps`, whose type is exactly that
statement.

Each proof restates a theorem of the helper modules `AcknowledgeLemmas` and `RevokeLemmas` (below
`Krepi.Proofs.Vm.Refinement`), and `verification/statements.json` registers the theorems as
`proved`. Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Krepi.Proofs.Vm.Refinement.Steps

open Krepi.Statements.Vm

/-- Proves `Acknowledge`. Feature: `krepi.kernel.private-memory`. -/
public theorem acknowledge : Acknowledge := EntryLemmas.acknowledge_spec

/-- Proves `RevokeStep`. Feature: `krepi.kernel.private-memory`. -/
public theorem revokeStep : RevokeStep := EntryLemmas.revoke_step_spec

end Krepi.Proofs.Vm.Refinement.Steps
