module

public import Krepi.Statements.Vm.Config
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Vm.Refinement.ConfigLemmas

/-!
# VM: refinement of the check of the capacity record

The theorem for the statement of `Krepi.Statements.Vm.Config`, whose type is exactly that
statement.

It is proved, a restatement of a lemma of the helper module `ConfigLemmas` (below
`Krepi.Proofs.Vm.Refinement`), and `verification/statements.json` registers it as `proved`.
Mathlib is imported so that the gate counts the heartbeats of the theorem.
-/

namespace Krepi.Proofs.Vm.Refinement.Config

open Krepi.Statements.Vm

/-- Proves `CheckConfig`. Feature: `krepi.kernel.kernel-memory`. -/
public theorem checkConfig : CheckConfig := fun _ => ConfigLemmas.check_config_spec

end Krepi.Proofs.Vm.Refinement.Config
