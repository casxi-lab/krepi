module

public import Krepi.Statements.Capabilities.Deletion
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.Refinement.RemovalLemmas
import Krepi.Proofs.Capabilities.Refinement.RevocationLemmas

/-!
# Capabilities: refinement of the close, the revocation and the teardown

One theorem for each statement of `Krepi.Statements.Capabilities.Deletion`,
whose type is exactly that statement.

Every theorem here is proved, each a restatement of a lemma of the helper
modules `RemovalLemmas` and `RevocationLemmas` (below
`Krepi.Proofs.Capabilities.Refinement`), and `verification/statements.json`
registers it as `proved`. Mathlib is imported so that the gate counts the
heartbeats of each theorem.
-/

namespace Krepi.Proofs.Capabilities.Refinement.Deletion

open Krepi.Statements.Capabilities

/-- Proves `TablesClose`. Feature: `krepi.kernel.capabilities`. -/
public theorem tablesClose : TablesClose := tables_close_spec

/-- Proves `TablesRevoke`. Feature: `krepi.kernel.capabilities`. -/
public theorem tablesRevoke : TablesRevoke := tables_revoke_spec

/-- Proves `TablesTeardownStep`. Feature: `krepi.kernel.capabilities`. -/
public theorem tablesTeardownStep : TablesTeardownStep := tables_teardown_step_spec

end Krepi.Proofs.Capabilities.Refinement.Deletion
