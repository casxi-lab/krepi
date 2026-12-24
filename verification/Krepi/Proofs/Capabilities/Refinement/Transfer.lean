module

public import Krepi.Statements.Capabilities.Transfer
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.Refinement.PlacingLemmas
import Krepi.Proofs.Capabilities.Refinement.TransferLemmas

/-!
# Capabilities: refinement of the table side of a transfer

One theorem for each statement of `Krepi.Statements.Capabilities.Transfer`,
whose type is exactly that statement.

Every theorem here is proved, each a restatement of a lemma of the helper
modules `PlacingLemmas` and `TransferLemmas` (below
`Krepi.Proofs.Capabilities.Refinement`), and `verification/statements.json`
registers it as `proved`. Mathlib is imported so that the gate counts the
heartbeats of each theorem.
-/

namespace Krepi.Proofs.Capabilities.Refinement.Transfer

open Krepi.Statements.Capabilities

/-- Proves `TablesReserve`. Feature: `krepi.kernel.capabilities`. -/
public theorem tablesReserve : TablesReserve := tables_reserve_spec

/-- Proves `TablesCommit`. Feature: `krepi.kernel.capabilities`. -/
public theorem tablesCommit : TablesCommit := tables_commit_spec

/-- Proves `TablesAbort`. Feature: `krepi.kernel.capabilities`. -/
public theorem tablesAbort : TablesAbort := tables_abort_spec

end Krepi.Proofs.Capabilities.Refinement.Transfer
