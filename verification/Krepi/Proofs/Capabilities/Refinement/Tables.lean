module

public import Krepi.Statements.Capabilities.Tables
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.Refinement.CountsLemmas
import Krepi.Proofs.Capabilities.Refinement.LookupLemmas

/-!
# Capabilities: refinement of the building of the tables and of the reads

One theorem for each statement of `Krepi.Statements.Capabilities.Tables`,
whose type is exactly that statement.

Every theorem here is proved, each a restatement of a lemma of the helper
modules `CountsLemmas` and `LookupLemmas` (below
`Krepi.Proofs.Capabilities.Refinement`), and `verification/statements.json`
registers it as `proved`. Mathlib is imported so that the gate counts the
heartbeats of each theorem.
-/

namespace Krepi.Proofs.Capabilities.Refinement.Tables

open Krepi.Statements.Capabilities

/-- Proves `TablesNew`. Feature: `krepi.kernel.capabilities`. -/
public theorem tablesNew : TablesNew := tables_new_spec

/-- Proves `TablesLookup`. Feature: `krepi.kernel.capabilities`. -/
public theorem tablesLookup : TablesLookup := tables_lookup_spec

/-- Proves `TablesCount`. Feature: `krepi.kernel.capabilities`. -/
public theorem tablesCount : TablesCount := tables_count_spec

end Krepi.Proofs.Capabilities.Refinement.Tables
