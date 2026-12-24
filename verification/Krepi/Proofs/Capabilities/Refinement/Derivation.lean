module

public import Krepi.Statements.Capabilities.Derivation
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.Refinement.PlacingLemmas

/-!
# Capabilities: refinement of the installation, the derivation and the copy

One theorem for each statement of `Krepi.Statements.Capabilities.Derivation`,
whose type is exactly that statement.

Every theorem here is proved, each a restatement of a lemma of the helper
module `PlacingLemmas` (below
`Krepi.Proofs.Capabilities.Refinement`), and `verification/statements.json`
registers it as `proved`. Mathlib is imported so that the gate counts the
heartbeats of each theorem.
-/

namespace Krepi.Proofs.Capabilities.Refinement.Derivation

open Krepi.Statements.Capabilities

/-- Proves `TablesInstall`. Feature: `krepi.kernel.capabilities`. -/
public theorem tablesInstall : TablesInstall := tables_install_spec

/-- Proves `TablesDerive`. Feature: `krepi.kernel.capabilities`. -/
public theorem tablesDerive : TablesDerive := tables_derive_spec

/-- Proves `TablesCopy`. Feature: `krepi.kernel.capabilities`. -/
public theorem tablesCopy : TablesCopy := tables_copy_spec

end Krepi.Proofs.Capabilities.Refinement.Derivation
