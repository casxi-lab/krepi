module

public import Krepi.Statements.Objects.Table
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.Refinement.AccessLemmas

/-!
# Objects: refinement of the object table

One theorem for each statement of `Krepi.Statements.Objects.Table`,
whose type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. Mathlib is imported so that the gate counts the heartbeats of
each theorem.
-/

namespace Krepi.Proofs.Objects.Refinement.Table

open Krepi.Statements.Objects

/-- Proves `ObjectTableNew`. Feature: `krepi.kernel.object-table`. -/
public theorem objectTableNew : ObjectTableNew := by
  sorry

/-- Proves `ObjectTableResolve`. Feature: `krepi.kernel.object-table`. -/
public theorem objectTableResolve : ObjectTableResolve := fun _ t r k => resolve_spec t r k

/-- Proves `ObjectTableChoose`. Feature: `krepi.kernel.object-table`. -/
public theorem objectTableChoose : ObjectTableChoose := by
  sorry

/-- Proves `ObjectTableOccupy`. Feature: `krepi.kernel.object-table`. -/
public theorem objectTableOccupy : ObjectTableOccupy := by
  sorry

/-- Proves `ObjectTableRelease`. Feature: `krepi.kernel.object-table`. -/
public theorem objectTableRelease : ObjectTableRelease := by
  sorry

/-- Proves `ObjectTableCounts`. Feature: `krepi.kernel.object-table`. -/
public theorem objectTableCounts : ObjectTableCounts := fun _ t p => counts_spec t p

end Krepi.Proofs.Objects.Refinement.Table
