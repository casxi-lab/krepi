module

public import Krepi.Statements.Objects.Table
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.Refinement.AccessLemmas
import Krepi.Proofs.Objects.Refinement.ChooseLemmas
import Krepi.Proofs.Objects.Refinement.NewLemmas
import Krepi.Proofs.Objects.Refinement.CopiesLemmas

/-!
# Objects: refinement of the object table

One theorem for each statement of `Krepi.Statements.Objects.Table`,
whose type is exactly that statement.

Every theorem here is proved, each a restatement of a lemma of the helper
modules `AccessLemmas` (`resolve`, `counts`), `NewLemmas` (`new`),
`ChooseLemmas` (`choose`) and `CopiesLemmas` (`occupy`, `release`), below
`Krepi.Proofs.Objects.Refinement`, and `verification/statements.json`
registers it as `proved`. Mathlib is imported so that the gate counts the
heartbeats of each theorem.
-/

namespace Krepi.Proofs.Objects.Refinement.Table

open Krepi.Statements.Objects

/-- Proves `ObjectTableNew`. Feature: `krepi.kernel.object-table`. -/
public theorem objectTableNew : ObjectTableNew := fun _ c first st => new_spec c first st

/-- Proves `ObjectTableResolve`. Feature: `krepi.kernel.object-table`. -/
public theorem objectTableResolve : ObjectTableResolve := fun _ t r k => resolve_spec t r k

/-- Proves `ObjectTableChoose`. Feature: `krepi.kernel.object-table`. -/
public theorem objectTableChoose : ObjectTableChoose := fun _ t pool cls =>
  choose_spec t pool cls

/-- Proves `ObjectTableOccupy`. Feature: `krepi.kernel.object-table`. -/
public theorem objectTableOccupy : ObjectTableOccupy :=
  fun _ t buffer _ pool slot owner hB hw hf => occupy_spec t buffer pool slot owner hB hw hf

/-- Proves `ObjectTableRelease`. Feature: `krepi.kernel.object-table`. -/
public theorem objectTableRelease : ObjectTableRelease :=
  fun _ t buffer _ reference kind hB hw hf => release_spec t buffer reference kind hB hw hf

/-- Proves `ObjectTableCounts`. Feature: `krepi.kernel.object-table`. -/
public theorem objectTableCounts : ObjectTableCounts := fun _ t p => counts_spec t p

end Krepi.Proofs.Objects.Refinement.Table
