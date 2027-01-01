module

public import Krepi.Statements.Vm.Operations
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Vm.Refinement.ReserveLemmas

/-!
# VM: refinement of the operations

One theorem for each statement of `Krepi.Statements.Vm.Operations`, whose type is exactly that
statement.

`regionsNew` and `reserve` are proved, each a restatement of a lemma of the helper modules
`RowsLemmas` and `ReserveLemmas` (below `Krepi.Proofs.Vm.Refinement`), and
`verification/statements.json` registers them as `proved`. The other four are planned: the
proof of each is `sorry` until a proof pull request proves it, and it is registered as
`planned`. Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Krepi.Proofs.Vm.Refinement.Operations

open Krepi.Statements.Vm

/-- Proves `RegionsNew`. Feature: `krepi.kernel.private-memory`. -/
public theorem regionsNew : RegionsNew := fun _ => RowsLemmas.regions_new_spec

/-- Proves `Reserve`. Feature: `krepi.kernel.private-memory`. -/
public theorem reserve : Reserve := EntryLemmas.reserve_spec

/-- Proves `Commit`. Feature: `krepi.kernel.private-memory`. -/
public theorem commit : Commit := by
  sorry

/-- Proves `Decommit`. Feature: `krepi.kernel.private-memory`. -/
public theorem decommit : Decommit := by
  sorry

/-- Proves `Mprotect`. Feature: `krepi.kernel.private-memory`. -/
public theorem mprotect : Mprotect := by
  sorry

/-- Proves `Release`. Feature: `krepi.kernel.private-memory`. -/
public theorem release : Release := by
  sorry

end Krepi.Proofs.Vm.Refinement.Operations
