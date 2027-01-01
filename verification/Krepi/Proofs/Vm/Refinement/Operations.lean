module

public import Krepi.Statements.Vm.Operations
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Vm.Refinement.CommitLemmas
import Krepi.Proofs.Vm.Refinement.DecommitLemmas
import Krepi.Proofs.Vm.Refinement.MprotectLemmas
import Krepi.Proofs.Vm.Refinement.ReleaseLemmas
import Krepi.Proofs.Vm.Refinement.ReserveLemmas

/-!
# VM: refinement of the operations

One theorem for each statement of `Krepi.Statements.Vm.Operations`, whose type is exactly that
statement.

Each proof restates a theorem of the helper modules (below `Krepi.Proofs.Vm.Refinement`), and
`verification/statements.json` registers the theorems as `proved`. Mathlib is imported so that the
gate counts the heartbeats of each theorem.
-/

namespace Krepi.Proofs.Vm.Refinement.Operations

open Krepi.Statements.Vm

/-- Proves `RegionsNew`. Feature: `krepi.kernel.private-memory`. -/
public theorem regionsNew : RegionsNew := fun _ => RowsLemmas.regions_new_spec

/-- Proves `Reserve`. Feature: `krepi.kernel.private-memory`. -/
public theorem reserve : Reserve := EntryLemmas.reserve_spec

/-- Proves `Commit`. Feature: `krepi.kernel.private-memory`. -/
public theorem commit : Commit := EntryLemmas.commit_refines

/-- Proves `Decommit`. Feature: `krepi.kernel.private-memory`. -/
public theorem decommit : Decommit := EntryLemmas.decommit_refines

/-- Proves `Mprotect`. Feature: `krepi.kernel.private-memory`. -/
public theorem mprotect : Mprotect := EntryLemmas.mprotect_refines

/-- Proves `Release`. Feature: `krepi.kernel.private-memory`. -/
public theorem release : Release := EntryLemmas.release_spec

end Krepi.Proofs.Vm.Refinement.Operations
