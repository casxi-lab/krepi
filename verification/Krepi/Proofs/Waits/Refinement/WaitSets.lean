module

public import Krepi.Statements.Waits.WaitSets
import Krepi.Proofs.Waits.Refinement.BlockingLemmas
import Krepi.Proofs.Waits.Refinement.DrainsLemmas
import Krepi.Proofs.Waits.Refinement.SetsLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: refinement of the entries on wait sets

One theorem for each statement of `Krepi.Statements.Waits.WaitSets`,
whose type is exactly that statement. The proofs are in `SetsLemmas`,
`DrainsLemmas` and `BlockingLemmas`.

Mathlib is imported so that the gate counts the heartbeats of each
theorem.
-/

namespace Krepi.Proofs.Waits.Refinement.WaitSets

open Krepi.Statements.Waits

/-- Proves `CheckSource`. Feature: `krepi.kernel.waits`. -/
public theorem checkSource : CheckSource := EntryLemmas.check_source_refines

/-- Proves `WaitSetAdd`. Feature: `krepi.kernel.waits`. -/
public theorem waitSetAdd : WaitSetAdd := EntryLemmas.wait_set_add_refines

/-- Proves `WaitSetRemove`. Feature: `krepi.kernel.waits`. -/
public theorem waitSetRemove : WaitSetRemove := EntryLemmas.wait_set_remove_refines

/-- Proves `Sources`. Feature: `krepi.kernel.waits`. -/
public theorem sources : Sources := EntryLemmas.sources_refines

/-- Proves `WaitSetWait`. Feature: `krepi.kernel.waits`. -/
public theorem waitSetWait : WaitSetWait := EntryLemmas.wait_set_wait_refines

end Krepi.Proofs.Waits.Refinement.WaitSets
