module

public import Krepi.Statements.Waits.Release
import Krepi.Proofs.Waits.Refinement.DrainsLemmas
import Krepi.Proofs.Waits.Refinement.EndsLemmas
import Krepi.Proofs.Waits.Refinement.SmallLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: refinement of the drain, the scan, the end of a pause and the kill

One theorem for each statement of `Krepi.Statements.Waits.Release`,
whose type is exactly that statement. The proofs are in `DrainsLemmas`,
`SmallLemmas` and `EndsLemmas`. Mathlib is imported so that the gate counts the
heartbeats of each theorem.
-/

namespace Krepi.Proofs.Waits.Refinement.Release

open Krepi.Statements.Waits

/-- Proves `Drain`. Feature: `krepi.kernel.waits`. -/
public theorem drain : Drain := EntryLemmas.drain_refines

/-- Proves `Revoked`. Feature: `krepi.kernel.waits`. -/
public theorem revoked : Revoked := EntryLemmas.revoked_refines

/-- Proves `Unpause`. Feature: `krepi.kernel.waits`. -/
public theorem unpause : Unpause := EntryLemmas.unpause_refines

/-- Proves `Cancel`. Feature: `krepi.kernel.waits`. -/
public theorem cancel : Cancel := EntryLemmas.cancel_refines

end Krepi.Proofs.Waits.Refinement.Release
