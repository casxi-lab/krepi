module

public import Krepi.Statements.Waits.Release
import Krepi.Proofs.Waits.Refinement.EndsLemmas
import Krepi.Proofs.Waits.Refinement.SmallLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: refinement of the drain, the scan, the end of a pause and the kill

One theorem for each statement of `Krepi.Statements.Waits.Release`,
whose type is exactly that statement. The proofs are in `SmallLemmas` and
`EndsLemmas`.

`drain` and `revoked` are planned: their proofs are `sorry` until a proof
pull request proves them, and `verification/statements.json` registers them
as `planned`. Mathlib is imported so that the gate counts the heartbeats of
each theorem.
-/

namespace Krepi.Proofs.Waits.Refinement.Release

open Krepi.Statements.Waits

/-- Proves `Drain`. Feature: `krepi.kernel.waits`. -/
public theorem drain : Drain := by
  sorry

/-- Proves `Revoked`. Feature: `krepi.kernel.waits`. -/
public theorem revoked : Revoked := by
  sorry

/-- Proves `Unpause`. Feature: `krepi.kernel.waits`. -/
public theorem unpause : Unpause := EntryLemmas.unpause_refines

/-- Proves `Cancel`. Feature: `krepi.kernel.waits`. -/
public theorem cancel : Cancel := EntryLemmas.cancel_refines

end Krepi.Proofs.Waits.Refinement.Release
