module

public import Krepi.Statements.Waits.WaitSets
import Mathlib.Util.CountHeartbeats

/-!
# Waits: refinement of the entries on wait sets

One theorem for each statement of `Krepi.Statements.Waits.WaitSets`,
whose type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. Mathlib is imported so that the gate counts the heartbeats of
each theorem.
-/

namespace Krepi.Proofs.Waits.Refinement.WaitSets

open Krepi.Statements.Waits

/-- Proves `CheckSource`. Feature: `krepi.kernel.waits`. -/
public theorem checkSource : CheckSource := by
  sorry

/-- Proves `WaitSetAdd`. Feature: `krepi.kernel.waits`. -/
public theorem waitSetAdd : WaitSetAdd := by
  sorry

/-- Proves `WaitSetRemove`. Feature: `krepi.kernel.waits`. -/
public theorem waitSetRemove : WaitSetRemove := by
  sorry

/-- Proves `Sources`. Feature: `krepi.kernel.waits`. -/
public theorem sources : Sources := by
  sorry

/-- Proves `WaitSetWait`. Feature: `krepi.kernel.waits`. -/
public theorem waitSetWait : WaitSetWait := by
  sorry

end Krepi.Proofs.Waits.Refinement.WaitSets
