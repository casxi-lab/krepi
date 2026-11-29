module

public import Krepi.SpecProperties.Objects.Invariants
import Mathlib.Util.CountHeartbeats

/-!
# Objects: proofs of the establishment of the invariants

One theorem for each registered statement of `Krepi.SpecProperties.Objects`
that `ObjectTable::new` and the state of the composed layer after it
establish the invariants, each functional invariant on its own, and that the
records that the entries start from keep their limits, whose type is exactly
that statement.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Objects.Establishment

open Krepi.SpecProperties.Objects

/-- Proves `NewWellFormed`. -/
public theorem newWellFormed : NewWellFormed := by
  sorry

/-- Proves `InitWellFormed`. -/
public theorem initWellFormed : InitWellFormed := by
  sorry

/-- Proves `InitOwnersLive`. -/
public theorem initOwnersLive : InitOwnersLive := by
  sorry

/-- Proves `InitThreadsMatchProcesses`. -/
public theorem initThreadsMatchProcesses : InitThreadsMatchProcesses := by
  sorry

/-- Proves `InitHeldOnlyLive`. -/
public theorem initHeldOnlyLive : InitHeldOnlyLive := by
  sorry

/-- Proves `InitGrantsFree`. -/
public theorem initGrantsFree : InitGrantsFree := by
  sorry

/-- Proves `InitRecordsWithinLimits`. -/
public theorem initRecordsWithinLimits : InitRecordsWithinLimits := by
  sorry

/-- Proves `InitUsagesOwned`. -/
public theorem initUsagesOwned : InitUsagesOwned := by
  sorry

/-- Proves `InitUsagesAllocated`. -/
public theorem initUsagesAllocated : InitUsagesAllocated := by
  sorry

/-- Proves `InitLimitsConserved`. -/
public theorem initLimitsConserved : InitLimitsConserved := by
  sorry

/-- Proves `StartWithinLimits`. -/
public theorem startWithinLimits : StartWithinLimits := by
  sorry

end Krepi.Proofs.Objects.Establishment
