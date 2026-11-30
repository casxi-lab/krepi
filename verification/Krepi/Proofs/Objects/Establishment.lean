module

public import Krepi.SpecProperties.Objects.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.InitLemmas
import Krepi.Proofs.Objects.QuotaLemmas

/-!
# Objects: proofs of the establishment of the invariants

One theorem for each registered statement of `Krepi.SpecProperties.Objects`
that `ObjectTable::new` and the state of the composed layer after it
establish the invariants, each functional invariant on its own, and that the
records that the entries start from keep their limits, whose type is exactly
that statement.

Every theorem here is proved, as a restatement of a lemma of
`Krepi.Proofs.Objects.InitLemmas` or `Krepi.Proofs.Objects.QuotaLemmas`.
No proof module imports this one, so that a proved module never imports a
planned theorem; lemmas that several proof modules share go into modules of
their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Objects.Establishment

open Krepi.SpecProperties.Objects

/-- Proves `NewWellFormed`. -/
public theorem newWellFormed : NewWellFormed :=
  fun _ _ _ _ h => new_wellFormed h

/-- Proves `InitWellFormed`. -/
public theorem initWellFormed : InitWellFormed :=
  fun _ _ _ _ h => init_wellFormed h

/-- Proves `InitOwnersLive`. -/
public theorem initOwnersLive : InitOwnersLive :=
  fun _ _ _ _ h => init_ownersLive h

/-- Proves `InitThreadsMatchProcesses`. -/
public theorem initThreadsMatchProcesses : InitThreadsMatchProcesses :=
  fun _ _ _ _ h => init_threadsMatchProcesses h

/-- Proves `InitHeldOnlyLive`. -/
public theorem initHeldOnlyLive : InitHeldOnlyLive :=
  fun _ _ _ _ h => init_heldOnlyLive h

/-- Proves `InitGrantsFree`. -/
public theorem initGrantsFree : InitGrantsFree :=
  fun _ _ _ _ h => init_grantsFree h

/-- Proves `InitRecordsWithinLimits`. -/
public theorem initRecordsWithinLimits : InitRecordsWithinLimits :=
  fun _ _ _ _ h => init_recordsWithinLimits h

/-- Proves `InitUsagesOwned`. -/
public theorem initUsagesOwned : InitUsagesOwned :=
  fun _ _ _ _ h => init_usagesOwned h

/-- Proves `InitUsagesAllocated`. -/
public theorem initUsagesAllocated : InitUsagesAllocated :=
  fun _ _ _ _ h => init_usagesAllocated h

/-- Proves `InitLimitsConserved`. -/
public theorem initLimitsConserved : InitLimitsConserved :=
  fun _ _ _ _ h => init_limitsConserved h

/-- Proves `StartWithinLimits`. -/
public theorem startWithinLimits : StartWithinLimits :=
  ⟨zero_withinLimits, start_withinLimits⟩

end Krepi.Proofs.Objects.Establishment
