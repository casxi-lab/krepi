module

public import Krepi.SpecProperties.Objects.Invariants
import Mathlib.Util.CountHeartbeats

/-!
# Objects: proofs about the write entries

One theorem for each registered statement of `Krepi.SpecProperties.Objects`
about the write entries of the component, whose type is exactly that
statement: that `stage`, `occupy`, `release`, `discard` and `commit` keep
the structural invariants of a buffer and of the table that it writes back,
that the quota entries keep the limits of their records, and that `split`
and `merge` transfer limits.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Objects.Entries

open Krepi.SpecProperties.Objects

/-! ## Write sets -/

/-- Proves `StageWellFormed`. -/
public theorem stageWellFormed : StageWellFormed := by
  sorry

/-- Proves `StageFits`. -/
public theorem stageFits : StageFits := by
  sorry

/-- Proves `OccupyWellFormed`. -/
public theorem occupyWellFormed : OccupyWellFormed := by
  sorry

/-- Proves `OccupyFits`. -/
public theorem occupyFits : OccupyFits := by
  sorry

/-- Proves `ReleaseWellFormed`. -/
public theorem releaseWellFormed : ReleaseWellFormed := by
  sorry

/-- Proves `ReleaseFits`. -/
public theorem releaseFits : ReleaseFits := by
  sorry

/-- Proves `DiscardWellFormed`. -/
public theorem discardWellFormed : DiscardWellFormed := by
  sorry

/-- Proves `CommitWellFormed`. -/
public theorem commitWellFormed : CommitWellFormed := by
  sorry

/-! ## Quota records -/

/-- Proves `ChargeWithinLimits`. -/
public theorem chargeWithinLimits : ChargeWithinLimits := by
  sorry

/-- Proves `CreditWithinLimits`. -/
public theorem creditWithinLimits : CreditWithinLimits := by
  sorry

/-- Proves `SplitWithinLimits`. -/
public theorem splitWithinLimits : SplitWithinLimits := by
  sorry

/-- Proves `MergeWithinLimits`. -/
public theorem mergeWithinLimits : MergeWithinLimits := by
  sorry

/-- Proves `StartRootWithinLimits`. -/
public theorem startRootWithinLimits : StartRootWithinLimits := by
  sorry

/-- Proves `SplitKeepsLimits`. -/
public theorem splitKeepsLimits : SplitKeepsLimits := by
  sorry

/-- Proves `MergeKeepsLimits`. -/
public theorem mergeKeepsLimits : MergeKeepsLimits := by
  sorry

end Krepi.Proofs.Objects.Entries
