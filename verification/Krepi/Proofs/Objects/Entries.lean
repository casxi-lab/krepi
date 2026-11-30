module

public import Krepi.SpecProperties.Objects.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.WriteSetLemmas
import Krepi.Proofs.Objects.QuotaLemmas

/-!
# Objects: proofs about the write entries

One theorem for each registered statement of `Krepi.SpecProperties.Objects`
about the write entries of the component, whose type is exactly that
statement: that `stage`, `occupy`, `release`, `discard` and `commit` keep
the structural invariants of a buffer and of the table that it writes back,
that the quota entries keep the limits of their records, and that `split`
and `merge` transfer limits.

Every theorem here is proved, as a restatement of a lemma of
`Krepi.Proofs.Objects.WriteSetLemmas` or `Krepi.Proofs.Objects.QuotaLemmas`.
No proof module imports this one, so that a proved module never imports a
planned theorem; lemmas that several proof modules share go into modules of
their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Objects.Entries

open Krepi.SpecProperties.Objects

/-! ## Write sets -/

/-- Proves `StageWellFormed`. -/
public theorem stageWellFormed : StageWellFormed :=
  fun _ _ _ _ hw h => stage_wellFormed hw h

/-- Proves `StageFits`. -/
public theorem stageFits : StageFits :=
  fun _ _ _ _ _ hf h => stage_fits hf h

/-- Proves `OccupyWellFormed`. -/
public theorem occupyWellFormed : OccupyWellFormed :=
  fun _ _ _ _ _ _ _ hw h => occupy_wellFormed hw h

/-- Proves `OccupyFits`. -/
public theorem occupyFits : OccupyFits :=
  fun _ _ _ _ _ _ _ hw hf h => occupy_fits hw hf h

/-- Proves `ReleaseWellFormed`. -/
public theorem releaseWellFormed : ReleaseWellFormed :=
  fun _ _ _ _ _ hw h => release_wellFormed hw h

/-- Proves `ReleaseFits`. -/
public theorem releaseFits : ReleaseFits :=
  fun _ _ _ _ _ hw hf h => release_fits hw hf h

/-- Proves `DiscardWellFormed`. -/
public theorem discardWellFormed : DiscardWellFormed :=
  fun _ _ ht => ⟨empty_wellFormed _, empty_fits ht⟩

/-- Proves `CommitWellFormed`. -/
public theorem commitWellFormed : CommitWellFormed :=
  fun _ _ _ _ _ _ _ hf h => (commit_ok h).2.1 ▸ hf

/-! ## Quota records -/

/-- Proves `ChargeWithinLimits`. -/
public theorem chargeWithinLimits : ChargeWithinLimits :=
  fun _ _ _ _ _ hr h => charge_withinLimits hr h

/-- Proves `CreditWithinLimits`. -/
public theorem creditWithinLimits : CreditWithinLimits :=
  fun _ _ _ _ _ hr h => credit_withinLimits hr h

/-- Proves `SplitWithinLimits`. -/
public theorem splitWithinLimits : SplitWithinLimits :=
  fun _ _ _ _ _ _ hp hc h => split_withinLimits hp hc h

/-- Proves `MergeWithinLimits`. -/
public theorem mergeWithinLimits : MergeWithinLimits :=
  fun _ _ _ _ hp hc h => merge_withinLimits hp hc h

/-- Proves `StartRootWithinLimits`. -/
public theorem startRootWithinLimits : StartRootWithinLimits :=
  fun _ _ _ hr h => startRoot_withinLimits hr h

/-- Proves `SplitKeepsLimits`. -/
public theorem splitKeepsLimits : SplitKeepsLimits :=
  fun _ _ _ _ _ _ h j _ =>
    ⟨(split_keepsLimits h j).1, fun k _ => (split_keepsLimits h j).2 k⟩

/-- Proves `MergeKeepsLimits`. -/
public theorem mergeKeepsLimits : MergeKeepsLimits :=
  fun _ _ _ _ h j _ =>
    ⟨(merge_keepsLimits h j).1, (merge_keepsLimits h j).2.1, fun k _ => (merge_keepsLimits h j).2.2 k⟩

end Krepi.Proofs.Objects.Entries
