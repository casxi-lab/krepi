module

public import Krepi.SpecProperties.Loader.Invariants
import Mathlib.Util.CountHeartbeats

/-!
# Loader: proofs of the invariants

One theorem for each registered statement of
`Krepi.SpecProperties.Loader.Invariants`, whose type is exactly that
statement, in the order of that module: that each computable check decides
its invariant; the establishment of the invariants by `Plan::new` and by the
step `Limits`; the preservation of each invariant of a plan by a segment
step; and the pages and the reachable plans.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Loader.Invariants

open Krepi.SpecProperties.Loader

/-- Proves `CheckWellFormed`. -/
public theorem checkWellFormed : CheckWellFormed := by
  sorry

/-- Proves `CheckDisjoint`. -/
public theorem checkDisjoint : CheckDisjoint := by
  sorry

/-- Proves `CheckInWindow`. -/
public theorem checkInWindow : CheckInWindow := by
  sorry

/-- Proves `CheckInImage`. -/
public theorem checkInImage : CheckInImage := by
  sorry

/-- Proves `CheckSizesFit`. -/
public theorem checkSizesFit : CheckSizesFit := by
  sorry

/-- Proves `CheckSegmentsWithin`. -/
public theorem checkSegmentsWithin : CheckSegmentsWithin := by
  sorry

/-- Proves `CheckPrivateWithin`. -/
public theorem checkPrivateWithin : CheckPrivateWithin := by
  sorry

/-- Proves `CheckCompatible`. -/
public theorem checkCompatible : CheckCompatible := by
  sorry

/-- Proves `NewWellFormed`. -/
public theorem newWellFormed : NewWellFormed := by
  sorry

/-- Proves `NewDisjoint`. -/
public theorem newDisjoint : NewDisjoint := by
  sorry

/-- Proves `NewInWindow`. -/
public theorem newInWindow : NewInWindow := by
  sorry

/-- Proves `NewInImage`. -/
public theorem newInImage : NewInImage := by
  sorry

/-- Proves `NewSizesFit`. -/
public theorem newSizesFit : NewSizesFit := by
  sorry

/-- Proves `NewSegmentsWithin`. -/
public theorem newSegmentsWithin : NewSegmentsWithin := by
  sorry

/-- Proves `NewPrivateWithin`. -/
public theorem newPrivateWithin : NewPrivateWithin := by
  sorry

/-- Proves `LimitsCompatible`. -/
public theorem limitsCompatible : LimitsCompatible := by
  sorry

/-- Proves `SegmentWellFormed`. -/
public theorem segmentWellFormed : SegmentWellFormed := by
  sorry

/-- Proves `SegmentDisjoint`. -/
public theorem segmentDisjoint : SegmentDisjoint := by
  sorry

/-- Proves `SegmentInWindow`. -/
public theorem segmentInWindow : SegmentInWindow := by
  sorry

/-- Proves `SegmentInImage`. -/
public theorem segmentInImage : SegmentInImage := by
  sorry

/-- Proves `SegmentSizesFit`. -/
public theorem segmentSizesFit : SegmentSizesFit := by
  sorry

/-- Proves `SegmentSegmentsWithin`. -/
public theorem segmentSegmentsWithin : SegmentSegmentsWithin := by
  sorry

/-- Proves `SegmentPrivateWithin`. -/
public theorem segmentPrivateWithin : SegmentPrivateWithin := by
  sorry

/-- Proves `SegmentsShareNoPage`. -/
public theorem segmentsShareNoPage : SegmentsShareNoPage := by
  sorry

/-- Proves `ReachableHolds`. -/
public theorem reachableHolds : ReachableHolds := by
  sorry

end Krepi.Proofs.Loader.Invariants
