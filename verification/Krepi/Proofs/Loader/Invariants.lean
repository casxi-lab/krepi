module

public import Krepi.SpecProperties.Loader.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Loader.PlanLemmas
import Krepi.Proofs.Loader.PageLemmas

/-!
# Loader: proofs of the invariants

One theorem for each registered statement of
`Krepi.SpecProperties.Loader.Invariants`, whose type is exactly that
statement, in the order of that module: that each computable check decides
its invariant; the establishment of the invariants by `Plan::new` and by the
step `Limits`; the preservation of each invariant of a plan by a segment
step; and the pages and the reachable plans.

Every theorem here is proved. The proofs of the checks stand here, each
condition of a check against that of its invariant; the other theorems follow
from the lemmas of `Krepi.Proofs.Loader.PlanLemmas` and
`Krepi.Proofs.Loader.PageLemmas` and, for the step `Limits`, from `limits_ok`.
No proof module imports this one; lemmas that several proof modules share are
in modules of their own that hold no registered theorem. Mathlib is imported
so that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Loader.Invariants

open Krepi.Spec.Loader
open Krepi.SpecProperties.Loader

/-- A check of every segment of a list decides the proposition that it decides of
each. -/
private theorem all_iff {f : Segment → Bool} {P : Segment → Prop} (h : ∀ s, f s = true ↔ P s)
    (l : List Segment) : l.all f = true ↔ ∀ s ∈ l, P s := by
  simp only [List.all_eq_true, h]

/-- The ranges of two segments do not meet exactly when one ends before the other
starts. -/
private theorem meets_eq_false_iff (s t : Segment) : s.meets t = false ↔
    s.address.toNat + s.memoryBytes.toNat ≤ t.address.toNat ∨
      t.address.toNat + t.memoryBytes.toNat ≤ s.address.toNat := by
  simp only [Segment.meets, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  simp only [Segment.memoryEnd]
  omega

/-- Proves `CheckWellFormed`. -/
public theorem checkWellFormed : CheckWellFormed := by
  intro p
  simp only [Plan.checkWellFormed, Plan.WellFormed, Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr Iff.rfl (all_iff (fun s => ?_) _)
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, List.contains_cons,
    List.contains_nil, Bool.or_eq_true, Bool.false_eq_true, or_false]
  simp only [Segment.Shaped, Segment.memoryPages, Segment.memoryEnd, Segment.fileEnd, PAGE,
    FLAGS_R, FLAGS_RX, FLAGS_RW]
  constructor
  · rintro ⟨h, hf⟩
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, hf⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, hf⟩
    exact ⟨by omega, hf⟩

/-- Proves `CheckDisjoint`. -/
public theorem checkDisjoint : CheckDisjoint := by
  intro p
  simp only [Plan.checkDisjoint, Plan.Disjoint, decide_eq_true_eq, meets_eq_false_iff]

/-- Proves `CheckInWindow`. -/
public theorem checkInWindow : CheckInWindow := by
  refine fun p l => all_iff (fun s => ?_) _
  simp only [Limits.inSegmentRange, Bool.and_eq_true, decide_eq_true_eq]
  simp only [Limits.top, Limits.stackBytes, Segment.memoryEnd, IMAGE_BASE, PAGE]
  omega

/-- Proves `CheckInImage`. -/
public theorem checkInImage : CheckInImage := by
  refine fun p => all_iff (fun s => ?_) _
  rw [decide_eq_true_eq, Segment.fileEnd, pageCeil, PAGE, Nat.mul_comm 4096]

/-- Proves `CheckSizesFit`. -/
public theorem checkSizesFit : CheckSizesFit := by
  refine fun p => all_iff (fun s => ?_) _
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
    beq_eq_false_iff_ne, beq_iff_eq, decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.toNat_inj,
    Decidable.imp_iff_not_or, not_or, FLAGS_R, FLAGS_RX, ne_eq]

/-- Proves `CheckSegmentsWithin`. -/
public theorem checkSegmentsWithin : CheckSegmentsWithin :=
  fun _ _ => decide_eq_true_iff

/-- Proves `CheckPrivateWithin`. -/
public theorem checkPrivateWithin : CheckPrivateWithin := by
  intro p l
  rw [Plan.checkPrivateWithin, decide_eq_true_eq, rwPages_eq, Plan.PrivateWithin]

/-- Proves `CheckCompatible`. -/
public theorem checkCompatible : CheckCompatible := by
  intro l
  simp only [Limits.checkCompatible, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq,
    UInt32.le_iff_toNat_le, ← UInt32.toNat_inj, UInt32.toNat_zero]
  simp only [Limits.Compatible, MAX_WINDOW_PAGES, MAX_SEGMENTS, MAX_BUNDLE_PAGES]
  omega

/-- Proves `NewWellFormed`. -/
public theorem newWellFormed : NewWellFormed :=
  fun i o b => (new_holds i o b default).1

/-- Proves `NewDisjoint`. -/
public theorem newDisjoint : NewDisjoint :=
  fun i o b => (new_holds i o b default).2.1

/-- Proves `NewInWindow`. -/
public theorem newInWindow : NewInWindow :=
  fun i o b l => (new_holds i o b l).2.2.1

/-- Proves `NewInImage`. -/
public theorem newInImage : NewInImage :=
  fun i o b => (new_holds i o b default).2.2.2.1

/-- Proves `NewSizesFit`. -/
public theorem newSizesFit : NewSizesFit :=
  fun i o b => (new_holds i o b default).2.2.2.2.1

/-- Proves `NewSegmentsWithin`. -/
public theorem newSegmentsWithin : NewSegmentsWithin :=
  fun i o b l => (new_holds i o b l).2.2.2.2.2.1

/-- Proves `NewPrivateWithin`. -/
public theorem newPrivateWithin : NewPrivateWithin :=
  fun i o b l => (new_holds i o b l).2.2.2.2.2.2

/-- Proves `LimitsCompatible`. -/
public theorem limitsCompatible : LimitsCompatible := by
  intro _ _ _ _ h
  obtain ⟨rfl, hc, -⟩ := limits_ok h
  exact hc

/-- Proves `SegmentWellFormed`. -/
public theorem segmentWellFormed : SegmentWellFormed :=
  fun _ _ _ _ => segment_wellFormed

/-- Proves `SegmentDisjoint`. -/
public theorem segmentDisjoint : SegmentDisjoint :=
  fun _ _ _ _ => segment_disjoint

/-- Proves `SegmentInWindow`. -/
public theorem segmentInWindow : SegmentInWindow :=
  fun _ _ _ _ => segment_inWindow

/-- Proves `SegmentInImage`. -/
public theorem segmentInImage : SegmentInImage :=
  fun _ _ _ _ => segment_inImage

/-- Proves `SegmentSizesFit`. -/
public theorem segmentSizesFit : SegmentSizesFit :=
  fun _ _ _ _ => segment_sizesFit

/-- Proves `SegmentSegmentsWithin`. -/
public theorem segmentSegmentsWithin : SegmentSegmentsWithin :=
  fun _ _ _ _ _ => segment_segmentsWithin

/-- Proves `SegmentPrivateWithin`. -/
public theorem segmentPrivateWithin : SegmentPrivateWithin :=
  fun _ _ _ _ _ => segment_privateWithin

/-- Proves `SegmentsShareNoPage`. -/
public theorem segmentsShareNoPage : SegmentsShareNoPage := by
  intro p hw hd
  exact hd.imp_of_mem fun hs ht h => no_shared_page (hw.2 _ hs) (hw.2 _ ht) h

/-- Proves `ReachableHolds`. -/
public theorem reachableHolds : ReachableHolds :=
  fun _ _ => reachable_holds

end Krepi.Proofs.Loader.Invariants
