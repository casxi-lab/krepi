module

public import Krepi.Proofs.Loader.StepLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Loader: the invariants of a plan along the segment steps

Lemmas for the proofs of the invariants and of the properties of the module
`loader`. Both use `reachable_holds`, which stands here so that neither
registered module imports the other:

- `new_holds`: the plan of `Plan::new` is well-formed and keeps the
  functional invariants;
- `segment_wellFormed`, `segment_disjoint`, `segment_inWindow`,
  `segment_inImage`, `segment_sizesFit`, `segment_segmentsWithin` and
  `segment_privateWithin`: an accepted segment step gives a plan with each
  invariant, the first five from the invariant of the plan before the step
  and the last two from the checks alone;
- `reachable_holds`: all of them on every reachable plan.

Each step lemma comes from `segment_ok`: in the first five the segments that
the plan held keep what they had, and `Fits` gives it for the new one; in the
last two `Fits` gives the bound of the whole plan. Mathlib is imported so that
the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Loader

open Krepi.Spec.Loader
open Krepi.SpecProperties.Loader

/-- The plan of `Plan::new`, which has no segment, is well-formed and keeps the
functional invariants for any limits. -/
theorem new_holds (image offset fileBytes : UInt64) (l : Limits) :
    (Plan.new image offset fileBytes).WellFormed ∧ (Plan.new image offset fileBytes).Holds l := by
  simp [Plan.new, Plan.WellFormed, Plan.Holds, Plan.Disjoint, Plan.InWindow, Plan.InImage,
    Plan.SizesFit, Plan.SegmentsWithin, Plan.PrivateWithin, privatePagesOf]

variable {p p' : Plan} {s : Segment} {l : Limits}

/-- An accepted segment step keeps a plan well-formed. -/
theorem segment_wellFormed (hp : p.WellFormed)
    (h : validate (some p) (.segment s) l = .ok (.segment p')) : p'.WellFormed := by
  obtain ⟨rfl, f⟩ := segment_ok h
  refine ⟨?_, List.forall_mem_append.2 ⟨hp.2, List.forall_mem_singleton.2 f.shaped⟩⟩
  have := f.room.2
  simp only [List.length_append, List.length_singleton]
  omega

/-- An accepted segment step keeps the segments of a plan disjoint. -/
theorem segment_disjoint (hp : p.Disjoint)
    (h : validate (some p) (.segment s) l = .ok (.segment p')) : p'.Disjoint := by
  obtain ⟨rfl, f⟩ := segment_ok h
  exact List.pairwise_append.2 ⟨hp, List.pairwise_singleton _ _,
    fun t ht => List.forall_mem_singleton.2 (f.apart t ht)⟩

/-- An accepted segment step keeps the segments of a plan in the segment range of its
limits. -/
theorem segment_inWindow (hp : p.InWindow l)
    (h : validate (some p) (.segment s) l = .ok (.segment p')) : p'.InWindow l := by
  obtain ⟨rfl, f⟩ := segment_ok h
  exact List.forall_mem_append.2 ⟨hp, List.forall_mem_singleton.2 ⟨f.base, f.guard⟩⟩

/-- An accepted segment step keeps the bytes of the segments of a plan in the entry of
the image. -/
theorem segment_inImage (hp : p.InImage)
    (h : validate (some p) (.segment s) l = .ok (.segment p')) : p'.InImage := by
  obtain ⟨rfl, f⟩ := segment_ok h
  exact List.forall_mem_append.2 ⟨hp, List.forall_mem_singleton.2 f.entry⟩

/-- An accepted segment step keeps the bytes of the segments of a plan fitting their
access. -/
theorem segment_sizesFit (hp : p.SizesFit)
    (h : validate (some p) (.segment s) l = .ok (.segment p')) : p'.SizesFit := by
  obtain ⟨rfl, f⟩ := segment_ok h
  exact List.forall_mem_append.2 ⟨hp, List.forall_mem_singleton.2 ⟨f.bytes, f.full⟩⟩

/-- An accepted segment step gives a plan with at most `image_segments` segments. -/
theorem segment_segmentsWithin
    (h : validate (some p) (.segment s) l = .ok (.segment p')) : p'.SegmentsWithin l := by
  obtain ⟨rfl, f⟩ := segment_ok h
  have := f.room.1
  simp only [Plan.SegmentsWithin, List.length_append, List.length_singleton]
  omega

/-- An accepted segment step gives a plan with the pages of its RW segments within the
limit. -/
theorem segment_privateWithin
    (h : validate (some p) (.segment s) l = .ok (.segment p')) : p'.PrivateWithin l := by
  obtain ⟨rfl, f⟩ := segment_ok h
  exact f.pages

/-- Every plan that `Plan::new` and segment steps with the limits `l` form is
well-formed and keeps the functional invariants for `l`. -/
theorem reachable_holds (h : Plan.Reachable l p) : p.WellFormed ∧ p.Holds l := by
  induction h with
  | new image offset fileBytes => exact new_holds image offset fileBytes l
  | segment _ h ih =>
    obtain ⟨hw, hd, hr, hi, hs, -, -⟩ := ih
    exact ⟨segment_wellFormed hw h, segment_disjoint hd h, segment_inWindow hr h,
      segment_inImage hi h, segment_sizesFit hs h, segment_segmentsWithin h,
      segment_privateWithin h⟩

end Krepi.Proofs.Loader
