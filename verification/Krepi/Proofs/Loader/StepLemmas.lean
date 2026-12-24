module

public import Krepi.SpecProperties.Loader.Invariants
import Mathlib.Util.CountHeartbeats

/-!
# Loader: what an accepted step gives

Lemmas about the three steps of `loader::validate`, in the numbers of the
contract, for the other proof modules of the component:

- `rwPages_eq`: the pages of the RW segments of a list are the same in the
  specification (`rwPages`) and in the statements (`privatePagesOf`);
- `segment_ok`: a segment step that accepts gives the plan with the segment
  after those that it held, and the segment broke none of the checks
  (`Fits`);
- `commit_ok` and `limits_ok`: the same for the other two steps.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Loader

open Krepi.Spec.Loader
open Krepi.SpecProperties.Loader

/-- The pages of the RW segments, summed over the segments with the flags 6 or
over all with 0 for the others. -/
theorem rwPages_eq (l : List Segment) : rwPages l = privatePagesOf l := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    simp only [rwPages, privatePagesOf, List.filter_cons, List.map_cons, List.sum_cons] at ih ⊢
    by_cases h : s.flags = 6
    · simp [h, FLAGS_RW, Segment.memoryPages, PAGE] at ih ⊢
      exact ih
    · simp [h, FLAGS_RW] at ih ⊢
      exact ih

/-- What the eleven checks of a segment step leave of the segment `s`, the plan
`p` and the limits `l`: the form of the segment, its bytes against its access,
its place in the window and in the entry of the image, no shared page, and the
two quotas. -/
structure Fits (p : Plan) (s : Segment) (l : Limits) : Prop where
  shaped : s.Shaped
  bytes : s.fileBytes.toNat ≤ s.memoryBytes.toNat
  full : s.flags = 4 ∨ s.flags = 5 → s.fileBytes.toNat = s.memoryBytes.toNat
  base : 0x4020000000 ≤ s.address.toNat
  guard : s.address.toNat + s.memoryBytes.toNat + 4096 * (l.imageStackPages.toNat + 1) ≤
    0x4020000000 + 4096 * l.imageWindowPages.toNat
  entry : s.offset.toNat + s.fileBytes.toNat ≤ 4096 * ((p.fileBytes.toNat + 4095) / 4096)
  apart : ∀ t ∈ p.segments, t.address.toNat + t.memoryBytes.toNat ≤ s.address.toNat ∨
    s.address.toNat + s.memoryBytes.toNat ≤ t.address.toNat
  room : p.segments.length < l.imageSegments.toNat ∧ p.segments.length < 8
  pages : privatePagesOf (p.segments ++ [s]) ≤ l.imagePrivatePages.toNat

/-- An accepted segment step gives the plan with the segment after those that it
held, and the segment fits the plan and the limits. -/
theorem segment_ok {p p' : Plan} {s : Segment} {l : Limits}
    (h : validate (some p) (.segment s) l = .ok (.segment p')) :
    p' = { p with segments := p.segments ++ [s] } ∧ Fits p s l := by
  have h : segmentStep (some p) s l = .ok p' := by
    revert h
    simp only [validate]
    cases segmentStep (some p) s l <;> simp [Except.map]
  unfold segmentStep at h
  simp only at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  rename_i h1 h2 h3 h4 h5 h6 h8 h9 h10 h11
  cases h
  simp only [not_or, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj, UInt64.toNat_zero] at h1
  simp only [PAGE, not_or, Decidable.not_not] at h2
  simp only [Segment.memoryEnd, Segment.fileEnd, not_or] at h3
  simp only [FLAGS_R, FLAGS_RX, FLAGS_RW, ne_eq, not_and, Decidable.not_not] at h4 h5
  simp only [Limits.inSegmentRange, Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true,
    decide_eq_true_eq] at h6
  simp only [Limits.stackBytes, Limits.top, Segment.memoryEnd, IMAGE_BASE, PAGE] at h6
  simp only [pageCeil, PAGE, Segment.fileEnd] at h8
  simp only [List.any_eq_true, not_exists, not_and, Segment.meets, Bool.and_eq_true,
    decide_eq_true_eq] at h9
  simp only [Segment.memoryEnd] at h9
  simp only [MAX_SEGMENTS] at h10
  rw [rwPages_eq] at h11
  have hf : s.flags = 4 ∨ s.flags = 5 ∨ s.flags = 6 := by
    by_cases a : s.flags = 4
    · exact .inl a
    · by_cases b : s.flags = 5
      · exact .inr (.inl b)
      · exact .inr (.inr (h4 a b))
  refine ⟨rfl, ⟨⟨h2.1, h2.2.1, h2.2.2, h1.1, by omega, by omega, hf⟩, by omega, ?_, h6.1, by omega,
    by omega, ?_, by omega, by omega⟩⟩
  · intro hx
    rw [h5 (by rcases hx with hx | hx <;> rw [hx] <;> decide)]
  · intro t ht
    have := h9 t ht
    omega

/-- An accepted commit step gives the private pages of the image, within the limit,
for an entry that is a multiple of 4 and lies in an RX segment of the plan. -/
theorem commit_ok {p : Plan} {entry : UInt64} {l : Limits} {n : Nat}
    (h : validate (some p) (.commit entry) l = .ok (.commit n)) :
    n = privatePagesOf p.segments + l.imageStackPages.toNat ∧ n ≤ l.imagePrivatePages.toNat ∧
      entry.toNat % 4 = 0 ∧ ∃ s ∈ p.segments, s.flags = 5 ∧ s.address.toNat ≤ entry.toNat ∧
        entry.toNat < s.address.toNat + s.memoryBytes.toNat := by
  have h : commitStep (some p) entry l = .ok n := by
    revert h
    simp only [validate]
    cases commitStep (some p) entry l <;> simp [Except.map]
  unfold commitStep at h
  simp only at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  rename_i h1 h2 h3 h4
  cases h
  simp only [Bool.not_eq_true', Bool.not_eq_false, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    Segment.contains, decide_eq_true_eq] at h3
  rw [Plan.privatePages, rwPages_eq] at h4 ⊢
  exact ⟨rfl, by omega, by omega, h3⟩

/-- An accepted step `Limits` gives the limits as they were, compatible with each other,
for a record of at least 92 bytes, a child whose tables are at most those of the facts of
the boot, and the root's pages and the bundle's pages and entries within the limits. -/
theorem limits_ok {plan : Option Plan} {b : Boot} {l l' : Limits}
    (h : validate plan (.limits b) l = .ok (.limits l')) :
    l' = l ∧ l.Compatible ∧ 92 ≤ b.recordBytes.toNat ∧
      2 + (l.imageWindowPages.toNat + 511) / 512 + 1 ≤ b.tables.toNat ∧
      b.rootPrivatePages.toNat ≤ l.rootPrivatePages.toNat ∧
      b.bundlePages.toNat ≤ l.bundlePages.toNat ∧
      b.bundleEntries.toNat ≤ l.bundleEntries.toNat := by
  have h : limitsStep b l = .ok l' := by
    revert h
    simp only [validate]
    cases limitsStep b l <;> simp [Except.map]
  unfold limitsStep at h
  simp only at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  rename_i h1 h2 h3 h4 h5 h6
  cases h
  simp only [LOADING_PART_END] at h1
  simp only [MAX_WINDOW_PAGES, MAX_SEGMENTS, MAX_BUNDLE_PAGES] at h2
  simp only [Limits.tables] at h4
  refine ⟨rfl, ?_, ?_⟩
  · unfold Limits.Compatible
    omega
  · omega

end Krepi.Proofs.Loader
