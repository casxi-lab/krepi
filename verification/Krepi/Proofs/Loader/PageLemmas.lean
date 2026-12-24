module

public import Krepi.SpecProperties.Loader.Invariants
import Mathlib.Util.CountHeartbeats

/-!
# Loader: the pages of a plan

Lemmas about the pages that a segment and the initial stack hold, which the
proofs of the invariants and of the properties of the module `loader` use:

- `no_shared_page`: two segments whose addresses and sizes are multiples of a
  page and of which one ends before the other starts share no page;
- `stack_page_not_segment`: a page of the initial stack is no page of a
  segment that ends at least a page below the stack;
- `disjoint_forall`: any two different segments of a plan with disjoint
  segments are apart, in either order.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Loader

open Krepi.Spec.Loader

/-- Two segments of the form that a step accepts, of which one ends before the other
starts, hold no page both. -/
theorem no_shared_page {s t : Segment} (hs : s.Shaped) (ht : t.Shaped)
    (h : s.address.toNat + s.memoryBytes.toNat ≤ t.address.toNat ∨
      t.address.toNat + t.memoryBytes.toNat ≤ s.address.toNat) (n : Nat) :
    ¬ (s.hasPage n = true ∧ t.hasPage n = true) := by
  obtain ⟨hs1, -, hs2, -⟩ := hs
  obtain ⟨ht1, -, ht2, -⟩ := ht
  simp only [Segment.hasPage, Bool.and_eq_true, decide_eq_true_eq]
  simp only [Segment.memoryEnd, PAGE]
  omega

/-- A page of the initial stack is no page of a segment that ends at least a page below
the stack. -/
theorem stack_page_not_segment {s : Segment} {l : Limits}
    (h : s.address.toNat + s.memoryBytes.toNat + 4096 * (l.imageStackPages.toNat + 1) ≤
      0x4020000000 + 4096 * l.imageWindowPages.toNat) (n : Nat) :
    ¬ (l.stackHasPage n = true ∧ s.hasPage n = true) := by
  simp only [Limits.stackHasPage, Limits.inStack, Segment.hasPage, Bool.and_eq_true,
    decide_eq_true_eq]
  simp only [Limits.top, Limits.stackBytes, Segment.memoryEnd, IMAGE_BASE, PAGE]
  omega

/-- Of any two different segments of a plan whose segments are disjoint, one ends before
the other starts. -/
theorem disjoint_forall {p : Plan} (h : p.Disjoint) {s t : Segment} (hs : s ∈ p.segments)
    (ht : t ∈ p.segments) (hne : s ≠ t) :
    s.address.toNat + s.memoryBytes.toNat ≤ t.address.toNat ∨
      t.address.toNat + t.memoryBytes.toNat ≤ s.address.toNat := by
  rw [Plan.Disjoint, List.pairwise_iff_getElem] at h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
  rcases Nat.lt_trichotomy i j with hij | rfl | hij
  · exact h i j hi hj hij
  · exact absurd rfl hne
  · exact (h j i hj hi hij).symm

end Krepi.Proofs.Loader
