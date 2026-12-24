module

public import Krepi.SpecProperties.Loader.Properties
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Loader.PlanLemmas
import Krepi.Proofs.Loader.PageLemmas

/-!
# Loader: proofs of the properties

One theorem for each property of `Krepi.SpecProperties.Loader.Properties`,
whose type is exactly that property, in the order of that module.

Every theorem here is proved: the first three from the invariants on every
reachable plan (`reachable_holds`), the first of them with the lemmas of
`Krepi.Proofs.Loader.PageLemmas` and the third with `commit_ok`; the last from
`limits_ok`. No proof module imports this one; lemmas that several proof
modules share are in modules of their own that hold no registered theorem.
Mathlib is imported so that the gate counts the heartbeats of each theorem. No
feature document covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Loader.Properties

open Krepi.Spec.Loader
open Krepi.SpecProperties.Loader

/-- Proves `NoWritableExecutablePage`. -/
public theorem noWritableExecutablePage : NoWritableExecutablePage := by
  rintro l p hp n ⟨hw, hx⟩
  obtain ⟨hf, hd, hr, -⟩ := reachable_holds hp
  simp only [Plan.executablePage, List.any_eq_true, Bool.and_eq_true, bne_iff_ne] at hx
  obtain ⟨t, ht, htx, htn⟩ := hx
  simp only [Plan.writablePage, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
    bne_iff_ne] at hw
  rcases hw with hw | ⟨s, hs, hsw, hsn⟩
  · exact stack_page_not_segment (hr t ht).2 n ⟨hw, htn⟩
  · refine no_shared_page (hf.2 s hs) (hf.2 t ht) (disjoint_forall hd hs ht ?_) n ⟨hsn, htn⟩
    intro he
    rw [← he] at htx
    obtain ⟨-, -, -, -, -, -, h | h | h⟩ := hf.2 s hs
    · exact hsw (by rw [h]; decide)
    · exact hsw (by rw [h]; decide)
    · exact htx (by rw [h]; decide)

/-- Proves `SegmentsBelowGuard`. -/
public theorem segmentsBelowGuard : SegmentsBelowGuard := by
  intro l p hp s hs a h1 h2
  have := (reachable_holds hp).2.2.1 s hs
  simp only [Limits.inGuard, Limits.inStack, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  simp only [Limits.top, Limits.stackBytes, IMAGE_BASE, PAGE]
  omega

/-- Proves `CommitWithinPrivatePages`. -/
public theorem commitWithinPrivatePages : CommitWithinPrivatePages := by
  intro l p entry n hp h
  obtain ⟨hn, hl, h4, s, hs, hf, h1, h2⟩ := commit_ok h
  obtain ⟨ha, -, hm, -⟩ := (reachable_holds hp).1.2 s hs
  exact ⟨hn, hl, h4, s, hs, hf, h1, by omega⟩

/-- Proves `LimitsKeepWindow`. -/
public theorem limitsKeepWindow : LimitsKeepWindow := by
  intro plan b l l' h
  obtain ⟨hl, hc, -, ht, -⟩ := limits_ok h
  unfold Limits.Compatible at hc
  have htop : l.top = 0x4020000000 + 4096 * l.imageWindowPages.toNat := rfl
  have hstack : l.stackBytes = 4096 * l.imageStackPages.toNat := rfl
  refine ⟨hl, htop, ?_, rfl, fun a => ?_, fun a => ?_, ?_⟩
  · rw [IMAGE_END]
    omega
  · rw [Limits.inStack, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    omega
  · rw [Limits.inGuard, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, PAGE]
    omega
  · omega

end Krepi.Proofs.Loader.Properties
