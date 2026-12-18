module

public import Krepi.SpecProperties.Context.Invariants
import Krepi.Proofs.Context.ContextLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Context: proofs of the invariants

One theorem for each registered statement of
`Krepi.SpecProperties.Context.Invariants`, whose type is exactly that
statement: that each check decides its invariant, that the entries and the
cold entry establish the invariants, that the save, the restore and every
step of a run preserve the two invariants of a CPU, and that each operation
that changes a saved context keeps its frame well-formed. The lemmas that
the proofs of the properties use as well are those of
`Krepi.Proofs.Context.ContextLemmas`.

Each theorem names the feature of the component, `krepi.kernel.context`,
as its statement does. Mathlib is imported so that the gate counts the
heartbeats of each theorem.
-/

namespace Krepi.Proofs.Context.Invariants

open Krepi.Spec.Context Krepi.SpecProperties.Context

/-! ## Checks -/

/-- Proves `CheckBoundsWellFormed`. Feature: `krepi.kernel.context`. -/
public theorem checkBoundsWellFormed : CheckBoundsWellFormed := by
  intro b; simp [Bounds.checkWellFormed, Bounds.WellFormed, codeRangeOk_iff, stackRangeOk_iff]

/-- Proves `CheckContextWellFormed`. Feature: `krepi.kernel.context`. -/
public theorem checkContextWellFormed : CheckContextWellFormed := by
  intro c b
  simp [Context.checkWellFormed, Context.WellFormed, pcOk_iff, spOk_iff, pstateOk_iff, and_assoc]

/-- Proves `CheckFpWindow`. Feature: `krepi.kernel.context`. -/
public theorem checkFpWindow : CheckFpWindow := by
  intro T s; cases h : s.phase <;> simp [Cpu.checkFpWindow, Cpu.FpWindow, h]

/-- Proves `CheckTlsRo`. Feature: `krepi.kernel.context`. -/
public theorem checkTlsRo : CheckTlsRo := by
  intro T s; by_cases h : s.phase = .kernel <;> simp [Cpu.checkTlsRo, Cpu.TlsRo, h]

/-! ## Establishment -/

/-- Proves `BoundsNewWellFormed`. Feature: `krepi.kernel.context`. -/
public theorem boundsNewWellFormed : BoundsNewWellFormed := by
  intro cs cl ss sl b h
  by_cases h1 : codeRangeOk cs cl <;> by_cases h2 : stackRangeOk ss sl <;> simp [Bounds.new, h1, h2] at h
  subst h; exact ⟨(codeRangeOk_iff _ _).1 h1, (stackRangeOk_iff _ _).1 h2⟩

/-- Proves `NewWellFormed`. Feature: `krepi.kernel.context`. -/
public theorem newWellFormed : NewWellFormed := by
  intro entry sp b; simp [Context.WellFormed, Context.new, PstateRule]

/-- Proves `ColdEntryFpWindow`. Feature: `krepi.kernel.context`. -/
public theorem coldEntryFpWindow : ColdEntryFpWindow :=
  fun _ _ _ _ _ => Or.inl ⟨rfl, fpen_withFpen_trap _⟩

/-- Proves `ColdEntryTlsRo`. Feature: `krepi.kernel.context`. -/
public theorem coldEntryTlsRo : ColdEntryTlsRo :=
  fun _ _ _ _ _ h => absurd rfl h

/-! ## Preservation -/

/-- Proves `SaveFpWindow`. Feature: `krepi.kernel.context`. -/
public theorem saveFpWindow : SaveFpWindow := fun _ s _ => save_fpWindow s

/-- Proves `RestoreFpWindow`. Feature: `krepi.kernel.context`. -/
public theorem restoreFpWindow : RestoreFpWindow := fun _ _ _ _ _ _ h => restore_fpWindow h

/-- Proves `SaveTlsRo`. Feature: `krepi.kernel.context`. -/
public theorem saveTlsRo : SaveTlsRo := by
  intro T s hp h
  refine ⟨fun h' => absurd rfl h', ?_⟩
  simp [Cpu.save, h (by simp [hp])]

/-- Proves `RestoreTlsRo`. Feature: `krepi.kernel.context`. -/
public theorem restoreTlsRo : RestoreTlsRo := fun _ _ _ _ _ _ h => restore_tlsRo h

/-- Proves `StepFpWindow`. Feature: `krepi.kernel.context`. -/
public theorem stepFpWindow : StepFpWindow := fun _ _ _ _ h hs => step_fpWindow h hs

/-- Proves `StepTlsRo`. Feature: `krepi.kernel.context`. -/
public theorem stepTlsRo : StepTlsRo := fun _ _ _ _ h hs => step_tlsRo h hs

/-! ## Well-formedness -/

private theorem wellFormed_withResults (c : Context) (vs : List UInt64) (b : Bounds) :
    (c.withResults vs).WellFormed b ↔ c.WellFormed b := by
  simp only [Context.WellFormed, Context.withResults]

/-- Proves `SetReturnValuesWellFormed`. Feature: `krepi.kernel.context`. -/
public theorem setReturnValuesWellFormed : SetReturnValuesWellFormed := by
  intro c b x0 x1 c' h
  cases hv : c.validate b <;> simp [Context.setReturnValues, hv] at h
  subst h; exact (wellFormed_withResults _ _ _).2 ((validate_ok_iff c b).1 hv)

/-- Proves `SetReturnRegistersWellFormed`. Feature: `krepi.kernel.context`. -/
public theorem setReturnRegistersWellFormed : SetReturnRegistersWellFormed := by
  intro c b vs c' h
  cases hv : c.validate b <;> simp [Context.setReturnRegisters, hv] at h
  subst h; exact (wellFormed_withResults _ _ _).2 ((validate_ok_iff c b).1 hv)

/-- Proves `SaveWellFormed`. Feature: `krepi.kernel.context`. -/
public theorem saveWellFormed : SaveWellFormed := by
  intro T s i b h
  by_cases hc : s.current = i
  · subst hc; simpa [Cpu.save, Context.WellFormed] using h
  · simpa [Cpu.save, Vector.getElem_set, Fin.val_ne_of_ne hc] using h

/-- Proves `RestoreWellFormed`. Feature: `krepi.kernel.context`. -/
public theorem restoreWellFormed : RestoreWellFormed := by
  intro T s t b s' h
  obtain ⟨hw, rfl⟩ := restore_eq h
  exact ⟨rfl, hw⟩

end Krepi.Proofs.Context.Invariants
