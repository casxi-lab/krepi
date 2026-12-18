module

public import Krepi.SpecProperties.Context.Properties
import Krepi.Proofs.Context.ContextLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Context: proofs of the properties

One theorem for each registered statement of
`Krepi.SpecProperties.Context.Properties`, whose type is exactly that
statement, in the order of that module: the layout, the initial context,
the exactness of `Bounds::new` and of `validate`, the restore of validated
contexts alone, the write of the result registers alone, the user state
across an entry and a return, and the invariants of the CPU on every run.

The three statements about runs are proved by induction on the list of
steps: `InvariantsOnEveryRun` with the two functional invariants and the
bits of `CPACR_EL1` outside FPEN, and `InitialContextClear` and
`ReturnRestoresUserState` with `run_away`, which states what the steps
that leave a thread alone keep of it.

Each theorem names the feature of the component, `krepi.kernel.context`,
as its statement does. Mathlib is imported so that the gate counts the
heartbeats of each theorem.
-/

namespace Krepi.Proofs.Context.Properties

open Krepi.Spec.Context Krepi.SpecProperties.Context

/-! ## Runs -/

private theorem run_append (s : Cpu T) (l₁ l₂ : List (Step T)) :
    s.run (l₁ ++ l₂) = (s.run l₁).bind (·.run l₂) := by
  induction l₁ generalizing s with
  | nil => rfl
  | cons st l ih => simp only [List.cons_append, Cpu.run, ih, Option.bind_assoc]

private theorem set_user {v : Vector Context T} {i t : Fin T} {c : Context}
    (hc : i = t → c.user = (v[t]).user) : ((v.set i c i.isLt)[t]).user = (v[t]).user := by
  rw [Fin.getElem_fin, Vector.getElem_set]; split
  · exact hc (Fin.ext ‹_›)
  · rfl

/-- A step that leaves thread `t` alone keeps the registers of EL0 in its
saved context, and keeps `t` from being the current thread outside the
kernel. -/
private theorem step_away {s s' : Cpu T} {t : Fin T} {st : Step T} (hl : st.LeavesThread t)
    (ha : s.phase = .kernel ∨ s.current ≠ t) (hs : s.step st = some s') :
    (s'.saved[t]).user = (s.saved[t]).user ∧ (s'.phase = .kernel ∨ s'.current ≠ t) := by
  have hc := ha.resolve_left
  cases st <;> simp only [Cpu.step] at hs <;> split at hs <;> (try cases hs)
  case restore.isTrue =>
    obtain ⟨-, rfl⟩ := restore_eq (restore_of_toOption hs); exact ⟨rfl, Or.inr hl⟩
  case save.isTrue.refl =>
    exact ⟨set_user fun e => absurd e (hc (by simp [*])), Or.inl rfl⟩
  case results.isTrue.refl =>
    exact ⟨set_user fun e => by cases e; simp [Context.user, Context.withResults], Or.inl ‹_›⟩
  case setTpidrro.isTrue.refl => exact ⟨set_user fun e => absurd e hl, Or.inl ‹_›⟩
  case create.isTrue.refl => exact ⟨set_user fun e => absurd e hl, Or.inl ‹_›⟩
  all_goals exact ⟨rfl, Or.inr (hc (by simp [*]))⟩

private theorem run_away {t : Fin T} : ∀ {l : List (Step T)} {s s' : Cpu T},
    (∀ st ∈ l, st.LeavesThread t) → (s.phase = .kernel ∨ s.current ≠ t) → s.run l = some s' →
    (s'.saved[t]).user = (s.saved[t]).user ∧ (s'.phase = .kernel ∨ s'.current ≠ t)
  | [], _, _, _, ha, h => by cases h; exact ⟨rfl, ha⟩
  | st :: _, _, _, hl, ha, h => by
    obtain ⟨_, h₁, h₂⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨e₁, a₁⟩ := step_away (hl st (List.mem_cons_self ..)) ha h₁
    obtain ⟨e₂, a₂⟩ := run_away (fun st h => hl st (List.mem_cons_of_mem _ h)) a₁ h₂
    exact ⟨e₂.trans e₁, a₂⟩

private theorem run_inv : ∀ {l : List (Step T)} {s s' : Cpu T}, s.FpWindow → s.TlsRo →
    s.run l = some s' → s'.FpWindow ∧ s'.TlsRo ∧ s'.cpacr &&& ~~~FPEN_MASK = s.cpacr &&& ~~~FPEN_MASK
  | [], _, _, hf, ht, h => by cases h; exact ⟨hf, ht, rfl⟩
  | _ :: _, _, _, hf, ht, h => by
    obtain ⟨_, h₁, h₂⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨f, t, k⟩ := run_inv (step_fpWindow hf h₁) (step_tlsRo ht h₁) h₂
    exact ⟨f, t, k.trans (step_keep h₁)⟩

/-- The restore of a step, then the rest of a run. -/
private theorem run_restore {s s' : Cpu T} {t : Fin T} {b : Bounds} {l : List (Step T)}
    (h : s.run (.restore t b :: l) = some s') : ∃ s₁, s.restore t b = .ok s₁ ∧ s₁.run l = some s' := by
  obtain ⟨s₁, h₁, h₂⟩ := Option.bind_eq_some_iff.1 h
  simp only [Cpu.step] at h₁; split at h₁
  · exact ⟨s₁, restore_of_toOption h₁, h₂⟩
  · cases h₁

/-! ## Properties -/

/-- Proves `LayoutContiguous`. Feature: `krepi.kernel.context`. -/
public theorem layoutContiguous : LayoutContiguous :=
  ⟨by decide, by decide, by decide, by decide, by decide, fun _ => by simp [Field.registers]⟩

/-- Proves `InitialContextClear`. Feature: `krepi.kernel.context`. -/
public theorem initialContextClear : InitialContextClear := by
  intro T s s' t entry sp middle b hl h
  rw [run_append] at h
  obtain ⟨s₃, h₃, h₄⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨s₁, h₁, h₂⟩ := Option.bind_eq_some_iff.1 h₃
  simp only [Cpu.step] at h₁; split at h₁ <;> cases h₁
  obtain ⟨e, -⟩ := run_away hl (Or.inl ‹_›) h₂
  obtain ⟨s₄, h₅, h₆⟩ := run_restore h₄
  obtain ⟨-, rfl⟩ := restore_eq h₅
  cases h₆
  simp only at e ⊢
  rw [e]; simp [Context.user, Context.new, UserRegs.initial]

/-- Proves `BoundsNewExact`. Feature: `krepi.kernel.context`. -/
public theorem boundsNewExact : BoundsNewExact := by
  intro cs cl ss sl
  simp only [← codeRangeOk_iff, ← stackRangeOk_iff]
  refine ⟨fun h => ?_, fun h₁ h₂ => ?_, fun h₁ h₂ => ?_⟩ <;> simp_all [Bounds.new]

/-- Proves `ValidateExact`. Feature: `krepi.kernel.context`. -/
public theorem validateExact : ValidateExact := by
  intro c b
  refine ⟨fun h => ?_, fun h₁ h₂ => ?_, fun h₁ h₂ h₃ => ?_, (validate_ok_iff c b).2⟩ <;>
    simp_all [Context.validate, ← pcOk_iff, ← spOk_iff, ← pstateOk_iff]

/-- Proves `RestoreOnlyValidated`. Feature: `krepi.kernel.context`. -/
public theorem restoreOnlyValidated : RestoreOnlyValidated := by
  intro T s t b
  refine ⟨fun s' h => ?_, fun e he => ?_⟩
  · simp only [Cpu.step] at h; split at h
    · exact (restore_eq (restore_of_toOption h)).1
    · cases h
  · simp only [Cpu.step, Cpu.restore, he]; split <;> rfl

private theorem withResults_x (c : Context) (vs : List UInt64) (i : Nat) (h : i < 31) :
    (c.withResults vs).x[i] = vs.getD i c.x[i] := by
  simp [Context.withResults]

private theorem sameBeyond (c : Context) (vs : List UInt64) :
    c.SameBeyond (c.withResults vs) vs.length := by
  refine ⟨fun i h hi => ?_, by simp [Context.withResults]⟩
  rw [withResults_x, List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]; rfl

/-- Proves `ResultsWriteOnlyResultRegisters`. Feature: `krepi.kernel.context`. -/
public theorem resultsWriteOnlyResultRegisters : ResultsWriteOnlyResultRegisters := by
  refine ⟨fun c b x0 x1 => ⟨fun e => ?_, fun h => ?_, fun c' h => ?_⟩,
    fun c b vs => ⟨fun e => ?_, fun h => ?_, fun c' h => ?_⟩⟩
  · unfold Context.setReturnValues; cases c.validate b <;> simp
  · simp [Context.setReturnValues, h]
  · cases hv : c.validate b <;> simp [Context.setReturnValues, hv] at h
    subst h; exact ⟨by simp [withResults_x], by simp [withResults_x], sameBeyond c [x0, x1]⟩
  · unfold Context.setReturnRegisters; cases c.validate b <;> simp
  · simp [Context.setReturnRegisters, h]
  · cases hv : c.validate b <;> simp [Context.setReturnRegisters, hv] at h
    subst h
    exact ⟨fun i hi => by simp [withResults_x, hi], by simpa using sameBeyond c vs.toList⟩

/-- Proves `ReturnRestoresUserState`. Feature: `krepi.kernel.context`. -/
public theorem returnRestoresUserState : ReturnRestoresUserState := by
  intro T s s' middle b hp ht hl h
  rw [run_append, Option.bind_eq_some_iff] at h
  obtain ⟨s₃, h₃, h₄⟩ := h
  rw [run_append, Option.bind_eq_some_iff] at h₃
  obtain ⟨s₂, h₂, h₃⟩ := h₃
  simp only [Cpu.run, Cpu.step, hp, ite_true, Option.bind_some, Option.some.injEq] at h₂
  subst h₂
  obtain ⟨e, -⟩ := run_away hl (Or.inl rfl) h₃
  obtain ⟨s₄, h₅, h₆⟩ := run_restore h₄
  obtain ⟨-, rfl⟩ := restore_eq h₅
  simp only [Cpu.run, Cpu.step, ite_true, Option.bind_some, Option.some.injEq] at h₆
  subst h₆
  refine ⟨?_, rfl, rfl⟩
  have := ht (by simp [hp])
  simp only [Fin.getElem_fin] at this e ⊢
  rw [e]
  simp only [Cpu.save, Vector.getElem_set, ite_true, Context.user, Fin.getElem_fin, ← this]

/-- Proves `InvariantsOnEveryRun`. Feature: `krepi.kernel.context`. -/
public theorem invariantsOnEveryRun : InvariantsOnEveryRun := by
  intro T regs cpacr current saved steps s' h
  obtain ⟨hf, ht, hk⟩ :=
    run_inv (s := Cpu.coldEntry regs cpacr current saved) (Or.inl ⟨rfl, fpen_withFpen_trap _⟩)
      (fun h => absurd rfl h) h
  simp only [Cpu.coldEntry] at hk
  refine ⟨hf, ht, fun hp => ?_, fun hp => ?_, hk.trans (withFpen_trap_keep _)⟩
  · rcases hf with ⟨-, e⟩ | ⟨n, -⟩
    · simp [fpTrapsAtEl1, e, FPEN_TRAP]
    · exact absurd hp n
  · rcases hf with ⟨k, -⟩ | ⟨-, e⟩
    · simp [hp] at k
    · simp [fpTrapsAtEl0, e]

end Krepi.Proofs.Context.Properties
