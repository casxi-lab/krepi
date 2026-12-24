module

public import Krepi.SpecProperties.Dispatch.Properties
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Dispatch.SyscallLemmas

/-!
# Dispatch: proofs of the properties

One theorem for each property of `Krepi.SpecProperties.Dispatch.Properties`,
whose type is exactly that property, in the order of that module.

Every theorem here is proved: the first three from the lemmas of
`Krepi.Proofs.Dispatch.SyscallLemmas`, and `ResultsKeepOthers` from the
definitions of the ends of a call, by the two cases of `validate`. No proof
module imports this one; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Dispatch.Properties

open Krepi.Spec.Dispatch Krepi.SpecProperties.Dispatch
open Krepi.Spec.Context (Context Bounds)

/-- Proves `EveryRowReached`. -/
public theorem everyRowReached : EveryRowReached := by
  intro α t hw row hm hv vs hl
  refine ⟨Vector.ofFn fun i => vs[row.uses.idxOf i]?.getD 0, ?_⟩
  rw [syscall_row (r := ⟨_, 0, 1, row.number⟩) hw rfl hm hv rfl, ite_eq_left]
  · congr 2
    refine List.ext_getElem (by simp [hl]) fun k h₁ h₂ => ?_
    simp [(hw.2.2 row hm).idxOf_getElem, h₂]
  · exact ⟨rfl, fun i hi => by
      simp [List.idxOf_eq_length hi, List.getElem?_eq_none (Nat.le_of_eq hl)]⟩

/-- Proves `DiagnosticRefused`. -/
public theorem diagnosticRefused : DiagnosticRefused := by
  intro α t immediate r hd h₁ h₂
  have hr : ∀ row ∈ t, row.number ≠ r.x8 := fun row hm hn => by
    have := hd row hm
    simp [isDiagnostic, hn, h₁, h₂] at this
  refine ⟨?_, fun h0 h7 => ?_⟩
  · cases h : syscall t immediate r with
    | error => rfl
    | ok c =>
      obtain ⟨row, -, ⟨hm, -, hn⟩, -⟩ := syscall_ok h
      exact absurd hn (hr row hm)
  · rw [h0]
    exact syscall_noRow h7 (.inr (.inr fun row hm _ => hr row hm))

/-- Proves `OperationFromNumber`. -/
public theorem operationFromNumber : OperationFromNumber := by
  intro α t immediate r c h
  obtain ⟨row, hr, ⟨hm, hv, hn⟩, ho⟩ := syscall_ok h
  refine ⟨⟨row, hm, hv, hn, ho⟩, fun immediate' r' c' h' h8 => ?_⟩
  obtain ⟨row', hr', -, ho'⟩ := syscall_ok h'
  rw [h8, hr] at hr'
  cases hr'
  exact ho'.symm.trans ho

/-! ## The end of a call -/

/-- A context keeps every field of itself. -/
private theorem keepsOthers_refl (c : Context) : KeepsOthers c c :=
  ⟨fun _ _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- When `validate` refuses the context, the write of the result registers keeps it. -/
private theorem writeResults_error {b : Bounds} {c : Context} {err : Krepi.Spec.Context.Error}
    (h : c.validate b = .error err) (vs : Vector UInt64 6) : writeResults b c vs = c := by
  simp only [writeResults, Context.setReturnRegisters, h]

/-- When `validate` passes the context, the write of the result registers replaces the
first registers by the six values. -/
private theorem writeResults_ok {b : Bounds} {c : Context} (h : c.validate b = .ok ())
    (vs : Vector UInt64 6) : writeResults b c vs = c.withResults vs.toList := by
  simp only [writeResults, Context.setReturnRegisters, h]

/-- The write of the result registers keeps every field but `x0` to `x5`, `elr` among
those that it keeps. -/
private theorem writeResults_keeps (b : Bounds) (c : Context) (vs : Vector UInt64 6) :
    KeepsOthers c (writeResults b c vs) ∧ (writeResults b c vs).elr = c.elr := by
  cases h : c.validate b with
  | error => rw [writeResults_error h]; exact ⟨keepsOthers_refl c, rfl⟩
  | ok =>
    rw [writeResults_ok h]
    refine ⟨⟨fun i h hi => ?_, by simp [Context.withResults]⟩, by simp [Context.withResults]⟩
    simp only [Context.withResults, Vector.getElem_ofFn]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hi)]
    rfl

/-- When `validate` passes the context, the write of the result registers of a status
and results leaves the status in `x0`, the first five results from `x1` on and 0 after
them. -/
private theorem writeResults_holds {b : Bounds} {c : Context} (h : c.validate b = .ok ())
    (status : UInt64) (rs : List UInt64) :
    HoldsResults (writeResults b c (resultRegisters status rs)) status rs := by
  rw [writeResults_ok h]
  refine ⟨by simp [Context.withResults, resultRegisters], fun ⟨i, hi⟩ => ?_⟩
  simp [Context.withResults, resultRegisters, show i + 1 < 6 by omega]

/-- Proves `ResultsKeepOthers`. -/
public theorem resultsKeepOthers : ResultsKeepOthers := by
  intro ok b c
  have hs rs : (Ending.success rs).apply ok b c = writeResults b c (resultRegisters ok rs) := by
    simp only [Ending.apply, Ending.registers?]
  have hf status : (Ending.failure status).apply ok b c =
      writeResults b c (resultRegisters status []) := by
    simp only [Ending.apply, Ending.registers?]
  have ha : Ending.again.apply ok b c = { c with elr := c.elr - 4 } := by
    simp [Ending.apply, Ending.registers?]
  have hb : Ending.blocked.apply ok b c = c := by simp [Ending.apply, Ending.registers?]
  have hn : Ending.noReturn.apply ok b c = c := by simp [Ending.apply, Ending.registers?]
  refine ⟨fun e => ?_, ?_⟩
  · cases e with
    | success rs => rw [hs]; exact (writeResults_keeps b c _).imp_right fun h _ => h
    | failure status => rw [hf]; exact (writeResults_keeps b c _).imp_right fun h _ => h
    | blocked => rw [hb]; exact ⟨keepsOthers_refl c, fun _ => rfl⟩
    | noReturn => rw [hn]; exact ⟨keepsOthers_refl c, fun _ => rfl⟩
    | again => rw [ha]; exact ⟨keepsOthers_refl c, fun h => absurd rfl h⟩
  · simp only [hs, hf, ha, hb, hn]
    exact ⟨fun h => ⟨writeResults_holds h ok, fun status => writeResults_holds h status []⟩,
      fun err h => ⟨fun _ => writeResults_error h _, fun _ => writeResults_error h _⟩, by
      simp [Registers.ofContext]⟩

end Krepi.Proofs.Dispatch.Properties
