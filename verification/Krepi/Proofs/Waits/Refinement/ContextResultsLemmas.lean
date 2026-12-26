module

public import Krepi.Statements.Waits.Results
public import Krepi.Proofs.Objects.Refinement.BasicLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Context.ContextLemmas

/-!
# Waits: the writes of results into a saved context

`Completion::write` and the six functions of the module `context` that it reaches, each as the
refinement of its counterpart in `Krepi.Spec.Context`: the checks of the program counter, of the
stack pointer and of the SPSR, `Context::validate`, and the two write entries, which leave the
context as it was when the check fails. All but the check of the SPSR take well-formed bounds: the
code fails where the end of a range leaves 64 bits. `completion_write_spec` has the conclusion of
`CompletionWrite`, and `completion_write_returns` proves `CompletionWriteReturns`.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Waits Krepi.Spec.Context Krepi.Statements
open Krepi.Statements.Waits (boundsOf BoundsWellFormed outcomeWords CompletionWriteReturns)
open Krepi.Statements.Waits.Context
open Krepi.Proofs.Objects.Refinement (word64_toNat spec_of_eq agrees_ok_iff agrees_err_iff)
open Krepi.Proofs.Context

namespace Krepi.Proofs.Waits.Refinement.ContextLemmas

/-- An error of the code as the error of the specification of the same name:
`ContextError` as `Error`, in the order of the rules. -/
def contextErrorOf : context.ContextError → Krepi.Spec.Context.Error
  | .CodeRange => .codeRange
  | .StackRange => .stackRange
  | .ProgramCounter => .programCounter
  | .StackPointer => .stackPointer
  | .Pstate => .pstate

/-- The six values of `set_return_registers` as the vector of `x0` to
`x5`. -/
def valuesOf (v : Std.Array U64 6#usize) : Vector UInt64 6 :=
  Vector.ofFn fun i => word64 (v.val.getD i.val 0#u64)

/-! ## Machine words and the rules -/

private theorem word64_toBitVec (x : U64) : (word64 x).toBitVec = x.bv := by
  apply BitVec.eq_of_toNat_eq
  rw [UInt64.toNat_toBitVec, word64_toNat]; rfl

/-! ## The validation -/

/-- The check of rule 3 gives `pcOk`. On well-formed bounds the end of the
code range fits in 64 bits, so the code computes it without overflow, and
an `elr + 4` that `checked_add` refuses lies beyond it. -/
@[step] theorem validate_pc_ok_spec (b : context.Bounds) (elr : U64)
    (hb : (boundsOf b).WellFormed) :
    context.pc_ok b elr ⦃ r => r = pcOk (boundsOf b) (word64 elr) ⦄ := by
  obtain ⟨⟨-, -, -, hc⟩, -⟩ := hb
  simp only [boundsOf, word64_toNat] at hc
  unfold context.pc_ok
  step*
  all_goals
    rw [Bool.eq_iff_iff, pcOk_iff]
    simp only [PcRule, boundsOf, word64_toNat]
    simp_all [U64.max, U64.numBits]
  all_goals omega

/-- The check of rule 4 gives `spOk`. On well-formed bounds the end of the
stack range fits in 64 bits, so the code computes it without overflow. -/
@[step] theorem validate_sp_ok_spec (b : context.Bounds) (sp : U64)
    (hb : (boundsOf b).WellFormed) :
    context.sp_ok b sp ⦃ r => r = spOk (boundsOf b) (word64 sp) ⦄ := by
  obtain ⟨-, ⟨-, -, -, hc⟩⟩ := hb
  simp only [boundsOf, word64_toNat] at hc
  unfold context.sp_ok
  step*
  all_goals
    rw [Bool.eq_iff_iff, spOk_iff]
    simp only [SpRule, boundsOf, word64_toNat]
    simp_all

/-- The check of rule 5 gives `pstateOk`: the masks and the constants of
the code are those of the specification, bit for bit. -/
@[step] theorem validate_pstate_ok_spec (spsr : U64) :
    context.pstate_ok spsr ⦃ r => r = pstateOk (word64 spsr) ⦄ := by
  unfold context.pstate_ok
  step*
  subst i_post i2_post
  rw [Bool.eq_iff_iff, decide_eq_true_eq, pstateOk, beq_iff_eq, ← UInt64.toBitVec_inj,
    U64.eq_equiv_bv_eq, i1_post1, i3_post1]
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_not, word64_toBitVec, UScalar.bv_not]
  unfold context.NZCV_MASK context.USER_PSTATE
  rfl

/-- `Context::validate` on well-formed bounds returns, and its result agrees
with `Context.validate`: success exactly when the three rules hold, and
otherwise the error of the first rule that fails. -/
@[step] theorem validate_spec (c : context.Context) (b : context.Bounds)
    (hb : (boundsOf b).WellFormed) :
    context.Context.validate c b ⦃ r =>
      Agrees (fun _ _ => True) contextErrorOf r ((contextOf c).validate (boundsOf b)) ⦄ := by
  unfold context.Context.validate
  step*
  all_goals
    subst_vars
    simp_all [Context.validate, contextOf, contextErrorOf, Agrees]

/-! ## The general registers after a write -/

/-- An array of general registers whose every element is the value at its
index in `vs`, or the element of `x` past the end of `vs`, stands for the
registers of `x` with the values of `vs` written from `x0`. -/
private theorem setReturn_registersOf (x y : Std.Array U64 31#usize) (vs : List U64)
    (hy : ∀ i < 31, y.val.getD i 0#u64 = vs.getD i (x.val.getD i 0#u64)) :
    registersOf y = Vector.ofFn fun i => (vs.map word64).getD i.val (registersOf x)[i] := by
  apply Vector.ext
  intro i hi
  simp only [registersOf, Vector.getElem_ofFn, Fin.getElem_fin, hy i hi, List.getD_map]

/-- A context whose general registers are those of `c` with the values of
`vs` written from `x0`, and whose other fields are those of `c`, stands for
the context of `c` with the results `vs` written. -/
private theorem setReturn_contextOf (c : context.Context) (y : Std.Array U64 31#usize)
    (vs : List U64) (hy : ∀ i < 31, y.val.getD i 0#u64 = vs.getD i (c.x.val.getD i 0#u64)) :
    contextOf { c with x := y } = (contextOf c).withResults (vs.map word64) := by
  simp only [contextOf, Context.withResults, setReturn_registersOf c.x y vs hy]

/-- The two writes of `set_return_values` put `x0` and `x1` at indices 0
and 1 and keep every other element. -/
private theorem setReturn_values_getD (x : Std.Array U64 31#usize) (x0 x1 : U64) :
    ∀ i < 31, ((x.set 0#usize x0).set 1#usize x1).val.getD i 0#u64 =
      [x0, x1].getD i (x.val.getD i 0#u64) := by
  intro i hi
  rcases i with _ | _ | i <;> simp [List.getD_eq_getElem?_getD]

/-- The six writes of `set_return_registers` put the six values at indices
0 to 5 and keep every other element. -/
private theorem setReturn_registers_getD (x : Std.Array U64 31#usize) (v : List U64)
    (hl : v.length = 6) :
    ∀ i < 31, ((((((x.set 0#usize v[0]).set 1#usize v[1]).set 2#usize v[2]).set 3#usize
      v[3]).set 4#usize v[4]).set 5#usize v[5]).val.getD i 0#u64 =
      v.getD i (x.val.getD i 0#u64) := by
  intro i hi
  rcases i with _ | _ | _ | _ | _ | _ | i <;> simp [List.getD_eq_getElem?_getD, hl]

/-- The six values of `set_return_registers`, in order, are its array of six
words read element by element. -/
private theorem setReturn_valuesOf (v : Std.Array U64 6#usize) :
    (valuesOf v).toList = v.val.map word64 := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [valuesOf]

/-! ## The two write entries -/

/-- `Context::set_return_values` refines `Context.setReturnValues`. -/
theorem set_return_values_spec (c : context.Context) (b : context.Bounds) (x0 x1 : U64)
    (hwf : (boundsOf b).WellFormed) :
    context.Context.set_return_values c b x0 x1 ⦃ r c' =>
      Writes (contextOf · = ·) (fun _ _ => True) (contextErrorOf · = ·) c r c'
        (((contextOf c).setReturnValues (boundsOf b) (word64 x0) (word64 x1)).map (·, ())) ⦄ := by
  unfold context.Context.set_return_values
  apply spec_bind (validate_spec c b hwf)
  intro r hr
  cases r with
  | Ok u =>
    obtain ⟨⟨⟩, hv, -⟩ := agrees_ok_iff.mp hr
    simp only [Context.setReturnValues, hv]
    step*
    subst a_post a1_post
    simp only [Except.map, Writes, true_and]
    exact setReturn_contextOf c _ [x0, x1] (setReturn_values_getD c.x x0 x1)
  | Err e =>
    simp [Context.setReturnValues, agrees_err_iff.mp hr,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, Except.map,
      Writes]

/-- `Context::set_return_registers` refines `Context.setReturnRegisters`. -/
theorem set_return_registers_spec (c : context.Context) (b : context.Bounds)
    (values : Std.Array U64 6#usize) (hwf : (boundsOf b).WellFormed) :
    context.Context.set_return_registers c b values ⦃ r c' =>
      Writes (contextOf · = ·) (fun _ _ => True) (contextErrorOf · = ·) c r c'
        (((contextOf c).setReturnRegisters (boundsOf b) (valuesOf values)).map (·, ())) ⦄ := by
  unfold context.Context.set_return_registers
  apply spec_bind (validate_spec c b hwf)
  intro r hr
  cases r with
  | Ok u =>
    obtain ⟨⟨⟩, hv, -⟩ := agrees_ok_iff.mp hr
    simp only [Context.setReturnRegisters, hv]
    step*
    subst_vars
    simp only [Except.map, Writes, true_and, setReturn_valuesOf]
    exact setReturn_contextOf c _ values.val
      (setReturn_registers_getD c.x values.val (by simp))
  | Err e =>
    simp [Context.setReturnRegisters, agrees_err_iff.mp hr,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, Except.map,
      Writes]

/-! ## The write of a completion -/

/-- What a write entry leaves: the context with the results when `validate` accepts it, and
otherwise the one that it found. -/
private theorem written {e : Except Krepi.Spec.Context.Error Unit}
    {r : core.result.Result Unit context.ContextError} {c c' : context.Context}
    {y : Krepi.Spec.Context.Context}
    (h : Writes (contextOf · = ·) (fun _ _ => True) (contextErrorOf · = ·) c r c'
      ((match e with | .error x => .error x | .ok () => .ok y : Except _ _).map (·, ()))) :
    if Krepi.Spec.Waits.isOk e = true then contextOf c' = y else c' = c := by
  cases e <;> cases r <;> simp_all [Except.map, Krepi.Spec.Waits.isOk]

/-- `Completion::write` on every path: each outcome, each form, and a context that `validate`
accepts or refuses. -/
theorem completion_write_spec (d : waits.Completion) (c : context.Context)
    (bounds : context.Bounds) (code : U64) (hb : BoundsWellFormed bounds) :
    waits.records.Completion.write d c bounds code ⦃ c' =>
      let x := contextOf c
      let registers := word64 code :: outcomeWords d.outcome
      if Krepi.Spec.Waits.isOk (x.validate (boundsOf bounds)) = true then
        contextOf c' = x.withResults (registers.take (match d.form with
          | .Two => 2
          | .Six => 6))
      else c' = c ⦄ := by
  obtain ⟨thread, outcome, form⟩ := d
  unfold waits.records.Completion.write
  refine spec_bind (Pₘ := fun v => outcomeWords outcome = v.val.map word64) ?_ ?_
  · cases outcome <;> exact spec_of_eq rfl rfl
  intro v hv
  obtain ⟨v0, v1, v2, v3, v4, he⟩ : ∃ v0 v1 v2 v3 v4, v.val = [v0, v1, v2, v3, v4] := by
    have hl : v.val.length = 5 := by simp
    match v.val, hl with
    | [v0, v1, v2, v3, v4], _ => exact ⟨v0, v1, v2, v3, v4, rfl⟩
  simp only [hv, he]
  cases form with
  | Two =>
    step as ⟨i, hi⟩
    simp only [he] at hi
    subst hi
    apply spec_bind (set_return_values_spec c bounds code _ hb)
    rintro ⟨r, c'⟩ h
    exact spec_of_eq rfl (written h)
  | Six =>
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    simp only [he] at hi hi1 hi2 hi3 hi4
    subst hi hi1 hi2 hi3 hi4
    apply spec_bind (set_return_registers_spec c bounds _ hb)
    rintro ⟨r, c'⟩ h
    have h := written h
    rw [setReturn_valuesOf] at h
    exact spec_of_eq rfl h

/-- The write of a completion returns. -/
theorem completion_write_returns : CompletionWriteReturns :=
  fun _ d c bounds code hb =>
    spec_mono (completion_write_spec d c bounds code hb) fun _ _ => trivial

end Krepi.Proofs.Waits.Refinement.ContextLemmas
