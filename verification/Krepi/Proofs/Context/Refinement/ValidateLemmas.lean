module

public import Krepi.Statements.Context.Validate
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Context.ContextLemmas

/-!
# Context: the triples of the initial context, the bounds and the validation

The triples of the generated functions of the `context` component that build
a context or bounds and that check a context against bounds, each stated as
the refinement of its counterpart in `Krepi.Spec.Context`. The triples of
the rule functions and of `validate` carry `@[step]`, so that a proof of a
caller steps over the call with the triple of the callee. No triple here
needs the premise `Usize64`: the code computes on `u64` alone, whose width
does not depend on the platform.

- `contextNew_refines`: `Context::new` gives the context of `Context.new`,
  every field of it.
- `boundsNew_code_range_ok_spec` and `boundsNew_stack_range_ok_spec`: the
  checks of rules 1 and 2 give `codeRangeOk` and `stackRangeOk`, the sums
  of their `checked_add` agreeing with the sums on `Nat`;
  `boundsNew_refines`: `Bounds::new` gives the bounds of `Bounds.new`, or
  its error.
- `validate_pc_ok_spec`, `validate_sp_ok_spec` and `validate_pstate_ok_spec`:
  the checks of rules 3, 4 and 5 give `pcOk`, `spOk` and `pstateOk`; the
  first two read the ends of the ranges of their bounds, which fit in 64
  bits when the bounds are well-formed, their premise.
- `validate_spec`: `Context::validate` on well-formed bounds agrees with
  `Context.validate`, the error with its priority included;
  `validate_refines` is the statement `ContextValidate`.

The other lemmas of the module are private steps of these; the lemmas that
read each rule check of the specification as its rule are those of
`Krepi.Proofs.Context.ContextLemmas`.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Context Krepi.Spec.Context Krepi.Statements Krepi.Statements.Context

namespace Krepi.Proofs.Context.Refinement

/-! ## Machine words and the rules -/

private theorem word64_toNat (x : U64) : (word64 x).toNat = x.val := by
  simp only [word64, UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by scalar_tac)

private theorem word64_toBitVec (x : U64) : (word64 x).toBitVec = x.bv := by
  apply BitVec.eq_of_toNat_eq
  rw [UInt64.toNat_toBitVec, word64_toNat]; rfl

/-! ## The initial context -/

private theorem registersOf_repeat :
    registersOf (Array.repeat 31#usize 0#u64) = Vector.replicate 31 0 := by
  apply Vector.ext; intro i hi
  simp only [registersOf, Vector.getElem_ofFn, Vector.getElem_replicate, Array.repeat_val,
    List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

private theorem vectorsOf_repeat :
    vectorsOf (Array.repeat 32#usize 0#u128) = Vector.replicate 32 0 := by
  apply Vector.ext; intro i hi
  simp only [vectorsOf, Vector.getElem_ofFn, Vector.getElem_replicate, Array.repeat_val,
    List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

/-- `Context::new(entry, sp)` gives the context of `Context.new`: zero
registers, `elr` and `sp` from its arguments, and the constants of the
code, which are those of the specification. -/
theorem contextNew_refines : ContextNew := by
  intro _ entry sp
  unfold context.Context.new context.USER_PSTATE context.DEFAULT_FPCR context.DEFAULT_FPSR
  simp only [spec_ok, contextOf, registersOf_repeat, vectorsOf_repeat]
  rfl

/-! ## Bounds -/

/-- The check of rule 1 gives `codeRangeOk`: a sum that `checked_add`
refuses is one that leaves 64 bits. -/
@[step] theorem boundsNew_code_range_ok_spec (s l : U64) :
    context.code_range_ok s l ⦃ b => b = codeRangeOk (word64 s) (word64 l) ⦄ := by
  unfold context.code_range_ok
  step*
  all_goals
    rw [Bool.eq_iff_iff, codeRangeOk_iff]
    simp only [CodeRule, word64_toNat]
    simp_all [U64.max, U64.numBits]
  all_goals omega

/-- The check of rule 2 gives `stackRangeOk`: a sum that `checked_add`
refuses is one that leaves 64 bits. -/
@[step] theorem boundsNew_stack_range_ok_spec (s l : U64) :
    context.stack_range_ok s l ⦃ b => b = stackRangeOk (word64 s) (word64 l) ⦄ := by
  unfold context.stack_range_ok
  step*
  all_goals
    rw [Bool.eq_iff_iff, stackRangeOk_iff]
    simp only [StackRule, word64_toNat]
    simp_all [U64.max, U64.numBits]
  all_goals omega

/-- `Bounds::new` gives the bounds of `Bounds.new`, or its error,
`CodeRange` before `StackRange`. -/
theorem boundsNew_refines : BoundsNew := by
  intro _ cs cl ss sl
  unfold context.Bounds.new
  step*
  all_goals
    subst_vars
    simp_all [Bounds.new, boundsOf, errorOf, Agrees]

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
      Agrees (fun _ _ => True) errorOf r ((contextOf c).validate (boundsOf b)) ⦄ := by
  unfold context.Context.validate
  step*
  all_goals
    subst_vars
    simp_all [Context.validate, contextOf, errorOf, Agrees]

/-- The statement `ContextValidate`: `validate_spec`, whose premise of the
platform is not needed. -/
theorem validate_refines : ContextValidate := fun _ c b hb => validate_spec c b hb

end Krepi.Proofs.Context.Refinement
