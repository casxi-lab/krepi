module

public import Krepi.Statements.Context.Results
public import Krepi.Statements.Context.Validate
import Mathlib.Util.CountHeartbeats

/-!
# Context: the two write entries refine their specification

The refinement of `Context::set_return_values` and
`Context::set_return_registers`, each from the refinement of
`Context::validate`, which both entries call first:

- `setReturnValues_refines` and `setReturnRegisters_refines` prove the
  statements `ContextSetReturnValues` and `ContextSetReturnRegisters` from
  the statement `ContextValidate`, taken as a hypothesis and used for
  nothing but the call of `validate` with the bounds of the entry.

When `validate` fails, both entries return its error, which the hypothesis
relates to the error of the specification, and leave the context as it was.
When it passes, the write phase writes the given values to the first
elements of the array of the general registers, and the context that it
leaves stands for the context of the specification with the values in `x0`
and `x1`, or in `x0` to `x5`: the other general registers and every other
field keep their values.

The other lemmas of the module are private steps of these two.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP
open KrepiGen.Context
open Krepi.Spec.Context
open Krepi.Statements Krepi.Statements.Context

namespace Krepi.Proofs.Context.Refinement

/-! ## The result of `validate` -/

/-- A success of `validate` that agrees with the specification is a success
of the specification. -/
private theorem setReturn_validate_ok {e : Except Krepi.Spec.Context.Error Unit} {u : Unit}
    (h : Agrees (fun _ _ => True) errorOf (.Ok u) e) : e = .ok () := by
  revert h; cases e <;> simp [Agrees]

/-- A failure of `validate` that agrees with the specification is the failure
of the specification with the mapped error. -/
private theorem setReturn_validate_err {e : Except Krepi.Spec.Context.Error Unit}
    {x : context.ContextError}
    (h : Agrees (fun _ _ => True) errorOf (.Err x : core.result.Result Unit _) e) :
    e = .error (errorOf x) := by
  revert h; cases e <;> simp [Agrees, eq_comm]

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

/-- `Context::set_return_values` refines `Context.setReturnValues`, given the
refinement of `Context::validate`. -/
public theorem setReturnValues_refines (hv : ContextValidate) : ContextSetReturnValues := by
  intro h64 c b x0 x1 hwf
  unfold context.Context.set_return_values
  apply spec_bind (hv h64 c b hwf)
  intro r hr
  cases r with
  | Ok u =>
    simp only [Context.setReturnValues, setReturn_validate_ok hr]
    step*
    subst a_post a1_post
    simp only [Except.map, Writes, true_and]
    exact setReturn_contextOf c _ [x0, x1] (setReturn_values_getD c.x x0 x1)
  | Err e =>
    simp [Context.setReturnValues, setReturn_validate_err hr,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, Except.map,
      Writes]

/-- `Context::set_return_registers` refines `Context.setReturnRegisters`,
given the refinement of `Context::validate`. -/
public theorem setReturnRegisters_refines (hv : ContextValidate) :
    ContextSetReturnRegisters := by
  intro h64 c b values hwf
  unfold context.Context.set_return_registers
  apply spec_bind (hv h64 c b hwf)
  intro r hr
  cases r with
  | Ok u =>
    simp only [Context.setReturnRegisters, setReturn_validate_ok hr]
    step*
    subst_vars
    simp only [Except.map, Writes, true_and, setReturn_valuesOf]
    exact setReturn_contextOf c _ values.val
      (setReturn_registers_getD c.x values.val (by simp))
  | Err e =>
    simp [Context.setReturnRegisters, setReturn_validate_err hr,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, Except.map,
      Writes]

end Krepi.Proofs.Context.Refinement
