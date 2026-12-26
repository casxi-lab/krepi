module

public import Krepi.Statements.Waits.Copies
public import Krepi.Proofs.Objects.Refinement.BasicLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: results, checks and borrows of the code

What the proofs of every layer of the target `waits` use of the generated code beside its own
functions:

- the operator `?` on a result: `branch_ok`, `branch_err`, `from_residual_err`, by which `simp`
  takes a body past a check;
- `eq_ok_of_spec`, the equation that a triple gives, and `scalarOf`, the word of the code for a
  number;
- `TableKept` of the backward function that the translation gives an entry: `tableKept_refl`.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Waits
open Krepi.Statements.Waits (TableKept)
open Krepi.Proofs.Objects.Refinement (spec_iff)

namespace Krepi.Proofs.Waits.Refinement.ObjectsLemmas

/-! ## The operator `?` on a result -/

section Try

variable {T E : Type}

theorem branch_ok (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok v : core.result.Result T E) =
      ok (.Continue v) := rfl

theorem branch_err (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T E) =
      ok (.Break (.Err e)) := rfl

/-- The error of a check leaves the function as it is. -/
theorem from_residual_err (e : E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame E) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

end Try

/-! ## Computations that return -/

section Returns

variable {α : Type}

/-- The equation of a triple that fixes the value. -/
theorem eq_ok_of_spec {m : Result α} {v : α} (h : m ⦃ r => r = v ⦄) : m = ok v := by
  obtain ⟨a, ha, rfl⟩ := spec_iff.mp h
  exact ha

/-- An access to an array within its length. -/
theorem index_usize_eq {n : Usize} (v : Array α n) (i : Usize) (h : i.val < v.val.length) :
    Array.index_usize v i = ok v.val[i.val] :=
  eq_ok_of_spec (Array.index_usize_spec v i h)

end Returns

/-! ## Words -/

section Words

/-- The word of the code for a number, modulo its width. -/
def scalarOf (ty : UScalarTy) (n : Nat) : UScalar ty := ⟨BitVec.ofNat ty.numBits n⟩

theorem scalarOf_mod (ty : UScalarTy) (n : Nat) :
    (scalarOf ty n).val = n % 2 ^ ty.numBits := BitVec.toNat_ofNat _ _

theorem scalarOf_val {ty : UScalarTy} {n : Nat} (h : n < 2 ^ ty.numBits) :
    (scalarOf ty n).val = n := by
  rw [scalarOf_mod, Nat.mod_eq_of_lt h]

/-- A word is that of its value. -/
theorem eq_scalarOf {ty : UScalarTy} {x : UScalar ty} {n : Nat} (h : x.val = n) :
    x = scalarOf ty n := by
  subst h
  exact UScalar.eq_of_val_eq (scalarOf_val x.hmax).symm

theorem cast_eq_scalarOf {src : UScalarTy} (ty : UScalarTy) (x : UScalar src) :
    UScalar.cast ty x = scalarOf ty x.val :=
  UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq, scalarOf_mod])

end Words

/-! ## The object table -/

theorem tableKept_refl (t : objects.ObjectTable) : TableKept t t fun x =>
    { x with
      capacities := t.capacities, first := t.first, directory := t.directory,
      counts := t.counts, kernel := t.kernel } :=
  ⟨rfl, fun _ => rfl⟩

end Krepi.Proofs.Waits.Refinement.ObjectsLemmas
