module

public import Krepi.Statements.Waits.Copies
public import Krepi.Proofs.Objects.Refinement.BasicLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: results, checks and borrows of the code

What the proofs of every layer of the target `waits` use of the generated code beside its own
functions:

- the operator `?` on a result: `branch_ok`, `branch_err`, `from_residual_err`, by which `simp`
  takes a body past a check, and `exc_ok_bind`, `exc_error_bind`, `exc_pure`, `exc_throw`, by which
  it takes the function of the specification past the same check;
- `eq_ok_of_spec`, the equation that a triple gives, and `scalarOf`, the word of the code for a
  number;
- `TableKept` of the backward functions that the translation gives an entry: `tableKept_refl` where
  no function called took the table, `tableKept_wrap` for the borrow that the entry adds,
  `tableKept_comp` for two calls.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Waits
open Krepi.Statements.Waits (TableKept)
open Krepi.Statements.Waits.Objects (InPlace)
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

/-! ## The results of the specification -/

section Except

variable {ε α β : Type}

theorem exc_ok_bind (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl

theorem exc_error_bind (e : ε) (f : α → Except ε β) : (Except.error e >>= f) = .error e := rfl

theorem exc_pure (a : α) : (pure a : Except ε α) = .ok a := rfl

theorem exc_throw (e : ε) : (throw e : Except ε α) = .error e := rfl

end Except

/-! ## The backward function of a borrow of the object table -/

section Borrow

variable {t t₁ : objects.ObjectTable} {f g : objects.ObjectTable → objects.ObjectTable}

/-- A borrow of the table within a borrow of it: the table `t₁` that the inner
one begins with differs from `t` in its slices alone. -/
theorem inPlace_comp (hf : InPlace t f) (hg : InPlace t₁ g) : InPlace t fun t' => f (g t') := by
  intro t'
  exact (hf (g t')).trans (by rw [hg t'])

end Borrow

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

variable {t t₁ t₂ : objects.ObjectTable} {b₁ b₂ : objects.ObjectTable → objects.ObjectTable}

theorem tableKept_refl (t : objects.ObjectTable) : TableKept t t fun x =>
    { x with
      capacities := t.capacities, first := t.first, directory := t.directory,
      counts := t.counts, kernel := t.kernel } :=
  ⟨rfl, fun _ => rfl⟩

/-- The borrow that a function adds around one that it calls. -/
theorem tableKept_wrap (h : TableKept t t₁ b₁) : TableKept t t₁ fun x =>
    { b₁ x with
      capacities := t.capacities, first := t.first, directory := t.directory,
      counts := t.counts, kernel := t.kernel } :=
  ⟨h.1, fun x => by simp only [h.2 x]⟩

theorem tableKept_comp (h : TableKept t t₁ b₁) (h' : TableKept t₁ t₂ b₂) :
    TableKept t t₂ fun x => b₁ (b₂ x) :=
  ⟨h'.1.trans h.1, inPlace_comp h.2 h'.2⟩

end Krepi.Proofs.Waits.Refinement.ObjectsLemmas
