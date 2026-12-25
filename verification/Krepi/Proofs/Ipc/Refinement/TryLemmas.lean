module

public import Krepi.Statements.Ipc.ObjectsRepresentation
import Mathlib.Util.CountHeartbeats

/-!
# IPC: results, checks and borrows of the code

What the proofs of every layer of the target `ipc` use of the generated code
beside its own functions:

- the operator `?` on a result: `branch_ok`, `branch_err`,
  `from_residual_err`, by which `simp` takes a body past a check;
- the results of the specification: `exc_ok_bind`, `exc_error_bind`,
  `exc_pure`, `exc_throw`, by which `simp` takes its function past the same
  check;
- the backward functions of the entries that take the object table by `&mut`:
  the identity writes in place, and so does the composition of two functions
  that do (`inPlace_id`, `inPlace_comp`).
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open KrepiGen.Ipc
open Krepi.Statements.Ipc.Objects (InPlace)

namespace Krepi.Proofs.Ipc.Refinement.ObjectsLemmas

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

/-- A borrow that ends where it began gives the table that it is given, in the
fields that a write in place leaves. -/
theorem inPlace_id (t : objects.ObjectTable) : InPlace t fun t' =>
    { t with
      processes := t'.processes, threads := t'.threads, endpoints := t'.endpoints,
      notifications := t'.notifications, device_grants := t'.device_grants,
      capability_tables := t'.capability_tables } := fun _ => rfl

/-- A write in place gives back the table that it began with. -/
theorem inPlace_self (h : InPlace t f) : f t = t := h t

/-- A borrow of the table within a borrow of it: the table `t₁` that the inner
one begins with differs from `t` in its slices alone. -/
theorem inPlace_comp (hf : InPlace t f) (hg : InPlace t₁ g) : InPlace t fun t' => f (g t') := by
  intro t'
  exact (hf (g t')).trans (by rw [hg t'])

end Borrow

end Krepi.Proofs.Ipc.Refinement.ObjectsLemmas
