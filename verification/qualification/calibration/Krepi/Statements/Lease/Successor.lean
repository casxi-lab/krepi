module

public import KrepiGen.Lease.Funs

/-!
# The premise of the target `lease` on a function that it cuts

What the target `calibration` proves of `handle::next`, which `lease` leaves
without a body. The largest generation is a parameter of the premise, as a
definition is that a target cannot state over its own types.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open KrepiGen.Lease

namespace Krepi.Statements.Lease

/-- The next handle names the same slot at the next generation, unless the
generation is the largest. -/
def Next (generationMax : Nat) : Prop :=
  ∀ h : Std.U32,
    handle.next h ⦃ r =>
      match r with
      | some h' => h'.val % 256 = h.val % 256 ∧ h'.val / 256 = h.val / 256 + 1
      | none => h.val / 256 = generationMax ⦄

end Krepi.Statements.Lease
