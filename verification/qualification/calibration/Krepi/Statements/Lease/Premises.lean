module

public import KrepiGen.Lease.Funs

/-!
# Two premises of the target `lease`

What the target `calibration` proves of two functions that `renew` calls,
over the generated types of the target `lease`: each premise has the text of
the statement in `Krepi.Calibration` with its name, and `generationMax` is a
copy. The order differs, so the match of `Alloc` has another helper than in
that module, where it is one of an earlier statement.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open KrepiGen.Lease

namespace Krepi.Statements.Lease

/-- The slot that is allocated is the first that is not in use, while one
of the capacity is left; the capacity and the generations do not change. -/
def Alloc : Prop :=
  ∀ t : table.Table, t.used.val ≤ t.capacity.val →
    t.alloc ⦃ r t' =>
      t'.capacity = t.capacity ∧ t'.generations = t.generations ∧
        match r with
        | some index =>
          index = t.used ∧ t.used.val < t.capacity.val ∧ t'.used.val = t.used.val + 1
        | none => t.capacity.val ≤ t.used.val ∧ t'.used = t.used ⦄

/-- The largest generation that a handle holds, `2 ^ 24 - 1`. -/
def generationMax : Nat := 16777215

/-- A handle packs an index of at most 255 and a generation that fits, the
generation above the eight bits of the index; anything else is refused. -/
def Encode : Prop :=
  ∀ index generation : Std.U32,
    handle.encode index generation ⦃ r =>
      match r with
      | some h =>
        index.val ≤ 255 ∧ generation.val ≤ generationMax ∧
          h.val = generation.val * 256 + index.val
      | none => 255 < index.val ∨ generationMax < generation.val ⦄

end Krepi.Statements.Lease
