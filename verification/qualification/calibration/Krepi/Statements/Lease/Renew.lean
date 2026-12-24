module

public import Krepi.Statements.Lease.Premises
public import Krepi.Statements.Lease.Successor

/-!
# The statement about the target `lease`

It assumes the three premises, the parameter of the last one at the value
that `calibration` gives it.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open KrepiGen.Lease

namespace Krepi.Statements.Lease

/-- A lease is renewed at the next generation of its slot, with the table as
it was, or, at the largest generation, at the generation 0 of the first slot
that is not in use, while one of the capacity is left. -/
def Renew : Prop :=
  Alloc → Encode → Next generationMax →
    ∀ (t : table.Table) (held : Std.U32), t.used.val ≤ t.capacity.val → t.capacity.val ≤ 4 →
      lease.renew t held ⦃ r t' =>
        match r with
        | some h =>
          (h.val % 256 = held.val % 256 ∧ h.val / 256 = held.val / 256 + 1 ∧ t' = t) ∨
            (held.val / 256 = generationMax ∧ h.val = t.used.val ∧
              t.used.val < t.capacity.val ∧ t'.used.val = t.used.val + 1)
        | none => held.val / 256 = generationMax ∧ t.capacity.val ≤ t.used.val ⦄

end Krepi.Statements.Lease
