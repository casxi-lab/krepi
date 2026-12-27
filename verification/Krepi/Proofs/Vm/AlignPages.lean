module

public import Krepi.SpecProperties.Vm.AlignPages
import Mathlib.Util.CountHeartbeats

/-!
# VM: proofs of the alignment with the page tables

One theorem for each statement of `Krepi.SpecProperties.Vm.AlignPages`, whose
type is exactly that statement, in the order of that module: a plan in flight
is one that the entries of the page-tables component give, and leaves a table
set that stands for the state after its `acknowledge`; the other steps leave
one that stands for the state; and the lookup of a page finds the leaves of
the state.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Vm.AlignPages

open Krepi.SpecProperties.Vm

/-- Proves `PlansApply`. -/
public theorem plansApply : PlansApply := by
  sorry

/-- Proves `OthersKeepTables`. -/
public theorem othersKeepTables : OthersKeepTables := by
  sorry

/-- Proves `LookupMatchesLeaves`. -/
public theorem lookupMatchesLeaves : LookupMatchesLeaves := by
  sorry

end Krepi.Proofs.Vm.AlignPages
