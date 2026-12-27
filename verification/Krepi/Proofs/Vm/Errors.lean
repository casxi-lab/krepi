module

public import Krepi.SpecProperties.Vm.Errors
import Mathlib.Util.CountHeartbeats

/-!
# VM: proof of the order of errors

One theorem for the property of `Krepi.SpecProperties.Vm.Errors`, whose type
is exactly that property: each of the eight entries that take the reference
of a process gives an error exactly when it is that of the first row of its
table whose condition holds; and `check_config` refuses exactly the records
that the contract refuses, and gives the values that it names.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Vm.Errors

open Krepi.SpecProperties.Vm

/-- Proves `ErrorsAsListed`. -/
public theorem errorsAsListed : ErrorsAsListed := by
  sorry

end Krepi.Proofs.Vm.Errors
