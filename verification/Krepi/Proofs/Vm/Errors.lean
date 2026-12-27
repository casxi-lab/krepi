module

public import Krepi.SpecProperties.Vm.Errors
import Krepi.Proofs.Vm.ErrorLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: proof of the order of errors

One theorem for the property of `Krepi.SpecProperties.Vm.Errors`, whose type
is exactly that property: each of the eight entries that take the reference
of a process gives an error exactly when it is that of the first row of its
table whose condition holds; and `check_config` refuses exactly the records
that the contract refuses, and gives the values that it names.

Every theorem here is proved: `Krepi.Proofs.Vm.ErrorLemmas` walks each entry
and its table together, one check after the other. No proof module imports this
one; lemmas that several proof modules share are in modules of their own that
hold no registered theorem. Mathlib is imported so that the gate counts the
heartbeats of each theorem. No feature document covers the component, so the
theorems name no feature ID.
-/

namespace Krepi.Proofs.Vm.Errors

open Krepi.SpecProperties.Vm
open Krepi.Proofs.Vm.ErrorLemmas

/-- Proves `ErrorsAsListed`. -/
public theorem errorsAsListed : ErrorsAsListed :=
  ⟨fun s h p => ⟨take_rows s p, reserve_rows h p, commit_rows h p, decommit_rows h p,
    mprotect_rows h p, mprotect_same h p, release_rows h p, acknowledge_rows h p,
    revokeStep_rows h p⟩, config_rows⟩

end Krepi.Proofs.Vm.Errors
