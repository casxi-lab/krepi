module

public import Krepi.Spec.Loader.Validate

/-!
# Loader: the shared limits, published once at boot

The one row of the contract's `State fields`
(`docs/domains/runtime-sdk/dispatch/contract.md`): the limits of the loading
part in the kernel root, shared and read-only after boot. The boot CPU
publishes them once, by the acceptance of the step `Limits`, before the first
entry from EL0 and before any other CPU starts; no transaction writes the
field afterwards, so its readers, the segment and commit steps of the
creation component and the boot of the root, hold no token.

The transaction takes the evidence of the owner that the row names, the boot
CPU (`BootCpu`). When it is not enabled it gives none; when the step refuses
the limits it gives the error of the step and leaves the field as it was, and
the boot stops. `syscall` and `validate` keep no field, so no other row is
here.
-/

@[expose] public section

namespace Krepi.Spec.Loader

/-- The boot CPU before any entry from EL0: the owner of the field until it
publishes the limits. -/
structure BootCpu where
  deriving DecidableEq, Repr, Inhabited

/-- The executing CPU at boot, the boot CPU. -/
def BootCpu.boot : BootCpu := {}

/-- The shared field of the module: the limits of the loading part, none until
they are published. -/
structure Shared where
  limits : Option Limits
  deriving DecidableEq, Repr

/-- The state that the boot starts from: no limits. -/
def Shared.boot (_ : BootCpu) : Shared := ⟨none⟩

/-- The step `Limits` by the boot CPU with the facts `b` of the boot and the
fields `l` of the record, enabled once, while no limits are published: the
limits that the step accepts, or its error with the field unchanged. -/
def Shared.publish (_ : BootCpu) (s : Shared) (b : Boot) (l : Limits) :
    Option (Except Error Shared) :=
  match s.limits with
  | some _ => none
  | none => some ((limitsStep b l).map fun l' => ⟨some l'⟩)

end Krepi.Spec.Loader
