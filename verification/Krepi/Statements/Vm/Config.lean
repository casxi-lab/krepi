module

public import Krepi.Statements.Vm.Premises

/-!
# VM: refinement of the check of the capacity record

The statement that relates `check_config` to `checkConfig` of `Krepi.Spec.Vm.Config`.
-/

@[expose] public section

open Aeneas
open Aeneas.Std (Slice U8 U32)
open KrepiGen.Vm
open Krepi.Spec.Vm

namespace Krepi.Statements.Vm

/-- `vm::check_config(record, processes)`: the `Config` of `checkConfig` of the bytes of
the record and the process capacity, or its error. It takes no premise: the record is any
bytes, of any length, and the capacity any number. The statement does not say that the
bytes of a record for which a `Config` is given make the object part or the loading part
of a capacity record.
Feature: `krepi.kernel.kernel-memory`. -/
def CheckConfig : Prop :=
  Usize64 →
  ∀ (record : Slice U8) (processes : U32),
    vm.check_config record processes ⦃ r =>
      Agrees (fun c C => configOf c = C) errorOf r
        (checkConfig (record.val.map byte) (word32 processes)) ⦄

end Krepi.Statements.Vm
