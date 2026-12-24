module

public import Krepi.Spec.Dispatch.Basic

/-!
# Dispatch: the decoding of a system call

`dispatch::syscall(immediate, registers)` of the contract's entry table
(`docs/domains/runtime-sdk/dispatch/contract.md`), with the rules of
`Operation numbers and versions` and `Rejection`: it gives the operation of
the dispatch table with the values of its argument registers, or refuses the
call with the status of the first of five checks that fails, in this order:

1. the immediate is 0 (`UNSUPPORTED_OPERATION`);
2. `x7` is `VERSION` (`UNSUPPORTED_VERSION`);
3. bits 16 to 63 of `x8` are 0, the number is not 0, and the table has a row
   for the version and the number (`UNSUPPORTED_OPERATION`);
4. `x6` is 0 (`INVALID_ARGUMENT`);
5. each argument register that the operation does not use, in ascending order
   of its number, is 0 (`INVALID_ARGUMENT`).

The checks 4 and 5 and the registers of check 5 give one status, so the order
among them shows in no result; the definition follows the order of the
contract. The function takes the table of the running image as an argument
and gives a value, so it writes nothing, a refused call included. The check
of the rights of an operation is none of these: the lookups of the handles of
the operation make it, with the rights of the operation, which no register
selects (`Krepi.Spec.Dispatch.Operations`).
-/

@[expose] public section

namespace Krepi.Spec.Dispatch

/-- `dispatch::VERSION`, 1: the only major version of the ABI that release 0.1
accepts. -/
def VERSION : UInt64 := 1

/-- The argument registers that a row does not use, in ascending order. -/
def Row.unused (r : Row α) : List (Fin 6) :=
  (List.finRange 6).filter fun i => !r.uses.contains i

/-- `dispatch::syscall(immediate, registers)` with the dispatch table `t` of
the running image: the five checks in their order, and then the operation of
the row with the values of the argument registers that it uses. -/
def syscall (t : Table α) (immediate : UInt16) (r : Registers) : Except Status (Call α) :=
  if immediate ≠ 0 then .error .unsupportedOperation
  else if r.x7 ≠ VERSION then .error .unsupportedVersion
  else if 0xFFFF < r.x8 ∨ r.x8 = 0 then .error .unsupportedOperation
  else match t.row? r.x7 r.x8 with
    | none => .error .unsupportedOperation
    | some row =>
      if r.x6 ≠ 0 then .error .invalidArgument
      else if row.unused.any fun i => r.args[i] != 0 then .error .invalidArgument
      else .ok ⟨row.operation, row.uses.map fun i => r.args[i]⟩

end Krepi.Spec.Dispatch
