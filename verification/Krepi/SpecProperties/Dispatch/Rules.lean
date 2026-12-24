module

public import Krepi.Spec.Dispatch.Syscall

/-!
# Dispatch: the rules of the dispatch function

The rules 1 to 5 that the contract states for `syscall`
(`docs/domains/runtime-sdk/dispatch/contract.md`, `Rejection`, The rules of the
dispatch function), each a proposition that a theorem below
`Krepi.Proofs.Dispatch` proves, for every operation type and every table; the
rules 4 and 5, which name one row, take a well-formed table, the premise that
the ABI inventory gives for the table of every image:

1. `ImmediateRefused`: an immediate other than 0;
2. `VersionRefused`: with the immediate 0, a version other than `VERSION`, 1;
3. `NumberRefused`: with both, an `x8` with a bit of bits 16 to 63 set, the
   number 0, or an `x8` without a row of the version 1;
4. `UnusedRefused`: with a row, an `x6` or an argument register that its
   operation does not use other than 0;
5. `CallAccepted`: otherwise the operation of the row with the values of the
   argument registers that it uses.

On a well-formed table the premises of the five cover every call and exclude each
other, so together they fix the result of `syscall`. They name the rows of the
table by membership and the registers one by one, and use neither the search of a
row nor the list of unused registers of the specification. Rule 6, `syscall`
writes nothing, is the type of the function: its result is a call or a status and
holds no state.
-/

@[expose] public section

namespace Krepi.SpecProperties.Dispatch

open Krepi.Spec.Dispatch

/-- Rule 1: an immediate other than 0 gives `UNSUPPORTED_OPERATION`, whatever the
registers hold. -/
def ImmediateRefused : Prop :=
  ∀ (α : Type) (t : Table α) (immediate : UInt16) (r : Registers),
    immediate ≠ 0 → syscall t immediate r = .error .unsupportedOperation

/-- Rule 2: with the immediate 0, an `x7` other than 1 gives
`UNSUPPORTED_VERSION`, whatever the other registers hold. -/
def VersionRefused : Prop :=
  ∀ (α : Type) (t : Table α) (r : Registers),
    r.x7 ≠ 1 → syscall t 0 r = .error .unsupportedVersion

/-- Rule 3: with the immediate 0 and the version 1, an `x8` above `0xFFFF`, the
number 0, and a number that no row of the version 1 has give
`UNSUPPORTED_OPERATION`, whatever the other registers hold; the first two also in a
table that has a row with such a number. -/
def NumberRefused : Prop :=
  ∀ (α : Type) (t : Table α) (r : Registers), r.x7 = 1 →
    (0xFFFF < r.x8 ∨ r.x8 = 0 ∨ ∀ row ∈ t, row.version = 1 → row.number ≠ r.x8) →
    syscall t 0 r = .error .unsupportedOperation

/-- Rule 4: in a well-formed table, with the immediate 0, the version 1 and the
number of a row of the version 1, an `x6` other than 0, or another value than 0 in
an argument register that the row does not use, gives `INVALID_ARGUMENT`. -/
def UnusedRefused : Prop :=
  ∀ (α : Type) (t : Table α) (r : Registers), t.WellFormed → r.x7 = 1 →
    ∀ row ∈ t, row.version = 1 → row.number = r.x8 →
      (r.x6 ≠ 0 ∨ ∃ i : Fin 6, i ∉ row.uses ∧ r.args[i] ≠ 0) →
      syscall t 0 r = .error .invalidArgument

/-- Rule 5: in a well-formed table, with the immediate 0, the version 1, the number
of a row of the version 1, and 0 in `x6` and in each argument register that the row
does not use, the result is the operation of the row with the values of the
registers that it uses, in the order of its arguments. -/
def CallAccepted : Prop :=
  ∀ (α : Type) (t : Table α) (r : Registers), t.WellFormed → r.x7 = 1 → r.x6 = 0 →
    ∀ row ∈ t, row.version = 1 → row.number = r.x8 →
      (∀ i : Fin 6, i ∉ row.uses → r.args[i] = 0) →
      syscall t 0 r = .ok ⟨row.operation, row.uses.map fun i => r.args[i]⟩

end Krepi.SpecProperties.Dispatch
