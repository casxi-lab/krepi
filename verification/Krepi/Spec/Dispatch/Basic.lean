module

/-!
# Dispatch: the registers of a call, the statuses and the dispatch table

The values that every part of the specification of `dispatch::syscall`
shares, as the contract of the dispatch component
(`docs/domains/runtime-sdk/dispatch/contract.md`) states them:

- the registers of a system call, `x0` to `x8` of the saved context of the
  current thread (`Terms`, Registers of a call), and its immediate, bits 0
  to 15 of the syndrome, a `UInt16`;
- the three statuses with which the dispatch refuses a call (`Errors`),
  whose numeric codes belong to the ABI inventory;
- a row of the dispatch table: its version and its number, the argument
  registers that its operation uses, in the order of its arguments, and the
  operation (`Terms`, Operation);
- the dispatch table, a list of rows keyed by the version and the number,
  its well-formedness, and the table of the default image, which has no row
  in the diagnostic range (`Operation numbers and versions`);
- `dispatch::Call`, the operation of a row with the values of its argument
  registers (`Rejection`).

The type of the operations is a parameter `α`: the decoding of a call does
not depend on what its operation does, and the statements about it hold for
every such type. The numbers, the registers of the arguments and the operations
of the kernel come from the ABI inventory, which this specification does not
fix; `Krepi.Spec.Dispatch.Operations` lists the operations of release 0.1
with their rights.
-/

@[expose] public section

namespace Krepi.Spec.Dispatch

/-! ## The registers of a call -/

/-- The registers of a call: the argument registers `x0` to `x5`, by number;
the reserved register `x6`; `x7`, the major version of the ABI for which the
caller was built; and `x8`, whose bits 0 to 15 hold the operation number.
Each holds any 64-bit value. -/
structure Registers where
  args : Vector UInt64 6
  x6 : UInt64
  x7 : UInt64
  x8 : UInt64
  deriving DecidableEq, Repr, Inhabited

/-! ## Statuses -/

/-- The statuses with which the dispatch refuses a call (`Errors`). -/
inductive Status where
  | unsupportedOperation
  | unsupportedVersion
  | invalidArgument
  deriving DecidableEq, Repr, Inhabited

/-- The name of a status as the contract writes it. -/
def Status.name : Status → String
  | .unsupportedOperation => "UNSUPPORTED_OPERATION"
  | .unsupportedVersion => "UNSUPPORTED_VERSION"
  | .invalidArgument => "INVALID_ARGUMENT"

/-! ## The dispatch table -/

/-- A row of the dispatch table: the version and the number that select it;
the argument registers that the operation uses, `x0` to `x5` by number, the
register of the first argument first; and the operation. The type admits
any version and number; `Table.WellFormed` states which numbers a row has. -/
structure Row (α : Type) where
  version : UInt64
  number : UInt64
  uses : List (Fin 6)
  operation : α
  deriving DecidableEq, Repr

/-- The dispatch table of an image: its production rows and, in a test build
only, its diagnostic rows. -/
abbrev Table (α : Type) := List (Row α)

/-- The row of a version and a number, none when the table has none. The
first counts when two rows have the same key, which no well-formed table
has. -/
def Table.row? (t : Table α) (version number : UInt64) : Option (Row α) :=
  t.find? fun r => r.version == version && r.number == number

/-- The premise that the ABI inventory gives for the table of every image
(`Operation numbers and versions`): no two rows have the same version and
number; every number is from `0x0001` to `0xFFFF`, the production range
`0x0001` to `0x7FFF` and the diagnostic range `0x8000` to `0xFFFF`; and no
row names an argument register twice. -/
def Table.WellFormed (t : Table α) : Prop :=
  (t.map fun r => (r.version, r.number)).Nodup ∧
    (∀ r ∈ t, 0x0001 ≤ r.number ∧ r.number ≤ 0xFFFF) ∧ ∀ r ∈ t, r.uses.Nodup

instance (t : Table α) : Decidable t.WellFormed :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Whether a number is in the diagnostic range, `0x8000` to `0xFFFF`. -/
def isDiagnostic (number : UInt64) : Bool := 0x8000 ≤ number && number ≤ 0xFFFF

/-- Whether a table has no row in the diagnostic range, as that of the default
image. -/
def Table.NoDiagnostic (t : Table α) : Prop := ∀ r ∈ t, isDiagnostic r.number = false

instance (t : Table α) : Decidable t.NoDiagnostic :=
  inferInstanceAs (Decidable (∀ r ∈ t, _))

/-! ## Decoded calls -/

/-- `dispatch::Call`: the operation that a call reaches and the values of the
argument registers that the operation uses, the first argument first. -/
structure Call (α : Type) where
  operation : α
  arguments : List UInt64
  deriving DecidableEq, Repr

end Krepi.Spec.Dispatch
