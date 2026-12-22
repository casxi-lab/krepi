module

public import Krepi.Spec.Objects.Table

/-!
# Budget ledger: classes, parameters, errors and periods

The values that every part of the specification of the `budget-ledger`
component shares, as its contract
(`docs/domains/scheduling/budget-ledger/contract.md`) states them:

- the three classes, control, interactive and background, from the highest
  to the lowest, and a value for each class (`Terms`, Class);
- the platform parameters that `Ledger::new` takes, in microseconds
  (`Classes`, Platform parameters);
- the seven errors of the error table, in its order (`Errors`): five of this
  component and `WrongPool` and `StaleReference` of the objects component,
  which the entries return as they are;
- `MAX_LOAN_DEPTH` = 8 (`Lending`, `Work bounds`);
- the period index $\pi(t) = \lfloor (t - E) / P \rfloor$ and the end of the
  current period (`Terms`, Period index).

Thread references are those of the objects component, `ObjectRef`, and a
thread resolves as `ObjectTable.resolve` of that component states, with its
errors and their order: this specification imports the object table and no
other module of that component beyond the table's own imports.

Machine widths are explicit where a value crosses an entry: times, amounts,
the frequency and the platform parameters are `UInt64`. Inside a definition
arithmetic is on `Nat`, which does not wrap, and every rule that compares
with a power of two compares the exact value.
-/

@[expose] public section

namespace Krepi.Spec.BudgetLedger

open Krepi.Spec.Objects (ObjectError)

/-! ## Classes -/

/-- The three priority classes, from the highest to the lowest
(`Terms`, Class). -/
inductive Class where
  | control
  | interactive
  | background
  deriving DecidableEq, Repr, Inhabited

/-- The place of a class in the order: control 2, interactive 1, background
0, so that a higher class has the higher level. -/
def Class.level : Class → Nat
  | .control => 2
  | .interactive => 1
  | .background => 0

/-- Whether class `a` is above class `b`. -/
def Class.above (a b : Class) : Bool := b.level < a.level

/-- The higher of two classes. -/
def Class.max (a b : Class) : Class := if a.level < b.level then b else a

/-- The lower of two classes. -/
def Class.min (a b : Class) : Class := if a.level < b.level then a else b

/-- The three classes, from the highest to the lowest. -/
def Class.all : List Class := [.control, .interactive, .background]

/-- The name of a class as the contract writes it. -/
def Class.name : Class → String
  | .control => "control"
  | .interactive => "interactive"
  | .background => "background"

/-- A value for each of the three classes. -/
structure PerClass (α : Type) where
  control : α
  interactive : α
  background : α
  deriving DecidableEq, Repr

/-- The value of a class. -/
def PerClass.get (v : PerClass α) : Class → α
  | .control => v.control
  | .interactive => v.interactive
  | .background => v.background

/-- The values with the value of class `k` replaced by `a`. -/
def PerClass.set (v : PerClass α) (k : Class) (a : α) : PerClass α :=
  match k with
  | .control => { v with control := a }
  | .interactive => { v with interactive := a }
  | .background => { v with background := a }

/-- The same value for every class. -/
def PerClass.const (a : α) : PerClass α := ⟨a, a, a⟩

/-- The value of each class from a function of the class. -/
def PerClass.ofFn (f : Class → α) : PerClass α :=
  ⟨f .control, f .interactive, f .background⟩

instance [Inhabited α] : Inhabited (PerClass α) := ⟨PerClass.const default⟩

/-! ## Platform parameters -/

/-- `ledger::Parameters`: the platform parameters of a board in
microseconds, `REPLENISH_PERIOD`, `CONTROL_CAP`, `INTERACTIVE_CAP`,
`BACKGROUND_CAP` and `KERNEL_MARGIN` (`Classes`, Platform parameters). -/
structure Parameters where
  replenishPeriod : UInt64
  controlCap : UInt64
  interactiveCap : UInt64
  backgroundCap : UInt64
  kernelMargin : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- The cap of a class among the parameters. -/
def Parameters.cap (p : Parameters) : Class → UInt64
  | .control => p.controlCap
  | .interactive => p.interactiveCap
  | .background => p.backgroundCap

/-! ## Errors -/

/-- `ledger::LedgerError`: the seven errors of the error table of `Errors`, in
its order. `wrongPool` and `staleReference` are the errors of the objects
component that the resolution of a thread reference gives. -/
inductive Error where
  | invalidConfiguration
  | overflow
  | wrongPool
  | staleReference
  | outstandingLoan
  | admissionRejected
  | loanDepth
  deriving DecidableEq, Repr, Inhabited

/-- The name of an error as the contract writes it. -/
def Error.name : Error → String
  | .invalidConfiguration => "InvalidConfiguration"
  | .overflow => "Overflow"
  | .wrongPool => "WrongPool"
  | .staleReference => "StaleReference"
  | .outstandingLoan => "OutstandingLoan"
  | .admissionRejected => "AdmissionRejected"
  | .loanDepth => "LoanDepth"

/-- An error of `ObjectTable.resolve` for the kind thread, as the entries of
this component return it: `WrongPool` as it is, and every other error as
`StaleReference`. For the kind thread `resolve` gives no error but these
two, so the second case only keeps the function total. -/
def Error.ofResolve : ObjectError → Error
  | .wrongPool => .wrongPool
  | _ => .staleReference

/-! ## Constants and periods -/

/-- `MAX_LOAN_DEPTH` = 8: the largest number of loans from the owner of a
context to the thread that runs on it (`Lending`). -/
def MAX_LOAN_DEPTH : Nat := 8

/-- The microseconds of a second, $10^6$: a parameter $u$ in microseconds at
the frequency $f$ in hertz is $u f / 10^6$ ticks. -/
def MICROS : Nat := 1000000

/-- The period index $\pi(t) = \lfloor (t - E) / P \rfloor$ of the time `t`
for the epoch `E` and the period `P` (`Terms`, Period index). The time is
not before the epoch by the premises of time; before it the index is 0. -/
def periodIndex (E P t : Nat) : Nat := (t - E) / P

/-- The end of the current period at `t`, $E + (\pi(t) + 1) P$, the next
boundary after `t`. -/
def periodEnd (E P t : Nat) : Nat := E + (periodIndex E P t + 1) * P

end Krepi.Spec.BudgetLedger
