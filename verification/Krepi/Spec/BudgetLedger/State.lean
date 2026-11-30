module

public import Krepi.Spec.BudgetLedger.Ledger

/-!
# Budget ledger: records and the state of the component

The budget record of a thread with the nine fields of `Budget records`
(`docs/domains/scheduling/budget-ledger/contract.md`), the state on which
the entries of the component act, the resolution of thread references and
the keys of the items that the write entries change (`Check and execute`).

The state holds the ledger of the executing CPU, the record of each thread
slot, by slot number, and the object table of the objects component, which
no entry of this component writes: a thread reference resolves as
`ObjectTable.resolve` states, with its errors in its order, and the record
of a thread is the record of the slot of its reference. The objects
specification's slots hold no record, so the records are held here, one for
each slot of the thread pool; a slot that holds no thread holds the cleared
record, `Record.cleared`, which holds nothing of any class. Which slots are
occupied, and the occupation and the release of a slot, are the object
table's and the composer's (`Krepi.Spec.BudgetLedger.Composed`).

The entries act on the state as on the copies of the write set of their
caller: the write-set buffer itself, its staging, its commit and its
discard belong to the objects component and to the composer, which this
specification does not import. A list of records is an input as its type
admits it: a slot number beyond its length holds the cleared record and a
write there changes nothing; the states that the composer reaches hold one
record for each slot of the thread pool.
-/

@[expose] public section

namespace Krepi.Spec.BudgetLedger

open Krepi.Spec.Objects (ObjectRef ObjectTable)

/-! ## Records -/

/-- A borrowed context: its owner, by the reference of the owner's thread,
and the depth, the number of loans from the owner to the borrower, from 1 to
`MAX_LOAN_DEPTH` (`Terms`, Source). The depth is a count of at most 8 and is
exact here; any width of the code holds it. -/
structure Source where
  owner : ObjectRef
  depth : Nat
  deriving DecidableEq, Repr, Inhabited

/-- `ledger::Record`: the budget record in the slot of a thread
(`Budget records`). The field `class` of the contract is `cls` here, since
`class` is a keyword of Lean. -/
structure Record where
  /-- The class of the thread. -/
  cls : Class
  /-- The class of its ceiling. -/
  ceiling : Class
  /-- One amount for each class; the one of `cls` is the budget. -/
  holdings : PerClass UInt64
  /-- The spent $s$, net of the replenishments it has received. -/
  spent : UInt64
  /-- The period index at which `spent` is up to date. -/
  stamp : UInt64
  /-- The CPU time. -/
  cpu : UInt64
  /-- None, or the owner of the borrowed context and the depth. -/
  source : Option Source
  /-- The effective class. -/
  effective : Class
  /-- The pending ticks: charges from another CPU not yet added to `spent`;
  with one CPU it stays 0. -/
  pending : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- The record of a slot that holds no thread: nothing of any class, no
spending, no CPU time, no source and no pending ticks, with the lowest
class as its class, ceiling and effective class. `release` leaves the
record of the released thread so. -/
def Record.cleared : Record :=
  ⟨.background, .background, PerClass.const 0, 0, 0, 0, none, .background, 0⟩

/-- The budget $b$ of a record, exact: its holding of its own class. -/
def Record.budget (r : Record) : Nat := (r.holdings.get r.cls).toNat

/-- The holding of class `k` of a record, exact. -/
def Record.holding (r : Record) (k : Class) : Nat := (r.holdings.get k).toNat

/-! ## The state -/

/-- The state of the component on one CPU: the ledger of the CPU, the record
of each thread slot by slot number, and the object table, read-only for the
entries of this component. -/
structure State where
  ledger : Ledger
  records : List Record
  table : ObjectTable
  deriving DecidableEq, Repr, Inhabited

/-- The record of thread slot `i`, the cleared record where the list holds
none. -/
def State.recordAt (s : State) (i : Nat) : Record := s.records.getD i Record.cleared

/-- The state with the record of thread slot `i` replaced by `r`; nothing
changes at a slot number beyond the list. -/
def State.setRecord (s : State) (i : Nat) (r : Record) : State :=
  { s with records := s.records.set i r }

/-- The state with the class ledger of class `k` replaced by `c`. -/
def State.setClass (s : State) (k : Class) (c : ClassLedger) : State :=
  { s with ledger := s.ledger.setClass k c }

/-- The resolution of a thread reference: the slot number of a live
reference to a thread, or the error of `ObjectTable.resolve` for the kind
thread, `WrongPool` or `StaleReference`, as that entry gives it. -/
def State.resolve (s : State) (r : ObjectRef) : Except Error Nat :=
  match s.table.resolve r .thread with
  | .ok _ => .ok r.slot.toNat
  | .error e => .error (Error.ofResolve e)

/-! ## Keys of the items that the write entries change -/

/-- The items that a write entry stages and changes (`Check and execute`):
the thread slot of a thread, which holds its record; the class ledger of a
class, keyed by the CPU and the class; and the unallocated holdings with the
root flag, keyed by the CPU. With one CPU the CPU of the last two is the
executing one. -/
inductive Key where
  | slot (i : Nat)
  | classLedger (k : Class)
  | unallocated
  deriving DecidableEq, Repr, Inhabited

/-- Whether `s'` equals `s` outside the items of `keys`: the object table,
the number of records and the read-only fields of the ledger are the same,
and so is every record, class ledger, and the unallocated holdings with the
root flag, whose key is not among `keys`. -/
def State.SameOutside (keys : List Key) (s s' : State) : Prop :=
  s'.table = s.table ∧ s'.records.length = s.records.length ∧
    s'.ledger.epoch = s.ledger.epoch ∧ s'.ledger.period = s.ledger.period ∧
    s'.ledger.caps = s.ledger.caps ∧ s'.ledger.margin = s.ledger.margin ∧
    (∀ i, Key.slot i ∉ keys → s'.recordAt i = s.recordAt i) ∧
    (∀ k, Key.classLedger k ∉ keys → s'.ledger.classes.get k = s.ledger.classes.get k) ∧
    (Key.unallocated ∉ keys →
      s'.ledger.unallocated = s.ledger.unallocated ∧ s'.ledger.rootAdmitted = s.ledger.rootAdmitted)

end Krepi.Spec.BudgetLedger
