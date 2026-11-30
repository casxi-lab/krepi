module

public import Krepi.Spec.BudgetLedger.Replenish

/-!
# Budget ledger: admission and release

`ledger::admit` and `ledger::release`, rows 2 and 3 of the contract's entry
table (`docs/domains/scheduling/budget-ledger/contract.md`), with the rules
of `Admission and release`, `Budget records` and `Errors`.

`ledger::admit` has two forms, which the specification writes as two
transitions: `admitRoot`, the admission of the root's thread by the kernel
domain, `admit(kernel, root, now)`, which the boot of the root makes once;
and `admit`, the admission of the thread of a new process for the thread of
the process that creates it, `admit(creator, child, class, amounts,
ceiling, now)`. The code has one function, whose first argument tells the
kernel domain from the thread reference of a creator.

An admission carves the holdings of a new thread from those of its creator,
class by class, and a release returns them to the owner. That `class` and
`ceiling` are not above the class of the creator is a check of the
scheduler's admission, which the composer makes; that the child is new and
has no record, and that the owner of a release is the creator of the child,
are premises of the composition that these entries do not check
(`Krepi.Spec.BudgetLedger.Composed` states the composition).
-/

@[expose] public section

namespace Krepi.Spec.BudgetLedger

open Krepi.Spec.Objects (ObjectRef)

/-! ## The record of an admitted thread -/

/-- The record that an admission writes for a new thread of class `k` with
the ceiling `ceiling` and the holdings `h` at the time `t`: `spent` 0 at the
stamp $\pi(t)$, `cpu` 0, no source, the effective class `k` and `pending`
0. -/
def Ledger.admitted (l : Ledger) (k ceiling : Class) (h : PerClass UInt64) (t : Nat) : Record :=
  ⟨k, ceiling, h, 0, UInt64.ofNat (l.index t), 0, none, k, 0⟩

/-! ## `admit` of the root -/

/-- `admit(kernel, root, now)` (`Admission and release`, The root): it
resolves `root`, and then refuses with `AdmissionRejected` when the root flag
is set, also when every cap is 0. It gives the root's thread the class
control, the ceiling control and every unallocated holding as its holdings,
sets the unallocated holdings to 0 and sets the root flag. -/
def State.admitRoot (s : State) (root : ObjectRef) (now : UInt64) : Except Error State := do
  let i ← s.resolve root
  let l := s.ledger
  if l.rootAdmitted then throw .admissionRejected
  let s1 := s.setRecord i (l.admitted .control .control l.unallocated now.toNat)
  pure { s1 with
    ledger := { s1.ledger with unallocated := PerClass.const 0, rootAdmitted := true } }

/-- The keys that the admission of the root changes: the thread slot of the
root and the unallocated holdings with the root flag. -/
def admitRootKeys (root : ObjectRef) : List Key := [.slot root.slot.toNat, .unallocated]

/-! ## `admit` of a thread -/

/-- Check 1 of `admit`: the amount of `k` is not 0, and the amount of each
class above `k` is 0. -/
def amountsValid (k : Class) (amounts : PerClass UInt64) : Bool :=
  (amounts.get k).toNat != 0 && Class.all.all fun j => !j.above k || (amounts.get j).toNat == 0

/-- Check 3 of `admit`: the amount of each class does not exceed the holding
of the creator of that class. -/
def amountsHeld (creator : Record) (amounts : PerClass UInt64) : Bool :=
  Class.all.all fun j => (amounts.get j).toNat ≤ creator.holding j

/-- `admit(creator, child, class, amounts, ceiling, now)` (`Admission and
release`, A thread): it checks in this order and returns the first error:

1. the amount of `class` is not 0, and the amount of each class above
   `class` is 0 (`InvalidConfiguration`);
2. `creator` and then `child` resolve (`WrongPool`, `StaleReference`);
3. the amount of each class does not exceed the holding of `creator` of that
   class (`AdmissionRejected`).

It then writes the record of `creator`, brought up to date at `now`, with
its holding of each class lowered by the amount of that class, its `spent`
kept; and then the record of `child`: the `class`, the `ceiling`, the
holdings that `amounts` gives, `spent` 0 at the stamp $\pi(\mathit{now})$,
`cpu` 0, no source, the effective class `class` and `pending` 0. -/
def State.admit (s : State) (creator child : ObjectRef) (k : Class) (amounts : PerClass UInt64)
    (ceiling : Class) (now : UInt64) : Except Error State := do
  if !amountsValid k amounts then throw .invalidConfiguration
  let ci ← s.resolve creator
  let di ← s.resolve child
  let crec := s.recordAt ci
  if !amountsHeld crec amounts then throw .admissionRejected
  let l := s.ledger
  let c1 := l.upToDate crec now.toNat
  let h := PerClass.ofFn fun j => UInt64.ofNat (c1.holding j - (amounts.get j).toNat)
  pure ((s.setRecord ci { c1 with holdings := h }).setRecord di
    (l.admitted k ceiling amounts now.toNat))

/-- The keys that the admission of a thread changes: the thread slots of the
creator and of the child. -/
def admitKeys (creator child : ObjectRef) : List Key :=
  [.slot creator.slot.toNat, .slot child.slot.toNat]

/-! ## `release` -/

/-- `release(owner, child, now)` (`Admission and release`, Release): it
checks that `owner` and then `child` resolve (`WrongPool`,
`StaleReference`), and that `child` has no source (`OutstandingLoan`). It
then writes the record of `owner`, brought up to date at `now`, with every
holding of `child` added to its holding of the same class, and clears the
record of `child`: its `spent`, with its debt, leaves with it. No class
ledger changes. -/
def State.release (s : State) (owner child : ObjectRef) (now : UInt64) : Except Error State := do
  let oi ← s.resolve owner
  let di ← s.resolve child
  let drec := s.recordAt di
  if drec.source.isSome then throw .outstandingLoan
  let l := s.ledger
  let o1 := l.upToDate (s.recordAt oi) now.toNat
  let h := PerClass.ofFn fun j => UInt64.ofNat (o1.holding j + drec.holding j)
  pure ((s.setRecord oi { o1 with holdings := h }).setRecord di Record.cleared)

/-- The keys that `release` changes: the thread slots of the owner and of
the child. -/
def releaseKeys (owner child : ObjectRef) : List Key :=
  [.slot owner.slot.toNat, .slot child.slot.toNat]

end Krepi.Spec.BudgetLedger
