module

public import Krepi.Spec.BudgetLedger.State

/-!
# Budget ledger: replenishment and the dispatch credit

`ledger::replenish` and `ledger::available`, rows 5 and 8 of the contract's
entry table (`docs/domains/scheduling/budget-ledger/contract.md`), with the
rules of `Replenishment` and `Charging and debt` (Dispatch credit), and the
two measures of termination of `Replenishment`.

Bringing a record up to date at a time $t$ applies the $k = \pi(t) - q$
boundaries since its `stamp` $q$ at once: its `spent` becomes
$\max(s - k b, 0)$ with its budget $b$, and its `stamp` $\pi(t)$. A class
ledger is brought up to date by the same rule with its cap. One boundary
sets the credit $r - d$ to the smaller of $r - d + b$ and $b$, which is
$s \mapsto \max(s - b, 0)$ on `spent` (`oneBoundary`); `boundaries` applies
it once for each boundary, by recursion on their number, and the rule of the
entries equals it while making a fixed number of steps.

The premises of time are that the time does not decrease within a boot and
stays below $2^{63}$, and that no stamp is later than the period index of
the time of an entry: on such inputs $k$ is the number of boundaries since
the stamp and no value leaves 64 bits. The definitions are total on every
input; the theorems state the premises that they need.
-/

@[expose] public section

namespace Krepi.Spec.BudgetLedger

open Krepi.Spec.Objects (ObjectRef)

/-! ## One boundary and the rule for many -/

/-- The `spent` after one boundary for the budget or cap `b`: the debt is
repaid first and a positive credit never exceeds `b`. -/
def oneBoundary (s b : Nat) : Nat := s - b

/-- The `spent` after `k` boundaries applied one at a time. The number of
boundaries left is the measure of this recursion; the entries do not loop
over boundaries but apply `replenished`. -/
def boundaries (s b : Nat) : Nat → Nat
  | 0 => s
  | k + 1 => boundaries (oneBoundary s b) b k

/-- The `spent` after `k` boundaries in one step, $\max(s - k b, 0)$:
one multiplication and one subtraction, whatever `k` is (`Replenishment`,
First termination). -/
def replenished (s b k : Nat) : Nat := s - k * b

/-- The remaining credit $\max(b - s, 0)$ of a spent `s` for the budget or
cap `b`. -/
def remainingOf (s b : Nat) : Nat := b - s

/-- The debt $\max(s - b, 0)$ of a spent `s` for the budget or cap `b`: the
measure of the second termination, which falls by `b` or to 0 at each
boundary while nothing is charged (`Replenishment`, Second termination). -/
def debtOf (s b : Nat) : Nat := s - b

/-! ## Records and class ledgers brought up to date -/

/-- The remaining credit of a record. -/
def Record.remaining (r : Record) : Nat := remainingOf r.spent.toNat r.budget

/-- The debt of a record. -/
def Record.debt (r : Record) : Nat := debtOf r.spent.toNat r.budget

/-- The remaining credit of the class ledger `c` of class `k`. -/
def Ledger.classRemaining (l : Ledger) (k : Class) (c : ClassLedger) : Nat :=
  remainingOf c.spent.toNat (l.cap k)

/-- The debt of the class ledger `c` of class `k`. -/
def Ledger.classDebt (l : Ledger) (k : Class) (c : ClassLedger) : Nat :=
  debtOf c.spent.toNat (l.cap k)

/-- The record brought up to date at the time `t`. -/
def Ledger.upToDate (l : Ledger) (r : Record) (t : Nat) : Record :=
  { r with
    spent := UInt64.ofNat (replenished r.spent.toNat r.budget (l.index t - r.stamp.toNat))
    stamp := UInt64.ofNat (l.index t) }

/-- The class ledger `c` of class `k` brought up to date at the time `t`. -/
def Ledger.classUpToDate (l : Ledger) (k : Class) (c : ClassLedger) (t : Nat) : ClassLedger :=
  ⟨UInt64.ofNat (replenished c.spent.toNat (l.cap k) (l.index t - c.stamp.toNat)),
    UInt64.ofNat (l.index t)⟩

/-! ## `replenish` -/

/-- The target of `replenish`: a thread, by its reference, or a class. -/
inductive Target where
  | thread (r : ObjectRef)
  | cls (k : Class)
  deriving DecidableEq, Repr, Inhabited

/-- `replenish(target, now)` (`Replenishment`): for a thread, it resolves
the thread, the only check, and writes its record and the class ledger of
its class brought up to date at `now`; for a class, it writes its class
ledger brought up to date, and has no error. -/
def State.replenish (s : State) (target : Target) (now : UInt64) : Except Error State :=
  let l := s.ledger
  match target with
  | .thread r => do
    let i ← s.resolve r
    let rd := s.recordAt i
    let k := rd.cls
    pure ((s.setRecord i (l.upToDate rd now.toNat)).setClass k
      (l.classUpToDate k (l.classes.get k) now.toNat))
  | .cls k => pure (s.setClass k (l.classUpToDate k (l.classes.get k) now.toNat))

/-- The keys that `replenish` changes: the thread slot and the class ledger
of its class, or the class ledger alone. -/
def State.replenishKeys (s : State) : Target → List Key
  | .thread r => [.slot r.slot.toNat, .classLedger (s.recordAt r.slot.toNat).cls]
  | .cls k => [.classLedger k]

/-! ## `available` -/

/-- The four values that `available` gives: the owner of the context, the
dispatch credit, the end of the current period and the effective class. -/
structure Available where
  owner : ObjectRef
  credit : UInt64
  periodEnd : UInt64
  effective : Class
  deriving DecidableEq, Repr, Inhabited

/-- The owner of the context of the thread `r` with the record `rd`: the
thread itself without a source, and the owner of its source with one. -/
def contextOwner (r : ObjectRef) (rd : Record) : ObjectRef :=
  match rd.source with
  | none => r
  | some src => src.owner

/-- `available(thread, now)` (`Charging and debt`, Dispatch credit): it
resolves the thread, the only check, and writes nothing. It gives the owner
$O$ of the context of the thread; the dispatch credit, the smaller of the
remaining credit of the record of $O$ and of the class ledger of the class
of $O$, both brought up to date at `now`; the end of the current period at
`now`; and the effective class of the thread. The record of $O$ is that of
the slot of its reference, which a source names only while the thread of
$O$ lives (`Budget records`, Released threads). -/
def State.available (s : State) (thread : ObjectRef) (now : UInt64) : Except Error Available := do
  let i ← s.resolve thread
  let l := s.ledger
  let rd := s.recordAt i
  let o := contextOwner thread rd
  let orec := l.upToDate (s.recordAt o.slot.toNat) now.toNat
  let k := orec.cls
  let cl := l.classUpToDate k (l.classes.get k) now.toNat
  pure ⟨o, UInt64.ofNat (min orec.remaining (l.classRemaining k cl)),
    UInt64.ofNat (l.periodEnd now.toNat), rd.effective⟩

end Krepi.Spec.BudgetLedger
