module

public import Krepi.Spec.BudgetLedger.Composed

/-!
# Budget ledger: invariants

The invariants of the state of the `budget-ledger` component and the
statements that `Ledger::new`, the write entries and the transitions of the
composed layer establish and preserve them
(`docs/domains/scheduling/budget-ledger/contract.md`). The state is the
ledger of a CPU, the record of each thread slot and the object table; the
state of the composed layer adds the creator of each thread and the thread
to which each thread has lent its context.

The invariants are of two kinds:

- **Structural**, the shape of the values: a well-formed ledger, whose
  period and caps pass checks 3 and 4 of `Ledger::new`
  (`Ledger.WellFormed`); a well-formed state, with one record for each
  thread slot (`State.WellFormed`); and a well-formed state of the composed
  layer, with one creator and one loan entry for each thread slot
  (`Composed.WellFormed`).
- **Functional**, what the state means: Conservation (`State.Conserved`);
  the holdings by class (`State.HoldingsByClass`); the bounds at a time
  (`State.Bounded`); the depth and the effective class of every loan
  (`State.LoansShaped`); the root flag and the unallocated holdings
  (`State.UnallocatedShaped`); no pending ticks with one CPU
  (`State.PendingZero`); and, on the composed layer, the three rules of the
  composition: free thread slots hold nothing (`Composed.FreeCleared`),
  creators live (`Composed.CreatorsLive`) and loans match the sources
  (`Composed.LoansMatch`).

Every invariant quantifies over lists, the records, the classes and the
thread slots of a value, so it is decidable in the specification. The
statements are propositions that theorems below `Krepi.Proofs.BudgetLedger`
prove, in six groups: the establishment of the invariants by `Ledger::new`
and the state after it, one statement for each invariant; the preservation
of the structural invariant by each write entry, one lemma for each, and of
each functional invariant that holds at every time, one statement for each
entry and invariant, on a well-formed state where all of them hold
(`State.Holds`); the preservation of the bounds by each write entry under
the premises of time; three statements of preservation under the premises
of the composition; the two measures of termination of `Replenishment`;
and, on the composed layer, the establishment of its invariants, their
preservation by each transition, and Conservation and the holdings by
class on every reachable state, with no premise but reachability.

`admit` alone does not keep Conservation, and `release` keeps neither it
nor the holdings by class: the child of an admission is to hold nothing and
not to be its creator, and the owner of a release is to be another thread
whose class is not below the child's, premises of the composition that the
entries do not check (`Admission and release`). Their statements take
these premises, which the guards of the creation and of the reap and the
structural invariants of the composed layer give: the slot of a new thread
was free, so it holds the cleared record, and a creator that resolves to
it holds nothing of the budget that check 3 requires; the owner of a reap
is the creator of the child, another thread whose class is not below the
child's. The definitions extend the namespace of the specification.
-/

@[expose] public section

namespace Krepi.Spec.BudgetLedger

open Krepi.Spec.Objects (ObjectRef ObjectTable Capacities Storage)

/-! ## The state of the component -/

/-- **Structural invariant of a ledger.** The period is at least 1 tick and
below $2^{62}$ ticks, and the caps and the margin add up to at most the
period: checks 3 and 4 of `Ledger::new`, which no entry changes. -/
abbrev Ledger.WellFormed (l : Ledger) : Prop :=
  1 ≤ l.P ∧ l.P < 2 ^ 62 ∧
    l.cap .control + l.cap .interactive + l.cap .background + l.margin.toNat ≤ l.P

/-- **Structural invariant of the state.** A well-formed ledger, and one
record for each slot of the thread pool. -/
abbrev State.WellFormed (s : State) : Prop :=
  s.ledger.WellFormed ∧ s.records.length = s.table.capacity .thread

/-- The holdings of class `k` of all records; a cleared record holds
nothing. -/
def State.holdingsOf (s : State) (k : Class) : Nat := (s.records.map (·.holding k)).sum

/-- **Conservation** (`Admission and release`, Conservation). For each
class, the holdings of that class of all records and its unallocated
holding add up to its cap. -/
abbrev State.Conserved (s : State) : Prop :=
  ∀ k ∈ Class.all, s.holdingsOf k + (s.ledger.unallocated.get k).toNat = s.ledger.cap k

/-- **Holdings by class** (`Budget records`, Holdings by class). No record
holds anything of a class above its own. -/
abbrev State.HoldingsByClass (s : State) : Prop :=
  ∀ r ∈ s.records, ∀ k ∈ Class.all, k.above r.cls = true → r.holding k = 0

/-- Whether the lending fields of a record have their shape: without a
source the effective class is the thread's own class; with one the depth
is from 1 to `MAX_LOAN_DEPTH`, and the effective class is not below the
thread's own class nor above the higher of it and the ceiling. -/
def Record.loanShaped (r : Record) : Bool :=
  match r.source with
  | none => r.effective == r.cls
  | some src =>
    1 ≤ src.depth && src.depth ≤ MAX_LOAN_DEPTH && r.cls.level ≤ r.effective.level &&
      r.effective.level ≤ (r.cls.max r.ceiling).level

/-- **Loans** (`Terms`, Source and Effective class; `Lending`). Every
record's lending fields have their shape. -/
abbrev State.LoansShaped (s : State) : Prop := ∀ r ∈ s.records, r.loanShaped = true

/-- **The root flag and the unallocated holdings** (`Classes`, Starting
state; `Admission and release`, The root). Before the admission of the root
every cap is unallocated, and after it nothing is. -/
abbrev State.UnallocatedShaped (s : State) : Prop :=
  (s.ledger.rootAdmitted = false → s.ledger.unallocated = s.ledger.caps) ∧
    (s.ledger.rootAdmitted = true → s.ledger.unallocated = ⟨0, 0, 0⟩)

/-- **Pending ticks** (`Charging and debt`, Other CPUs). With one CPU no
record has pending ticks. -/
abbrev State.PendingZero (s : State) : Prop := ∀ r ∈ s.records, r.pending = 0

/-- **Bounds at the time `t`** (`Budget records`, Bounds; `Charging and
debt`). The `spent` and the `cpu` of every record and the `spent` of every
class ledger are at most $t - E$, and every stamp is at most $\pi(t)$: the
intervals of the dispatches of one CPU do not overlap and end by `t`, and
no entry has brought a record or a class ledger up to date after `t`. -/
abbrev State.Bounded (t : Nat) (s : State) : Prop :=
  (∀ r ∈ s.records, r.spent.toNat ≤ t - s.ledger.E ∧ r.cpu.toNat ≤ t - s.ledger.E ∧
      r.stamp.toNat ≤ s.ledger.index t) ∧
    ∀ k ∈ Class.all, (s.ledger.classes.get k).spent.toNat ≤ t - s.ledger.E ∧
      (s.ledger.classes.get k).stamp.toNat ≤ s.ledger.index t

/-- The functional invariants of the state that hold at every time,
together: the hypothesis of their preservation by the entries. -/
abbrev State.Holds (s : State) : Prop :=
  s.Conserved ∧ s.HoldingsByClass ∧ s.LoansShaped ∧ s.UnallocatedShaped ∧ s.PendingZero

/-- The state after `Ledger::new` of the ledger `l` and before any entry:
the cleared record in every slot of the thread pool of the table `t`. -/
def State.init (l : Ledger) (t : ObjectTable) : State :=
  ⟨l, List.replicate (t.capacity .thread) Record.cleared, t⟩

/-- The seven write entries, the admission of the root and of a thread
counted apart. -/
inductive WriteEntry where
  | admitRoot
  | admit
  | release
  | charge
  | replenish
  | lend
  | withdraw
  deriving DecidableEq, Repr

/-- A successful call of a write entry from `s` to `s'`, with any arguments. -/
def State.Step : WriteEntry → State → State → Prop
  | .admitRoot, s, s' => ∃ r now, s.admitRoot r now = .ok s'
  | .admit, s, s' => ∃ c d k a e now, s.admit c d k a e now = .ok s'
  | .release, s, s' => ∃ o d now, s.release o d now = .ok s'
  | .charge, s, s' => ∃ t o since now, s.charge t o since now = .ok s'
  | .replenish, s, s' => ∃ t now, s.replenish t now = .ok s'
  | .lend, s, s' => ∃ a b, s.lend a b = .ok s'
  | .withdraw, s, s' => ∃ b w, s.withdraw b = .ok (w, s')

/-! ## The composed layer -/

/-- Whether thread slot `i` holds a thread. -/
def Composed.allocatedAt (c : Composed) (i : Nat) : Bool :=
  (c.state.table.slot? .thread i).any (·.owner?.isSome)

/-- The number of thread slots. -/
def Composed.slots (c : Composed) : Nat := c.state.table.capacity .thread

/-- **Structural invariant of the composed layer.** A well-formed state, and
one creator and one loan entry for each thread slot. -/
abbrev Composed.WellFormed (c : Composed) : Prop :=
  c.state.WellFormed ∧ c.creator.length = c.slots ∧ c.lentTo.length = c.slots

/-- **Free thread slots hold nothing.** A thread slot that holds no thread
holds the cleared record, has no creator and has lent its context to no
thread: the records are those of the live threads. -/
abbrev Composed.FreeCleared (c : Composed) : Prop :=
  ∀ i < c.slots, c.allocatedAt i = false →
    c.state.recordAt i = Record.cleared ∧ c.creatorAt i = none ∧ c.lentAt i = none

/-- Whether the creator of the thread of slot `i` is the thread of another
slot that holds a thread whose class is not below that of slot `i`. -/
def Composed.creatorOk (c : Composed) (i : Nat) : Bool :=
  match c.creatorAt i with
  | none => true
  | some j =>
    j != i && c.allocatedAt j && (c.state.recordAt i).cls.level ≤ (c.state.recordAt j).cls.level

/-- **Creators live** (`Admission and release`, Order). The creator of
every thread is another live thread whose class is not below the thread's. -/
abbrev Composed.CreatorsLive (c : Composed) : Prop := ∀ i < c.slots, c.creatorOk i = true

/-- The context that the thread of slot `i` lends (`Lending`): its own
record at depth 1 without a source, and the owner of its source one level
deeper with one. -/
def Composed.lentContext (c : Composed) (i : Nat) : Source :=
  match (c.state.recordAt i).source with
  | none => ⟨threadRef c.state.table i, 1⟩
  | some src => ⟨src.owner, src.depth + 1⟩

/-- Whether the loan of the thread of slot `i` matches the sources: it has
lent its context to no thread, or to the thread of another slot whose
source is the context that it lends. -/
def Composed.loanOk (c : Composed) (i : Nat) : Bool :=
  match c.lentAt i with
  | none => true
  | some j => j != i && (c.state.recordAt j).source == some (c.lentContext i)

/-- The number of threads that have lent their context to the thread of
slot `j`. -/
def Composed.lendersOf (c : Composed) (j : Nat) : Nat :=
  (List.range c.slots).countP (c.lentAt · == some j)

/-- Whether the owner of the source of the record of slot `j`, if it has
one, is a live thread. -/
def Composed.sourceLive (c : Composed) (j : Nat) : Bool :=
  match (c.state.recordAt j).source with
  | none => true
  | some src =>
    match c.state.resolve src.owner with
    | .ok _ => true
    | .error _ => false

/-- **Loans match the sources** (`Lending`, One holder; `Budget records`,
Released threads). Every loan is to another thread whose source is the
context lent; a thread has one lender when it has a source and none
otherwise; and the owner of every source is a live thread, so no source
names a thread whose slot has been released. -/
abbrev Composed.LoansMatch (c : Composed) : Prop :=
  ∀ i < c.slots, c.loanOk i = true ∧
    c.lendersOf i = (if (c.state.recordAt i).source.isSome then 1 else 0) ∧ c.sourceLive i = true

/-- The functional invariants of the composed layer together: those of its
state and the three rules of the composition. -/
abbrev Composed.Holds (c : Composed) : Prop :=
  c.state.Holds ∧ c.FreeCleared ∧ c.CreatorsLive ∧ c.LoansMatch

/-- The six transitions of the composed layer. -/
inductive Transition where
  | bootRoot
  | spawn
  | reap
  | deliver
  | finish
  | account
  deriving DecidableEq, Repr

/-- The transition of an action. -/
def Action.transition : Action → Transition
  | .bootRoot .. => .bootRoot
  | .spawn .. => .spawn
  | .reap .. => .reap
  | .deliver .. => .deliver
  | .finish .. => .finish
  | .account .. => .account

/-- A successful transition `tr` from `c` to `c'`, with any arguments. -/
def Composed.StepBy (tr : Transition) (c c' : Composed) : Prop :=
  ∃ a, a.transition = tr ∧ c.apply a = some (.ok c')

end Krepi.Spec.BudgetLedger

namespace Krepi.SpecProperties.BudgetLedger

open Krepi.Spec.BudgetLedger
open Krepi.Spec.Objects (ObjectRef ObjectTable Capacities Storage)

/-! ## Establishment

`Ledger::new` and the state after it, with every record cleared, establish
the invariants of the state, for every table: the structural ones in one
lemma each, and each functional invariant in a statement of its own; the
bounds hold at the epoch. -/

/-- The ledger of `Ledger::new` is well-formed.
Feature: `krepi.kernel.scheduling`. -/
def NewWellFormed : Prop :=
  ∀ (p : Parameters) (f now : UInt64) (l : Ledger), Ledger.new p f now = .ok l → l.WellFormed

/-- The state after `Ledger::new` is well-formed.
Feature: `krepi.kernel.scheduling`. -/
def InitWellFormed : Prop :=
  ∀ (p : Parameters) (f now : UInt64) (l : Ledger) (t : ObjectTable),
    Ledger.new p f now = .ok l → (State.init l t).WellFormed

/-- After `Ledger::new` Conservation holds: no record holds anything and every
cap is unallocated.
Feature: `krepi.kernel.scheduling`. -/
def InitConserved : Prop :=
  ∀ (p : Parameters) (f now : UInt64) (l : Ledger) (t : ObjectTable),
    Ledger.new p f now = .ok l → (State.init l t).Conserved

/-- After `Ledger::new` no record holds anything of a class above its own.
Feature: `krepi.kernel.scheduling`. -/
def InitHoldingsByClass : Prop :=
  ∀ (p : Parameters) (f now : UInt64) (l : Ledger) (t : ObjectTable),
    Ledger.new p f now = .ok l → (State.init l t).HoldingsByClass

/-- After `Ledger::new` the bounds hold at the epoch.
Feature: `krepi.kernel.scheduling`. -/
def InitBounded : Prop :=
  ∀ (p : Parameters) (f now : UInt64) (l : Ledger) (t : ObjectTable),
    Ledger.new p f now = .ok l → (State.init l t).Bounded now.toNat

/-- After `Ledger::new` no record has a source.
Feature: `krepi.kernel.scheduling`. -/
def InitLoansShaped : Prop :=
  ∀ (p : Parameters) (f now : UInt64) (l : Ledger) (t : ObjectTable),
    Ledger.new p f now = .ok l → (State.init l t).LoansShaped

/-- After `Ledger::new` the root flag is clear and every cap unallocated.
Feature: `krepi.kernel.scheduling`. -/
def InitUnallocatedShaped : Prop :=
  ∀ (p : Parameters) (f now : UInt64) (l : Ledger) (t : ObjectTable),
    Ledger.new p f now = .ok l → (State.init l t).UnallocatedShaped

/-- After `Ledger::new` no record has pending ticks.
Feature: `krepi.kernel.scheduling`. -/
def InitPendingZero : Prop :=
  ∀ (p : Parameters) (f now : UInt64) (l : Ledger) (t : ObjectTable),
    Ledger.new p f now = .ok l → (State.init l t).PendingZero

/-! ## The write entries

For each write entry, one lemma that it keeps the state well-formed, and
one statement for each functional invariant that holds at every time that
it keeps it, on a well-formed state where all of them hold. `admit` has no
such statement of Conservation and `release` none of Conservation and of the
holdings by class; their statements under the premises of the composition
follow. -/

/-- The admission of the root keeps the state well-formed.
Feature: `krepi.kernel.scheduling`. -/
def AdmitRootWellFormed : Prop :=
  ∀ s s' : State, s.WellFormed → State.Step .admitRoot s s' → s'.WellFormed

/-- The admission of the root keeps Conservation: before it every cap is
unallocated, so no record holds anything, and it moves every unallocated
holding to the root.
Feature: `krepi.kernel.scheduling`. -/
def AdmitRootConserved : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .admitRoot s s' → s'.Conserved

/-- The admission of the root keeps the holdings by class: the root's class
is control, the highest.
Feature: `krepi.kernel.scheduling`. -/
def AdmitRootHoldingsByClass : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .admitRoot s s' → s'.HoldingsByClass

/-- The admission of the root keeps the shape of the loans.
Feature: `krepi.kernel.scheduling`. -/
def AdmitRootLoansShaped : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .admitRoot s s' → s'.LoansShaped

/-- The admission of the root keeps the root flag and the unallocated
holdings in their relation: it sets the one and clears the other.
Feature: `krepi.kernel.scheduling`. -/
def AdmitRootUnallocatedShaped : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .admitRoot s s' → s'.UnallocatedShaped

/-- The admission of the root writes no pending ticks.
Feature: `krepi.kernel.scheduling`. -/
def AdmitRootPendingZero : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .admitRoot s s' → s'.PendingZero

/-- The admission of a thread keeps the state well-formed.
Feature: `krepi.kernel.scheduling`. -/
def AdmitWellFormed : Prop := ∀ s s' : State, s.WellFormed → State.Step .admit s s' → s'.WellFormed

/-- The admission of a thread keeps the holdings by class: the child holds
nothing above its class, by check 1, and the creator's holdings only fall.
Feature: `krepi.kernel.scheduling`. -/
def AdmitHoldingsByClass : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .admit s s' → s'.HoldingsByClass

/-- The admission of a thread keeps the shape of the loans.
Feature: `krepi.kernel.scheduling`. -/
def AdmitLoansShaped : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .admit s s' → s'.LoansShaped

/-- The admission of a thread keeps the root flag and the unallocated
holdings.
Feature: `krepi.kernel.scheduling`. -/
def AdmitUnallocatedShaped : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .admit s s' → s'.UnallocatedShaped

/-- The admission of a thread writes no pending ticks.
Feature: `krepi.kernel.scheduling`. -/
def AdmitPendingZero : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .admit s s' → s'.PendingZero

/-- `release` keeps the state well-formed.
Feature: `krepi.kernel.scheduling`. -/
def ReleaseWellFormed : Prop :=
  ∀ s s' : State, s.WellFormed → State.Step .release s s' → s'.WellFormed

/-- `release` keeps the shape of the loans: the child is cleared.
Feature: `krepi.kernel.scheduling`. -/
def ReleaseLoansShaped : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .release s s' → s'.LoansShaped

/-- `release` keeps the root flag and the unallocated holdings.
Feature: `krepi.kernel.scheduling`. -/
def ReleaseUnallocatedShaped : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .release s s' → s'.UnallocatedShaped

/-- `release` writes no pending ticks.
Feature: `krepi.kernel.scheduling`. -/
def ReleasePendingZero : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .release s s' → s'.PendingZero

/-- `charge` keeps the state well-formed.
Feature: `krepi.kernel.scheduling`. -/
def ChargeWellFormed : Prop :=
  ∀ s s' : State, s.WellFormed → State.Step .charge s s' → s'.WellFormed

/-- `charge` keeps Conservation: it moves no holding.
Feature: `krepi.kernel.scheduling`. -/
def ChargeConserved : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .charge s s' → s'.Conserved

/-- `charge` keeps the holdings by class.
Feature: `krepi.kernel.scheduling`. -/
def ChargeHoldingsByClass : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .charge s s' → s'.HoldingsByClass

/-- `charge` keeps the shape of the loans.
Feature: `krepi.kernel.scheduling`. -/
def ChargeLoansShaped : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .charge s s' → s'.LoansShaped

/-- `charge` keeps the root flag and the unallocated holdings.
Feature: `krepi.kernel.scheduling`. -/
def ChargeUnallocatedShaped : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .charge s s' → s'.UnallocatedShaped

/-- `charge` writes no pending ticks.
Feature: `krepi.kernel.scheduling`. -/
def ChargePendingZero : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .charge s s' → s'.PendingZero

/-- `replenish` keeps the state well-formed.
Feature: `krepi.kernel.scheduling`. -/
def ReplenishWellFormed : Prop :=
  ∀ s s' : State, s.WellFormed → State.Step .replenish s s' → s'.WellFormed

/-- `replenish` keeps Conservation: it moves no holding.
Feature: `krepi.kernel.scheduling`. -/
def ReplenishConserved : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .replenish s s' → s'.Conserved

/-- `replenish` keeps the holdings by class.
Feature: `krepi.kernel.scheduling`. -/
def ReplenishHoldingsByClass : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .replenish s s' → s'.HoldingsByClass

/-- `replenish` keeps the shape of the loans.
Feature: `krepi.kernel.scheduling`. -/
def ReplenishLoansShaped : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .replenish s s' → s'.LoansShaped

/-- `replenish` keeps the root flag and the unallocated holdings.
Feature: `krepi.kernel.scheduling`. -/
def ReplenishUnallocatedShaped : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .replenish s s' → s'.UnallocatedShaped

/-- `replenish` writes no pending ticks.
Feature: `krepi.kernel.scheduling`. -/
def ReplenishPendingZero : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .replenish s s' → s'.PendingZero

/-- `lend` keeps the state well-formed.
Feature: `krepi.kernel.scheduling`. -/
def LendWellFormed : Prop := ∀ s s' : State, s.WellFormed → State.Step .lend s s' → s'.WellFormed

/-- `lend` keeps Conservation: a loan moves no holding.
Feature: `krepi.kernel.scheduling`. -/
def LendConserved : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .lend s s' → s'.Conserved

/-- `lend` keeps the holdings by class.
Feature: `krepi.kernel.scheduling`. -/
def LendHoldingsByClass : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .lend s s' → s'.HoldingsByClass

/-- `lend` keeps the shape of the loans: the new depth is checked, and the
effective class is the higher of the borrower's class and the lower of the
lender's effective class and the borrower's ceiling.
Feature: `krepi.kernel.scheduling`. -/
def LendLoansShaped : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .lend s s' → s'.LoansShaped

/-- `lend` keeps the root flag and the unallocated holdings.
Feature: `krepi.kernel.scheduling`. -/
def LendUnallocatedShaped : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .lend s s' → s'.UnallocatedShaped

/-- `lend` writes no pending ticks.
Feature: `krepi.kernel.scheduling`. -/
def LendPendingZero : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .lend s s' → s'.PendingZero

/-- `withdraw` keeps the state well-formed.
Feature: `krepi.kernel.scheduling`. -/
def WithdrawWellFormed : Prop :=
  ∀ s s' : State, s.WellFormed → State.Step .withdraw s s' → s'.WellFormed

/-- `withdraw` keeps Conservation.
Feature: `krepi.kernel.scheduling`. -/
def WithdrawConserved : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .withdraw s s' → s'.Conserved

/-- `withdraw` keeps the holdings by class.
Feature: `krepi.kernel.scheduling`. -/
def WithdrawHoldingsByClass : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .withdraw s s' → s'.HoldingsByClass

/-- `withdraw` keeps the shape of the loans: the borrower's own class again.
Feature: `krepi.kernel.scheduling`. -/
def WithdrawLoansShaped : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .withdraw s s' → s'.LoansShaped

/-- `withdraw` keeps the root flag and the unallocated holdings.
Feature: `krepi.kernel.scheduling`. -/
def WithdrawUnallocatedShaped : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .withdraw s s' → s'.UnallocatedShaped

/-- `withdraw` writes no pending ticks.
Feature: `krepi.kernel.scheduling`. -/
def WithdrawPendingZero : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .withdraw s s' → s'.PendingZero

/-! ## Bounds under the premises of time

Each write entry keeps the bounds from a time `t` to its own time, when the
time does not decrease. `charge` keeps them from the time `t` to the end
`now` of its interval, under the premises of `Charging and debt` at its
start `since`, which is not before the epoch: the `spent` of the record of
the owner of the context and of the class ledger of its class are at most
$\mathit{since} - E$, their stamps at most $\pi(\mathit{since})$ as the
composers of admission and release ensure, and the `cpu` of the thread that
ran is at most $\mathit{since} - E$, the intervals of the dispatches of one
CPU not overlapping. Another record may have been brought up to date after
`since`: an admission or a release during the dispatch calls `requeue` first
only when it writes the record of the owner of the context (`Admission and
release`, The current dispatch). -/

/-- The admission of the root keeps the bounds from `t` to `now`.
Feature: `krepi.kernel.scheduling`. -/
def AdmitRootBounded : Prop :=
  ∀ (s s' : State) (r : ObjectRef) (now : UInt64) (t : Nat), s.Bounded t → t ≤ now.toNat →
    s.admitRoot r now = .ok s' → s'.Bounded now.toNat

/-- The admission of a thread keeps the bounds from `t` to `now`.
Feature: `krepi.kernel.scheduling`. -/
def AdmitBounded : Prop :=
  ∀ (s s' : State) (c d : ObjectRef) (k : Class) (a : PerClass UInt64) (e : Class) (now : UInt64)
    (t : Nat), s.Bounded t → t ≤ now.toNat → s.admit c d k a e now = .ok s' → s'.Bounded now.toNat

/-- `release` keeps the bounds from `t` to `now`.
Feature: `krepi.kernel.scheduling`. -/
def ReleaseBounded : Prop :=
  ∀ (s s' : State) (o d : ObjectRef) (now : UInt64) (t : Nat), s.Bounded t → t ≤ now.toNat →
    s.release o d now = .ok s' → s'.Bounded now.toNat

/-- `charge` keeps the bounds from `t` to the end `now` of its interval, when
at its start `since` the `spent` and the stamp of the record of `owner` and
of the class ledger of its class, and the `cpu` of `thread`, are within the
bounds: the charge adds at most $\mathit{now} - \mathit{since}$ to a `spent`
and exactly that to a `cpu`, and leaves every other record as it was.
Feature: `krepi.kernel.scheduling`. -/
def ChargeBounded : Prop :=
  ∀ (s s' : State) (thread owner : ObjectRef) (since now : UInt64) (t : Nat),
    s.Bounded t → t ≤ now.toNat → s.ledger.E ≤ since.toNat → since.toNat ≤ now.toNat →
      (s.recordAt owner.slot.toNat).spent.toNat ≤ since.toNat - s.ledger.E →
      (s.recordAt owner.slot.toNat).stamp.toNat ≤ s.ledger.index since.toNat →
      (s.ledger.classes.get (s.recordAt owner.slot.toNat).cls).spent.toNat ≤
        since.toNat - s.ledger.E →
      (s.ledger.classes.get (s.recordAt owner.slot.toNat).cls).stamp.toNat ≤
        s.ledger.index since.toNat →
      (s.recordAt thread.slot.toNat).cpu.toNat ≤ since.toNat - s.ledger.E →
        s.charge thread owner since now = .ok s' → s'.Bounded now.toNat

/-- `replenish` keeps the bounds from `t` to `now`.
Feature: `krepi.kernel.scheduling`. -/
def ReplenishBounded : Prop :=
  ∀ (s s' : State) (target : Target) (now : UInt64) (t : Nat), s.Bounded t → t ≤ now.toNat →
    s.replenish target now = .ok s' → s'.Bounded now.toNat

/-- `lend` keeps the bounds at every time: it writes no `spent`, `cpu` or
stamp.
Feature: `krepi.kernel.scheduling`. -/
def LendBounded : Prop :=
  ∀ (s s' : State) (a b : ObjectRef) (t : Nat), s.Bounded t → s.lend a b = .ok s' → s'.Bounded t

/-- `withdraw` keeps the bounds at every time.
Feature: `krepi.kernel.scheduling`. -/
def WithdrawBounded : Prop :=
  ∀ (s s' : State) (b : ObjectRef) (w : Withdrawal) (t : Nat), s.Bounded t →
    s.withdraw b = .ok (w, s') → s'.Bounded t

/-! ## Under the premises of the composition -/

/-- **`admit` keeps Conservation** when the child's record holds nothing and
the child is not the creator: it moves each amount from the creator to the
child.
Feature: `krepi.kernel.scheduling`. -/
def AdmitConservedIf : Prop :=
  ∀ (s s' : State) (c d : ObjectRef) (k : Class) (a : PerClass UInt64) (e : Class) (now : UInt64),
    s.WellFormed → s.Holds → c.slot ≠ d.slot →
      (∀ j ∈ Class.all, (s.recordAt d.slot.toNat).holding j = 0) →
        s.admit c d k a e now = .ok s' → s'.Conserved

/-- **`release` keeps Conservation** when the owner is not the child: it
moves each holding of the child back to the owner.
Feature: `krepi.kernel.scheduling`. -/
def ReleaseConservedIf : Prop :=
  ∀ (s s' : State) (o d : ObjectRef) (now : UInt64),
    s.WellFormed → s.Holds → o.slot ≠ d.slot → s.release o d now = .ok s' → s'.Conserved

/-- **`release` keeps the holdings by class** when the owner is not the
child and its class is not below the child's.
Feature: `krepi.kernel.scheduling`. -/
def ReleaseHoldingsByClassIf : Prop :=
  ∀ (s s' : State) (o d : ObjectRef) (now : UInt64),
    s.WellFormed → s.Holds → o.slot ≠ d.slot →
      (s.recordAt d.slot.toNat).cls.level ≤ (s.recordAt o.slot.toNat).cls.level →
        s.release o d now = .ok s' → s'.HoldingsByClass

/-! ## Termination (`Replenishment`) -/

/-- **First termination.** Bringing a `spent` up to date across `k`
boundaries in one step, with one multiplication and one subtraction, equals
`k` applications of the rule of one boundary, for every budget or cap.
Feature: `krepi.kernel.scheduling`. -/
def ReplenishedIsBoundaries : Prop := ∀ s b k : Nat, replenished s b k = boundaries s b k

/-- **Second termination.** For a budget or a cap `b` above 0 and a `spent`
that no charge reaches, the debt falls strictly at each boundary while it is
positive, and is 0 after $\lceil d / b \rceil$ boundaries.
Feature: `krepi.kernel.scheduling`. -/
def DebtTerminates : Prop :=
  ∀ s b : Nat, 0 < b →
    (0 < debtOf s b → debtOf (oneBoundary s b) b < debtOf s b) ∧
      debtOf (boundaries s b ((debtOf s b + b - 1) / b)) b = 0

/-! ## The composed layer

The state after `ObjectTable::new` and `Ledger::new` establishes the
invariants of the composed layer, and each transition keeps them: one lemma
for each transition that it keeps the state well-formed, and for each of the
five invariants of Conservation, the holdings by class and the three rules
of the composition one statement for each transition, on a well-formed state
where all of them hold. The state of `Composed.init` is `State.init`, so the
invariants of the state are established above. -/

/-- The state after `ObjectTable::new` and `Ledger::new` is well-formed.
Feature: `krepi.kernel.scheduling`. -/
def ComposedInitWellFormed : Prop :=
  ∀ (caps : Capacities) (first : UInt64) (st : Storage) (t : ObjectTable)
    (p : Parameters) (f now : UInt64) (l : Ledger), ObjectTable.new caps first st = .ok t →
      Ledger.new p f now = .ok l → (Composed.init t l).WellFormed

/-- In the state after `ObjectTable::new` and `Ledger::new` every thread slot
is free and holds nothing.
Feature: `krepi.kernel.scheduling`. -/
def ComposedInitFreeCleared : Prop :=
  ∀ (caps : Capacities) (first : UInt64) (st : Storage) (t : ObjectTable)
    (p : Parameters) (f now : UInt64) (l : Ledger), ObjectTable.new caps first st = .ok t →
      Ledger.new p f now = .ok l → (Composed.init t l).FreeCleared

/-- In the state after `ObjectTable::new` and `Ledger::new` no thread has a
creator.
Feature: `krepi.kernel.scheduling`. -/
def ComposedInitCreatorsLive : Prop :=
  ∀ (caps : Capacities) (first : UInt64) (st : Storage) (t : ObjectTable)
    (p : Parameters) (f now : UInt64) (l : Ledger), ObjectTable.new caps first st = .ok t →
      Ledger.new p f now = .ok l → (Composed.init t l).CreatorsLive

/-- In the state after `ObjectTable::new` and `Ledger::new` there is no loan
and no source.
Feature: `krepi.kernel.scheduling`. -/
def ComposedInitLoansMatch : Prop :=
  ∀ (caps : Capacities) (first : UInt64) (st : Storage) (t : ObjectTable)
    (p : Parameters) (f now : UInt64) (l : Ledger), ObjectTable.new caps first st = .ok t →
      Ledger.new p f now = .ok l → (Composed.init t l).LoansMatch

/-- The boot of the root keeps the state well-formed.
Feature: `krepi.kernel.scheduling`. -/
def BootRootWellFormed : Prop :=
  ∀ c c' : Composed, c.WellFormed → c.StepBy .bootRoot c' → c'.WellFormed

/-- The boot of the root keeps Conservation.
Feature: `krepi.kernel.scheduling`. -/
def BootRootConserved : Prop :=
  ∀ c c' : Composed, c.WellFormed → c.Holds → c.StepBy .bootRoot c' → c'.state.Conserved

/-- The boot of the root keeps the holdings by class.
Feature: `krepi.kernel.scheduling`. -/
def BootRootHoldingsByClass : Prop :=
  ∀ c c' : Composed, c.WellFormed → c.Holds → c.StepBy .bootRoot c' → c'.state.HoldingsByClass

/-- The boot of the root keeps every free slot holding nothing.
Feature: `krepi.kernel.scheduling`. -/
def BootRootFreeCleared : Prop :=
  ∀ c c' : Composed, c.WellFormed → c.Holds → c.StepBy .bootRoot c' → c'.FreeCleared

/-- The boot of the root keeps the creators live: the root has none.
Feature: `krepi.kernel.scheduling`. -/
def BootRootCreatorsLive : Prop :=
  ∀ c c' : Composed, c.WellFormed → c.Holds → c.StepBy .bootRoot c' → c'.CreatorsLive

/-- The boot of the root keeps the loans matching the sources.
Feature: `krepi.kernel.scheduling`. -/
def BootRootLoansMatch : Prop :=
  ∀ c c' : Composed, c.WellFormed → c.Holds → c.StepBy .bootRoot c' → c'.LoansMatch

/-- A creation keeps the state well-formed.
Feature: `krepi.kernel.scheduling`. -/
def SpawnWellFormed : Prop := ∀ c c' : Composed, c.WellFormed → c.StepBy .spawn c' → c'.WellFormed

/-- A creation keeps Conservation: the new thread's slot was free and holds
nothing, and its creator is another thread.
Feature: `krepi.kernel.scheduling`. -/
def SpawnConserved : Prop :=
  ∀ c c' : Composed, c.WellFormed → c.Holds → c.StepBy .spawn c' → c'.state.Conserved

/-- A creation keeps the holdings by class.
Feature: `krepi.kernel.scheduling`. -/
def SpawnHoldingsByClass : Prop :=
  ∀ c c' : Composed, c.WellFormed → c.Holds → c.StepBy .spawn c' → c'.state.HoldingsByClass

/-- A creation keeps every free slot holding nothing.
Feature: `krepi.kernel.scheduling`. -/
def SpawnFreeCleared : Prop :=
  ∀ c c' : Composed, c.WellFormed → c.Holds → c.StepBy .spawn c' → c'.FreeCleared

/-- A creation keeps the creators live: the new thread's creator is another
live thread whose class is not below the new thread's, by the scheduler's
check.
Feature: `krepi.kernel.scheduling`. -/
def SpawnCreatorsLive : Prop :=
  ∀ c c' : Composed, c.WellFormed → c.Holds → c.StepBy .spawn c' → c'.CreatorsLive

/-- A creation keeps the loans matching the sources.
Feature: `krepi.kernel.scheduling`. -/
def SpawnLoansMatch : Prop :=
  ∀ c c' : Composed, c.WellFormed → c.Holds → c.StepBy .spawn c' → c'.LoansMatch

/-- A reap keeps the state well-formed.
Feature: `krepi.kernel.scheduling`. -/
def ReapWellFormed : Prop := ∀ c c' : Composed, c.WellFormed → c.StepBy .reap c' → c'.WellFormed

/-- A reap keeps Conservation: the owner is the creator, another thread.
Feature: `krepi.kernel.scheduling`. -/
def ReapConserved : Prop :=
  ∀ c c' : Composed, c.WellFormed → c.Holds → c.StepBy .reap c' → c'.state.Conserved

/-- A reap keeps the holdings by class: the creator's class is not below the
child's.
Feature: `krepi.kernel.scheduling`. -/
def ReapHoldingsByClass : Prop :=
  ∀ c c' : Composed, c.WellFormed → c.Holds → c.StepBy .reap c' → c'.state.HoldingsByClass

/-- A reap keeps every free slot holding nothing: the child's slot is freed
with its record cleared.
Feature: `krepi.kernel.scheduling`. -/
def ReapFreeCleared : Prop :=
  ∀ c c' : Composed, c.WellFormed → c.Holds → c.StepBy .reap c' → c'.FreeCleared

/-- A reap keeps the creators live: no live thread was created by the
child.
Feature: `krepi.kernel.scheduling`. -/
def ReapCreatorsLive : Prop :=
  ∀ c c' : Composed, c.WellFormed → c.Holds → c.StepBy .reap c' → c'.CreatorsLive

/-- A reap keeps the loans matching the sources: the child has lent its
context to no thread, so no source names it.
Feature: `krepi.kernel.scheduling`. -/
def ReapLoansMatch : Prop :=
  ∀ c c' : Composed, c.WellFormed → c.Holds → c.StepBy .reap c' → c'.LoansMatch

/-- A delivery keeps the state well-formed.
Feature: `krepi.kernel.scheduling`. -/
def DeliverWellFormed : Prop :=
  ∀ c c' : Composed, c.WellFormed → c.StepBy .deliver c' → c'.WellFormed

/-- A delivery keeps Conservation.
Feature: `krepi.kernel.scheduling`. -/
def DeliverConserved : Prop :=
  ∀ c c' : Composed, c.WellFormed → c.Holds → c.StepBy .deliver c' → c'.state.Conserved

/-- A delivery keeps the holdings by class.
Feature: `krepi.kernel.scheduling`. -/
def DeliverHoldingsByClass : Prop :=
  ∀ c c' : Composed, c.WellFormed → c.Holds → c.StepBy .deliver c' → c'.state.HoldingsByClass

/-- A delivery keeps every free slot holding nothing.
Feature: `krepi.kernel.scheduling`. -/
def DeliverFreeCleared : Prop :=
  ∀ c c' : Composed, c.WellFormed → c.Holds → c.StepBy .deliver c' → c'.FreeCleared

/-- A delivery keeps the creators live.
Feature: `krepi.kernel.scheduling`. -/
def DeliverCreatorsLive : Prop :=
  ∀ c c' : Composed, c.WellFormed → c.Holds → c.StepBy .deliver c' → c'.CreatorsLive

/-- A delivery keeps the loans matching the sources: the lender, which has
lent its context to no other thread, lends it to the borrower.
Feature: `krepi.kernel.scheduling`. -/
def DeliverLoansMatch : Prop :=
  ∀ c c' : Composed, c.WellFormed → c.Holds → c.StepBy .deliver c' → c'.LoansMatch

/-- The end of a call keeps the state well-formed.
Feature: `krepi.kernel.scheduling`. -/
def FinishWellFormed : Prop := ∀ c c' : Composed, c.WellFormed → c.StepBy .finish c' → c'.WellFormed

/-- The end of a call keeps Conservation.
Feature: `krepi.kernel.scheduling`. -/
def FinishConserved : Prop :=
  ∀ c c' : Composed, c.WellFormed → c.Holds → c.StepBy .finish c' → c'.state.Conserved

/-- The end of a call keeps the holdings by class.
Feature: `krepi.kernel.scheduling`. -/
def FinishHoldingsByClass : Prop :=
  ∀ c c' : Composed, c.WellFormed → c.Holds → c.StepBy .finish c' → c'.state.HoldingsByClass

/-- The end of a call keeps every free slot holding nothing.
Feature: `krepi.kernel.scheduling`. -/
def FinishFreeCleared : Prop :=
  ∀ c c' : Composed, c.WellFormed → c.Holds → c.StepBy .finish c' → c'.FreeCleared

/-- The end of a call keeps the creators live.
Feature: `krepi.kernel.scheduling`. -/
def FinishCreatorsLive : Prop :=
  ∀ c c' : Composed, c.WellFormed → c.Holds → c.StepBy .finish c' → c'.CreatorsLive

/-- The end of a call keeps the loans matching the sources: it withdraws the
receiver and every thread downstream of it, which the depth bounds by
`MAX_LOAN_DEPTH`, and forgets their loans and the loan to the receiver.
Feature: `krepi.kernel.scheduling`. -/
def FinishLoansMatch : Prop :=
  ∀ c c' : Composed, c.WellFormed → c.Holds → c.StepBy .finish c' → c'.LoansMatch

/-- A step that moves no holding keeps the state well-formed.
Feature: `krepi.kernel.scheduling`. -/
def AccountWellFormed : Prop :=
  ∀ c c' : Composed, c.WellFormed → c.StepBy .account c' → c'.WellFormed

/-- A step that moves no holding keeps Conservation.
Feature: `krepi.kernel.scheduling`. -/
def AccountConserved : Prop :=
  ∀ c c' : Composed, c.WellFormed → c.Holds → c.StepBy .account c' → c'.state.Conserved

/-- A step that moves no holding keeps the holdings by class.
Feature: `krepi.kernel.scheduling`. -/
def AccountHoldingsByClass : Prop :=
  ∀ c c' : Composed, c.WellFormed → c.Holds → c.StepBy .account c' → c'.state.HoldingsByClass

/-- A step that moves no holding keeps every free slot holding nothing.
Feature: `krepi.kernel.scheduling`. -/
def AccountFreeCleared : Prop :=
  ∀ c c' : Composed, c.WellFormed → c.Holds → c.StepBy .account c' → c'.FreeCleared

/-- A step that moves no holding keeps the creators live.
Feature: `krepi.kernel.scheduling`. -/
def AccountCreatorsLive : Prop :=
  ∀ c c' : Composed, c.WellFormed → c.Holds → c.StepBy .account c' → c'.CreatorsLive

/-- A step that moves no holding keeps the loans matching the sources.
Feature: `krepi.kernel.scheduling`. -/
def AccountLoansMatch : Prop :=
  ∀ c c' : Composed, c.WellFormed → c.Holds → c.StepBy .account c' → c'.LoansMatch

/-! ## Reachable states

The invariants hold on every state of the composed layer that a successful
`ObjectTable::new` and `Ledger::new` and a sequence of its transitions
reach, with no premise but reachability. -/

/-- Every reachable state is well-formed.
Feature: `krepi.kernel.scheduling`. -/
def ReachableWellFormed : Prop := ∀ c : Composed, Composed.Reachable c → c.WellFormed

/-- **Conservation on every reachable state.** For each class, the holdings
of that class of the records of all live threads and its unallocated
holding add up to its cap, so the budgets of the threads of a class never
add up to more than its cap.
Feature: `krepi.kernel.scheduling`. -/
def ReachableConserved : Prop := ∀ c : Composed, Composed.Reachable c → c.state.Conserved

/-- **Holdings by class on every reachable state.** No record holds
anything of a class above its own.
Feature: `krepi.kernel.scheduling`. -/
def ReachableHoldingsByClass : Prop :=
  ∀ c : Composed, Composed.Reachable c → c.state.HoldingsByClass

/-- **Loans on every reachable state.** Every loan matches the sources, and
no source names a thread whose slot has been released.
Feature: `krepi.kernel.scheduling`. -/
def ReachableLoansMatch : Prop := ∀ c : Composed, Composed.Reachable c → c.LoansMatch

end Krepi.SpecProperties.BudgetLedger
