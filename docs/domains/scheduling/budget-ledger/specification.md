---
specifications:
  - Krepi.Spec.BudgetLedger.Basic
  - Krepi.Spec.BudgetLedger.Ledger
  - Krepi.Spec.BudgetLedger.State
  - Krepi.Spec.BudgetLedger.Replenish
  - Krepi.Spec.BudgetLedger.Charge
  - Krepi.Spec.BudgetLedger.Admission
  - Krepi.Spec.BudgetLedger.Lending
  - Krepi.Spec.BudgetLedger.Tokens
  - Krepi.Spec.BudgetLedger.Composed
  - Krepi.Spec.BudgetLedger.Witnesses
---

# Budget-ledger specification

The Lean specification of the `budget-ledger` component, written from its
[requirements](requirements.md) and [contract](contract.md) and never from an
implementation. It is an executable model: every definition is computable
and public (`@[expose]`), none is `noncomputable` or chooses with
`Classical.choice`, and none loops: an entry makes a fixed number of steps
whatever the number of boundaries since a stamp, and the recursions of the
model, one boundary at a time and the chain of a withdrawal, are structural
on a count. The modules lie below
[`verification/Krepi/Spec/BudgetLedger/`](../../../../verification/Krepi/Spec/BudgetLedger/)
and import Lean core, the object table of the objects specification and the
earlier modules of the component alone ([Dependencies](#dependencies)). The
[proof path](proof.md) gives the proof of the code against this
specification, the formal target `budget-ledger`.

This page describes the modules of the state machine: the classes, the
platform parameters, the errors and the periods; the ledger of a CPU with
`Ledger::new`; the budget records and the state of the component; the
replenishment and the dispatch credit; the charge and the CPU time; the
admission and the release; the loans; the shared fields of the
[state fields](contract.md#state-fields) as transactions that hold a token;
and the composed layer, the transactions of the kernel that compose these
entries, on whose reachable states the conservation of holdings and the
holdings by class are stated. The 9 functions of the
[entry table](contract.md#entry-points) are stated in the five modules
from `Ledger` to `Lending`. The invariants and the properties are stated in
[`verification/Krepi/SpecProperties/BudgetLedger/`](../../../../verification/Krepi/SpecProperties/BudgetLedger/),
`Invariants` and `Properties`, and the specification tests in `Stp` below
[`verification/Krepi/SpecTests/BudgetLedger/`](../../../../verification/Krepi/SpecTests/BudgetLedger/),
all on the statement side. Each proposition that a theorem is to prove is a
definition there, registered in
[`verification/statements.json`](../../../../verification/statements.json)
with its theorem below
[`verification/Krepi/Proofs/BudgetLedger/`](../../../../verification/Krepi/Proofs/BudgetLedger/),
which proves it
([statements and proofs](../../../formal-verification.md#statements-and-proofs)).
The witnesses that the specification is not vacuous are proved in
`Witnesses` and, for the composed layer and the tokens, at the end of
`Composed` and `Tokens` ([Witnesses](#witnesses)).
[`Krepi.SpecTests.BudgetLedger.Replay`](../../../../verification/Krepi/SpecTests/BudgetLedger/Replay.lean)
replays the cases of the
[vector file](../../../../verification/vectors/scheduling/budget-ledger.vectors)
through the specification ([vector notation](#vector-notation)).

## Widths and quantifiers

The state of the component, `State`, is the ledger of one CPU, the budget
record of each thread slot by its slot number and the object table of the
objects specification, which no entry of this component writes. An entry
that writes returns, on success, the state after it, and a failure returns
one error and nothing else, since a result is an `Except Error α`: a refused
call changes no record, class ledger or holding, and no counter of failures
exists. The entries act on the state as on the copies of the write set of
their caller; the write-set buffer, its staging, its commit and its discard
belong to the objects component and to the composer
([Readings of the contract](#readings-of-the-contract)). The modification
set of each entry:

| Entry | Writes |
| --- | --- |
| `Ledger.new` | Nothing but the ledger that it returns |
| `State.admitRoot` | The record of the root's thread slot; the unallocated holdings, set to 0, and the root flag, set |
| `State.admit` | The records of the thread slots of the creator and of the child |
| `State.release` | The records of the thread slots of the owner and of the child, the second cleared |
| `State.charge` | The record of the owner of the context; the class ledger of its class; the `cpu` of the record of the thread that ran |
| `State.replenish` | For a thread, its record and the class ledger of its class; for a class, its class ledger |
| `State.lend` | The source and the effective class of the record of the borrower |
| `State.withdraw` | The source and the effective class of the record of the borrower, when it has a source |
| `State.available`, `State.cpuTime` | Nothing |
| The transitions of `Composed.lean` | The state of the component through the entries that they compose, the thread slots of the object table that they occupy and release, and the two relations of the layer ([Composed](#composed)) |

Each entry is stated for all of its inputs at their machine widths:

| Value | Lean type | Range |
| --- | --- | --- |
| A time, `now` and `since` | `UInt64` | $[0, 2^{64})$; the premises of time, that the time does not decrease and stays below $2^{63}$, are hypotheses of the statements that need them |
| The frequency and the five platform parameters | `UInt64` | $[0, 2^{64})$, the frequency 0 among them |
| The epoch, the period, a cap, the margin | `UInt64` | $[0, 2^{64})$; every value of `Ledger`, also one that `Ledger.new` refuses |
| A holding, an amount of an admission | `UInt64`; the amounts a `PerClass UInt64` | $[0, 2^{64})$ each, also an amount above 0 for a class above the thread's |
| The `spent`, `stamp`, `cpu` and `pending` of a record and the `spent` and `stamp` of a class ledger | `UInt64` | $[0, 2^{64})$ |
| A class, a ceiling, an effective class | `Class` | The three classes |
| A thread reference | `ObjectRef` of the objects specification | Every value, also one of another pool, of a slot beyond the pool or of another generation |
| The depth of a source | `Nat` | Every natural number; `lend` writes at most `MAX_LOAN_DEPTH` |
| The records | `List Record`, by thread slot number | Every list, also one shorter or longer than the thread pool |
| The object table | `ObjectTable` | Every value, also one that no entry built |
| The two relations of the composed layer | `List (Option Nat)`, by thread slot number | Every list |

Inside a definition arithmetic is on `Nat`, which does not wrap, and every
rule that compares with a power of two compares the exact value: the five
converted values of `Ledger.new` against $2^{64}$ and the period against
$2^{62}$. A value written back into a field of 64 bits is the exact value
modulo $2^{64}$ (`UInt64.ofNat`); on the states that the invariants describe,
under the premises of time, every such value is below $2^{64}$
([Invariants](#invariants)). A subtraction of the rules, such as
$\max(b - s, 0)$ and $\max(s - k b, 0)$, is the truncated subtraction of
`Nat`. The functions are total, so "for every input the entry returns" holds
of the specification by construction. The results that the contract fixes
are those on well-formed states within the bounds at the time of the call,
which the invariants state.

## Model

### Basic

[`Basic.lean`](../../../../verification/Krepi/Spec/BudgetLedger/Basic.lean):
the shared values. `Class`, the three classes from the highest to the
lowest, with `Class.level`, `above`, `max`, `min` and `all`; `PerClass`, a
value for each class; `Parameters`, the five platform parameters in
microseconds; `Error`, the seven errors in the order of the error table,
`WrongPool` and `StaleReference` among them, with `Error.ofResolve`, which
returns an error of `ObjectTable.resolve` as the entries do;
`MAX_LOAN_DEPTH` = 8; `periodIndex`, $\pi(t) = \lfloor (t - E) / P \rfloor$,
and `periodEnd`, $E + (\pi(t) + 1) P$.

### Ledger

[`Ledger.lean`](../../../../verification/Krepi/Spec/BudgetLedger/Ledger.lean):
row 1 of the entry table. A `ClassLedger` holds the `spent` and the `stamp`
of a class; a `Ledger` holds the epoch, the period, the caps, the margin,
the class ledger of each class, the unallocated holding of each class and
the root flag. `Ledger.new parameters frequency now` converts each
parameter $u$ into $\lfloor u f / 10^6 \rfloor$ ticks (`ticksDown`) and the
margin into $\lceil u f / 10^6 \rceil$ ticks (`ticksUp`), makes the four
checks of [Classes](contract.md#classes) in their order on the exact values,
`InvalidConfiguration` for checks 1, 3 and 4 and `Overflow` for check 2, and
builds the starting state: the epoch `now`, every class ledger at `spent` 0
and `stamp` 0, an unallocated holding of each class equal to its cap and the
root flag clear. No entry writes the epoch, the period, the caps or the
margin.

### State

[`State.lean`](../../../../verification/Krepi/Spec/BudgetLedger/State.lean):
the records and the state. A `Record` holds the nine fields of
[Budget records](contract.md#budget-records), the class as `cls`; a `Source`
holds the reference of the owner of a borrowed context and the depth.
`Record.cleared`, the record of a slot that holds no thread, holds nothing of
any class, no spending, no CPU time, no source and no pending ticks.
`Record.budget` is the holding of the record's own class. `State` holds the
ledger, the list of records by thread slot number and the object table;
`State.recordAt` reads the record of a slot, the cleared record beyond the
list, and `State.setRecord` writes one, nothing beyond the list.
`State.resolve` resolves a thread reference as `ObjectTable.resolve` of the
objects specification states for the kind thread, with its errors in its
order, and gives the slot number of a live reference. `Key` names the items
of [Check and execute](contract.md#check-and-execute), a thread slot, the
class ledger of a class and the unallocated holdings with the root flag, and
`State.SameOutside` says that a state equals another outside the items of a
list of keys.

### Replenish

[`Replenish.lean`](../../../../verification/Krepi/Spec/BudgetLedger/Replenish.lean):
rows 5 and 8. `oneBoundary` is the rule of one boundary on `spent`,
$s \mapsto \max(s - b, 0)$; `boundaries` applies it once for each of $k$
boundaries, by recursion on $k$; and `replenished` is the rule of
[Replenishment](contract.md#replenishment), $\max(s - k b, 0)$ in one step.
`remainingOf` and `debtOf` give the remaining credit and the debt of a
`spent` for a budget or a cap. `Ledger.upToDate` brings a record up to date
at a time with its budget and $k = \pi(t) - q$ for its stamp $q$, and
`Ledger.classUpToDate` a class ledger with its cap. `State.replenish` takes a
`Target`, a thread or a class: for a thread it resolves it, its only check,
and writes its record and the class ledger of its class brought up to date;
for a class it writes its class ledger and has no error.
`State.available` resolves the thread and gives an `Available`: the owner of
its context (`contextOwner`), the thread itself without a source and the
owner of its source with one; the dispatch credit, the smaller of the
remaining credit of the record of that owner and of the class ledger of the
owner's class, both brought up to date; the end of the current period; and
the effective class of the thread.

### Charge

[`Charge.lean`](../../../../verification/Krepi/Spec/BudgetLedger/Charge.lean):
rows 4 and 9. `chargedSpent` is the closed form of
[Charging and debt](contract.md#charging-and-debt), within one period and
across boundaries, whose overrun stays in the `spent` in full.
`Ledger.chargeRecord` brings a record up to date at `since` and then sets its
`spent` by the closed form with its budget and its stamp to $\pi(now)$;
`Ledger.chargeClass` does the same for a class ledger with its cap.
`State.charge thread owner since now` resolves `thread` and then `owner`, its
only checks, writes the record of the owner and the class ledger of the
owner's class, each charged, and adds $now - since$ to the `cpu` of the
record of `thread`; when `thread` is the owner, one record takes both
changes. `State.cpuTime` resolves the thread and gives the `cpu` of its
record.

### Admission

[`Admission.lean`](../../../../verification/Krepi/Spec/BudgetLedger/Admission.lean):
rows 2 and 3. `ledger::admit` has two forms, written as two transitions:
`State.admitRoot`, the admission of the root's thread by the kernel domain,
which resolves the root, refuses with `AdmissionRejected` when the root flag
is set, gives the root's thread the class and ceiling control and every
unallocated holding, and sets the unallocated holdings to 0 and the root
flag; and `State.admit`, which makes check 1 (`amountsValid`), resolves the
creator and then the child, makes check 3 (`amountsHeld`), brings the
creator's record up to date and lowers its holding of each class by the
amount of that class, and writes the child's record (`Ledger.admitted`).
`State.release` resolves the owner and then the child, refuses a child with
a source with `OutstandingLoan`, brings the owner's record up to date, adds
each holding of the child to the owner's holding of the same class and
clears the child's record; no class ledger changes. The keys of each,
`admitRootKeys`, `admitKeys` and `releaseKeys`, are the items of its write
set.

### Lending

[`Lending.lean`](../../../../verification/Krepi/Spec/BudgetLedger/Lending.lean):
rows 6 and 7. `lentContext` gives the context that a lender lends, itself at
depth 1 or the owner of its source one level deeper, and `borrowedEffective`
the effective class of a borrower, the higher of its own class and the lower
of the lender's effective class and its ceiling. `State.lend` resolves the
lender, the borrower and, when the lender has a source, the owner $O$ of that
source, in this order; refuses with `OutstandingLoan` a borrower that has a
source or whose slot is that of the lender or of $O$, and with `LoanDepth` a
new depth beyond `MAX_LOAN_DEPTH`; and writes the source and the effective
class of the borrower alone. `State.withdraw` resolves the borrower and gives
`withdrawn` with the source cleared and the effective class set to the
borrower's own, or `none` with nothing written for a record without a
source.

### Tokens

[`Tokens.lean`](../../../../verification/Krepi/Spec/BudgetLedger/Tokens.lean):
the two shared rows of the [state fields](contract.md#state-fields). A
`TokenKey` names the lending fields, `source` and `effective`, or the pending
ticks of the record of a thread slot; `Tokens` says which of them a
transaction holds, and `Tokens.hold` gives the result of an entry when the
tokens cover every key that it names and none otherwise. Each entry has a
transaction `<entry>Under` whose keys are those of the table: the lending
fields of the borrower for `lend`, `withdraw` and `available`, of the thread
that ran for `charge` and of the child for `release`; the pending ticks of
the record that a write entry brings up to date and of the child that an
admission writes or a release clears; none for `cpu_time` and for the
replenishment of a class. With one CPU the executing CPU holds every token,
`Tokens.executing`, and every transaction is the entry itself; the charges
from another CPU, which would add to `pending`, are not modelled. Two
witnesses at the end of the module show the transactions not vacuous
([Witnesses](#witnesses)).

### Composed

[`Composed.lean`](../../../../verification/Krepi/Spec/BudgetLedger/Composed.lean):
the composed layer. The contract states Conservation from the return of
`Ledger::new` on, with each admission and release moving one amount between
two of its terms, and the holdings by class with the creator of a release
whose class is not below the child's
([Admission and release](contract.md#admission-and-release)): neither holds
of the entries alone, since `admit` does not check that the child holds
nothing and `release` does not check that the owner is the creator. The
layer states the effect of the transactions that compose these entries on
the state of this component, so that both are statements on the states that
they reach, without a premise. Its state, `Composed`, holds the state of the
component with its object table and two abstract relations: the creator of
the thread of each thread slot and the thread to which each thread has lent
its context. Each transition combines entries of this component with the
checks of its composer, and an error of any of them is the error of the
transition, `StepError`, with the state unchanged.

| Transition | Composes | Steps |
| --- | --- | --- |
| `Composed.bootRoot` | The boot of the root | The occupation of a thread slot for the kernel domain and `admitRoot` |
| `Composed.spawn` | The creation of the thread of a process | The occupation of a free thread slot for its owner, `admit` for the creator, and the check of the scheduler's [admission](../scheduler/contract.md#admission) that the class and the ceiling are not above the class of the creator (`classAboveCreator`); the creator is recorded |
| `Composed.reap` | The reap of the thread of a process | The thread resolves, has a creator (`noCreator`), has created no thread that lives (`childrenLive`) and has lent its context to none (`contextLent`); `release` to its creator and the release of its thread slot |
| `Composed.deliver` | The delivery of a call | `lend`, when neither the lender nor the borrower has lent its context (`contextLent`); the loan is recorded |
| `Composed.finish` | The end of a call, for any reason | For a receiver to which a thread has lent its context (`noLoan`), `withdraw` of the receiver and of each thread downstream of it, at most `MAX_LOAN_DEPTH` in the order of the chain; their loans and the loan to the receiver are forgotten, the loans upstream stay |
| `Composed.account` | A step that moves no holding: the charge of a stop of a dispatch or of `requeue`, or a replenishment | `charge` or `replenish` |

The thread slots are occupied and released as the objects specification
changes the copies of a slot and of the counts of the thread pool
(`occupyThread` with `occupyCopy`, `releaseThread` with `releaseCopy`),
written back into the table; the slot and its owner are arguments. The
layer is wider than the kernel: it takes the slot, the owner, the times and
the owner of a charge as arguments and admits steps that the composers
never make, such as a charge to a thread that is not the owner of the
context; once the composing components align with it, its reachable states
include the projection of every state that the kernel reaches, and what
holds of all of them holds of each of those projections
([Dependencies](#dependencies)). The projection of a state of the kernel is
the ledger of the CPU, the record of each thread slot, the thread pool of
the object table, its slots and its counts, and the two relations; the
capacities, the first pool number, the other pools and the kernel's quota
record of the table are not in it, and the layer keeps them as
`ObjectTable::new` built them, since no transition changes them. Process
slots, quota records, capabilities,
write sets and the selection, readiness and time slices of the scheduler are
not modelled; the order of the errors of a transition is the order of its
checks as written here, and the composers fix the orders of their own
operations. `Composed.apply` enables the boot of the root while the root
flag is clear and every other transition once it is set;
`Composed.Step` is a successful transition with any arguments;
`Composed.init` is the state after `ObjectTable::new` and `Ledger::new`,
every record cleared and no creator or loan; and `Composed.Reachable`, with
the two constructors `init` and `step`, holds of `Composed.init` for any
successful `ObjectTable.new` and `Ledger.new` and of every state that a step
reaches from a reachable one. A failed transition adds no state. The
transitions are not entries of the target `budget-ledger`: no code refines
them here ([proof path](proof.md#not-proved)).

### Invariants

[`Invariants.lean`](../../../../verification/Krepi/SpecProperties/BudgetLedger/Invariants.lean):
the invariants of the state of the component and of the composed layer and
the statements of their establishment and preservation. It imports
`Composed.lean`. A structural invariant states the shape of the values that
the entries write; a functional invariant states what the state means.
Every invariant is a bounded quantification over the lists of a value, its
records, classes and thread slots, so it is decidable in the specification.
The column "Boot check" says whether the kernel can check the invariant at
boot, or at any time, on the state of this component alone; the relations of
the composed layer stand for state of the composing components, which the
kernel does not hold in this component.

| Invariant | Kind | States | Established by | Preserved by | Read by | Decidable | Boot check |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `Ledger.WellFormed` | Structural, of a ledger | A period of at least 1 tick and below $2^{62}$ ticks, and caps and a margin that add up to at most the period | `Ledger::new` (`NewWellFormed`) | No entry writes these fields; each write entry keeps `State.WellFormed` | The period index, whose division needs a period of at least 1; the closed form, whose $(n - 1)(P - b)$ needs a cap at most $P$; `ClosedFormIsTickModel`, `DispatchCreditBounded` | Yes | Yes, on the ledger of each CPU |
| `State.WellFormed` | Structural, of the state | A well-formed ledger and one record for each slot of the thread pool | The state after `Ledger::new` (`InitWellFormed`) | Each write entry (`AdmitRootWellFormed` to `WithdrawWellFormed`) | Every entry that reads a record by its slot number; the functional invariants | Yes | Yes: in the code each thread slot holds its record |
| `Composed.WellFormed` | Structural, of the composed layer | A well-formed state and one creator and one loan entry for each thread slot | The state after `ObjectTable::new` and `Ledger::new` (`ComposedInitWellFormed`) | Each transition (`BootRootWellFormed` to `AccountWellFormed`); `ReachableWellFormed` | The functional invariants of the layer and their preservation | Yes | Its state part, `State.WellFormed`; the relations are state of the composing components |
| `State.Conserved` | Functional: Conservation | For each class, the holdings of that class of all records and its unallocated holding add up to its cap | The state after `Ledger::new` (`InitConserved`) | `admitRoot`, `charge`, `replenish`, `lend`, `withdraw` (`AdmitRootConserved`, `ChargeConserved` to `WithdrawConserved`); `admit` and `release` under the premises of the composition (`AdmitConservedIf`, `ReleaseConservedIf`); each transition (`BootRootConserved` to `AccountConserved`); `ReachableConserved` | The scheduler's [reserved control capacity](../scheduler/contract.md#reserved-control-capacity), by which the budgets of a class never add up to more than its cap; with `Ledger.WellFormed`, every holding at most the period ([No overflow](contract.md#replenishment)) | Yes | Yes, on the ledger and the records of the thread slots |
| `State.HoldingsByClass` | Functional | No record holds anything of a class above its own | The state after `Ledger::new` (`InitHoldingsByClass`) | Each write entry but `release` (`AdmitRootHoldingsByClass` to `WithdrawHoldingsByClass`); `release` under the premises of the composition (`ReleaseHoldingsByClassIf`); each transition; `ReachableHoldingsByClass` | The second termination, by which an admission of a lower class leaves the budget; Conservation by class | Yes | Yes, on each record |
| `State.Bounded t` | Functional, at the time $t$ | The `spent` and `cpu` of every record and the `spent` of every class ledger at most $t - E$, and every stamp at most $\pi(t)$ | The state after `Ledger::new`, at the epoch (`InitBounded`) | Each write entry from a time to its own under the premises of time, `charge` with the premises of [Charging and debt](contract.md#charging-and-debt) at `since` on the record of the owner of the context, the class ledger of its class and the `cpu` of the thread that ran (`AdmitRootBounded` to `WithdrawBounded`) | `charge`, `replenish` and `available`, whose values then fit 64 bits | Yes, for each $t$ | Yes, with the time of the check |
| `State.LoansShaped` | Functional | Without a source the effective class is the thread's own; with one the depth is from 1 to `MAX_LOAN_DEPTH` and the effective class is not below the thread's own class nor above the higher of it and the ceiling | The state after `Ledger::new` (`InitLoansShaped`) | Each write entry (`AdmitRootLoansShaped` to `WithdrawLoansShaped`) | `lend`, whose new depth is then at most 9; the effective class that `available` gives | Yes | Yes, on each record |
| `State.UnallocatedShaped` | Functional | Before the admission of the root every cap is unallocated, and after it nothing is | The state after `Ledger::new` (`InitUnallocatedShaped`) | Each write entry (`AdmitRootUnallocatedShaped` to `WithdrawUnallocatedShaped`) | `AdmitRootConserved`, by which no record holds anything before the root | Yes | Yes, on the ledger |
| `State.PendingZero` | Functional | With one CPU no record has pending ticks | The state after `Ledger::new` (`InitPendingZero`) | Each write entry (`AdmitRootPendingZero` to `WithdrawPendingZero`) | The write entries, which add no pending ticks to `spent` | Yes | Yes, on each record, with one CPU |
| `Composed.FreeCleared` | Functional, of the composed layer | A thread slot that holds no thread holds the cleared record, has no creator and has lent its context to no thread | `ComposedInitFreeCleared` | Each transition (`BootRootFreeCleared` to `AccountFreeCleared`) | `SpawnConserved`, whose new thread holds nothing (the hypothesis of `AdmitConservedIf`); Conservation over the slots, which is then over the live threads | Yes | Its record part, on the thread slots and their records |
| `Composed.CreatorsLive` | Functional, of the composed layer | The creator of every thread is the thread of another slot that holds a thread whose class is not below its own | `ComposedInitCreatorsLive` | Each transition (`BootRootCreatorsLive` to `AccountCreatorsLive`) | `ReapConserved` and `ReapHoldingsByClass` (the hypotheses of `ReleaseConservedIf` and `ReleaseHoldingsByClassIf`) | Yes | No: the creator is state of the creation and lifecycle components |
| `Composed.LoansMatch` | Functional, of the composed layer | Every loan is to another thread whose source is the context lent; a thread has one lender when it has a source and none otherwise; the owner of every source resolves | `ComposedInitLoansMatch` | Each transition (`BootRootLoansMatch` to `AccountLoansMatch`); `ReachableLoansMatch` | `FinishLoansMatch`, whose chain from a receiver covers every thread downstream of it; `ReapLoansMatch`, by which no source names a reaped thread ([Released threads](contract.md#budget-records)); `available`, which reads the record of the owner of a source | Yes | Its last part, on the records and the table; the loans are state of the IPC component |

`State.Holds` is the conjunction of the five functional invariants of the
state that hold at every time, the hypothesis of their preservation by the
entries, and `Composed.Holds` adds the three rules of the composition. The
103 statements of the module are in eight groups:

- **Establishment**, 8: `NewWellFormed`, `InitWellFormed` and one statement
  for each functional invariant of the state after `Ledger::new`,
  `Init<Invariant>`, the bounds at the epoch.
- **Write entries**, 39: for each of the seven write entries, the admission
  of the root and of a thread counted apart, one lemma that it keeps the
  state well-formed, `<Entry>WellFormed`, and one statement for each
  functional invariant that holds at every time that it keeps that
  invariant on a well-formed state where all of them hold,
  `<Entry><Invariant>`. `admit` has no statement of Conservation, and
  `release` none of Conservation and of the holdings by class.
- **Bounds**, 7: each write entry keeps `State.Bounded` from a time $t$ to
  its own time when $t$ is not later, and `lend` and `withdraw` at every
  time (`<Entry>Bounded`). `charge` keeps it from $t$ to the end of its
  interval under the premises of
  [Charging and debt](contract.md#charging-and-debt) at its start `since`,
  not before the epoch: the `spent` of the record of the owner of the
  context and of the class ledger of its class at most $since - E$, their
  stamps at most $\pi(since)$, and the `cpu` of the thread that ran at most
  $since - E$. Another record may be later than `since`: an admission or a
  release during the dispatch calls `requeue` first only when it writes the
  record of the owner of the context
  ([Admission and release](contract.md#admission-and-release), The current
  dispatch).
- **Under the premises of the composition**, 3: `AdmitConservedIf`, that
  `admit` keeps Conservation when the child is not the creator and its
  record holds nothing; `ReleaseConservedIf`, that `release` keeps it when
  the owner is not the child; and `ReleaseHoldingsByClassIf`, that `release`
  keeps the holdings by class when moreover the owner's class is not below
  the child's. The guards of `spawn` and `reap` with `Composed.FreeCleared`
  and `Composed.CreatorsLive` give these hypotheses: the slot of a new
  thread was free, so it holds nothing, and a creator that resolved to it
  would hold nothing of the amount that check 3 requires. Two of them follow
  from the others and are kept as the guards give them: that the child is
  not the creator, in `AdmitConservedIf`, since a creator in the child's
  slot would hold nothing and check 3 would refuse; and that the owner is
  not the child, in `ReleaseHoldingsByClassIf`, since a release clears the
  child's record last.
- **Termination**, 2: `ReplenishedIsBoundaries`, that the rule of $k$
  boundaries in one step equals $k$ applications of the rule of one, and
  `DebtTerminates`, that for a budget or a cap $b > 0$ the debt falls at each
  boundary while it is positive and is 0 after $\lceil d / b \rceil$
  boundaries.
- **The composed layer**, 4: `ComposedInitWellFormed` and the three rules of
  the composition on `Composed.init`, whose state is that of `Ledger::new`.
- **Transitions**, 36: for each of `bootRoot`, `spawn`, `reap`, `deliver`,
  `finish` and `account`, one lemma that it keeps `Composed.WellFormed` and
  one statement for each of Conservation, the holdings by class and the
  three rules of the composition that it keeps it on a well-formed state
  where all of them hold, such as `SpawnConserved` or `FinishLoansMatch`.
- **Reachable states**, 4: `ReachableWellFormed`, `ReachableConserved`,
  `ReachableHoldingsByClass` and `ReachableLoansMatch`, with no premise but
  `Composed.Reachable`: from the return of `Ledger::new` on and after every
  write-back, also while threads are created and reaped and calls lend and
  withdraw.

### Properties

[`Properties.lean`](../../../../verification/Krepi/SpecProperties/BudgetLedger/Properties.lean):
the cross-cutting properties, each a registered statement. `tickStep` and
`tickModel` are the model of the contract that charges one tick at a time
and applies the rule of one boundary at each boundary.

| Property | States | Requirements | Contract |
| --- | --- | --- | --- |
| `ClosedFormIsTickModel` | For a period of at least 1 tick, a budget or a cap at most the period and an interval from `since`, not before the epoch, to `now`, the closed form equals the tick model; a stop exactly at a boundary charges the old period and then replenishes | [LEDG-R03](requirements.md#ledg-r03) | [Charging and debt](contract.md#charging-and-debt), Closed form |
| `UpToDateComposes` | A record or a class ledger brought up to date at $t_1$ and then at $t_2$ equals one brought up to date at $t_2$, so a wait or a sleep across boundaries neither adds nor removes credit | [LEDG-R04](requirements.md#ledg-r04) | [Replenishment](contract.md#replenishment), Waits and sleeps |
| `FailuresAsListed` | Each entry fails only with the errors that its row of the error table gives, and the replenishment of a class never fails | [LEDG-R09](requirements.md#ledg-r09) | [Errors](contract.md#errors) |
| `WritesAsListed` | Each write entry that succeeds changes only the items of its write set, at most two, two, three, two, one and one for `admit`, `release`, `charge`, `replenish`, `lend` and `withdraw`; the table, the number of records and the read-only fields of the ledger stay | [LEDG-R09](requirements.md#ledg-r09) | [Check and execute](contract.md#check-and-execute) |
| `LoanMovesNoCredit` | A loan and a withdrawal change only the source and the effective class of the borrower | [LEDG-R06](requirements.md#ledg-r06) | [Lending](contract.md#lending), No duplication |
| `ChargeToOwner` | When the thread that ran is not the owner of the context, the charge writes the owner's record by the closed form with its `cpu` kept, the borrower's record by its `cpu` alone, and the class ledger of the owner's class alone | [LEDG-R02](requirements.md#ledg-r02), [LEDG-R06](requirements.md#ledg-r06), [LEDG-R07](requirements.md#ledg-r07) | [Charging and debt](contract.md#charging-and-debt), Context; [CPU time](contract.md#cpu-time) |
| `DispatchCreditBounded` | `available` gives the owner of the context, a credit at most the remaining credit of that owner's record and of its class, 0 for a budget of 0 or a debt, and an end of the period after the time | [LEDG-R02](requirements.md#ledg-r02), [LEDG-R04](requirements.md#ledg-r04), [LEDG-R06](requirements.md#ledg-r06) | [Charging and debt](contract.md#charging-and-debt), Dispatch credit; [Lending](contract.md#lending), No fallback |
| `ExecutingHoldsEveryToken` | With one CPU every transaction under the tokens of the executing CPU is the entry itself | None: the section has no requirement | [State fields](contract.md#state-fields) |

That a failure changes nothing holds in the specification by the type of a
result: an entry that fails returns an error and no state, so its caller
keeps the state that it had, and the read entries return values and no
state. `FailuresAsListed` states what the type does not, that the errors are
those of the table. In the code, that a failing function writes nothing is
the part of the refinement theorems of the target `budget-ledger` that a
failure returns nothing else and writes nothing
([obligations](proof.md#budget-ledger)).

### Specification tests

[`Stp.lean`](../../../../verification/Krepi/SpecTests/BudgetLedger/Stp.lean):
for each requirement, one input that the specification must accept, with
the result that it must give, and one that it must reject, with the error or
the outcome that it rules out. Each test is a proposition, registered in
`statements.json` with its theorem in `Krepi.Proofs.BudgetLedger.Stp`, and
quotes the words of the criterion of its requirement that it instantiates.
The expected results are literals written from the requirements and the
contract, the outputs of the rows of the frozen vectors among them; none is
computed by the specification. The ledgers and the steps of a case are those
of [`Builder.lean`](../../../../verification/Krepi/SpecTests/BudgetLedger/Builder.lean),
as the [notation](contract.md#legacy-test-vectors) of the vectors writes
them. The criteria of LEDG-R03, LEDG-R04, LEDG-R07 and LEDG-R08 rule out an
outcome, not an input, so their rejecting tests state that the outcome does
not occur on a concrete input.

| Requirement | Test | Input | Result |
| --- | --- | --- | --- |
| [LEDG-R01](requirements.md#ledg-r01) | Accepted: `LedgerAccepted` | Periods of 1 and of $2^{62} - 1$ ticks; caps and a margin that add up to the period; `scheduler-budget-8` | Accepted; at 137, A in control and B in background have the credit 20 and the end of the period 237 |
| [LEDG-R01](requirements.md#ledg-r01) | Rejected: `LedgerRejected` | The frequency 0, the periods of 0 and $2^{62}$ ticks, caps and a margin one tick above the period, a period of $2^{65} - 2$ ticks; `scheduler-budget-8` at 136 | `InvalidConfiguration` or `Overflow`; A has the credit 0 before 137 |
| [LEDG-R02](requirements.md#ledg-r02) | Accepted: `ClassesAccepted` | `scheduler-budget-4`; the nine pairs of `scheduler-budget-loans-10` | T has the credit 0 while the other classes spent nothing; 7 ticks charged to the class of the context alone |
| [LEDG-R02](requirements.md#ledg-r02) | Rejected: `ClassesRejected` | `scheduler-budget-scopes-lifecycle-1` | Q has its own credit 20 and the dispatch credit 0, which no other class lends it |
| [LEDG-R03](requirements.md#ledg-r03) | Accepted: `ChargingAccepted` | `scheduler-budget-accounting-1`, `-2` and `-9` | The debt 7 of T and of the class; the debt 110 and the CPU time 170; the debt 79,999,999,999,980 |
| [LEDG-R03](requirements.md#ledg-r03) | Rejected: `ChargingRejected` | The overrun of 7 ticks of `scheduler-budget-accounting-1` | At 100 the remaining credit of T is not the whole budget: the debt is not forgiven |
| [LEDG-R04](requirements.md#ledg-r04) | Accepted: `ReplenishmentAccepted` | `scheduler-budget-waits-2`; `scheduler-budget-6` | The debt 25, 5 at 100, the credit 20 and the CPU time 45 at 1,000; the credit 20 of T and of the class after $10^{10}$ boundaries |
| [LEDG-R04](requirements.md#ledg-r04) | Rejected: `ReplenishmentRejected` | $10^{10}$ idle boundaries; the debt 25 across them | The credit of T is not above its budget; the debt is not left at 5, as one boundary would leave it |
| [LEDG-R05](requirements.md#ledg-r05) | Accepted: `AdmissionAccepted` | `scheduler-budget-scopes-lifecycle-7`; `scheduler-budget-lifecycle-4` | R holds 20/50/20 after the six reaps, with Conservation; B has its own credit 20 and the dispatch credit 0 at 100 with the class debt 5 |
| [LEDG-R05](requirements.md#ledg-r05) | Rejected: `AdmissionRejected` | An amount one tick above the creator's holding; a budget of 0; an amount above 0 of a class above the thread's, also beyond the holding | `AdmissionRejected`; `InvalidConfiguration` |
| [LEDG-R06](requirements.md#ledg-r06) | Accepted: `LendingAccepted` | `scheduler-budget-loans-9` | T8 has the source T0 at depth 8 and the effective class control, the dispatches are charged to T0 alone, and no record has a source after the eight withdrawals |
| [LEDG-R06](requirements.md#ledg-r06) | Rejected: `LendingRejected` | `scheduler-budget-loans-11`; the loan from T8 to T9 of `scheduler-budget-loans-9` | `OutstandingLoan`; `LoanDepth` |
| [LEDG-R07](requirements.md#ledg-r07) | Accepted: `CpuTimeAccepted` | `scheduler-budget-loans-1` | B has the CPU time 7 and A keeps its 2 |
| [LEDG-R07](requirements.md#ledg-r07) | Rejected: `CpuTimeRejected` | `scheduler-budget-loans-1` | The CPU time of the caller is not 9 |
| [LEDG-R08](requirements.md#ledg-r08) | Accepted: `TimeAccepted` | Two dispatches of 10 ticks at different times of one period | The same record at 50, with the remaining credit 10 |
| [LEDG-R08](requirements.md#ledg-r08) | Rejected: `TimeRejected` | 20 ticks ending at 99 and at 100 | The credits differ: the result depends on the time that the call passes |
| [LEDG-R09](requirements.md#ledg-r09) | Accepted: `NoChangeAccepted` | One call for each of the seven errors; `scheduler-budget-loans-8` | Each error with no state; `OutstandingLoan` for a loan from A to A and from B to the owner of its context |
| [LEDG-R09](requirements.md#ledg-r09) | Rejected: `NoChangeRejected` | An admission that R's holding refuses, then one of the whole 20 | The second admission succeeds: a refused call returns no state, so the second is made on the state before the first, which the test reads as the state after the refusal |

### Witnesses

[`Witnesses.lean`](../../../../verification/Krepi/Spec/BudgetLedger/Witnesses.lean):
the 46 theorems that witness that the specification is not vacuous
([specifications](../../../formal-verification.md#specifications)). For each
of the 9 functions of the entry table, with the two forms of `admit` counted
apart, one input on which it succeeds, with the value that it gives
(`<function>Ok`), and for each of the 26 errors that the contract gives a
function, one input on which it fails with that error
(`<function><Error>`); where an error has several rules or a function takes
several references, its witness is a conjunction with one input for each.
The inputs at the limits of the rules are among them: the frequency 0, the
periods of 0 and of $2^{62}$ ticks, caps and a margin one tick above the
period, a parameter whose ticks are $2^{65} - 2$, a budget of 0, an amount
above 0 of a class above the thread's that also exceeds the creator's
holding, an amount one tick above that holding and a loan at the depth 9.
Eight witnesses give the order of the errors: for each pair of consecutive
checks of an entry whose errors differ, an input that breaks both, with the
error of the earlier (`newFrequencyBeforeOverflow`,
`newOverflowBeforePeriod`, `admitRootResolutionBeforeFlag`,
`admitFormBeforeResolution`, `admitResolutionBeforeHolding`,
`releaseResolutionBeforeLoan`, `lendResolutionBeforeLoan`,
`lendLoanBeforeDepth`); `notAlwaysRejecting` and `notAlwaysSucceeding`
refute the two variants that reject or accept every input. Every error is
reached by an input, so no branch needs a statement that it is never taken.
The inputs are the ledger `period=100 caps=20/50/20 margin=10 epoch=0`, a
table of four thread slots allocated at generation 1, and the records of the
root R, of A, which R admitted in interactive with 0/30/10, and of B, which A
admitted in background with 0/0/5.

The 14 theorems at the end of `Composed.lean`, in
`Krepi.Spec.BudgetLedger.ComposedWitnesses`, witness the transitions: for
each, a state on which it succeeds with the fields that it changes and
states on which it fails, on the states `s0` to `s8` of one sequence from
`ObjectTable.new` and `Ledger.new`, the boot of the root, the creations of A
and of B, a call of A to B with a charge of B on A's context, its end and the
reaps of B and of A, and on the state `nested`, where B, serving the call of
A, calls R; `finishNested`, the chain of two loans that these calls make and
the end of each call, where the end of the call of B to R leaves the loan of
A to B; and `reachableReaped`, that the last state is reachable. Among the
refusals are the delivery to a borrower that has lent its context, which
`lend` alone accepts, and the reap of a thread that has lent its context.
The 2 theorems at the end of `Tokens.lean`, in
`Krepi.Spec.BudgetLedger.TokenWitnesses`, show that with the tokens of the
executing CPU `lend` and `charge` are the entries, and without them are not
enabled. They are registered with their modules, not with the target. Every
witness is proved in its module, by `decide +kernel` or, for the tokens, by
`rfl`, and its expected values are literals worked out from the contract.

## Design decisions

### Readings of the contract

Where the contract leaves a rule open, the specification takes the reading
below. A row whose reading the contract now states names the section that
states it; the other rows remain readings of the specification.

| Reading | Contract | Basis |
| --- | --- | --- |
| The fields of a record, of a ledger and of a class ledger are 64 bits, as the module holds them; the bounds of a record are the invariant `State.Bounded` at a time, and the premises of time, that the time does not decrease and stays below $2^{63}$, that `since` is not later than `now`, and for `charge` that the `spent` of the record of the owner of the context and of the class ledger of its class is at most $since - E$, their stamps at most $\pi(since)$, and the `cpu` of the thread that ran at most $since - E$, are hypotheses of the statements that need them; another record may be later than `since`; no field of the specification alone records time | [Budget records](contract.md#budget-records), Bounds; [Terms](contract.md#terms), Time; [Charging and debt](contract.md#charging-and-debt) | "no entry checks them"; the premise of `charge` names the record of $O$ and the class ledger of its class alone |
| The records are held by thread slot number, and a slot that holds no thread holds `Record.cleared`; Conservation sums the records of every slot, which on the composed layer is the sum over the live threads (`Composed.FreeCleared`) | [Budget records](contract.md#budget-records) | "Every thread slot that holds a thread holds its budget record" |
| `admit` checks 1, then resolves the creator and the child, then makes check 3; `release` resolves the owner and then the child before it reads the source; `charge` resolves `thread` and then `owner`; `lend` resolves the lender, the borrower and then the owner of the lender's source; "neither `lender` nor $O$" compares slot numbers | [Admission and release](contract.md#admission-and-release); [Lending](contract.md#lending); [Check and execute](contract.md#check-and-execute) | The order in which the rules name the references |
| `available` resolves its thread alone and reads the record of the owner of its source by its slot number; the owner of a source lives on every reachable state (`ReachableLoansMatch`) | [Charging and debt](contract.md#charging-and-debt), Dispatch credit; [Work bounds](contract.md#work-bounds) | `available` "makes the same steps" as `replenish`, which resolves one reference |
| The admission of the root resolves the root before it reads the root flag, and writes the record that the admission of a thread writes: `spent` 0 at the stamp $\pi(now)$, `cpu` 0, no source, the effective class control and `pending` 0 | [Admission and release](contract.md#admission-and-release), The root; [Errors](contract.md#errors) | The error table places handle resolution before the caller's quota, the place of `AdmissionRejected`; the rule names the class, the ceiling and the holdings alone |
| A record or a class ledger whose stamp is later than $\pi(t)$ is brought up to date at $t$ with no boundary, and its stamp becomes $\pi(t)$ | [Replenishment](contract.md#replenishment) | Outside the premises of time, which no entry checks |
| No entry adds pending ticks to `spent`, and with one CPU `pending` stays 0 (`State.PendingZero`); a charge from another CPU is not modelled | [Charging and debt](contract.md#charging-and-debt), Other CPUs | "With one CPU ... `pending` stays 0" |
| `Error.ofResolve` returns `WrongPool` as it is and every other error of `ObjectTable.resolve` as `StaleReference`; for the kind thread `resolve` gives no other | [Errors](contract.md#errors) | The rows of `WrongPool` and `StaleReference` |
| `withdraw` resolves its reference and gives the errors of the resolution, as every entry that takes a thread does; it has no error of its own | Now stated in [Errors](contract.md#errors), Results | The rows of `WrongPool` and `StaleReference` and [Work bounds](contract.md#work-bounds) |
| The two forms of `admit` are two transitions, `admitRoot` and `admit`, and the target of `replenish` is a thread or a class; the code has one function each, whose argument tells the forms apart ([code shapes](proof.md#code-shapes)) | [Entry points](contract.md#entry-points); [Replenishment](contract.md#replenishment) | One row of the entry table each |
| The entries change the state as they change the copies of their write set; the keys of each entry are those of the table of write sets, and `charge` names three keys also when the thread is the owner | [Check and execute](contract.md#check-and-execute) | The buffer is the objects component's and the composer's |
| The tokens: `admitRoot` and `admit` hold the pending ticks of the records that they write, `release` the lending fields of the child and the pending ticks of both, `charge` the lending fields of the thread and the pending ticks of the owner, `replenish` the pending ticks of a thread, `lend`, `withdraw` and `available` the lending fields of the borrower or the thread; the source and the effective class of a new record are written without the token, since no other CPU names a new thread | [State fields](contract.md#state-fields) | The holders that the table names |
| The composed layer: `deliver` also requires that the borrower has lent its context to no thread; `finish` requires a thread that has lent its context to the receiver, and withdraws along the chain of loans from it; `spawn` makes the scheduler's check of the class and the ceiling after the checks of `admit`, so that where the holdings and the class or the ceiling both refuse it gives the error of `admit`, while the scheduler's order puts the class and the ceiling first; both are `AdmissionRejected` in the kernel, and a refused transition adds no state; the slot and its owner are arguments; `account` is a charge or a replenishment | [Lending](contract.md#lending), Premises of the composition and Withdrawal; the IPC component's [states and transitions](../../ipc-waits/ipc/contract.md#states-and-transitions) and [budget lending](../../ipc-waits/ipc/contract.md#budget-lending); the scheduler's [errors](../scheduler/contract.md#errors), Order | A call is delivered only to a receiver that executes `receive` or waits in it, and a thread lends its context only at the delivery of its own call, has at most one call and is blocked in it until the call ends (One holder), so a receiver has lent its context to no thread; the IPC component withdraws at the end of a delivered call, and the chain from its receiver then holds every thread downstream of it within `MAX_LOAN_DEPTH`; a receiver whose withdrawal gives `none` has lost the context to the end of a call upstream, and the settlement then writes nothing (The chain that is withdrawn), so that end is no step of the layer, which `finish` refuses with `noLoan` |
| A thread downstream of a receiver is one that holds the context that the call lent, as the IPC component defines it | Now stated in [Lending](contract.md#lending), Withdrawal | The IPC component's [chain of a call](../../ipc-waits/ipc/contract.md#terms) |
| Checks 1 and 2 of `Ledger::new` cannot fail together, since the frequency 0 converts every value to 0 ticks; the pair of consecutive checks whose errors differ is witnessed by the frequency 0 with a period of $2^{64} - 1$ microseconds, whose ticks overflow at every frequency above 1,000,000 Hz, 2,000,000 Hz among them, which gives the error of check 1 | Now stated in [Testing obligations](contract.md#testing-obligations), Boot checks | No input breaks both |
| The feature document `krepi.kernel.scheduling` covers the component, and the statements name it | [Requirements](requirements.md) | The key `features` of the page |

### Vector notation

The vector file holds the cases of
[legacy test vectors](contract.md#legacy-test-vectors): for a scenario, one
line for each call of an entry that a test makes and each value that it
asserts, with the output that it asserts, in the order of the test; for the
two vectors of a property, one line for each input of its generation rule.
An input holds the whole test up to the case, fields separated by single
spaces. A scenario, every vector but those of `budget/credit.rs`:

| Field | Meaning |
| --- | --- |
| `period=P caps=c/i/b margin=M epoch=E` | The ledger of the case, which `Ledger::new` builds from these values as parameters in microseconds at 1,000,000 Hz at the time `E`; R, the root's thread, is then admitted at the epoch |
| `do=` | The earlier calls of the test, `-` for none, joined by `;`, run in order, their outputs dropped |
| `call=` | The call of the case |

The arithmetic of one record, the vectors of `budget/credit.rs`, is
`period=P budget=b spent=s call=<call>`: a record of class control with the
budget `b` and the `spent` `s` up to date in period 0, on the ledger of the
period `P` with the epoch 0, every cap and the margin 0.

A call is `<name>(<arguments>)`, the arguments joined by `,`; threads are
named by their names in the rows, classes by `control`, `interactive` and
`background`, and amounts by `c/i/b`, one for each class from the highest.
`admit(X,T,k,c/i/b,ceiling,now)` admits the new thread `T` for `X`, which
occupies the lowest free thread slot, every slot for the kernel domain;
`run(T,s,t)` is "T runs from s to t", `available(T,s)` and then
`charge(T,O,s,t)` with the owner `O` that it gives;
`release(X,T,now)` is the reap of `T` by `X`, `release` and the release of
the thread slot of `T`, so that a later reference to `T` is
`StaleReference`; `replenish(T,now)`, `replenish(k,now)`, `lend(A,B)`,
`withdraw(B)`, `available(T,t)`, `cpu_time(T)` and `new()` call the entries.
`record(T,t)` and `class(k,t)` give a record and a class ledger as brought up
to date at `t`, without a write. In the arithmetic of a record,
`charge(since,now)` is the charge of the record (`Ledger.chargeRecord`) and
`replenish(now)` the record brought up to date (`Ledger.upToDate`).

The output of a call is `ok` followed by its fields, or `err=<error>`:
`available` gives `owner=<thread> credit=<n> end=<n> effective=<class>`,
`cpu_time` gives `cpu=<n>`, `withdraw` gives `withdrawn` or `none`, `new`
gives the ledger in the notation of the contract, and the arithmetic of a
record gives `spent=<n>`. `record` gives `remaining=<n> debt=<n> spent=<n>
cpu=<n> holdings=<c>/<i>/<b> source=<owner>:<depth> effective=<class>`, with
`source=none` without a source, and `class` gives `remaining=<n> debt=<n>
spent=<n>`, each without `ok`. A call followed by `.` and names of fields of
its output, joined by `.`, gives those fields alone, in that order, so that
each line holds the values that its row asserts. The ledger is built once
the numbers before the calls are read, so a case whose ledger `Ledger::new`
refuses gives its error, whatever its calls are. Any other input that names
an unknown call, thread, class or field, a number that does not fit 64 bits
or the admission of a name already taken gives `malformed`.

"Nothing is selectable at $t$" is read with the ready threads that the row
names: for each thread that the row leaves ready, one line gives its
dispatch credit 0, `available(X,t).credit`. The selection itself, the
deadlines and the readiness are the scheduler's and have no line. The
property vectors keep every case of their loops in their order, also where
the values of a loop repeat, so `scheduler-budget-credit-1` holds 38,100
lines; `scheduler-budget-credit-2`, whose test has no period, writes $k$
boundaries as the time $100 k$ of the period 100. The expected outputs of
the two property vectors come from models of their rows that do not use the
specification, the tick model and $k$ applications of the rule of one
boundary.

### Vector disposition

Of the 45 vectors of [legacy test vectors](contract.md#legacy-test-vectors),
the vector file holds 39, in 38,918 cases: 38,100 and 480 of the two
property vectors and 338 of the 37 scenarios; 6 are not in it.

| Disposition | Vectors | Reason |
| --- | --- | --- |
| Replayed, 25 | `scheduler-budget-credit-1` and `-2`; `scheduler-budget-scopes-accounting-2` and `-7`; `scheduler-budget-scopes-lifecycle-1`, `-3` and `-7`; `scheduler-budget-4`; `scheduler-budget-accounting-3`, `-4`, `-5`, `-7`, `-8` and `-9`; `scheduler-budget-loan-scopes-1`; `scheduler-budget-loans-2`, `-3`, `-5`, `-7`, `-8`, `-9` and `-11`; `scheduler-budget-waits-1` to `-3` | Every case of an entry of this component is a line |
| Replayed in part, 14 | `scheduler-budget-scopes-accounting-1`, `-3`, `-4` and `-5`; `scheduler-budget-6` and `-8`; `scheduler-budget-accounting-1`, `-2` and `-6`; `scheduler-budget-lifecycle-3` and `-4`; `scheduler-budget-loans-1`, `-4` and `-10` | Their rows give a deadline or a selection, which is the scheduler's; the records, the class ledgers and the values of `available` and `cpu_time` are lines |
| Not applicable, 6 | `scheduler-budget-scopes-accounting-6` and `-8`; `scheduler-budget-failures-7` and `-8`; `scheduler-budget-loan-scopes-2`; `scheduler-budget-loans-6` | Their Entry column names no entry of this component, for the reason that their rows give |

The comments of the vector file name the source of each vector, its number
of cases, the part that a vector replayed in part leaves out and the
vectors that it does not hold. The replay module checks in guards one case
of each of the 39 vectors of the file and inputs whose ledger `Ledger::new`
refuses, which the file does not hold, and the whole file is replayed
through the same `replay` by the driver of `cargo xtask formal vectors`,
which compares each output with that of the host tests.

## Contract correspondence

Each row of the [entry table](contract.md#entry-points) and the Lean
definitions that state its entries, below `Krepi.Spec.BudgetLedger`:

| Line | Entry | Lean |
| ---: | --- | --- |
| 94 | `Ledger::new` with `ledger::Parameters` and `ledger::LedgerError` | `Ledger.new` with `ticksDown`, `ticksUp`, `Parameters` and `Error` |
| 95 | `ledger::admit` | `State.admitRoot`; `State.admit` with `amountsValid`, `amountsHeld` and `Ledger.admitted` |
| 96 | `ledger::release` | `State.release` |
| 97 | `ledger::charge` | `State.charge` with `chargedSpent`, `Ledger.chargeRecord` and `Ledger.chargeClass` |
| 98 | `ledger::replenish` | `State.replenish` with `Target`, `replenished`, `Ledger.upToDate` and `Ledger.classUpToDate` |
| 99 | `ledger::lend` | `State.lend` with `lentContext` and `borrowedEffective` |
| 100 | `ledger::withdraw` | `State.withdraw` with `Withdrawal` |
| 101 | `ledger::available` | `State.available` with `Available` and `contextOwner` |
| 102 | `ledger::cpu_time` | `State.cpuTime` |

The rules of the contract and the definitions that state them:

| Contract | Lean |
| --- | --- |
| [Terms](contract.md#terms): tick, time, ledger, class, period index, boundaries, budget record, holding, spent, context, source, lender and borrower, effective class, ceiling, dispatch credit, kernel domain | Times in ticks as `UInt64`, `Ledger`, `Class`, `periodIndex`, `periodEnd`, `Record`, `Record.holding`, `Record.budget`, `remainingOf`, `debtOf`, `contextOwner`, `Source`, `borrowedEffective`, `Available`, `admitRoot` |
| [Budget records](contract.md#budget-records): fields, one model, bounds, holdings by class, references, released threads | `Record`, `Record.cleared`; `State.Bounded`, `State.HoldingsByClass`; `Source.owner` as an `ObjectRef`; `Composed.LoansMatch` |
| [Classes](contract.md#classes) | `ClassLedger`, `Ledger.new` with its four checks and starting state, `Ledger.WellFormed`; the margin, which no record holds, in `Ledger.margin` |
| [Charging and debt](contract.md#charging-and-debt) | `State.charge`, `chargedSpent`, `State.available`; `ClosedFormIsTickModel`, `ChargeToOwner`, `DispatchCreditBounded`; `State.PendingZero` for other CPUs |
| [Replenishment](contract.md#replenishment) | `oneBoundary`, `boundaries`, `replenished`, `Ledger.upToDate`, `Ledger.classUpToDate`, `State.replenish`; `ReplenishedIsBoundaries`, `DebtTerminates`, `UpToDateComposes` |
| [Admission and release](contract.md#admission-and-release) | `State.admitRoot`, `State.admit`, `State.release`; the scheduler's check of the class and the ceiling, the current dispatch and the order of reaps in the transitions of `Composed.lean`; Conservation as `State.Conserved` on `Composed.Reachable` |
| [Lending](contract.md#lending) | `State.lend`, `State.withdraw`, `State.LoansShaped`, `LoanMovesNoCredit`; the premises of the composition and the withdrawal of a chain in `Composed.deliver` and `Composed.finish` |
| [CPU time](contract.md#cpu-time) | The `cpu` of `State.charge` and `State.cpuTime`; `ChargeToOwner`, `ChargeBounded` |
| [Errors](contract.md#errors) | `Error`, `Error.ofResolve`; the order of each entry is that of its definition; `FailuresAsListed` |
| [Check and execute](contract.md#check-and-execute) | Each entry checks every rule before it returns a state; `Key` and the key lists of the entries; `WritesAsListed` |
| [Work bounds](contract.md#work-bounds) | No entry recurs: `amountsValid` and `amountsHeld` fold over the three classes and `Ledger.new` over its five values; `Composed.finish` withdraws at most `MAX_LOAN_DEPTH` threads |
| [Determinism](contract.md#determinism) | Every definition is a function of its arguments, the times among them |
| [State fields](contract.md#state-fields) | The transactions of `Tokens.lean`; the per-CPU rows are the ledger, which the state holds |

## Requirement correspondence

Each requirement, the definitions that state it, its registered statements,
its specification tests and its vectors. The last row is the section of
liveness, time and performance of the requirements, which has no ID.

| Requirement | Stated by | Registered statements | Specification tests | Vectors | Not stated by the specification |
| --- | --- | --- | --- | --- | --- |
| [LEDG-R01](requirements.md#ledg-r01) | `Ledger.new`, `periodIndex`, `periodEnd` | `NewWellFormed`, `InitWellFormed`, `FailuresAsListed` | `LedgerAccepted`, `LedgerRejected` | `scheduler-budget-8` | The platform parameters of each board, which the scheduler's [platform parameters](../scheduler/contract.md#platform-parameters-and-time) give and the specification takes as arguments |
| [LEDG-R02](requirements.md#ledg-r02) | `ClassLedger`, `Ledger.chargeClass`, `State.available` | `DispatchCreditBounded`, `ChargeToOwner` | `ClassesAccepted`, `ClassesRejected` | `scheduler-budget-4`, `scheduler-budget-accounting-8`, `scheduler-budget-loans-10` | The selection that finds no thread selectable, the scheduler's; its entries are [open obligations](../scheduler/contract.md#open-obligations) carried by the proof of object lifetimes, waits and sequential composition by release 0.2 |
| [LEDG-R03](requirements.md#ledg-r03) | `chargedSpent`, `Ledger.chargeRecord`, `State.charge` | `ClosedFormIsTickModel`, `ChargeToOwner`, `ChargeBounded` | `ChargingAccepted`, `ChargingRejected` | `scheduler-budget-credit-1`; `scheduler-budget-scopes-accounting-1` and `-3`; `scheduler-budget-accounting-1` to `-4`, `-7` and `-9` | The stop of a dispatch and its interval, the scheduler's, whose entries are open obligations carried as for LEDG-R02 |
| [LEDG-R04](requirements.md#ledg-r04) | `replenished`, `Ledger.upToDate`, `State.replenish`, `State.available` | `ReplenishedIsBoundaries`, `DebtTerminates`, `UpToDateComposes`, `ReplenishBounded` | `ReplenishmentAccepted`, `ReplenishmentRejected` | `scheduler-budget-credit-2`; `scheduler-budget-6`; `scheduler-budget-accounting-5`, `-6` and `-8`; `scheduler-budget-scopes-accounting-7`; `scheduler-budget-waits-1` to `-3` | - |
| [LEDG-R05](requirements.md#ledg-r05) | `State.admitRoot`, `State.admit`, `State.release`; `Composed.bootRoot`, `spawn`, `reap` | The statements of the three entries, `AdmitConservedIf`, `ReleaseConservedIf`, `ReleaseHoldingsByClassIf`, the 18 of the three transitions, `ReachableConserved`, `ReachableHoldingsByClass` | `AdmissionAccepted`, `AdmissionRejected` | `scheduler-budget-scopes-accounting-2`, `-4` and `-5`; `scheduler-budget-scopes-lifecycle-1`, `-3` and `-7`; `scheduler-budget-lifecycle-3` and `-4` | That the creation and the reap of the kernel project to `spawn` and `reap`, and the boot of the root to `bootRoot`, carried by the specifications of the creation and lifecycle components ([Dependencies](#dependencies)) |
| [LEDG-R06](requirements.md#ledg-r06) | `State.lend`, `State.withdraw`, `State.charge`; `Composed.deliver`, `finish` | `LendLoansShaped`, `WithdrawLoansShaped`, `LoanMovesNoCredit`, `ChargeToOwner`, `DispatchCreditBounded`, the 12 of the two transitions, `ReachableLoansMatch` | `LendingAccepted`, `LendingRejected` | `scheduler-budget-loans-1` to `-5` and `-7` to `-11`; `scheduler-budget-loan-scopes-1` | When a loan is made and withdrawn, carried by the specification of the IPC component, which is to align with `deliver` and `finish` ([Dependencies](#dependencies)) |
| [LEDG-R07](requirements.md#ledg-r07) | The `cpu` of `State.charge`, `State.cpuTime` | `ChargeToOwner`, `ChargeBounded` | `CpuTimeAccepted`, `CpuTimeRejected` | `scheduler-budget-scopes-accounting-1`; `scheduler-budget-accounting-2`, `-3` and `-7`; `scheduler-budget-lifecycle-3`; `scheduler-budget-loans-1` | The query of the CPU time of a process from EL0, the lifecycle component's |
| [LEDG-R08](requirements.md#ledg-r08) | Every definition, whose times are arguments | The bounds statements, under the premises of time; `UpToDateComposes` | `TimeAccepted`, `TimeRejected` | Every vector | The reading of the counter on entry, `virtual_counter`, an [open obligation](../../boot-platform/boot/contract.md#open-obligations) of the boot component carried by the proof of the boot and board assembly, the kernel boot and initialization code and the unsafe sites by release 0.2 |
| [LEDG-R09](requirements.md#ledg-r09) | Every entry, whose failure returns its error alone | `FailuresAsListed`, `WritesAsListed` | `NoChangeAccepted`, `NoChangeRejected` | `scheduler-budget-loans-7` to `-9` and `-11` | The discard of the buffer and the fault-injection points, those of the objects component's [write-set transactions](../../objects-capabilities/objects/contract.md#write-set-transactions) |
| [Liveness, time and performance](requirements.md#liveness-time-and-performance) | Every definition is total and no entry recurs; `boundaries` recurs on the number of boundaries and `Composed.finish` on at most `MAX_LOAN_DEPTH` slots | `ReplenishedIsBoundaries`, `DebtTerminates` | None | Every case returns, also across $10^{12}$ boundaries | The time of an entry; when a thread with credit is selected, the scheduler's |

### LEDG-R01

[LEDG-R01](requirements.md#ledg-r01), the ledger of a CPU, is `Ledger.new`:
the conversions, rounded down for the period and the caps and up for the
margin, and the four checks in their order. Every record and class ledger
counts its periods by `periodIndex` of the one epoch and period of its
ledger. The tests take each limit of the checks and the epoch 37 of
`scheduler-budget-8`, whose replenishment happens at 137 and not at 136.

### LEDG-R02

[LEDG-R02](requirements.md#ledg-r02), the classes, is the class ledger of
each class, charged by `Ledger.chargeClass` with the class of the owner of
the context, and the dispatch credit of `State.available`, which no cap of
another class enlarges (`DispatchCreditBounded`). The rejecting test shows a
thread with its own credit and the dispatch credit 0 that its spent class
gives it.

### LEDG-R03

[LEDG-R03](requirements.md#ledg-r03), charging and debt, is the closed form
`chargedSpent`, whose overrun stays in `spent` in full, and
`ClosedFormIsTickModel` states that it equals the independent tick model for
every interval, which the host tests only sample. `ChargeToOwner` states
that the whole interval goes to the owner of the context and its class.

### LEDG-R04

[LEDG-R04](requirements.md#ledg-r04), replenishment, is `replenished`, in a
fixed number of steps for any number of boundaries, equal to one boundary at
a time (`ReplenishedIsBoundaries`); `DebtTerminates` gives the second
measure, and `UpToDateComposes` that waits and sleeps neither add nor remove
credit. A budget of 0 is never replenished, since $\max(s - k \cdot 0, 0)$
is $s$.

### LEDG-R05

[LEDG-R05](requirements.md#ledg-r05), admission and release, is the two
forms of `admit` and `release`, with the composed layer: Conservation and
the holdings by class hold on every reachable state, and each transition
keeps them with the rules of the composition. The entries alone do not keep
Conservation, so their statements take the premises of the composition
([Invariants](#invariants)).

### LEDG-R06

[LEDG-R06](requirements.md#ledg-r06), budget lending, is `State.lend` and
`State.withdraw`, with the chains of loans of `Composed.deliver` and
`Composed.finish`: a loan moves no credit (`LoanMovesNoCredit`), the charge
goes to the owner of the context (`ChargeToOwner`), the borrower gets no
credit of its own (`DispatchCreditBounded`), and on every reachable state the
loans match the sources and no source names a reaped thread
(`ReachableLoansMatch`).

### LEDG-R07

[LEDG-R07](requirements.md#ledg-r07), CPU time, is the `cpu` that
`State.charge` adds to the thread that ran, never to the owner of a borrowed
context (`ChargeToOwner`), and that `ChargeBounded` keeps within the time
since the epoch under the premises of time.

### LEDG-R08

[LEDG-R08](requirements.md#ledg-r08), time as an argument, holds by the
definitions, which are functions of their arguments, the times among them,
and read no counter; the premises of time are hypotheses of the statements
that need them. The tests show the same calls with the same times giving
the same result, and the result changing with the time alone.

### LEDG-R09

[LEDG-R09](requirements.md#ledg-r09), no change on failure, holds by the
type of every result; `FailuresAsListed` states that the errors are those of
the table and `WritesAsListed` that a success changes only its write set.
The tests refuse each error and show that a refused admission leaves the
holdings for the next one.

## Dependencies

- Lean core and the object table of the objects specification. `Basic.lean`
  imports `Krepi.Spec.Objects.Table`, and through it the objects modules
  `Basic`, `Capacities` and `Quota`; `Ledger.lean` imports `Basic.lean`,
  `State.lean` `Ledger.lean`, `Replenish.lean` and `Lending.lean`
  `State.lean`, `Charge.lean` and `Admission.lean` `Replenish.lean`,
  `Tokens.lean` `Charge.lean`, `Admission.lean` and `Lending.lean`, and
  `Composed.lean` and `Witnesses.lean` `Tokens.lean`. No module imports
  Mathlib, the Aeneas library, a generated module, the write sets, tokens
  or composed layer of the objects specification, or the specification of
  another component. A change of the object table of the objects
  specification changes the meaning of the references and the resolution
  of this one.
- The composed layer is aligned with the specifications of the components
  that compose these entries: the creation of a process with `spawn`, after
  an `account` when the current dispatch runs on the context of the thread
  of the creator, and the boot of the root with `bootRoot`, by the
  [creation specification](../../objects-capabilities/creation/specification.md);
  the reap of a process with `reap`, after an `account` when the current
  dispatch runs on the context of the owner's thread, and in its
  destruction the end of a delivered call with `finish` and the charge of
  the thread that is removed with `account`, by the
  [lifecycle specification](../../objects-capabilities/lifecycle/specification.md),
  whose statements are planned; the delivery of a call with `deliver`, its
  end, by reply, timeout, kill, revocation or peer closure, with `finish`,
  and the charge of a `requeue` with `account` by the
  [IPC specification](../../ipc-waits/ipc/specification.md); and the
  charges of the stops of the scheduler, its `preempt`, `yield_now` and
  `block`, with `account` by the
  [dispatch specification](../../runtime-sdk/dispatch/specification.md), on
  its model of the stops, since the scheduler has no specification. Each
  shows that the projection of each of its transactions, on the ledger, the
  records, the thread pool and the two relations as [Composed](#composed)
  defines it, is a finite sequence of transitions of the layer, none for a
  transaction that changes none of these items, from the projection of the
  state before the transaction to that of the state after its write-back.
  That the code composes the entries so is the proof of object lifetimes,
  waits and sequential composition, by release 0.2; until then,
  Conservation and the holdings by class of the kernel rest on that
  composition.
- The scheduler, which has no specification: the check of its admission
  that `spawn` makes, its `requeue` before an admission or a release by the
  owner of the context of the current dispatch, and the dispatches of one
  CPU that do not overlap, which the premises of time of `charge` state.
- The objects component for the thread slots and the write sets in which
  the composers stage the items of these entries, and the architecture crate
  for the time and the ledger of the executing CPU
  ([open obligations](contract.md#open-obligations)).
