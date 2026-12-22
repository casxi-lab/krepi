module

public import Krepi.SpecProperties.BudgetLedger.Invariants
public import Krepi.SpecTests.BudgetLedger.Builder

/-!
# Budget ledger: specification tests

The specification tests of the `budget-ledger` component: for each
requirement of `docs/domains/scheduling/budget-ledger/requirements.md`,
LEDG-R01 to LEDG-R09, one input that the specification must accept, with
the result that it must give, and one that it must reject, with the error
or the outcome that it must give. Each test is a proposition on concrete
ledgers and cases, and a theorem below `Krepi.Proofs.BudgetLedger.Stp`
proves it. Each instantiates the criterion of its requirement, the sentence
of the requirement that begins "The criterion:", and its docstring quotes
the words of that sentence that it instantiates.

The expected results are literals written from the requirements and the
contract: the outputs of the rows of the frozen vectors, named in the
docstrings, and the errors of `Errors`. None is computed by the
specification. A case runs its steps from R admitted on its ledger, as the
builder states; the threads of a case take the thread slots 1, 2 and on in
the order of their admissions, at generation 1, and a thread admitted
after a reap takes the freed slot at generation 2. A refused call gives an
error and no state, so the state before it is the state after it.

Some criteria have no rejection of their own, since what they rule out is
an outcome and not an input: the charges of LEDG-R03, the credit that
LEDG-R04 never banks, the CPU time of LEDG-R07 and the dependence on the
times of LEDG-R08. Their rejecting tests state that the outcome that the
rule rules out does not occur on a concrete input, and each would fail for
a specification that gave it.
-/

@[expose] public section

namespace Krepi.SpecTests.BudgetLedger

open Krepi.Spec.BudgetLedger
open Krepi.Spec.Objects (ObjectRef)

/-! ## Cases -/

/-- The ledger `period=P caps=c/i/b margin=M epoch=E`, or the default ledger
where `Ledger::new` refuses it. -/
def L (P c i b M E : Nat) : Ledger := (ledgerOf P c i b M E).toOption.getD default

/-- The reference of thread slot `i` at generation `g`, 1 unless given. -/
def th (i : Nat) (g : UInt64 := 1) : ObjectRef := ⟨2, UInt32.ofNat i, g⟩

/-- A step of a case. -/
abbrev CaseStep := Env → Except StepError Env

/-- The admission by the thread of slot `x` of a thread in class `k` with
`b` of that class alone, the ceiling `c`, at `now`. -/
def adm (x : Nat) (k : Class) (b : UInt64) (now : UInt64) (c : Class := k) : CaseStep :=
  fun e => e.admit (th x) "" k (PerClass.ofFn fun j => if j == k then b else 0) c now

/-- "The thread of slot `t` runs from `s` to `u`". -/
def run (t : Nat) (s u : UInt64) : CaseStep := fun e => e.run (th t) s u

/-- A loan from slot `a` to slot `b`. -/
def lend (a b : Nat) : CaseStep := fun e => e.entry (·.lend (th a) (th b))

/-- The withdrawal of slot `b`. -/
def withdraw (b : Nat) : CaseStep :=
  fun e => (e.state.withdraw (th b)).map (fun (_, s) => e.set s) |>.mapError .ledger

/-- The reap of `t` by its owner `x` at `now`. -/
def reap (x t : ObjectRef) (now : UInt64) : CaseStep := fun e => e.release x t now

/-- The replenishment of slot `t` at `now`. -/
def refill (t : Nat) (now : UInt64) : CaseStep :=
  fun e => e.entry (·.replenish (.thread (th t)) now)

/-- What `f` reads after the steps of a case on the ledger `l`, none when a
step fails. -/
def obs (l : Ledger) (steps : List CaseStep) (f : Env → α) : Option α :=
  ((do steps.foldlM (fun e s => s e) (← Env.start l)) : Except StepError Env).toOption.map f

/-- The record of slot `i` as brought up to date at `t`. -/
def Env.upTo (e : Env) (i t : Nat) : Record := e.state.ledger.upToDate (e.state.recordAt i) t

/-- The debt of the class ledger of `k` as brought up to date at `t`. -/
def Env.classDebt (e : Env) (k : Class) (t : Nat) : Nat :=
  e.state.ledger.classDebt k (e.classAt k t)

/-- The error of a step, none when it succeeds. -/
def errOf (r : Except StepError Env) : Option StepError :=
  match r with
  | .error x => some x
  | .ok _ => none

/-- The fixture `period=100 caps=20/50/20 margin=10 epoch=0`. -/
def F : Ledger := L 100 20 50 20 10 0

/-- The fixture of `budget/tests/loans.rs`: A in control with 20, which runs
from 0 to 2, and B and C in background with 10 each and the ceiling
control, in slots 1, 2 and 3. -/
def BLOCKED : List CaseStep :=
  [adm 0 .control 20 0, run 1 0 2, adm 0 .background 10 2 .control, adm 0 .background 10 2 .control]

/-! ## LEDG-R01: the ledger of a CPU -/

/-- **LEDG-R01, accepted.** Criterion: "the checks hold at their limits, and
replenishment of a ledger whose epoch is 37 happens at 137 for a control
and a background thread": periods of 1 and of $2^{62} - 1$ ticks and caps
and a margin that add up to the period are accepted; and on the ledger of
`scheduler-budget-8`, A in control, which ran from 40 to 60, and B in
background, which ran from 135 to 137, each have the credit 20 at 137, with
the end of the period 237.
Feature: `krepi.kernel.scheduling`. -/
def LedgerAccepted : Prop :=
  (ledgerOf 1 0 0 0 0 0).toOption.map (·.P) = some 1 ∧
    (ledgerOf 4611686018427387903 0 0 0 0 0).toOption.map (·.P) = some 4611686018427387903 ∧
    (ledgerOf 100 20 50 20 10 0).toOption.map (·.margin) = some 10 ∧
    obs (L 100 20 50 20 10 37)
        [adm 0 .control 20 37, run 1 40 60, adm 0 .background 20 60, run 2 135 137]
        (fun e => (e.state.available (th 1) 137, e.state.available (th 2) 137)) =
      some (.ok ⟨th 1, 20, 237, .control⟩, .ok ⟨th 2, 20, 237, .background⟩)

/-- **LEDG-R01, rejected.** Criterion: "the checks hold at their limits",
with the refusals of the requirement: the frequency 0, a period of 0 and of
$2^{62}$ ticks and caps and a margin one tick above the period are
`InvalidConfiguration`, and a period of $2^{65} - 2$ ticks is `Overflow`;
and the replenishment does not happen before 137: at 136 A has the credit
0.
Feature: `krepi.kernel.scheduling`. -/
def LedgerRejected : Prop :=
  Ledger.new ⟨100, 20, 50, 20, 10⟩ 0 0 = .error .invalidConfiguration ∧
    ledgerOf 0 0 0 0 0 0 = .error .invalidConfiguration ∧
    ledgerOf 4611686018427387904 0 0 0 0 0 = .error .invalidConfiguration ∧
    ledgerOf 100 20 50 20 11 0 = .error .invalidConfiguration ∧
    Ledger.new ⟨18446744073709551615, 0, 0, 0, 0⟩ 2000000 0 = .error .overflow ∧
    obs (L 100 20 50 20 10 37) [adm 0 .control 20 37, run 1 40 60]
        (fun e => e.state.available (th 1) 136) = some (.ok ⟨th 1, 0, 137, .control⟩)

/-! ## LEDG-R02: classes -/

/-- **LEDG-R02, accepted.** Criterion: "a control thread that has used the
control cap is not selectable while the interactive and background caps
stay unused, and a loan between threads of any two classes charges only the
class of the context": `scheduler-budget-4`, T in control after 20 ticks
has the credit 0 while the other classes have spent nothing; and for each of
the nine pairs of `scheduler-budget-loans-10`, a dispatch of 7 ticks of B
in Y on the context of A in X charges 7 to X alone.
Feature: `krepi.kernel.scheduling`. -/
def ClassesAccepted : Prop :=
  obs F [adm 0 .control 20 0, run 1 0 10, run 1 10 20]
      (fun e => (e.state.available (th 1) 20, (e.classAt .interactive 20).spent,
        (e.classAt .background 20).spent)) = some (.ok ⟨th 1, 0, 100, .control⟩, 0, 0) ∧
    (Class.all.all fun X => Class.all.all fun Y =>
      obs F [adm 0 X 10 0, run 1 0 0, adm 0 Y 5 0 .control, lend 1 2, run 2 0 7]
          (fun e => Class.all.map fun k => (e.classAt k 7).spent.toNat) ==
        some (Class.all.map fun k => if k == X then 7 else 0)) = true

/-- **LEDG-R02, rejected.** Criterion: "a control thread that has used the
control cap is not selectable while the interactive and background caps
stay unused": `scheduler-budget-scopes-lifecycle-1`, Q admitted in control
with 20 after P used the control cap has its own remaining credit 20 and
the dispatch credit 0, which no other class lends it.
Feature: `krepi.kernel.scheduling`. -/
def ClassesRejected : Prop :=
  obs F [adm 0 .control 20 0, run 1 0 20, reap (th 0) (th 1) 20, adm 0 .control 20 20]
      (fun e => ((e.upTo 1 20).remaining, e.state.available (th 1 2) 20)) =
    some (20, .ok ⟨th 1 2, 0, 100, .control⟩)

/-! ## LEDG-R03: charging and debt -/

/-- **LEDG-R03, accepted.** Criterion: "the charges equal those of an
independent tick model, among them an overrun of 7 ticks in one period, a
stop across two boundaries and a stop after $10^{12}$ periods":
`scheduler-budget-accounting-1`, the debt 7 of T and of the control class;
`scheduler-budget-accounting-2`, the debt 110 and the CPU time 170; and
`scheduler-budget-accounting-9`, the debt 79,999,999,999,980.
Feature: `krepi.kernel.scheduling`. -/
def ChargingAccepted : Prop :=
  obs F [adm 0 .control 20 0, run 1 0 27] (fun e => ((e.upTo 1 27).debt, e.classDebt .control 27)) =
      some (7, 7) ∧
    obs F [adm 0 .control 20 0, run 1 0 10, run 1 90 250]
        (fun e => ((e.upTo 1 250).debt, (e.upTo 1 250).cpu)) = some (110, 170) ∧
    obs F [adm 0 .control 20 0, run 1 0 100000000000000]
        (fun e => (e.upTo 1 100000000000000).debt) = some 79999999999980

/-- **LEDG-R03, rejected.** Criterion: "an overrun of 7 ticks in one period":
the debt is not forgiven at the boundary, so at 100 T's remaining credit is
not the whole budget 20.
Feature: `krepi.kernel.scheduling`. -/
def ChargingRejected : Prop :=
  obs F [adm 0 .control 20 0, run 1 0 27] (fun e => (e.upTo 1 100).remaining) ≠ some 20

/-! ## LEDG-R04: replenishment -/

/-- **LEDG-R04, accepted.** Criterion: "the vectors of replenishment hold,
among them a gap of $10^{10}$ periods and a debt of 25 that a wait across
one boundary leaves at 5": `scheduler-budget-waits-2`, the debt 25, 5 at
100 and the credit 20 and the CPU time 45 at 1000; and `scheduler-budget-6`, the credit 20 of T
and of the control class after $10^{10}$ boundaries.
Feature: `krepi.kernel.scheduling`. -/
def ReplenishmentAccepted : Prop :=
  obs F [adm 0 .control 20 0, run 1 0 45] (fun e => (e.upTo 1 45).debt) = some 25 ∧
    obs F [adm 0 .control 20 0, run 1 0 45, refill 1 100]
        (fun e => ((e.upTo 1 100).debt, (e.upTo 1 1000).remaining, (e.upTo 1 1000).cpu)) =
      some (5, 20, 45) ∧
    obs F [adm 0 .control 20 0, run 1 0 3, refill 1 1000000000000]
        (fun e => e.state.available (th 1) 1000000000000) =
      some (.ok ⟨th 1, 20, 1000000000100, .control⟩)

/-- **LEDG-R04, rejected.** Criterion: "a gap of $10^{10}$ periods" and "a
debt of 25 that a wait across one boundary leaves at 5": unused credit never
accumulates, so after $10^{10}$ idle boundaries T's remaining credit is not
above its budget 20; and the gap applies every boundary, not one, so the
debt 25 is not left at 5 after $10^{10}$ boundaries, as a rule that applied
one boundary however many have passed would leave it.
Feature: `krepi.kernel.scheduling`. -/
def ReplenishmentRejected : Prop :=
  obs F [adm 0 .control 20 0, run 1 0 3]
      (fun e => decide (20 < (e.upTo 1 1000000000000).remaining)) = some false ∧
    obs F [adm 0 .control 20 0, run 1 0 45] (fun e => (e.upTo 1 1000000000000).debt) ≠ some 5

/-! ## LEDG-R05: admission and release -/

/-- **LEDG-R05, accepted.** Criterion: "the vectors hold, among them a chain
of six processes each of which gives its whole holding to the next, and a
thread admitted after the reap of one that overran its budget, which the
class ledger throttles": `scheduler-budget-scopes-lifecycle-7`, after the
six reaps R holds 20/50/20 again and Conservation holds; and
`scheduler-budget-lifecycle-4`, B admitted after the reap of A has its own
remaining credit 20 and the dispatch credit 0 at 100, where the control
class has the debt 5.
Feature: `krepi.kernel.scheduling`. -/
def AdmissionAccepted : Prop :=
  obs F ([adm 0 .control 20 0, adm 1 .control 20 0, adm 2 .control 20 0, adm 3 .control 20 0,
        adm 4 .control 20 0, adm 5 .control 20 0, run 6 0 10] ++
        [(5, 6), (4, 5), (3, 4), (2, 3), (1, 2), (0, 1)].map fun (x, t) => reap (th x) (th t) 100)
      (fun e => ((e.state.recordAt 0).holdings, decide e.state.Conserved)) =
      some (⟨20, 50, 20⟩, true) ∧
    obs F [adm 0 .control 20 0, run 1 0 45, reap (th 0) (th 1) 45, adm 0 .control 20 45]
        (fun e => ((e.upTo 1 100).remaining, e.state.available (th 1 2) 100,
          e.classDebt .control 100)) =
      some (20, .ok ⟨th 1 2, 0, 200, .control⟩, 5)

/-- **LEDG-R05, rejected.** Criterion: "the host test of the carving by
class holds": an amount one tick above the creator's holding of its class
is `AdmissionRejected`, and a budget of 0 and an amount above 0 of a class
above the thread's, also beyond the creator's holding, are
`InvalidConfiguration`.
Feature: `krepi.kernel.scheduling`. -/
def AdmissionRejected : Prop :=
  obs F [] (fun e => (errOf (e.admit (th 0) "" .control ⟨21, 0, 0⟩ .control 0),
      errOf (e.admit (th 0) "" .interactive ⟨0, 0, 5⟩ .interactive 0),
      errOf (e.admit (th 0) "" .background ⟨21, 0, 5⟩ .background 0))) =
    some (some (.ledger .admissionRejected), some (.ledger .invalidConfiguration),
      some (.ledger .invalidConfiguration))

/-! ## LEDG-R06: budget lending -/

/-- The case of `scheduler-budget-loans-9` up to the eighth loan: T0 in
control with 100 in slot 1, and T1 to T9 in background with 10 and the
ceiling control in slots 2 to 10; T$n$ runs from $n$ to $n + 1$ and lends to
T$(n+1)$ for $n$ from 0 to 7. -/
def CHAIN : List CaseStep :=
  adm 0 .control 100 0 :: (List.range 9).map (fun _ => adm 0 .background 10 0 .control) ++
    (List.range 8).flatMap fun n =>
      [run (n + 1) (UInt64.ofNat n) (UInt64.ofNat (n + 1)), lend (n + 1) (n + 2)]

/-- **LEDG-R06, accepted.** Criterion: "the vectors of loans hold, among them
a chain of eight loans whose withdrawal leaves no record with a source":
`scheduler-budget-loans-9`, T8 has the source T0 at depth 8 and the
effective class control, the eight dispatches are charged to T0 alone, and
after the withdrawals of T1 to T8 no record has a source.
Feature: `krepi.kernel.scheduling`. -/
def LendingAccepted : Prop :=
  obs (L 1000 100 600 200 100 0) CHAIN
      (fun e => ((e.state.recordAt 9).source, (e.state.recordAt 9).effective, (e.upTo 1 8).spent,
        (e.upTo 2 8).spent)) = some (some ⟨th 1, 8⟩, .control, 8, 0) ∧
    obs (L 1000 100 600 200 100 0) (CHAIN ++ (List.range' 2 8).map withdraw)
        (fun e => e.state.records.all (·.source.isNone)) = some true

/-- **LEDG-R06, rejected.** Criterion: "A second loan to a borrower is
refused with `OutstandingLoan`, and a ninth level of depth with
`LoanDepth`": `scheduler-budget-loans-11`, a loan from D to B, which
borrows A's context, and `scheduler-budget-loans-9`, the loan from T8 to
T9.
Feature: `krepi.kernel.scheduling`. -/
def LendingRejected : Prop :=
  obs F (BLOCKED ++ [lend 1 2, adm 0 .interactive 50 2]) (fun e => errOf (lend 4 2 e)) =
      some (some (.ledger .outstandingLoan)) ∧
    obs (L 1000 100 600 200 100 0) (CHAIN ++ [run 9 8 9]) (fun e => errOf (lend 9 10 e)) =
      some (some (.ledger .loanDepth))

/-! ## LEDG-R07: CPU time -/

/-- **LEDG-R07, accepted.** Criterion: "a service that runs 7 ticks on its
caller's context, whose CPU time grows by 7 while its caller's grows by
nothing": `scheduler-budget-loans-1`, B runs from 2 to 9 on A's context and
has the CPU time 7, and A keeps its 2.
Feature: `krepi.kernel.scheduling`. -/
def CpuTimeAccepted : Prop :=
  obs F (BLOCKED ++ [lend 1 2, run 2 2 9])
      (fun e => (e.state.cpuTime (th 2), e.state.cpuTime (th 1))) =
    some (.ok 7, .ok 2)

/-- **LEDG-R07, rejected.** Criterion: "whose CPU time grows by 7 while its
caller's grows by nothing": the caller's CPU time is not 9.
Feature: `krepi.kernel.scheduling`. -/
def CpuTimeRejected : Prop :=
  obs F (BLOCKED ++ [lend 1 2, run 2 2 9]) (fun e => e.state.cpuTime (th 1)) ≠ some (.ok 9)

/-! ## LEDG-R08: time as an argument -/

/-- **LEDG-R08, accepted.** Criterion: "the same calls with the same times
give the same results": two dispatches of 10 ticks at different times of
one period give T the same record at 50, with the remaining credit 10.
Feature: `krepi.kernel.scheduling`. -/
def TimeAccepted : Prop :=
  obs F [adm 0 .control 20 0, run 1 10 20] (fun e => ((e.upTo 1 50).remaining, e.upTo 1 50)) =
      obs F [adm 0 .control 20 0, run 1 30 40] (fun e => ((e.upTo 1 50).remaining, e.upTo 1 50)) ∧
    obs F [adm 0 .control 20 0, run 1 10 20] (fun e => (e.upTo 1 50).remaining) = some 10

/-- **LEDG-R08, rejected.** Criterion: "the results do not depend on the
speed of the host": the result depends on the time that the call passes and
on nothing else, so the credit of T after 20 ticks at 99 and at 100 differ.
Feature: `krepi.kernel.scheduling`. -/
def TimeRejected : Prop :=
  obs F [adm 0 .control 20 0, run 1 0 20] (fun e => e.state.available (th 1) 99) ≠
    obs F [adm 0 .control 20 0, run 1 0 20] (fun e => e.state.available (th 1) 100)

/-! ## LEDG-R09: no change on failure -/

/-- **LEDG-R09, accepted.** Criterion: "for each error of the contract, a
call that gives it leaves every field compared before and after unchanged,
and the frozen vectors of refused loans hold": each of the seven errors is
the result of one call, with no state, so the state of the case is the one
before it; and `scheduler-budget-loans-8`, a loan from A to A and from B to
the owner A of its context are `OutstandingLoan`.
Feature: `krepi.kernel.scheduling`. -/
def NoChangeAccepted : Prop :=
  obs F BLOCKED (fun e => [errOf (e.admit (th 0) "" .control ⟨0, 0, 0⟩ .control 2),
      errOf (e.entry (·.lend ⟨1, 0, 1⟩ (th 2))), errOf (run 15 2 3 e), errOf (lend 1 1 e),
      errOf ((adm 0 .control 1 2) e)]) =
      some [some (.ledger .invalidConfiguration), some (.ledger .wrongPool),
        some (.ledger .staleReference), some (.ledger .outstandingLoan),
        some (.ledger .admissionRejected)] ∧
    Ledger.new ⟨18446744073709551615, 0, 0, 0, 0⟩ 2000000 0 = .error .overflow ∧
    obs (L 1000 100 600 200 100 0) (CHAIN ++ [run 9 8 9]) (fun e => errOf (lend 9 10 e)) =
      some (some (.ledger .loanDepth)) ∧
    obs F (BLOCKED ++ [lend 1 2, run 2 2 3]) (fun e => errOf (lend 2 1 e)) =
      some (some (.ledger .outstandingLoan))

/-- **LEDG-R09, rejected.** Criterion: "a refused admission, release or loan
writes nothing, and no refusal is counted": after an admission that R's
holding of control refuses, R still admits a thread with the whole 20.
Feature: `krepi.kernel.scheduling`. -/
def NoChangeRejected : Prop :=
  obs F [] (fun e => (errOf ((adm 0 .control 21 0) e), errOf ((adm 0 .control 20 0) e))) =
    some (some (.ledger .admissionRejected), none)

end Krepi.SpecTests.BudgetLedger
