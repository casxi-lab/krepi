module

public import Krepi.Spec.BudgetLedger.Tokens

/-!
# Budget ledger: witnesses

Theorems that witness that the specification of the `budget-ledger`
component is not vacuous: for each of the nine functions of the entry table
of its contract (`docs/domains/scheduling/budget-ledger/contract.md`,
`Entry points`), with the two forms of `admit`, the admission of the root
and of a thread, counted apart, one input on which it succeeds, with the
value that it gives, and for each error that the contract gives a function,
one input on which it fails with that error. Every expected value is a
literal worked out from the contract, never computed by the specification;
the object table of a resulting state is the table of the input, which no
entry of this component writes.

Each witness is proved here by `decide +kernel`, with a local instance that
decides the equality of `Except` values. Where an error has several rules,
or a function takes several references, its witness is a conjunction with one
input for each rule or reference; the inputs at the limits of the rules are
among them: the frequency 0, the periods of 0 and of $2^{62}$ ticks, caps and
a margin one tick above the period, a parameter whose ticks are $2^{65} - 2$,
a budget of 0, an amount above 0 of a class above the thread's that also
exceeds the creator's holding, an amount one tick above that holding, and a
loan at the depth 9.

For each pair of consecutive checks of an entry whose errors differ, one more
witness gives an input that breaks both and states the error of the earlier
(`Errors`, Order). Checks 1 and 2 of `Ledger::new` cannot fail together, since
the frequency 0 converts every parameter to 0 ticks: their witness gives the
frequency 0 with a period of $2^{64} - 1$ microseconds, whose ticks overflow
at every frequency above 1,000,000 Hz, 2,000,000 Hz among them. The two
variants of the specification that reject every input or accept every input
are refuted by `notAlwaysRejecting` and `notAlwaysSucceeding`. The
transitions of the composed layer and the transactions under tokens have
their own witnesses in `Composed` and `Tokens`.

The inputs: the ledger `period=100 caps=20/50/20 margin=10 epoch=0` that
`Ledger::new` builds from the parameters in microseconds at 1,000,000 Hz;
a table of four thread slots, each allocated at generation 1, with the
thread pool numbered 2; and the records of the root R in slot 0, of A in
slot 1, which R admitted in interactive with 0/30/10 and the ceiling
control, and of B in slot 2, which A admitted in background with 0/0/5 and
the ceiling interactive, with slot 3 holding the cleared record of a thread
that is not yet admitted.
-/

@[expose] public section

namespace Krepi.Spec.BudgetLedger.Witnesses

open Krepi.Spec.BudgetLedger
open Krepi.Spec.Objects (ObjectRef ObjectTable)

/-- Equality of two `Except` values, decided by their constructors and
payloads; Lean core has no such instance. -/
local instance instDecidableEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α)
  | .ok a, .ok b => if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.ok.inj e)
  | .error a, .error b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.error.inj e)
  | .ok _, .error _ => isFalse nofun
  | .error _, .ok _ => isFalse nofun

/-! ## Inputs -/

/-- The capacity record of the witnesses: one process, four threads, one
object of every other kind and no reserve. -/
def RECORD : Objects.Record := ⟨1, 4, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0⟩

/-- `ObjectTable::new` of `RECORD` at the first pool number 1, with its four
thread slots allocated at generation 1 for the kernel domain, as `occupy`
leaves them. -/
def TABLE : ObjectTable :=
  match ObjectTable.new ⟨RECORD, 1, 1⟩ 1 ⟨1, 4, 1, 1, 1⟩ with
  | .ok t =>
    ([0, 1, 2, 3].foldl (fun t i => t.setSlot .thread i ⟨.allocated .kernel, 1, .zero⟩) t).setCounts
      .thread ⟨0, 4, 0⟩
  | .error _ => default

/-- The parameters of the fixture in microseconds. -/
def PARAMS : Parameters := ⟨100, 20, 50, 20, 10⟩

/-- The ledger of the fixture before the admission of the root. -/
def LEDGER0 : Ledger := ⟨0, 100, ⟨20, 50, 20⟩, 10, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨20, 50, 20⟩, false⟩

/-- The ledger of the fixture after the admission of the root. -/
def LEDGER : Ledger := ⟨0, 100, ⟨20, 50, 20⟩, 10, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨0, 0, 0⟩, true⟩

/-- R, the root's thread, in thread slot 0. -/
def R : ObjectRef := ⟨2, 0, 1⟩

/-- A, in thread slot 1. -/
def A : ObjectRef := ⟨2, 1, 1⟩

/-- B, in thread slot 2. -/
def B : ObjectRef := ⟨2, 2, 1⟩

/-- C, in thread slot 3, the thread to admit. -/
def C : ObjectRef := ⟨2, 3, 1⟩

/-- A reference of the process pool. -/
def OTHER : ObjectRef := ⟨1, 0, 1⟩

/-- A stale reference of thread slot 1. -/
def STALE : ObjectRef := ⟨2, 1, 2⟩

/-- The record of R after the admission of A. -/
def REC_R : Record := ⟨.control, .control, ⟨20, 20, 10⟩, 0, 0, 0, none, .control, 0⟩

/-- The record of A after the admission of B. -/
def REC_A : Record := ⟨.interactive, .control, ⟨0, 30, 5⟩, 0, 0, 0, none, .interactive, 0⟩

/-- The record of B. -/
def REC_B : Record := ⟨.background, .interactive, ⟨0, 0, 5⟩, 0, 0, 0, none, .background, 0⟩

/-- B on the context of A, at depth 1 and the effective class interactive. -/
def LENT_B : Record := { REC_B with source := some ⟨A, 1⟩, effective := .interactive }

/-- The state before the admission of the root. -/
def S0 : State := ⟨LEDGER0, List.replicate 4 Record.cleared, TABLE⟩

/-- The state after the admissions of A and B. -/
def S : State := ⟨LEDGER, [REC_R, REC_A, REC_B, Record.cleared], TABLE⟩

/-- `S` with a loan of A to B. -/
def S_LENT : State := ⟨LEDGER, [REC_R, REC_A, LENT_B, Record.cleared], TABLE⟩

/-- `S` with A on the context of R at depth 8, the deepest loan. -/
def S_DEEP : State :=
  ⟨LEDGER, [REC_R, { REC_A with source := some ⟨R, 8⟩, effective := .control }, REC_B, .cleared],
    TABLE⟩

/-- `S` after 40 ticks of A from 0 to 40: A has the debt 10 and the
interactive class 40 spent. -/
def S_SPENT : State :=
  ⟨{ LEDGER with classes := ⟨⟨0, 0⟩, ⟨40, 0⟩, ⟨0, 0⟩⟩ },
    [REC_R, { REC_A with spent := 40, cpu := 40 }, REC_B, Record.cleared], TABLE⟩

/-! ## Successes -/

/-- `Ledger::new` of the fixture; and at 3 Hz, where the caps round down and
the margin up: a period of 3 ticks, the caps 1, 0 and 0 and the margin 1,
from the epoch 5. -/
theorem newOk :
    Ledger.new PARAMS 1000000 0 = .ok LEDGER0 ∧
      Ledger.new ⟨1000000, 333334, 333333, 0, 1⟩ 3 5 =
        .ok ⟨5, 3, ⟨1, 0, 0⟩, 1, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨1, 0, 0⟩, false⟩ := by
  decide +kernel

/-- `admit(kernel, R, 0)`: R holds every unallocated holding, 20/50/20, in
control with the ceiling control; the unallocated holdings are 0 and the
root flag is set. -/
theorem admitRootOk :
    S0.admitRoot R 0 =
      .ok ⟨LEDGER, [⟨.control, .control, ⟨20, 50, 20⟩, 0, 0, 0, none, .control, 0⟩, .cleared,
        .cleared, .cleared], TABLE⟩ := by
  decide +kernel

/-- `admit` by A of C in background with 0/0/5, which leaves A's budget of
interactive; and in interactive with 0/10/0, which lowers it to 20. -/
theorem admitOk :
    S.admit A C .background ⟨0, 0, 5⟩ .background 0 =
        .ok ⟨LEDGER, [REC_R, { REC_A with holdings := ⟨0, 30, 0⟩ }, REC_B,
          ⟨.background, .background, ⟨0, 0, 5⟩, 0, 0, 0, none, .background, 0⟩], TABLE⟩ ∧
      S.admit A C .interactive ⟨0, 10, 0⟩ .interactive 0 =
        .ok ⟨LEDGER, [REC_R, { REC_A with holdings := ⟨0, 20, 5⟩ }, REC_B,
          ⟨.interactive, .interactive, ⟨0, 10, 0⟩, 0, 0, 0, none, .interactive, 0⟩], TABLE⟩ := by
  decide +kernel

/-- `release(A, B, 0)`: A's holdings 0/30/10 again and B's record cleared. -/
theorem releaseOk :
    S.release A B 0 =
      .ok ⟨LEDGER, [REC_R, { REC_A with holdings := ⟨0, 30, 10⟩ }, .cleared, .cleared], TABLE⟩ := by
  decide +kernel

/-- `charge(B, A, 10, 15)` of B on A's context: A and the interactive class
spend 5, and B's CPU time is 5; and `charge(A, A, 90, 210)` across two
boundaries: A's spent 80 at the stamp 2, the interactive class's 60, and
A's CPU time 120. -/
theorem chargeOk :
    S_LENT.charge B A 10 15 =
        .ok ⟨{ LEDGER with classes := ⟨⟨0, 0⟩, ⟨5, 0⟩, ⟨0, 0⟩⟩ },
          [REC_R, { REC_A with spent := 5 }, { LENT_B with cpu := 5 }, .cleared], TABLE⟩ ∧
      S.charge A A 90 210 =
        .ok ⟨{ LEDGER with classes := ⟨⟨0, 0⟩, ⟨60, 2⟩, ⟨0, 0⟩⟩ },
          [REC_R, { REC_A with spent := 80, stamp := 2, cpu := 120 }, REC_B, .cleared], TABLE⟩ := by
  decide +kernel

/-- `replenish` at 100 of A, with the debt 10: its spent 10 at the stamp 1,
and the interactive class 0; and of the interactive class alone. -/
theorem replenishOk :
    S_SPENT.replenish (.thread A) 100 =
        .ok ⟨{ LEDGER with classes := ⟨⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩ },
          [REC_R, { REC_A with spent := 10, stamp := 1, cpu := 40 }, REC_B, .cleared], TABLE⟩ ∧
      S_SPENT.replenish (.cls .interactive) 100 =
        .ok ⟨{ LEDGER with classes := ⟨⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩ },
          [REC_R, { REC_A with spent := 40, cpu := 40 }, REC_B, .cleared], TABLE⟩ := by
  decide +kernel

/-- `lend(A, B)`: B's source A at depth 1 and its effective class
interactive, the lower of A's interactive and its ceiling interactive. -/
theorem lendOk : S.lend A B = .ok S_LENT := by
  decide +kernel

/-- `withdraw(B)` of B on A's context gives `withdrawn` and B's own context;
of B without a source, `none`. -/
theorem withdrawOk : S_LENT.withdraw B = .ok (.withdrawn, S) ∧ S.withdraw B = .ok (.none, S) := by
  decide +kernel

/-- `available(B, 10)` of B on A's context: the owner A, the credit 30 of A,
the end 100 and the effective class interactive; and `available(A, 50)` of
A with debt: the credit 0. -/
theorem availableOk :
    S_LENT.available B 10 = .ok ⟨A, 30, 100, .interactive⟩ ∧
      S_SPENT.available A 50 = .ok ⟨A, 0, 100, .interactive⟩ := by
  decide +kernel

/-- `cpu_time(A)` after 40 ticks of A: 40. -/
theorem cpuTimeOk : S_SPENT.cpuTime A = .ok 40 := by
  decide +kernel

/-! ## Errors -/

/-- `Ledger::new` refuses with `InvalidConfiguration`: the frequency 0; a
period of 0 ticks; a period of $2^{62}$ ticks; and caps and a margin one tick
above the period. -/
theorem newInvalidConfiguration :
    Ledger.new PARAMS 0 0 = .error .invalidConfiguration ∧
      Ledger.new ⟨0, 0, 0, 0, 0⟩ 1000000 0 = .error .invalidConfiguration ∧
      Ledger.new ⟨4611686018427387904, 0, 0, 0, 0⟩ 1000000 0 = .error .invalidConfiguration ∧
      Ledger.new ⟨100, 20, 50, 20, 11⟩ 1000000 0 = .error .invalidConfiguration := by
  decide +kernel

/-- `Ledger::new` refuses with `Overflow` a period and a margin of
$2^{64} - 1$ microseconds at 2,000,000 Hz, $2^{65} - 2$ ticks. -/
theorem newOverflow :
    Ledger.new ⟨18446744073709551615, 0, 0, 0, 0⟩ 2000000 0 = .error .overflow ∧
      Ledger.new ⟨100, 0, 0, 0, 18446744073709551615⟩ 2000000 0 = .error .overflow := by
  decide +kernel

/-- The admission of the root refuses with `WrongPool` a reference of the
process pool. -/
theorem admitRootWrongPool : S0.admitRoot OTHER 0 = .error .wrongPool := by
  decide +kernel

/-- The admission of the root refuses with `StaleReference` a reference of
slot 0 at generation 2. -/
theorem admitRootStaleReference : S0.admitRoot ⟨2, 0, 2⟩ 0 = .error .staleReference := by
  decide +kernel

/-- The admission of the root refuses with `AdmissionRejected` once the root
flag is set, also when every cap is 0. -/
theorem admitRootAdmissionRejected :
    S.admitRoot R 0 = .error .admissionRejected ∧
      { S with ledger := { LEDGER with caps := ⟨0, 0, 0⟩ } }.admitRoot R 0 =
        .error .admissionRejected := by
  decide +kernel

/-- `admit` refuses with `InvalidConfiguration` a budget of 0, and an amount
above 0 of interactive for a background thread, which also exceeds A's 30. -/
theorem admitInvalidConfiguration :
    S.admit A C .background ⟨0, 0, 0⟩ .background 0 = .error .invalidConfiguration ∧
      S.admit A C .background ⟨0, 31, 5⟩ .background 0 = .error .invalidConfiguration := by
  decide +kernel

/-- `admit` refuses with `WrongPool` a creator and a child of the process
pool. -/
theorem admitWrongPool :
    S.admit OTHER C .background ⟨0, 0, 5⟩ .background 0 = .error .wrongPool ∧
      S.admit A OTHER .background ⟨0, 0, 5⟩ .background 0 = .error .wrongPool := by
  decide +kernel

/-- `admit` refuses with `StaleReference` a stale creator and a stale child. -/
theorem admitStaleReference :
    S.admit STALE C .background ⟨0, 0, 5⟩ .background 0 = .error .staleReference ∧
      S.admit A ⟨2, 3, 2⟩ .background ⟨0, 0, 5⟩ .background 0 = .error .staleReference := by
  decide +kernel

/-- `admit` refuses with `AdmissionRejected` an amount one tick above A's
holding of the same class: 31 of interactive and 6 of background. -/
theorem admitAdmissionRejected :
    S.admit A C .interactive ⟨0, 31, 0⟩ .interactive 0 = .error .admissionRejected ∧
      S.admit A C .background ⟨0, 0, 6⟩ .background 0 = .error .admissionRejected := by
  decide +kernel

/-- `release` refuses with `WrongPool` an owner and a child of the process
pool. -/
theorem releaseWrongPool :
    S.release OTHER B 0 = .error .wrongPool ∧ S.release A OTHER 0 = .error .wrongPool := by
  decide +kernel

/-- `release` refuses with `StaleReference` a stale owner and a stale child. -/
theorem releaseStaleReference :
    S.release STALE B 0 = .error .staleReference ∧
      S.release A ⟨2, 2, 2⟩ 0 = .error .staleReference := by
  decide +kernel

/-- `release` refuses with `OutstandingLoan` a child that has a source. -/
theorem releaseOutstandingLoan : S_LENT.release A B 0 = .error .outstandingLoan := by
  decide +kernel

/-- `charge` refuses with `WrongPool` a thread and an owner of the process
pool. -/
theorem chargeWrongPool :
    S.charge OTHER A 0 5 = .error .wrongPool ∧ S.charge A OTHER 0 5 = .error .wrongPool := by
  decide +kernel

/-- `charge` refuses with `StaleReference` a stale thread and a stale owner. -/
theorem chargeStaleReference :
    S.charge STALE A 0 5 = .error .staleReference ∧
      S.charge A STALE 0 5 = .error .staleReference := by
  decide +kernel

/-- `replenish` refuses with `WrongPool` a thread of the process pool. -/
theorem replenishWrongPool : S.replenish (.thread OTHER) 100 = .error .wrongPool := by
  decide +kernel

/-- `replenish` refuses with `StaleReference` a stale thread. -/
theorem replenishStaleReference : S.replenish (.thread STALE) 100 = .error .staleReference := by
  decide +kernel

/-- `lend` refuses with `WrongPool` a lender, a borrower and the owner of the
lender's source of the process pool. -/
theorem lendWrongPool :
    S.lend OTHER B = .error .wrongPool ∧ S.lend A OTHER = .error .wrongPool ∧
      ({ S with records := [REC_R, REC_A, { LENT_B with source := some ⟨OTHER, 1⟩ }, .cleared] }
        ).lend B C = .error .wrongPool := by
  decide +kernel

/-- `lend` refuses with `StaleReference` a stale lender, a stale borrower and
a stale owner of the lender's source. -/
theorem lendStaleReference :
    S.lend STALE B = .error .staleReference ∧ S.lend A ⟨2, 2, 2⟩ = .error .staleReference ∧
      ({ S with records := [REC_R, REC_A, { LENT_B with source := some ⟨STALE, 1⟩ }, .cleared] }
        ).lend B C = .error .staleReference := by
  decide +kernel

/-- `lend` refuses with `OutstandingLoan` a borrower that has a source, a
borrower that is the lender, and a borrower that is the owner of the
lender's context. -/
theorem lendOutstandingLoan :
    S_LENT.lend A B = .error .outstandingLoan ∧ S.lend A A = .error .outstandingLoan ∧
      S_LENT.lend B A = .error .outstandingLoan := by
  decide +kernel

/-- `lend` refuses with `LoanDepth` a loan from A at depth 8, which would be
at depth 9. -/
theorem lendLoanDepth : S_DEEP.lend A B = .error .loanDepth := by
  decide +kernel

/-- `withdraw` refuses with `WrongPool` a reference of the process pool, the
error of the resolution of its reference. -/
theorem withdrawWrongPool : S.withdraw OTHER = .error .wrongPool := by
  decide +kernel

/-- `withdraw` refuses with `StaleReference` a stale reference. -/
theorem withdrawStaleReference : S.withdraw STALE = .error .staleReference := by
  decide +kernel

/-- `available` refuses with `WrongPool` a reference of the process pool. -/
theorem availableWrongPool : S.available OTHER 0 = .error .wrongPool := by
  decide +kernel

/-- `available` refuses with `StaleReference` a stale reference. -/
theorem availableStaleReference : S.available STALE 0 = .error .staleReference := by
  decide +kernel

/-- `cpu_time` refuses with `WrongPool` a reference of the process pool. -/
theorem cpuTimeWrongPool : S.cpuTime OTHER = .error .wrongPool := by
  decide +kernel

/-- `cpu_time` refuses with `StaleReference` a stale reference. -/
theorem cpuTimeStaleReference : S.cpuTime STALE = .error .staleReference := by
  decide +kernel

/-! ## The order of errors -/

/-- `Ledger::new`, checks 1 and 2: the frequency 0 with a period of
$2^{64} - 1$ microseconds, which overflows at 2,000,000 Hz, is
`InvalidConfiguration`. -/
theorem newFrequencyBeforeOverflow :
    Ledger.new ⟨18446744073709551615, 0, 0, 0, 0⟩ 0 0 = .error .invalidConfiguration := by
  decide +kernel

/-- `Ledger::new`, checks 2 and 3: a period of $2^{65} - 2$ ticks, which also
reaches $2^{62}$, is `Overflow`. -/
theorem newOverflowBeforePeriod :
    Ledger.new ⟨18446744073709551615, 0, 0, 0, 0⟩ 2000000 0 = .error .overflow := by
  decide +kernel

/-- The admission of the root resolves before it reads the root flag: a
stale reference once the flag is set is `StaleReference`. -/
theorem admitRootResolutionBeforeFlag : S.admitRoot ⟨2, 0, 2⟩ 0 = .error .staleReference := by
  decide +kernel

/-- `admit`, checks 1 and 2: a budget of 0 with a stale creator is
`InvalidConfiguration`. -/
theorem admitFormBeforeResolution :
    S.admit STALE C .background ⟨0, 0, 0⟩ .background 0 = .error .invalidConfiguration := by
  decide +kernel

/-- `admit`, check 2, the creator before the child, and checks 2 and 3: a
creator of the process pool with a stale child is `WrongPool`, and a stale
child with an amount above A's holding is `StaleReference`. -/
theorem admitResolutionBeforeHolding :
    S.admit OTHER ⟨2, 3, 2⟩ .background ⟨0, 0, 5⟩ .background 0 = .error .wrongPool ∧
      S.admit A ⟨2, 3, 2⟩ .interactive ⟨0, 31, 0⟩ .interactive 0 = .error .staleReference := by
  decide +kernel

/-- `release` resolves the owner, then the child, before it reads the source:
an owner of the process pool with a stale child is `WrongPool`, and a stale
owner of a child with a source is `StaleReference`. -/
theorem releaseResolutionBeforeLoan :
    S_LENT.release OTHER ⟨2, 2, 2⟩ 0 = .error .wrongPool ∧
      S_LENT.release STALE B 0 = .error .staleReference := by
  decide +kernel

/-- `lend` resolves before its check of the borrower: a stale reference of
B, which has a source, and a stale reference of the lender's own slot are
`StaleReference`. -/
theorem lendResolutionBeforeLoan :
    S_LENT.lend A ⟨2, 2, 2⟩ = .error .staleReference ∧ S.lend A STALE = .error .staleReference := by
  decide +kernel

/-- `lend` checks the borrower before the depth: a loan from A at depth 8 to
R, the owner of A's context, is `OutstandingLoan`. -/
theorem lendLoanBeforeDepth : S_DEEP.lend A R = .error .outstandingLoan := by
  decide +kernel

/-! ## The two variants -/

/-- **The variant that rejects every input is refuted.** Each function
succeeds on an input, by the success witnesses above. -/
theorem notAlwaysRejecting :
    (∃ p f n l, Ledger.new p f n = .ok l) ∧
    (∃ s : State, ∃ r n s', s.admitRoot r n = .ok s') ∧
    (∃ s : State, ∃ c d k a e n s', s.admit c d k a e n = .ok s') ∧
    (∃ s : State, ∃ o d n s', s.release o d n = .ok s') ∧
    (∃ s : State, ∃ t o a b s', s.charge t o a b = .ok s') ∧
    (∃ s : State, ∃ t n s', s.replenish t n = .ok s') ∧
    (∃ s : State, ∃ a b s', s.lend a b = .ok s') ∧
    (∃ s : State, ∃ b y, s.withdraw b = .ok y) ∧
    (∃ s : State, ∃ t n y, s.available t n = .ok y) ∧
    (∃ s : State, ∃ t y, s.cpuTime t = .ok y) :=
  ⟨⟨_, _, _, _, newOk.1⟩, ⟨_, _, _, _, admitRootOk⟩, ⟨_, _, _, _, _, _, _, _, admitOk.1⟩,
    ⟨_, _, _, _, _, releaseOk⟩, ⟨_, _, _, _, _, _, chargeOk.1⟩, ⟨_, _, _, _, replenishOk.1⟩,
    ⟨_, _, _, _, lendOk⟩, ⟨_, _, _, withdrawOk.1⟩, ⟨_, _, _, _, availableOk.1⟩,
    ⟨_, _, _, cpuTimeOk⟩⟩

/-- **The variant that accepts every input is refuted.** Each function fails
on an input, by the rejection witnesses above. -/
theorem notAlwaysSucceeding :
    (∃ p f n e, Ledger.new p f n = .error e) ∧
    (∃ s : State, ∃ r n e, s.admitRoot r n = .error e) ∧
    (∃ s : State, ∃ c d k a x n e, s.admit c d k a x n = .error e) ∧
    (∃ s : State, ∃ o d n e, s.release o d n = .error e) ∧
    (∃ s : State, ∃ t o a b e, s.charge t o a b = .error e) ∧
    (∃ s : State, ∃ t n e, s.replenish t n = .error e) ∧
    (∃ s : State, ∃ a b e, s.lend a b = .error e) ∧
    (∃ s : State, ∃ b e, s.withdraw b = .error e) ∧
    (∃ s : State, ∃ t n e, s.available t n = .error e) ∧
    (∃ s : State, ∃ t e, s.cpuTime t = .error e) :=
  ⟨⟨_, _, _, _, newInvalidConfiguration.1⟩, ⟨_, _, _, _, admitRootWrongPool⟩,
    ⟨_, _, _, _, _, _, _, _, admitInvalidConfiguration.1⟩, ⟨_, _, _, _, _, releaseOutstandingLoan⟩,
    ⟨_, _, _, _, _, _, chargeWrongPool.1⟩, ⟨_, _, _, _, replenishWrongPool⟩,
    ⟨_, _, _, _, lendLoanDepth⟩, ⟨_, _, _, withdrawWrongPool⟩, ⟨_, _, _, _, availableWrongPool⟩,
    ⟨_, _, _, cpuTimeWrongPool⟩⟩

end Krepi.Spec.BudgetLedger.Witnesses
