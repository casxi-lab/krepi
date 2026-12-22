module

public import Krepi.SpecProperties.BudgetLedger.Invariants

/-!
# Budget ledger: properties

The cross-cutting properties of the `budget-ledger` component, each a
proposition that a theorem below `Krepi.Proofs.BudgetLedger` proves, drawn
from its requirements (`docs/domains/scheduling/budget-ledger/requirements.md`)
and the sentences of its contract that they restate:

1. `ClosedFormIsTickModel`: the closed form of a charge equals a model that
   charges one tick at a time and applies the rule of one boundary at each
   boundary, for every interval, `spent` and budget or cap of at most the
   period (LEDG-R03).
2. `UpToDateComposes`: bringing a record or a class ledger up to date at one
   time and then at a later one equals bringing it up to date at the later
   one, so a wait or a sleep across boundaries neither adds nor removes
   credit (LEDG-R04).
3. `FailuresAsListed`: each entry fails only with the errors of its row of
   the error table, and the replenishment of a class never fails (LEDG-R09).
4. `WritesAsListed`: each write entry changes only the items of its write
   set in `Check and execute` (LEDG-R09).
5. `LoanMovesNoCredit`: a loan and a withdrawal change only the source and
   the effective class of the borrower (LEDG-R06).
6. `ChargeToOwner`: a charge of a borrower's interval changes the `spent` of
   the owner of the context and of the owner's class, and only the `cpu` of
   the borrower (LEDG-R02, LEDG-R06, LEDG-R07).
7. `DispatchCreditBounded`: the dispatch credit is that of the context, the
   thread's own record without a source and its owner's with one, never
   above the remaining credit of that record and of its class, 0 for a
   budget of 0 or a debt, and the end of the current period is after the
   time (LEDG-R02, LEDG-R04, LEDG-R06).
8. `ExecutingHoldsEveryToken`: with one CPU, every transaction under the
   tokens of the executing CPU is the entry itself (`State fields`).

A failed entry returns its error and no state, so it changes no record,
class ledger or holding by the type of its result, and the read entries,
`available` and `cpu_time`, return values and no state; property 3 states
what the type does not, that the errors are those of the table. That the
code of a failing entry writes nothing back is the part of the refinement
theorems of the target `budget-ledger` that a failure returns nothing else
and writes nothing. The definitions that the properties need extend the
namespace of the specification.
-/

@[expose] public section

namespace Krepi.Spec.BudgetLedger

/-- The `spent` after the tick at the time `τ`: one tick charged, and the
rule of one boundary when the tick ends at a boundary $E + nP$. -/
def tickStep (E P b s τ : Nat) : Nat :=
  if (τ + 1 - E) % P = 0 then oneBoundary (s + 1) b else s + 1

/-- The tick model of `Charging and debt`: the `spent` after `n` ticks from
the time `since`, one tick at a time. -/
def tickModel (E P b s since : Nat) : Nat → Nat
  | 0 => s
  | n + 1 => tickModel E P b (tickStep E P b s since) (since + 1) n

/-- Whether two records agree in every field but the source and the
effective class. -/
def Record.sameBudget (r r' : Record) : Bool :=
  r.cls == r'.cls && r.ceiling == r'.ceiling && r.holdings == r'.holdings && r.spent == r'.spent &&
    r.stamp == r'.stamp && r.cpu == r'.cpu && r.pending == r'.pending

end Krepi.Spec.BudgetLedger

namespace Krepi.SpecProperties.BudgetLedger

open Krepi.Spec.BudgetLedger
open Krepi.Spec.Objects (ObjectRef)

/-- **Property 1: the closed form is the tick model** (`Charging and debt`,
Closed form). For a period of at least 1 tick, a budget or cap at most the
period, a `spent` up to date at `since`, and an interval from `since`, not
before the epoch, to `now`, the closed form equals the model that charges
each tick in turn and, at each boundary, sets the credit to the smaller of
the credit plus the budget and the budget; a stop exactly at a boundary is
charged to the old period and then replenished.
Feature: `krepi.kernel.scheduling`. -/
def ClosedFormIsTickModel : Prop :=
  ∀ E P b s since now : Nat, 1 ≤ P → b ≤ P → E ≤ since → since ≤ now →
    chargedSpent E P b s since now = tickModel E P b s since (now - since)

/-- **Property 2: bringing up to date composes** (`Replenishment`, Waits and
sleeps). For a ledger whose period is at least 1 tick, a record or a class
ledger whose stamp is at most $\pi(t_1)$ brought up to date at $t_1$ and
then at $t_2$, from $t_1$ to a time below $2^{64}$, is the same as brought
up to date at $t_2$ alone: what a record has after boundaries does not
depend on whether it was blocked or ready across them.
Feature: `krepi.kernel.scheduling`. -/
def UpToDateComposes : Prop :=
  ∀ (l : Ledger) (t₁ t₂ : Nat), 1 ≤ l.P → t₁ ≤ t₂ → t₂ < 2 ^ 64 →
    (∀ r : Record, r.stamp.toNat ≤ l.index t₁ →
        l.upToDate (l.upToDate r t₁) t₂ = l.upToDate r t₂) ∧
      ∀ (k : Class) (c : ClassLedger), c.stamp.toNat ≤ l.index t₁ →
        l.classUpToDate k (l.classUpToDate k c t₁) t₂ = l.classUpToDate k c t₂

/-- **Property 3: failures are those of the error table** (`Errors`). Each
entry fails only with the errors that its row gives, and the replenishment
of a class has no error.
Feature: `krepi.kernel.scheduling`. -/
def FailuresAsListed : Prop :=
  (∀ (p : Parameters) (f n : UInt64) (e : Error), Ledger.new p f n = .error e →
      e ∈ [.invalidConfiguration, .overflow]) ∧
    (∀ (s : State) r n e, s.admitRoot r n = .error e →
      e ∈ [.wrongPool, .staleReference, .admissionRejected]) ∧
    (∀ (s : State) c d k a x n e, s.admit c d k a x n = .error e →
      e ∈ [.invalidConfiguration, .wrongPool, .staleReference, .admissionRejected]) ∧
    (∀ (s : State) o d n e, s.release o d n = .error e →
      e ∈ [.wrongPool, .staleReference, .outstandingLoan]) ∧
    (∀ (s : State) t o a b e, s.charge t o a b = .error e → e ∈ [.wrongPool, .staleReference]) ∧
    (∀ (s : State) t n e, s.replenish t n = .error e → e ∈ [.wrongPool, .staleReference]) ∧
    (∀ (s : State) k n e, s.replenish (.cls k) n ≠ .error e) ∧
    (∀ (s : State) a b e, s.lend a b = .error e →
      e ∈ [.wrongPool, .staleReference, .outstandingLoan, .loanDepth]) ∧
    (∀ (s : State) b e, s.withdraw b = .error e → e ∈ [.wrongPool, .staleReference]) ∧
    (∀ (s : State) t n e, s.available t n = .error e → e ∈ [.wrongPool, .staleReference]) ∧
    (∀ (s : State) t e, s.cpuTime t = .error e → e ∈ [.wrongPool, .staleReference])

/-- **Property 4: the writes are those of the write sets** (`Check and
execute`). Each write entry that succeeds changes only the items of its
write set: the thread slots, class ledgers and unallocated holdings that its
keys name, at most two, two, three, two, one and one for `admit`,
`release`, `charge`, `replenish`, `lend` and `withdraw`; the object table,
the number of records and the read-only fields of the ledger stay.
Feature: `krepi.kernel.scheduling`. -/
def WritesAsListed : Prop :=
  (∀ (s s' : State) r n, s.admitRoot r n = .ok s' → State.SameOutside (admitRootKeys r) s s') ∧
    (∀ (s s' : State) c d k a x n, s.admit c d k a x n = .ok s' →
      State.SameOutside (admitKeys c d) s s') ∧
    (∀ (s s' : State) o d n, s.release o d n = .ok s' → State.SameOutside (releaseKeys o d) s s') ∧
    (∀ (s s' : State) t o a b, s.charge t o a b = .ok s' →
      State.SameOutside (s.chargeKeys t o) s s') ∧
    (∀ (s s' : State) t n, s.replenish t n = .ok s' → State.SameOutside (s.replenishKeys t) s s') ∧
    (∀ (s s' : State) a b, s.lend a b = .ok s' → State.SameOutside (lendKeys b) s s') ∧
    (∀ (s s' : State) b w, s.withdraw b = .ok (w, s') → State.SameOutside (withdrawKeys b) s s')

/-- **Property 5: a loan moves no credit** (`Lending`, No duplication). A
loan and a withdrawal leave the ledger and the table as they were, and every
record as it was but for the source and the effective class.
Feature: `krepi.kernel.scheduling`. -/
def LoanMovesNoCredit : Prop :=
  (∀ (s s' : State) a b, s.lend a b = .ok s' →
      s'.ledger = s.ledger ∧ s'.table = s.table ∧ ∀ i, (s'.recordAt i).sameBudget (s.recordAt i)) ∧
    ∀ (s s' : State) b w, s.withdraw b = .ok (w, s') →
      s'.ledger = s.ledger ∧ s'.table = s.table ∧ ∀ i, (s'.recordAt i).sameBudget (s.recordAt i)

/-- **Property 6: a charge goes to the owner of the context** (`Charging and
debt`, Context; `CPU time`). On a well-formed state, when the thread that
ran is not the owner of the context, the charge writes the owner's record as the closed form gives
it, with its `cpu` as it was; the borrower's record changes only by its
`cpu`, which grows by the interval; and the class ledger charged is that of
the owner's class, never that of the borrower's class or of its effective
class.
Feature: `krepi.kernel.scheduling`. -/
def ChargeToOwner : Prop :=
  ∀ (s s' : State) (t o : ObjectRef) (since now : UInt64),
    s.WellFormed → t.slot ≠ o.slot → s.charge t o since now = .ok s' →
      let O := s.recordAt o.slot.toNat
      let T := s.recordAt t.slot.toNat
      s'.recordAt o.slot.toNat = s.ledger.chargeRecord O since.toNat now.toNat ∧
        s'.recordAt t.slot.toNat =
          { T with cpu := UInt64.ofNat (T.cpu.toNat + (now.toNat - since.toNat)) } ∧
        s'.ledger.classes.get O.cls =
          s.ledger.chargeClass O.cls (s.ledger.classes.get O.cls) since.toNat now.toNat ∧
        ∀ k, k ≠ O.cls → s'.ledger.classes.get k = s.ledger.classes.get k

/-- **Property 7: the dispatch credit is the context's** (`Charging and
debt`, Dispatch credit; `Lending`, No fallback). On a well-formed state and
a time from the epoch and below $2^{63}$, `available` gives as the owner the thread itself
without a source and the owner of its source with one; a credit at most the
remaining credit of the owner's record and of its class, both brought up to
date, and 0 when the owner's budget is 0 or the owner or its class has debt;
and an end of the current period after the time.
Feature: `krepi.kernel.scheduling`. -/
def DispatchCreditBounded : Prop :=
  ∀ (s : State) (t : ObjectRef) (now : UInt64) (av : Available),
    s.WellFormed → s.ledger.E ≤ now.toNat → now.toNat < 2 ^ 63 → s.available t now = .ok av →
      let O := s.ledger.upToDate (s.recordAt av.owner.slot.toNat) now.toNat
      let c := s.ledger.classUpToDate O.cls (s.ledger.classes.get O.cls) now.toNat
      av.owner = contextOwner t (s.recordAt t.slot.toNat) ∧ av.credit.toNat ≤ O.remaining ∧
        av.credit.toNat ≤ s.ledger.classRemaining O.cls c ∧
        (O.budget = 0 ∨ 0 < O.debt ∨ 0 < s.ledger.classDebt O.cls c → av.credit = 0) ∧
        now.toNat < av.periodEnd.toNat

/-- **Property 8: one CPU holds every token** (`State fields`). Under the
tokens of the executing CPU every entry of the component is enabled and
gives what the entry gives alone.
Feature: `krepi.kernel.scheduling`. -/
def ExecutingHoldsEveryToken : Prop :=
  ∀ (s : State) (a b : ObjectRef) (k : Class) (m : PerClass UInt64) (e : Class) (x y : UInt64)
    (target : Target),
    s.admitRootUnder .executing a x = some (s.admitRoot a x) ∧
      s.admitUnder .executing a b k m e x = some (s.admit a b k m e x) ∧
      s.releaseUnder .executing a b x = some (s.release a b x) ∧
      s.chargeUnder .executing a b x y = some (s.charge a b x y) ∧
      s.replenishUnder .executing target x = some (s.replenish target x) ∧
      s.lendUnder .executing a b = some (s.lend a b) ∧
      s.withdrawUnder .executing a = some (s.withdraw a) ∧
      s.availableUnder .executing a x = some (s.available a x) ∧
      s.cpuTimeUnder .executing a = some (s.cpuTime a)

end Krepi.SpecProperties.BudgetLedger
