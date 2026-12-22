module

public import Krepi.Spec.BudgetLedger.Replenish

/-!
# Budget ledger: charging and CPU time

`ledger::charge` and `ledger::cpu_time`, rows 4 and 9 of the contract's
entry table (`docs/domains/scheduling/budget-ledger/contract.md`), with the
rules of `Charging and debt` and `CPU time`.

`charge(thread, owner, since, now)` charges the interval from `since` to
`now` of a dispatch of `thread` to the record of `owner`, the owner $O$ of
the context that the dispatch had at its start, and to the class ledger of
the class of $O$: it brings each up to date at `since` and then applies the
closed form, whose result equals, for a budget or cap of at most the period,
that of a model that charges one tick at a time and replenishes at each
boundary. The part of the charge beyond the remaining credit becomes debt in
full. The charge adds the length of the interval to the `cpu` of `thread`,
not of $O$; it writes nothing in the credit of a borrower.

The premises of the charge are those of the scheduler: `since` is not later
than `now`, the premises of time hold, and the stamps of the record of $O$
and of the class ledger of its class are at most $\pi(\mathit{since})$. The
definitions are total on every input; the theorems state the premises.
-/

@[expose] public section

namespace Krepi.Spec.BudgetLedger

open Krepi.Spec.Objects (ObjectRef)

/-! ## The closed form -/

/-- The closed form of `Charging and debt` for a `spent` $s$ up to date at
`since`, with the budget or cap $b$, the epoch $E$ and the period $P$:
$s + (\mathit{now} - \mathit{since})$ within one period, and otherwise
$\max(s + (e - \mathit{since}) - b, 0) + (n - 1)(P - b)
+ (\mathit{now} - E - \pi(\mathit{now}) P)$, with $e$ the end of the period
of `since` and $n$ the number of boundaries that the interval crosses. A
stop exactly at a boundary charges the old period and then replenishes. -/
def chargedSpent (E P b s since now : Nat) : Nat :=
  let ps := periodIndex E P since
  let pn := periodIndex E P now
  if pn = ps then s + (now - since)
  else
    let e := E + (ps + 1) * P
    (s + (e - since) - b) + (pn - ps - 1) * (P - b) + (now - E - pn * P)

/-- The record charged with the interval from `since` to `now`: brought up
to date at `since`, then its `spent` by the closed form with its budget, and
its `stamp` $\pi(\mathit{now})$. -/
def Ledger.chargeRecord (l : Ledger) (r : Record) (since now : Nat) : Record :=
  let r1 := l.upToDate r since
  { r1 with
    spent := UInt64.ofNat (chargedSpent l.E l.P r1.budget r1.spent.toNat since now)
    stamp := UInt64.ofNat (l.index now) }

/-- The class ledger `c` of class `k` charged with the interval from `since`
to `now`, by the same rule with the cap of the class. -/
def Ledger.chargeClass (l : Ledger) (k : Class) (c : ClassLedger) (since now : Nat) :
    ClassLedger :=
  let c1 := l.classUpToDate k c since
  ⟨UInt64.ofNat (chargedSpent l.E l.P (l.cap k) c1.spent.toNat since now),
    UInt64.ofNat (l.index now)⟩

/-! ## `charge` -/

/-- `charge(thread, owner, since, now)` (`Charging and debt`, `CPU time`):
it resolves `thread` and then `owner`, its only checks, and then writes the
record of $O$ = `owner` and the class ledger of the class of $O$, each
charged by the closed form, and adds $\mathit{now} - \mathit{since}$ to the
`cpu` of `thread`. When `thread` is $O$, one record takes both changes. -/
def State.charge (s : State) (thread owner : ObjectRef) (since now : UInt64) :
    Except Error State := do
  let ti ← s.resolve thread
  let oi ← s.resolve owner
  let l := s.ledger
  let orec := s.recordAt oi
  let k := orec.cls
  let s1 := (s.setRecord oi (l.chargeRecord orec since.toNat now.toNat)).setClass k
    (l.chargeClass k (l.classes.get k) since.toNat now.toNat)
  let trec := s1.recordAt ti
  let cpu := UInt64.ofNat (trec.cpu.toNat + (now.toNat - since.toNat))
  pure (s1.setRecord ti { trec with cpu })

/-- The keys that `charge` changes: the thread slot of the owner of the
context, the class ledger of its class, and the thread slot of the thread
that ran. -/
def State.chargeKeys (s : State) (thread owner : ObjectRef) : List Key :=
  [.slot owner.slot.toNat, .classLedger (s.recordAt owner.slot.toNat).cls, .slot thread.slot.toNat]

/-! ## `cpu_time` -/

/-- `cpu_time(thread)` (`CPU time`, Reading): it resolves the thread, the
only check, writes nothing and gives the `cpu` of its record. -/
def State.cpuTime (s : State) (thread : ObjectRef) : Except Error UInt64 := do
  let i ← s.resolve thread
  pure (s.recordAt i).cpu

end Krepi.Spec.BudgetLedger
