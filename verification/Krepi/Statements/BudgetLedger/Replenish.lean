module

public import Krepi.Statements.BudgetLedger.Representation

/-!
# Budget ledger: refinement of the replenishment and the dispatch credit

The statements of lines 98 and 101 of the entry table of the contract
(`docs/domains/scheduling/budget-ledger/contract.md`): `ledger::replenish`,
a write entry on the copies of a ledger, and `ledger::available`, a read
entry. On a ledger and an object table that stand for a state of the
specification, each returns, and it agrees with its function of
`Krepi.Spec.BudgetLedger`, the error with its order included; `replenish`
leaves the ledger and the buffer as
`Krepi.Statements.BudgetLedger.Admission` describes for its entries.

`replenish` has one statement with the two forms of its target. For a thread
it stages the slot of the thread and then the class ledger of the class of
the record there; for a class it stages the key of its class ledger twice,
the second time without an effect, and writes no record. It takes a period
of at least 1 tick, by which it divides, and no premise on the time.

`available` takes the bounds of the period and the premises of time, the
epoch at most `now` and `now` below $2^{63}$: with a period below $2^{62}$
the end of the current period is then below $2^{64}$, so that its sum does
not leave 64 bits, where the code would fail and the specification would
not. It reads the record of the owner of a source by its slot number, which
the relation covers beyond the capacity of the thread pool as well.

The theorems below `Krepi.Proofs.BudgetLedger.Refinement` prove them.
-/

@[expose] public section

open Aeneas
open Aeneas.Std (U64)
open KrepiGen.BudgetLedger
open Krepi.Spec.BudgetLedger
open Krepi.Spec.Objects (WriteSet)
open Krepi.Statements.BudgetLedger.Objects (refOf WriteSetRepr)

namespace Krepi.Statements.BudgetLedger

/-- `replenish(target, now)`, on a period of at least 1 tick: the state of
`State.replenish` for a thread and for a class, or its error with the ledger
unchanged.
Feature: `krepi.kernel.scheduling`. -/
def LedgerReplenish : Prop :=
  Usize64 →
  ∀ (l : ledger.Ledger) (t : objects.ObjectTable) (s : State) (buffer : objects.WriteSet)
    (B : WriteSet) (target : ledger.ReplenishTarget) (now : U64),
    StateRepr l t s → WriteSetRepr buffer B → 1 ≤ s.ledger.P →
    ledger.replenish l t buffer target now ⦃ r l' buffer' =>
      Writes (StateRepr · t ·) (fun _ _ => True) (errorOf · = ·) l r l'
          ((s.replenish (targetOf target) (word64 now)).map (·, ())) ∧
        match target with
        | .Thread thread =>
          WriteSetRepr buffer'
              (stageEach B s.table [.slot thread.slot.val,
                .classLedger (s.recordAt thread.slot.val).cls]) ∧
            (r = .Ok () → Frame [thread.slot.val] l l')
        | .Class k =>
          WriteSetRepr buffer'
              (stageEach B s.table [.classLedger (classOf k), .classLedger (classOf k)]) ∧
            (r = .Ok () → Frame [] l l') ⦄

/-- `available(thread, now)`, on a period from 1 tick to below $2^{62}$ ticks
and a time from the epoch to below $2^{63}$: the four values of
`State.available`, or its error.
Feature: `krepi.kernel.scheduling`. -/
def LedgerAvailable : Prop :=
  Usize64 →
  ∀ (l : ledger.Ledger) (t : objects.ObjectTable) (s : State) (thread : objects.ObjectRef)
    (now : U64),
    StateRepr l t s → 1 ≤ s.ledger.P → s.ledger.P < 2 ^ 62 → s.ledger.E ≤ now.val →
    now.val < 2 ^ 63 →
    ledger.available l t thread now ⦃ r =>
      Agrees (availableOf · = ·) errorOf r (s.available (refOf thread) (word64 now)) ⦄

end Krepi.Statements.BudgetLedger
