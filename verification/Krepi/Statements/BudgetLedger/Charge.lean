module

public import Krepi.Statements.BudgetLedger.Representation
public import Krepi.Spec.BudgetLedger.Charge

/-!
# Budget ledger: refinement of the charge and the CPU time

The statements of lines 97 and 102 of the entry table of the contract
(`docs/domains/scheduling/budget-ledger/contract.md`): `ledger::charge`, a
write entry on the copies of a ledger, and `ledger::cpu_time`, a read entry.
On a ledger and an object table that stand for a state of the specification,
each returns, and it agrees with its function of `Krepi.Spec.BudgetLedger`,
the error with its order included; `charge` leaves the ledger and the buffer
as `Krepi.Statements.BudgetLedger.Admission` describes for its entries.

`charge` stages the slot of the owner of the context, the class ledger of
the class of the record there, which it reads before it knows that the owner
resolves, and the slot of the thread. It takes a period of at least 1 tick
and four premises on its times: `since` is not later than `now`, and the
`spent` of the record of the owner, the `spent` of the class ledger of its
class and the `cpu` of the thread are at most `since` less the epoch, since
the dispatches of one CPU do not overlap. Under them every sum and product of
the closed form is at most `now`, so that none leaves 64 bits, where the code
would fail and the specification would not. It takes neither a bound of `now`
nor one of the stamps: with a stamp later than the period index of `since`
the code and the specification both apply no boundary.

`cpu_time` takes no premise but the representation of its arguments.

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

/-- `charge(thread, owner, since, now)`, on a period of at least 1 tick, an
interval that does not end before it starts, and a `spent` of the record of
the owner and of the class ledger of its class and a `cpu` of the thread of
at most `since` less the epoch: the state of `State.charge`, or its error
with the ledger unchanged.
Feature: `krepi.kernel.scheduling`. -/
def LedgerCharge : Prop :=
  Usize64 →
  ∀ (l : ledger.Ledger) (t : objects.ObjectTable) (s : State) (buffer : objects.WriteSet)
    (B : WriteSet) (thread owner : objects.ObjectRef) (since now : U64),
    StateRepr l t s → WriteSetRepr buffer B → 1 ≤ s.ledger.P → since.val ≤ now.val →
    (s.recordAt owner.slot.val).spent.toNat ≤ since.val - s.ledger.E →
    (s.ledger.classes.get (s.recordAt owner.slot.val).cls).spent.toNat ≤
      since.val - s.ledger.E →
    (s.recordAt thread.slot.val).cpu.toNat ≤ since.val - s.ledger.E →
    ledger.charge l t buffer thread owner since now ⦃ r l' buffer' =>
      Writes (StateRepr · t ·) (fun _ _ => True) (errorOf · = ·) l r l'
          ((s.charge (refOf thread) (refOf owner) (word64 since) (word64 now)).map (·, ())) ∧
        WriteSetRepr buffer'
          (stageEach B s.table [.slot owner.slot.val,
            .classLedger (s.recordAt owner.slot.val).cls, .slot thread.slot.val]) ∧
        (r = .Ok () → Frame [owner.slot.val, thread.slot.val] l l') ⦄

/-- `cpu_time(thread)`: the CPU time of `State.cpuTime`, or its error.
Feature: `krepi.kernel.scheduling`. -/
def LedgerCpuTime : Prop :=
  Usize64 →
  ∀ (l : ledger.Ledger) (t : objects.ObjectTable) (s : State) (thread : objects.ObjectRef),
    StateRepr l t s →
    ledger.cpu_time l t thread ⦃ r =>
      Agrees (word64 · = ·) errorOf r (s.cpuTime (refOf thread)) ⦄

end Krepi.Statements.BudgetLedger
