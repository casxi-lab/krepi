module

public import Krepi.Statements.Ipc.LedgerRepresentation
public import Krepi.Spec.BudgetLedger.Charge

/-!
# IPC: the two functions of the ledger that the scheduler calls

The refinement of `ledger::charge_if` and `ledger::available` on the
generated types of this target. The entries of `ipc` reach both through the
scheduler alone, whose functions have no specification: the assumptions on
`scheduler::block`, `enqueue` and `requeue` take as premises that these two
functions of the code succeed, and name what they give. The two statements
relate those results to `State.charge` and `State.available` of
`Krepi.Spec.BudgetLedger`, so that the assumptions say nothing of the ledger
and the conditions on the times stay here, in statements to prove. The target
`budget-ledger` states `ledger::charge` (`LedgerCharge` of
`Krepi.Statements.BudgetLedger.Charge`) and `ledger::available`
(`LedgerAvailable` of `Krepi.Statements.BudgetLedger.Replenish`) on its own
types, and it does not reach `ledger::charge_if`.

`charge_if(charge, key, now)` takes the charge or none.

- With a charge it is `ledger::charge` of its thread, its owner and its start
  up to `now`, and the conclusion is that of `LedgerCharge`: the state or the
  error of `State.charge`, the ledger unchanged on an error; the keys of the
  slot of the owner, of the class ledger of the class of the record there
  and of the slot of the thread, staged in this order on an error as well;
  and the frame of a success. The premises are those of `LedgerCharge`. The
  period is at least 1 tick, since the code divides by it. The start is not
  later than `now`, and the `spent` of the record of the owner, the `spent`
  of the class ledger of its class and the `cpu` of the thread are at most
  the start less the epoch: every sum and product of the closed form is then
  at most `now`, and without them one could leave 64 bits, where the code
  fails and the specification does not.
- With none it succeeds and leaves the ledger as it was, and `key` is staged.
  The code stages it three times, of which the second and the third change
  nothing: the buffer holds the key, or it is full and refuses it again. No
  premise on the times is taken for it.

`available(thread, now)` is a read entry, and the statement is that of
`LedgerAvailable` of the target `budget-ledger`. The code divides by the
period, and with a period below $2^{62}$ and a time from the epoch to below
$2^{63}$ the end of the current period is below $2^{64}$.

Both take the relation of the ledger, and `charge_if` that of the buffer as
well, whose room it does not need: a key that a full buffer refuses is
passed over by the code and by `stageEach` alike.
-/

@[expose] public section

open Aeneas
open Aeneas.Std (U64)
open KrepiGen.Ipc
open Krepi.Spec.BudgetLedger
open Krepi.Spec.Objects (WriteSet)
open Krepi.Statements.Ipc.Objects (refOf keyOf WriteSetRepr)

namespace Krepi.Statements.Ipc

/-- `charge_if(charge, key, now)`. With a charge, on a period of at least 1
tick, a start not later than `now`, and a `spent` of the record of the owner
and of the class ledger of its class and a `cpu` of the thread of at most the
start less the epoch: the state of `State.charge`, or its error with the
ledger unchanged, the keys of its three items staged in both cases. With none:
success, the ledger unchanged and `key` staged.
Feature: `krepi.kernel.ipc`. -/
def LedgerChargeIf : Prop :=
  Usize64 →
  ∀ (l : ledger.Ledger) (t : objects.ObjectTable) (s : State) (buffer : objects.WriteSet)
    (B : WriteSet) (run : Option ledger.Charge) (key : objects.WriteKey) (now : U64),
    Ledger.StateRepr l t s → WriteSetRepr buffer B →
    (∀ c, run = some c →
      1 ≤ s.ledger.P ∧ c.since.val ≤ now.val ∧
      (s.recordAt c.owner.slot.val).spent.toNat ≤ c.since.val - s.ledger.E ∧
      (s.ledger.classes.get (s.recordAt c.owner.slot.val).cls).spent.toNat ≤
        c.since.val - s.ledger.E ∧
      (s.recordAt c.thread.slot.val).cpu.toNat ≤ c.since.val - s.ledger.E) →
    ledger.charge_if l t buffer run key now ⦃ r l' buffer' =>
      match run with
      | none => r = .Ok () ∧ l' = l ∧ Ledger.Staged buffer buffer' B s.table [keyOf key]
      | some c =>
        Writes (Ledger.StateRepr · t ·) (fun _ _ => True) (Ledger.errorOf · = ·) l r l'
            ((s.charge (refOf c.thread) (refOf c.owner) (word64 c.since) (word64 now)).map
              (·, ())) ∧
          Ledger.Staged buffer buffer' B s.table (List.map Ledger.itemKey
            [.slot c.owner.slot.val, .classLedger (s.recordAt c.owner.slot.val).cls,
              .slot c.thread.slot.val]) ∧
          (r = .Ok () → Ledger.Frame [c.owner.slot.val, c.thread.slot.val] l l') ⦄

/-- `available(thread, now)`, on a period from 1 tick to below $2^{62}$ ticks
and a time from the epoch to below $2^{63}$: the four values of
`State.available`, or its error.
Feature: `krepi.kernel.ipc`. -/
def LedgerAvailable : Prop :=
  Usize64 →
  ∀ (l : ledger.Ledger) (t : objects.ObjectTable) (s : State) (thread : objects.ObjectRef)
    (now : U64),
    Ledger.StateRepr l t s → 1 ≤ s.ledger.P → s.ledger.P < 2 ^ 62 → s.ledger.E ≤ now.val →
    now.val < 2 ^ 63 →
    ledger.available l t thread now ⦃ r =>
      Agrees (Ledger.availableOf · = ·) Ledger.errorOf r
        (s.available (refOf thread) (word64 now)) ⦄

end Krepi.Statements.Ipc
