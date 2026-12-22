module

public import Krepi.Statements.BudgetLedger.Representation
public import Krepi.Spec.BudgetLedger.Admission

/-!
# Budget ledger: refinement of the admission and the release

The statements of lines 95 and 96 of the entry table of the contract
(`docs/domains/scheduling/budget-ledger/contract.md`): `ledger::admit` and
`ledger::release`, two write entries on the copies of a ledger. On a ledger
and an object table that stand for a state of the specification, each
returns, and

- it agrees with its function of `Krepi.Spec.BudgetLedger`: on a success the
  ledger that it leaves, with the same table, stands for the state that the
  specification gives, so the records, the class ledgers, the unallocated
  holdings and the root flag that change are exactly those of the
  specification; on a failure the error is that of the specification, the
  first of its order, and the ledger, its copies included, is unchanged;
- the buffer that it leaves holds the keys of its items staged in the order
  of the code, on a failure as well;
- on a success the parts of the ledger outside the representation follow
  `Frame` for the records that it writes.

`admit` has one statement with the two forms of its first argument. For the
kernel domain it is `State.admitRoot`, whatever the class, the amounts and
the ceiling are, which that form does not read, and it stages the unallocated
holdings before the slot of the root, the other order than `admitRootKeys`.
For a creator it is `State.admit`.

Both take, besides the representation of their arguments, a period of at
least 1 tick, since each brings a record up to date by a division by the
period. They take no premise on the time or on the holdings: a product of
boundaries and a budget beyond 64 bits gives the `spent` 0, as the exact
value does; the amounts of an admission are at most the holdings after its
third check; and a release adds holdings modulo $2^{64}$, as its
specification does.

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

/-- `admit(admitter, child, class, amounts, ceiling, now)`, on a period of at
least 1 tick: the admission of the root, `State.admitRoot`, for the kernel
domain, and the admission of a thread, `State.admit`, for a creator, or their
errors with the ledger unchanged.
Feature: `krepi.kernel.scheduling`. -/
def LedgerAdmit : Prop :=
  Usize64 →
  ∀ (l : ledger.Ledger) (t : objects.ObjectTable) (s : State) (buffer : objects.WriteSet)
    (B : WriteSet) (admitter : ledger.Admitter) (child : objects.ObjectRef) (k : ledger.Class)
    (amounts : ledger.Amounts) (ceiling : ledger.Class) (now : U64),
    StateRepr l t s → WriteSetRepr buffer B → 1 ≤ s.ledger.P →
    ledger.admit l t buffer admitter child k amounts ceiling now ⦃ r l' buffer' =>
      match admitter with
      | .Kernel =>
        Writes (StateRepr · t ·) (fun _ _ => True) (errorOf · = ·) l r l'
            ((s.admitRoot (refOf child) (word64 now)).map (·, ())) ∧
          WriteSetRepr buffer' (stageEach B s.table [.unallocated, .slot child.slot.val]) ∧
          (r = .Ok () → Frame [child.slot.val] l l')
      | .Creator creator =>
        Writes (StateRepr · t ·) (fun _ _ => True) (errorOf · = ·) l r l'
            ((s.admit (refOf creator) (refOf child) (classOf k) (amountsOf amounts)
              (classOf ceiling) (word64 now)).map (·, ())) ∧
          WriteSetRepr buffer'
            (stageEach B s.table [.slot creator.slot.val, .slot child.slot.val]) ∧
          (r = .Ok () → Frame [creator.slot.val, child.slot.val] l l') ⦄

/-- `release(owner, child, now)`, on a period of at least 1 tick: the state of
`State.release`, or its error with the ledger unchanged.
Feature: `krepi.kernel.scheduling`. -/
def LedgerRelease : Prop :=
  Usize64 →
  ∀ (l : ledger.Ledger) (t : objects.ObjectTable) (s : State) (buffer : objects.WriteSet)
    (B : WriteSet) (owner child : objects.ObjectRef) (now : U64),
    StateRepr l t s → WriteSetRepr buffer B → 1 ≤ s.ledger.P →
    ledger.release l t buffer owner child now ⦃ r l' buffer' =>
      Writes (StateRepr · t ·) (fun _ _ => True) (errorOf · = ·) l r l'
          ((s.release (refOf owner) (refOf child) (word64 now)).map (·, ())) ∧
        WriteSetRepr buffer'
          (stageEach B s.table [.slot owner.slot.val, .slot child.slot.val]) ∧
        (r = .Ok () → Frame [owner.slot.val, child.slot.val] l l') ⦄

end Krepi.Statements.BudgetLedger
