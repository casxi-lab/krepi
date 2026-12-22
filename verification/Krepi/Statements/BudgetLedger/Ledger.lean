module

public import Krepi.Statements.BudgetLedger.Representation
public import Krepi.SpecProperties.BudgetLedger.Invariants

/-!
# Budget ledger: refinement of the building of a ledger

The statement of line 94 of the entry table of the contract
(`docs/domains/scheduling/budget-ledger/contract.md`), `Ledger::new`. For
every input of its machine widths the function returns, and its result agrees
with that of `Ledger.new` of `Krepi.Spec.BudgetLedger` through the
representation of `Krepi.Statements.BudgetLedger.Representation`, the same
error with the same priority included. It takes no premise: its four checks
are all in the code, on products of 64-bit values that fit the 128 bits in
which it computes them.

The ledger that it returns stands for the starting state of the
specification, `State.init`, over every object table of at most 256 thread
slots, so the relation that the other statements take holds at boot. The
relation reads the copies alone, so the statement also gives that the copies
hold no record and that the class ledgers, the unallocated holdings and the
root flag of the ledger itself equal those of the copies, which
`Ledger::discard` puts back.

The theorem below `Krepi.Proofs.BudgetLedger.Refinement` proves it.
-/

@[expose] public section

open Aeneas
open Aeneas.Std (U64)
open KrepiGen.BudgetLedger
open Krepi.Spec.BudgetLedger
open Krepi.Statements.BudgetLedger.Objects (tableOf)

namespace Krepi.Statements.BudgetLedger

/-- `Ledger::new(parameters, frequency, now)`: a ledger that stands for the
starting state of `Ledger.new` over every object table within the record
table, with empty copies equal to the ledger, or its error.
Feature: `krepi.kernel.scheduling`. -/
def LedgerNew : Prop :=
  Usize64 →
  ∀ (p : ledger.Parameters) (frequency now : U64),
    ledger.Ledger.new p frequency now ⦃ r =>
      Agrees (fun l L =>
          (∀ t, (tableOf t).capacity .thread ≤ 256 →
            StateRepr l t (State.init L (tableOf t))) ∧
          l.copies.len.val = 0 ∧ (∀ i, atOf l.copies i = 0) ∧
          l.classes = l.copies.classes ∧ l.unallocated = l.copies.unallocated ∧
          l.root = l.copies.root)
        errorOf r (Ledger.new (parametersOf p) (word64 frequency) (word64 now)) ⦄

end Krepi.Statements.BudgetLedger
