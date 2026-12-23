module

public import Krepi.SpecProperties.BudgetLedger.Properties
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.BudgetLedger.ClosedFormLemmas
import Krepi.Proofs.BudgetLedger.FailureLemmas
import Krepi.Proofs.BudgetLedger.WritesLemmas
import Krepi.Proofs.BudgetLedger.ContextLemmas

/-!
# Budget ledger: proofs of the properties

One theorem for each registered statement of
`Krepi.SpecProperties.BudgetLedger.Properties`, whose type is exactly that
statement, in the order of that module: the closed form against the tick
model, the composition of bringing up to date, the errors of each entry,
the writes of each write entry, a loan that moves no credit, a charge to
the owner of the context, the dispatch credit of the context and the tokens
of the executing CPU.

Every theorem here is proved, from the lemmas of the modules that it
imports, which hold no registered theorem, or directly by `rfl` and case
analysis (the tokens of the executing CPU): the closed form and bringing up
to date (`ClosedFormLemmas`), the errors of each entry (`FailureLemmas`),
the writes of each entry (`WritesLemmas`) and the owner of the context
(`ContextLemmas`). No proof module imports this one; lemmas that several
proof modules share go into modules of their own that hold no registered
theorem. Mathlib is imported so that the gate counts the heartbeats of each
theorem.
-/

namespace Krepi.Proofs.BudgetLedger.Properties

open Krepi.SpecProperties.BudgetLedger

/-- Proves `ClosedFormIsTickModel`. Feature: `krepi.kernel.scheduling`. -/
public theorem closedFormIsTickModel : ClosedFormIsTickModel :=
  fun _ _ _ _ _ _ hP hb hE hs => closedForm_eq hP hb hE hs

/-- Proves `UpToDateComposes`. Feature: `krepi.kernel.scheduling`. -/
public theorem upToDateComposes : UpToDateComposes := fun l _ _ _ h12 h2 =>
  ⟨fun r hq => upToDate_composes l h12 h2 r hq,
    fun k c hq => classUpToDate_composes l h12 h2 k c hq⟩

/-- Proves `FailuresAsListed`. Feature: `krepi.kernel.scheduling`. -/
public theorem failuresAsListed : FailuresAsListed :=
  ⟨fun _ _ _ _ h => failures_new h, fun _ _ _ _ h => failures_admitRoot h,
    fun _ _ _ _ _ _ _ _ h => failures_admit h, fun _ _ _ _ _ h => failures_release h,
    fun _ _ _ _ _ _ h => failures_charge h, fun _ _ _ _ h => failures_replenish h,
    failures_replenishClass, fun _ _ _ _ h => failures_lend h,
    fun _ _ _ h => failures_withdraw h, fun _ _ _ _ h => failures_available h,
    fun _ _ _ h => failures_cpuTime h⟩

/-- Proves `WritesAsListed`. Feature: `krepi.kernel.scheduling`. -/
public theorem writesAsListed : WritesAsListed :=
  ⟨fun _ _ _ _ h => writes_admitRoot h, fun _ _ _ _ _ _ _ _ h => writes_admit h,
    fun _ _ _ _ _ h => writes_release h, fun _ _ _ _ _ _ h => writes_charge h,
    fun _ _ _ _ h => writes_replenish h, fun _ _ _ _ h => writes_lend h,
    fun _ _ _ _ h => writes_withdraw h⟩

/-- Proves `LoanMovesNoCredit`. Feature: `krepi.kernel.scheduling`. -/
public theorem loanMovesNoCredit : LoanMovesNoCredit :=
  ⟨fun _ _ _ _ h => loanMoves_lend h, fun _ _ _ _ h => loanMoves_withdraw h⟩

/-- Proves `ChargeToOwner`. Feature: `krepi.kernel.scheduling`. -/
public theorem chargeToOwner : ChargeToOwner := fun _ _ _ _ _ _ hw hne h => context_charge hw hne h

/-- Proves `DispatchCreditBounded`. Feature: `krepi.kernel.scheduling`. -/
public theorem dispatchCreditBounded : DispatchCreditBounded :=
  fun _ _ _ _ hw hE hn h => context_available hw hE hn h

/-- Proves `ExecutingHoldsEveryToken`. Feature: `krepi.kernel.scheduling`. -/
public theorem executingHoldsEveryToken : ExecutingHoldsEveryToken := by
  intro _ _ _ _ _ _ _ _ target
  exact ⟨rfl, rfl, rfl, rfl, by cases target <;> rfl, rfl, rfl, rfl, rfl⟩

end Krepi.Proofs.BudgetLedger.Properties
