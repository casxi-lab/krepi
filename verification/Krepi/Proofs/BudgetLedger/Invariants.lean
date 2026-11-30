module

public import Krepi.SpecProperties.BudgetLedger.Invariants
import Mathlib.Util.CountHeartbeats

/-!
# Budget ledger: proofs of the invariants of the entries

One theorem for each registered statement of
`Krepi.SpecProperties.BudgetLedger.Invariants` about the state of the
component, whose type is exactly that statement, in the order of that
module: the establishment of the invariants by `Ledger::new` and the state
after it; for each write entry, that it keeps the state well-formed and
each functional invariant that holds at every time; the bounds under the
premises of time; the three statements under the premises of the
composition; and the two measures of termination.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.BudgetLedger.Invariants

open Krepi.SpecProperties.BudgetLedger

/-- Proves `NewWellFormed`. -/
public theorem newWellFormed : NewWellFormed := by
  sorry

/-- Proves `InitWellFormed`. -/
public theorem initWellFormed : InitWellFormed := by
  sorry

/-- Proves `InitConserved`. -/
public theorem initConserved : InitConserved := by
  sorry

/-- Proves `InitHoldingsByClass`. -/
public theorem initHoldingsByClass : InitHoldingsByClass := by
  sorry

/-- Proves `InitBounded`. -/
public theorem initBounded : InitBounded := by
  sorry

/-- Proves `InitLoansShaped`. -/
public theorem initLoansShaped : InitLoansShaped := by
  sorry

/-- Proves `InitUnallocatedShaped`. -/
public theorem initUnallocatedShaped : InitUnallocatedShaped := by
  sorry

/-- Proves `InitPendingZero`. -/
public theorem initPendingZero : InitPendingZero := by
  sorry

/-- Proves `AdmitRootWellFormed`. -/
public theorem admitRootWellFormed : AdmitRootWellFormed := by
  sorry

/-- Proves `AdmitRootConserved`. -/
public theorem admitRootConserved : AdmitRootConserved := by
  sorry

/-- Proves `AdmitRootHoldingsByClass`. -/
public theorem admitRootHoldingsByClass : AdmitRootHoldingsByClass := by
  sorry

/-- Proves `AdmitRootLoansShaped`. -/
public theorem admitRootLoansShaped : AdmitRootLoansShaped := by
  sorry

/-- Proves `AdmitRootUnallocatedShaped`. -/
public theorem admitRootUnallocatedShaped : AdmitRootUnallocatedShaped := by
  sorry

/-- Proves `AdmitRootPendingZero`. -/
public theorem admitRootPendingZero : AdmitRootPendingZero := by
  sorry

/-- Proves `AdmitWellFormed`. -/
public theorem admitWellFormed : AdmitWellFormed := by
  sorry

/-- Proves `AdmitHoldingsByClass`. -/
public theorem admitHoldingsByClass : AdmitHoldingsByClass := by
  sorry

/-- Proves `AdmitLoansShaped`. -/
public theorem admitLoansShaped : AdmitLoansShaped := by
  sorry

/-- Proves `AdmitUnallocatedShaped`. -/
public theorem admitUnallocatedShaped : AdmitUnallocatedShaped := by
  sorry

/-- Proves `AdmitPendingZero`. -/
public theorem admitPendingZero : AdmitPendingZero := by
  sorry

/-- Proves `ReleaseWellFormed`. -/
public theorem releaseWellFormed : ReleaseWellFormed := by
  sorry

/-- Proves `ReleaseLoansShaped`. -/
public theorem releaseLoansShaped : ReleaseLoansShaped := by
  sorry

/-- Proves `ReleaseUnallocatedShaped`. -/
public theorem releaseUnallocatedShaped : ReleaseUnallocatedShaped := by
  sorry

/-- Proves `ReleasePendingZero`. -/
public theorem releasePendingZero : ReleasePendingZero := by
  sorry

/-- Proves `ChargeWellFormed`. -/
public theorem chargeWellFormed : ChargeWellFormed := by
  sorry

/-- Proves `ChargeConserved`. -/
public theorem chargeConserved : ChargeConserved := by
  sorry

/-- Proves `ChargeHoldingsByClass`. -/
public theorem chargeHoldingsByClass : ChargeHoldingsByClass := by
  sorry

/-- Proves `ChargeLoansShaped`. -/
public theorem chargeLoansShaped : ChargeLoansShaped := by
  sorry

/-- Proves `ChargeUnallocatedShaped`. -/
public theorem chargeUnallocatedShaped : ChargeUnallocatedShaped := by
  sorry

/-- Proves `ChargePendingZero`. -/
public theorem chargePendingZero : ChargePendingZero := by
  sorry

/-- Proves `ReplenishWellFormed`. -/
public theorem replenishWellFormed : ReplenishWellFormed := by
  sorry

/-- Proves `ReplenishConserved`. -/
public theorem replenishConserved : ReplenishConserved := by
  sorry

/-- Proves `ReplenishHoldingsByClass`. -/
public theorem replenishHoldingsByClass : ReplenishHoldingsByClass := by
  sorry

/-- Proves `ReplenishLoansShaped`. -/
public theorem replenishLoansShaped : ReplenishLoansShaped := by
  sorry

/-- Proves `ReplenishUnallocatedShaped`. -/
public theorem replenishUnallocatedShaped : ReplenishUnallocatedShaped := by
  sorry

/-- Proves `ReplenishPendingZero`. -/
public theorem replenishPendingZero : ReplenishPendingZero := by
  sorry

/-- Proves `LendWellFormed`. -/
public theorem lendWellFormed : LendWellFormed := by
  sorry

/-- Proves `LendConserved`. -/
public theorem lendConserved : LendConserved := by
  sorry

/-- Proves `LendHoldingsByClass`. -/
public theorem lendHoldingsByClass : LendHoldingsByClass := by
  sorry

/-- Proves `LendLoansShaped`. -/
public theorem lendLoansShaped : LendLoansShaped := by
  sorry

/-- Proves `LendUnallocatedShaped`. -/
public theorem lendUnallocatedShaped : LendUnallocatedShaped := by
  sorry

/-- Proves `LendPendingZero`. -/
public theorem lendPendingZero : LendPendingZero := by
  sorry

/-- Proves `WithdrawWellFormed`. -/
public theorem withdrawWellFormed : WithdrawWellFormed := by
  sorry

/-- Proves `WithdrawConserved`. -/
public theorem withdrawConserved : WithdrawConserved := by
  sorry

/-- Proves `WithdrawHoldingsByClass`. -/
public theorem withdrawHoldingsByClass : WithdrawHoldingsByClass := by
  sorry

/-- Proves `WithdrawLoansShaped`. -/
public theorem withdrawLoansShaped : WithdrawLoansShaped := by
  sorry

/-- Proves `WithdrawUnallocatedShaped`. -/
public theorem withdrawUnallocatedShaped : WithdrawUnallocatedShaped := by
  sorry

/-- Proves `WithdrawPendingZero`. -/
public theorem withdrawPendingZero : WithdrawPendingZero := by
  sorry

/-- Proves `AdmitRootBounded`. -/
public theorem admitRootBounded : AdmitRootBounded := by
  sorry

/-- Proves `AdmitBounded`. -/
public theorem admitBounded : AdmitBounded := by
  sorry

/-- Proves `ReleaseBounded`. -/
public theorem releaseBounded : ReleaseBounded := by
  sorry

/-- Proves `ChargeBounded`. -/
public theorem chargeBounded : ChargeBounded := by
  sorry

/-- Proves `ReplenishBounded`. -/
public theorem replenishBounded : ReplenishBounded := by
  sorry

/-- Proves `LendBounded`. -/
public theorem lendBounded : LendBounded := by
  sorry

/-- Proves `WithdrawBounded`. -/
public theorem withdrawBounded : WithdrawBounded := by
  sorry

/-- Proves `AdmitConservedIf`. -/
public theorem admitConservedIf : AdmitConservedIf := by
  sorry

/-- Proves `ReleaseConservedIf`. -/
public theorem releaseConservedIf : ReleaseConservedIf := by
  sorry

/-- Proves `ReleaseHoldingsByClassIf`. -/
public theorem releaseHoldingsByClassIf : ReleaseHoldingsByClassIf := by
  sorry

/-- Proves `ReplenishedIsBoundaries`. -/
public theorem replenishedIsBoundaries : ReplenishedIsBoundaries := by
  sorry

/-- Proves `DebtTerminates`. -/
public theorem debtTerminates : DebtTerminates := by
  sorry

end Krepi.Proofs.BudgetLedger.Invariants
