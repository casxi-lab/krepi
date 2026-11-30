module

public import Krepi.SpecProperties.BudgetLedger.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.BudgetLedger.InitLemmas
import Krepi.Proofs.BudgetLedger.AdmissionLemmas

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

A theorem here whose proof is `sorry` is planned until a proof pull request
proves it, and `verification/statements.json` registers it as `planned`; the
others restate lemmas of the helper modules below `Krepi.Proofs.BudgetLedger`.
No proof module imports this one, so that a proved module never imports a
planned theorem; lemmas that several proof modules share go into modules of
their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.BudgetLedger.Invariants

open Krepi.SpecProperties.BudgetLedger

/-- Proves `NewWellFormed`. -/
public theorem newWellFormed : NewWellFormed := fun _ _ _ _ h => new_wellFormed h

/-- Proves `InitWellFormed`. -/
public theorem initWellFormed : InitWellFormed := fun _ _ _ _ t h => (new_init h t).1

/-- Proves `InitConserved`. -/
public theorem initConserved : InitConserved := fun _ _ _ _ t h => (new_init h t).2.1.1

/-- Proves `InitHoldingsByClass`. -/
public theorem initHoldingsByClass : InitHoldingsByClass :=
  fun _ _ _ _ t h => (new_init h t).2.1.2.1

/-- Proves `InitBounded`. -/
public theorem initBounded : InitBounded := fun _ _ _ _ t h => (new_init h t).2.2 _

/-- Proves `InitLoansShaped`. -/
public theorem initLoansShaped : InitLoansShaped := fun _ _ _ _ t h => (new_init h t).2.1.2.2.1

/-- Proves `InitUnallocatedShaped`. -/
public theorem initUnallocatedShaped : InitUnallocatedShaped :=
  fun _ _ _ _ t h => (new_init h t).2.1.2.2.2.1

/-- Proves `InitPendingZero`. -/
public theorem initPendingZero : InitPendingZero := fun _ _ _ _ t h => (new_init h t).2.1.2.2.2.2

/-- Proves `AdmitRootWellFormed`. -/
public theorem admitRootWellFormed : AdmitRootWellFormed :=
  fun _ _ hw ⟨_, _, h⟩ => admitRoot_wellFormed hw h

/-- Proves `AdmitRootConserved`. -/
public theorem admitRootConserved : AdmitRootConserved :=
  fun _ _ hw hh ⟨_, _, h⟩ => (admitRoot_keeps hw hh h).2.1

/-- Proves `AdmitRootHoldingsByClass`. -/
public theorem admitRootHoldingsByClass : AdmitRootHoldingsByClass :=
  fun _ _ hw hh ⟨_, _, h⟩ => (admitRoot_keeps hw hh h).2.2.1

/-- Proves `AdmitRootLoansShaped`. -/
public theorem admitRootLoansShaped : AdmitRootLoansShaped :=
  fun _ _ hw hh ⟨_, _, h⟩ => (admitRoot_keeps hw hh h).2.2.2.1

/-- Proves `AdmitRootUnallocatedShaped`. -/
public theorem admitRootUnallocatedShaped : AdmitRootUnallocatedShaped :=
  fun _ _ hw hh ⟨_, _, h⟩ => (admitRoot_keeps hw hh h).2.2.2.2.1

/-- Proves `AdmitRootPendingZero`. -/
public theorem admitRootPendingZero : AdmitRootPendingZero :=
  fun _ _ hw hh ⟨_, _, h⟩ => (admitRoot_keeps hw hh h).2.2.2.2.2

/-- Proves `AdmitWellFormed`. -/
public theorem admitWellFormed : AdmitWellFormed :=
  fun _ _ hw ⟨_, _, _, _, _, _, h⟩ => admit_wellFormed hw h

/-- Proves `AdmitHoldingsByClass`. -/
public theorem admitHoldingsByClass : AdmitHoldingsByClass :=
  fun _ _ hw hh ⟨_, _, _, _, _, _, h⟩ => (admit_keeps hw hh h).2.1

/-- Proves `AdmitLoansShaped`. -/
public theorem admitLoansShaped : AdmitLoansShaped :=
  fun _ _ hw hh ⟨_, _, _, _, _, _, h⟩ => (admit_keeps hw hh h).2.2.1

/-- Proves `AdmitUnallocatedShaped`. -/
public theorem admitUnallocatedShaped : AdmitUnallocatedShaped :=
  fun _ _ hw hh ⟨_, _, _, _, _, _, h⟩ => (admit_keeps hw hh h).2.2.2.1

/-- Proves `AdmitPendingZero`. -/
public theorem admitPendingZero : AdmitPendingZero :=
  fun _ _ hw hh ⟨_, _, _, _, _, _, h⟩ => (admit_keeps hw hh h).2.2.2.2

/-- Proves `ReleaseWellFormed`. -/
public theorem releaseWellFormed : ReleaseWellFormed :=
  fun _ _ hw ⟨_, _, _, h⟩ => release_wellFormed hw h

/-- Proves `ReleaseLoansShaped`. -/
public theorem releaseLoansShaped : ReleaseLoansShaped :=
  fun _ _ hw hh ⟨_, _, _, h⟩ => (release_keeps hw hh h).2.1

/-- Proves `ReleaseUnallocatedShaped`. -/
public theorem releaseUnallocatedShaped : ReleaseUnallocatedShaped :=
  fun _ _ hw hh ⟨_, _, _, h⟩ => (release_keeps hw hh h).2.2.1

/-- Proves `ReleasePendingZero`. -/
public theorem releasePendingZero : ReleasePendingZero :=
  fun _ _ hw hh ⟨_, _, _, h⟩ => (release_keeps hw hh h).2.2.2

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
public theorem admitRootBounded : AdmitRootBounded :=
  fun _ _ _ _ _ hb ht h => admitRoot_bounded hb ht h

/-- Proves `AdmitBounded`. -/
public theorem admitBounded : AdmitBounded := fun _ _ _ _ _ _ _ _ _ hb ht h => admit_bounded hb ht h

/-- Proves `ReleaseBounded`. -/
public theorem releaseBounded : ReleaseBounded := fun _ _ _ _ _ _ hb ht h => release_bounded hb ht h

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
