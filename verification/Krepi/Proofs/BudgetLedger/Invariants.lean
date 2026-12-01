module

public import Krepi.SpecProperties.BudgetLedger.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.BudgetLedger.InitLemmas
import Krepi.Proofs.BudgetLedger.AdmissionLemmas
import Krepi.Proofs.BudgetLedger.ConditionalLemmas
import Krepi.Proofs.BudgetLedger.ChargeLemmas
import Krepi.Proofs.BudgetLedger.ReplenishLemmas
import Krepi.Proofs.BudgetLedger.LendLemmas
import Krepi.Proofs.BudgetLedger.WithdrawLemmas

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

Every theorem here is proved, as a restatement of lemmas of the helper
modules below `Krepi.Proofs.BudgetLedger` (`InitLemmas`, `AdmissionLemmas`,
`ConditionalLemmas`, `ChargeLemmas`, `ReplenishLemmas`, `LendLemmas` and
`WithdrawLemmas`). No proof module imports this one; lemmas that several
proof modules share go into modules of their own that hold no registered
theorem. Mathlib is imported so that the gate counts the heartbeats of each
theorem. No feature document covers the component, so the theorems name no
feature ID.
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
public theorem chargeWellFormed : ChargeWellFormed :=
  fun _ _ hw ⟨_, _, _, _, h⟩ => charge_wellFormed hw h

/-- Proves `ChargeConserved`. -/
public theorem chargeConserved : ChargeConserved :=
  fun _ _ hw hh ⟨_, _, _, _, h⟩ => (charge_keeps hw hh h).2.1

/-- Proves `ChargeHoldingsByClass`. -/
public theorem chargeHoldingsByClass : ChargeHoldingsByClass :=
  fun _ _ hw hh ⟨_, _, _, _, h⟩ => (charge_keeps hw hh h).2.2.1

/-- Proves `ChargeLoansShaped`. -/
public theorem chargeLoansShaped : ChargeLoansShaped :=
  fun _ _ hw hh ⟨_, _, _, _, h⟩ => (charge_keeps hw hh h).2.2.2.1

/-- Proves `ChargeUnallocatedShaped`. -/
public theorem chargeUnallocatedShaped : ChargeUnallocatedShaped :=
  fun _ _ hw hh ⟨_, _, _, _, h⟩ => (charge_keeps hw hh h).2.2.2.2.1

/-- Proves `ChargePendingZero`. -/
public theorem chargePendingZero : ChargePendingZero :=
  fun _ _ hw hh ⟨_, _, _, _, h⟩ => (charge_keeps hw hh h).2.2.2.2.2

/-- Proves `ReplenishWellFormed`. -/
public theorem replenishWellFormed : ReplenishWellFormed :=
  fun _ _ hw ⟨_, _, h⟩ => replenish_wellFormed hw h

/-- Proves `ReplenishConserved`. -/
public theorem replenishConserved : ReplenishConserved :=
  fun _ _ hw hh ⟨_, _, h⟩ => (replenish_keeps hw hh h).2.1

/-- Proves `ReplenishHoldingsByClass`. -/
public theorem replenishHoldingsByClass : ReplenishHoldingsByClass :=
  fun _ _ hw hh ⟨_, _, h⟩ => (replenish_keeps hw hh h).2.2.1

/-- Proves `ReplenishLoansShaped`. -/
public theorem replenishLoansShaped : ReplenishLoansShaped :=
  fun _ _ hw hh ⟨_, _, h⟩ => (replenish_keeps hw hh h).2.2.2.1

/-- Proves `ReplenishUnallocatedShaped`. -/
public theorem replenishUnallocatedShaped : ReplenishUnallocatedShaped :=
  fun _ _ hw hh ⟨_, _, h⟩ => (replenish_keeps hw hh h).2.2.2.2.1

/-- Proves `ReplenishPendingZero`. -/
public theorem replenishPendingZero : ReplenishPendingZero :=
  fun _ _ hw hh ⟨_, _, h⟩ => (replenish_keeps hw hh h).2.2.2.2.2

/-- Proves `LendWellFormed`. -/
public theorem lendWellFormed : LendWellFormed := fun _ _ hw ⟨_, _, h⟩ => lend_wellFormed hw h

/-- Proves `LendConserved`. -/
public theorem lendConserved : LendConserved := fun _ _ hw hh ⟨_, _, h⟩ => (lend_keeps hw hh h).2.1

/-- Proves `LendHoldingsByClass`. -/
public theorem lendHoldingsByClass : LendHoldingsByClass :=
  fun _ _ hw hh ⟨_, _, h⟩ => (lend_keeps hw hh h).2.2.1

/-- Proves `LendLoansShaped`. -/
public theorem lendLoansShaped : LendLoansShaped :=
  fun _ _ hw hh ⟨_, _, h⟩ => (lend_keeps hw hh h).2.2.2.1

/-- Proves `LendUnallocatedShaped`. -/
public theorem lendUnallocatedShaped : LendUnallocatedShaped :=
  fun _ _ hw hh ⟨_, _, h⟩ => (lend_keeps hw hh h).2.2.2.2.1

/-- Proves `LendPendingZero`. -/
public theorem lendPendingZero : LendPendingZero :=
  fun _ _ hw hh ⟨_, _, h⟩ => (lend_keeps hw hh h).2.2.2.2.2

/-- Proves `WithdrawWellFormed`. -/
public theorem withdrawWellFormed : WithdrawWellFormed :=
  fun _ _ hw ⟨_, _, h⟩ => withdraw_wellFormed hw h

/-- Proves `WithdrawConserved`. -/
public theorem withdrawConserved : WithdrawConserved :=
  fun _ _ hw hh ⟨_, _, h⟩ => (withdraw_keeps hw hh h).2.1

/-- Proves `WithdrawHoldingsByClass`. -/
public theorem withdrawHoldingsByClass : WithdrawHoldingsByClass :=
  fun _ _ hw hh ⟨_, _, h⟩ => (withdraw_keeps hw hh h).2.2.1

/-- Proves `WithdrawLoansShaped`. -/
public theorem withdrawLoansShaped : WithdrawLoansShaped :=
  fun _ _ hw hh ⟨_, _, h⟩ => (withdraw_keeps hw hh h).2.2.2.1

/-- Proves `WithdrawUnallocatedShaped`. -/
public theorem withdrawUnallocatedShaped : WithdrawUnallocatedShaped :=
  fun _ _ hw hh ⟨_, _, h⟩ => (withdraw_keeps hw hh h).2.2.2.2.1

/-- Proves `WithdrawPendingZero`. -/
public theorem withdrawPendingZero : WithdrawPendingZero :=
  fun _ _ hw hh ⟨_, _, h⟩ => (withdraw_keeps hw hh h).2.2.2.2.2

/-- Proves `AdmitRootBounded`. -/
public theorem admitRootBounded : AdmitRootBounded :=
  fun _ _ _ _ _ hb ht h => admitRoot_bounded hb ht h

/-- Proves `AdmitBounded`. -/
public theorem admitBounded : AdmitBounded := fun _ _ _ _ _ _ _ _ _ hb ht h => admit_bounded hb ht h

/-- Proves `ReleaseBounded`. -/
public theorem releaseBounded : ReleaseBounded := fun _ _ _ _ _ _ hb ht h => release_bounded hb ht h

/-- Proves `ChargeBounded`. -/
public theorem chargeBounded : ChargeBounded :=
  fun _ _ _ _ _ _ _ hb ht hE hs hos _ hcs _ htc h =>
    charge_bounded hb ht hE hs hos hcs htc h

/-- Proves `ReplenishBounded`. -/
public theorem replenishBounded : ReplenishBounded :=
  fun _ _ _ _ _ hb ht h => replenish_bounded hb ht h

/-- Proves `LendBounded`. -/
public theorem lendBounded : LendBounded := fun _ _ _ _ _ hb h => lend_bounded hb h

/-- Proves `WithdrawBounded`. -/
public theorem withdrawBounded : WithdrawBounded := fun _ _ _ _ _ hb h => withdraw_bounded hb h

/-- Proves `AdmitConservedIf`. -/
public theorem admitConservedIf : AdmitConservedIf :=
  fun _ _ _ _ _ _ _ _ hw hh hcd hz h =>
    admit_conserved_if hw hh hcd hz h

/-- Proves `ReleaseConservedIf`. -/
public theorem releaseConservedIf : ReleaseConservedIf :=
  fun _ _ _ _ _ hw hh hod h => release_conserved_if hw hh hod h

/-- Proves `ReleaseHoldingsByClassIf`. -/
public theorem releaseHoldingsByClassIf : ReleaseHoldingsByClassIf :=
  fun _ _ _ _ _ _ hh _ hcls h =>
    release_holdingsByClass_if hh hcls h

/-- Proves `ReplenishedIsBoundaries`. -/
public theorem replenishedIsBoundaries : ReplenishedIsBoundaries := replenished_eq_boundaries

/-- Proves `DebtTerminates`. -/
public theorem debtTerminates : DebtTerminates :=
  fun _ _ hb => ⟨debtOf_oneBoundary_lt hb, debtOf_boundaries_ceil hb⟩

end Krepi.Proofs.BudgetLedger.Invariants
