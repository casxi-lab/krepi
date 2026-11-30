module

public import Krepi.SpecTests.BudgetLedger.Stp
import Mathlib.Util.CountHeartbeats

/-!
# Budget ledger: proofs of the specification tests

One theorem for each specification test of
`Krepi.SpecTests.BudgetLedger.Stp`, whose type is exactly that test, in the
order of that module: for each requirement, LEDG-R01 to LEDG-R09, the input
that the specification accepts and the input that it rejects.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.BudgetLedger.Stp

open Krepi.SpecTests.BudgetLedger

/-- Proves `LedgerAccepted`. -/
public theorem ledgerAccepted : LedgerAccepted := by
  sorry

/-- Proves `LedgerRejected`. -/
public theorem ledgerRejected : LedgerRejected := by
  sorry

/-- Proves `ClassesAccepted`. -/
public theorem classesAccepted : ClassesAccepted := by
  sorry

/-- Proves `ClassesRejected`. -/
public theorem classesRejected : ClassesRejected := by
  sorry

/-- Proves `ChargingAccepted`. -/
public theorem chargingAccepted : ChargingAccepted := by
  sorry

/-- Proves `ChargingRejected`. -/
public theorem chargingRejected : ChargingRejected := by
  sorry

/-- Proves `ReplenishmentAccepted`. -/
public theorem replenishmentAccepted : ReplenishmentAccepted := by
  sorry

/-- Proves `ReplenishmentRejected`. -/
public theorem replenishmentRejected : ReplenishmentRejected := by
  sorry

/-- Proves `AdmissionAccepted`. -/
public theorem admissionAccepted : AdmissionAccepted := by
  sorry

/-- Proves `AdmissionRejected`. -/
public theorem admissionRejected : AdmissionRejected := by
  sorry

/-- Proves `LendingAccepted`. -/
public theorem lendingAccepted : LendingAccepted := by
  sorry

/-- Proves `LendingRejected`. -/
public theorem lendingRejected : LendingRejected := by
  sorry

/-- Proves `CpuTimeAccepted`. -/
public theorem cpuTimeAccepted : CpuTimeAccepted := by
  sorry

/-- Proves `CpuTimeRejected`. -/
public theorem cpuTimeRejected : CpuTimeRejected := by
  sorry

/-- Proves `TimeAccepted`. -/
public theorem timeAccepted : TimeAccepted := by
  sorry

/-- Proves `TimeRejected`. -/
public theorem timeRejected : TimeRejected := by
  sorry

/-- Proves `NoChangeAccepted`. -/
public theorem noChangeAccepted : NoChangeAccepted := by
  sorry

/-- Proves `NoChangeRejected`. -/
public theorem noChangeRejected : NoChangeRejected := by
  sorry

end Krepi.Proofs.BudgetLedger.Stp
