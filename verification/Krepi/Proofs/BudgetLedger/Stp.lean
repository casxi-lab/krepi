module

public import Krepi.SpecTests.BudgetLedger.Stp
import Mathlib.Util.CountHeartbeats

/-!
# Budget ledger: proofs of the specification tests

One theorem for each specification test of
`Krepi.SpecTests.BudgetLedger.Stp`, whose type is exactly that test, in the
order of that module: for each requirement, LEDG-R01 to LEDG-R09, the input
that the specification accepts and the input that it rejects.

Every theorem here is proved: each test is a closed proposition, which one
kernel decision evaluates, one decision for each theorem. No proof module
imports this one; lemmas that several proof modules share go into modules of
their own that hold no registered theorem. Mathlib is imported so that the
gate counts the heartbeats of each theorem. No feature document covers the
component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.BudgetLedger.Stp

open Krepi.SpecTests.BudgetLedger

/-- Equality of two `Except` values, decided by their constructors and
payloads, so that the kernel decides the tests that compare results; Lean
core has no such instance. -/
local instance instDecidableEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α)
  | .ok a, .ok b => if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.ok.inj e)
  | .error a, .error b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.error.inj e)
  | .ok _, .error _ => isFalse nofun
  | .error _, .ok _ => isFalse nofun

/-- Proves `LedgerAccepted`. -/
public theorem ledgerAccepted : LedgerAccepted := by
  unfold LedgerAccepted; decide +kernel

/-- Proves `LedgerRejected`. -/
public theorem ledgerRejected : LedgerRejected := by
  unfold LedgerRejected; decide +kernel

/-- Proves `ClassesAccepted`. -/
public theorem classesAccepted : ClassesAccepted := by
  unfold ClassesAccepted; decide +kernel

/-- Proves `ClassesRejected`. -/
public theorem classesRejected : ClassesRejected := by
  unfold ClassesRejected; decide +kernel

/-- Proves `ChargingAccepted`. -/
public theorem chargingAccepted : ChargingAccepted := by
  unfold ChargingAccepted; decide +kernel

/-- Proves `ChargingRejected`. -/
public theorem chargingRejected : ChargingRejected := by
  unfold ChargingRejected; decide +kernel

/-- Proves `ReplenishmentAccepted`. -/
public theorem replenishmentAccepted : ReplenishmentAccepted := by
  unfold ReplenishmentAccepted; decide +kernel

/-- Proves `ReplenishmentRejected`. -/
public theorem replenishmentRejected : ReplenishmentRejected := by
  unfold ReplenishmentRejected; decide +kernel

/-- Proves `AdmissionAccepted`. -/
public theorem admissionAccepted : AdmissionAccepted := by
  unfold AdmissionAccepted; decide +kernel

/-- Proves `AdmissionRejected`. -/
public theorem admissionRejected : AdmissionRejected := by
  unfold AdmissionRejected; decide +kernel

/-- Proves `LendingAccepted`. -/
public theorem lendingAccepted : LendingAccepted := by
  unfold LendingAccepted; decide +kernel

/-- Proves `LendingRejected`. -/
public theorem lendingRejected : LendingRejected := by
  unfold LendingRejected; decide +kernel

/-- Proves `CpuTimeAccepted`. -/
public theorem cpuTimeAccepted : CpuTimeAccepted := by
  unfold CpuTimeAccepted; decide +kernel

/-- Proves `CpuTimeRejected`. -/
public theorem cpuTimeRejected : CpuTimeRejected := by
  unfold CpuTimeRejected; decide +kernel

/-- Proves `TimeAccepted`. -/
public theorem timeAccepted : TimeAccepted := by
  unfold TimeAccepted; decide +kernel

/-- Proves `TimeRejected`. -/
public theorem timeRejected : TimeRejected := by
  unfold TimeRejected; decide +kernel

/-- Proves `NoChangeAccepted`. -/
public theorem noChangeAccepted : NoChangeAccepted := by
  unfold NoChangeAccepted; decide +kernel

/-- Proves `NoChangeRejected`. -/
public theorem noChangeRejected : NoChangeRejected := by
  unfold NoChangeRejected; decide +kernel

end Krepi.Proofs.BudgetLedger.Stp
