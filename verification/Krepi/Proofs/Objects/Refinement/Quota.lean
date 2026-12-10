module

public import Krepi.Statements.Objects.Quota
import Mathlib.Util.CountHeartbeats

/-!
# Objects: refinement of the quota records

One theorem for each statement of `Krepi.Statements.Objects.Quota`,
whose type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. Mathlib is imported so that the gate counts the heartbeats of
each theorem.
-/

namespace Krepi.Proofs.Objects.Refinement.Quota

open Krepi.Statements.Objects

/-- Proves `QuotaRecordCheck`. Feature: `krepi.kernel.object-table`. -/
public theorem quotaRecordCheck : QuotaRecordCheck := by
  sorry

/-- Proves `QuotaRecordCharge`. Feature: `krepi.kernel.object-table`. -/
public theorem quotaRecordCharge : QuotaRecordCharge := by
  sorry

/-- Proves `QuotaRecordCredit`. Feature: `krepi.kernel.object-table`. -/
public theorem quotaRecordCredit : QuotaRecordCredit := by
  sorry

/-- Proves `QuotaRecordSplit`. Feature: `krepi.kernel.object-table`. -/
public theorem quotaRecordSplit : QuotaRecordSplit := by
  sorry

/-- Proves `QuotaRecordMerge`. Feature: `krepi.kernel.object-table`. -/
public theorem quotaRecordMerge : QuotaRecordMerge := by
  sorry

/-- Proves `QuotaRecordStartRoot`. Feature: `krepi.kernel.object-table`. -/
public theorem quotaRecordStartRoot : QuotaRecordStartRoot := by
  sorry

/-- Proves `QuotaRecordUsage`. Feature: `krepi.kernel.object-table`. -/
public theorem quotaRecordUsage : QuotaRecordUsage := by
  sorry

end Krepi.Proofs.Objects.Refinement.Quota
