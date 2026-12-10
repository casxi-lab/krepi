module

public import Krepi.Statements.Objects.Quota
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.Refinement.QuotaRecordLemmas

/-!
# Objects: refinement of the quota records

One theorem for each statement of `Krepi.Statements.Objects.Quota`,
whose type is exactly that statement.

Every theorem here is proved, each a restatement of a lemma of the helper
module `QuotaRecordLemmas` (below `Krepi.Proofs.Objects.Refinement`), and
`verification/statements.json` registers it as `proved`. Mathlib is
imported so that the gate counts the heartbeats of each theorem.
-/

namespace Krepi.Proofs.Objects.Refinement.Quota

open Krepi.Statements.Objects Krepi.Proofs.Objects.Refinement

/-- Proves `QuotaRecordCheck`. Feature: `krepi.kernel.object-table`. -/
public theorem quotaRecordCheck : QuotaRecordCheck := fun _ record item n =>
  quota_check_spec record item n

/-- Proves `QuotaRecordCharge`. Feature: `krepi.kernel.object-table`. -/
public theorem quotaRecordCharge : QuotaRecordCharge := fun _ record item n cls =>
  quota_charge_spec record item n cls

/-- Proves `QuotaRecordCredit`. Feature: `krepi.kernel.object-table`. -/
public theorem quotaRecordCredit : QuotaRecordCredit := fun _ record item n cls =>
  quota_credit_spec record item n cls

/-- Proves `QuotaRecordSplit`. Feature: `krepi.kernel.object-table`. -/
public theorem quotaRecordSplit : QuotaRecordSplit := fun _ parent child item share =>
  quota_split_spec parent child item share

/-- Proves `QuotaRecordMerge`. Feature: `krepi.kernel.object-table`. -/
public theorem quotaRecordMerge : QuotaRecordMerge := fun _ parent child =>
  quota_merge_spec parent child

/-- Proves `QuotaRecordStartRoot`. Feature: `krepi.kernel.object-table`. -/
public theorem quotaRecordStartRoot : QuotaRecordStartRoot := fun _ record limits =>
  quota_start_root_spec record limits

/-- Proves `QuotaRecordUsage`. Feature: `krepi.kernel.object-table`. -/
public theorem quotaRecordUsage : QuotaRecordUsage := fun _ record item =>
  quota_usage_spec record item

end Krepi.Proofs.Objects.Refinement.Quota
