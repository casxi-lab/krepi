module

public import Krepi.Statements.Objects.Representation

/-!
# Objects: refinement of the quota records

One statement for each function of line 98 and of `usage` of line 100 of
the entry table of the contract
(`docs/domains/objects-capabilities/objects/contract.md`):
`QuotaRecord::check`, `charge`, `credit`, `split`, `merge`, `start_root` and
`usage`. For every input of its machine widths the function returns, and its
result agrees with that of its function of `Krepi.Spec.Objects` through the
representation of `Krepi.Statements.Objects.Representation`, the same error
with the same priority included. `check` and `usage` write nothing; the
write entries return the records that stand for those that their
specification gives, and on a failure the records unchanged. The entries
compare a sum with a limit as the room that the limit leaves and check every
result that could leave 64 bits, so they take no premise on their records.
The theorems below `Krepi.Proofs.Objects.Refinement` prove them.
-/

@[expose] public section

open Aeneas
open Aeneas.Std (U64)
open KrepiGen.Objects
open Krepi.Spec.Objects

namespace Krepi.Statements.Objects

/-- `QuotaRecord::check(item, n)`: success exactly when `QuotaRecord.check`
succeeds, and its error otherwise.
Feature: `krepi.kernel.object-table`. -/
def QuotaRecordCheck : Prop :=
  Usize64 →
  ∀ (record : objects.QuotaRecord) (item : objects.QuotaItem) (n : U64),
    objects.quota.QuotaRecord.check record item n ⦃ r =>
      Agrees (fun _ _ => True) errorOf r ((recordOf record).check (itemOf item) (word64 n)) ⦄

/-- `QuotaRecord::charge(item, n, class)`: the record of `QuotaRecord.charge`,
or its error with the record unchanged.
Feature: `krepi.kernel.object-table`. -/
def QuotaRecordCharge : Prop :=
  Usize64 →
  ∀ (record : objects.QuotaRecord) (item : objects.QuotaItem) (n : U64)
    (cls : objects.AllocClass),
    objects.quota.QuotaRecord.charge record item n cls ⦃ r record' =>
      Writes (recordOf · = ·) (fun _ _ => True) (errorOf · = ·) record r record'
        (((recordOf record).charge (itemOf item) (word64 n) (classOf cls)).map (·, ())) ⦄

/-- `QuotaRecord::credit(item, n, class)`: the record of `QuotaRecord.credit`,
or its error with the record unchanged.
Feature: `krepi.kernel.object-table`. -/
def QuotaRecordCredit : Prop :=
  Usize64 →
  ∀ (record : objects.QuotaRecord) (item : objects.QuotaItem) (n : U64)
    (cls : objects.AllocClass),
    objects.quota.QuotaRecord.credit record item n cls ⦃ r record' =>
      Writes (recordOf · = ·) (fun _ _ => True) (errorOf · = ·) record r record'
        (((recordOf record).credit (itemOf item) (word64 n) (classOf cls)).map (·, ())) ⦄

/-- `QuotaRecord::split(child, item, share)`: the parent's and the child's
records of `QuotaRecord.split`, or its error with both unchanged.
Feature: `krepi.kernel.object-table`. -/
def QuotaRecordSplit : Prop :=
  Usize64 →
  ∀ (parent child : objects.QuotaRecord) (item : objects.SplitItem) (share : U64),
    objects.quota.QuotaRecord.split parent child item share ⦃ r parent' child' =>
      Writes (fun (p, c) (P, C) => recordOf p = P ∧ recordOf c = C) (fun _ _ => True)
        (errorOf · = ·) (parent, child) r (parent', child')
        (((recordOf parent).split (recordOf child) (splitItemOf item) (word64 share)).map
          (·, ())) ⦄

/-- `QuotaRecord::merge(child)`: the parent's and the child's records of
`QuotaRecord.merge`, or its error with both unchanged.
Feature: `krepi.kernel.object-table`. -/
def QuotaRecordMerge : Prop :=
  Usize64 →
  ∀ parent child : objects.QuotaRecord,
    objects.quota.QuotaRecord.merge parent child ⦃ r parent' child' =>
      Writes (fun (p, c) (P, C) => recordOf p = P ∧ recordOf c = C) (fun _ _ => True)
        (errorOf · = ·) (parent, child) r (parent', child')
        (((recordOf parent).merge (recordOf child)).map (·, ())) ⦄

/-- `QuotaRecord::start_root(limits)`: the record of `QuotaRecord.startRoot`,
or its error with the record unchanged.
Feature: `krepi.kernel.object-table`. -/
def QuotaRecordStartRoot : Prop :=
  Usize64 →
  ∀ (record : objects.QuotaRecord) (limits : objects.Limits),
    objects.quota.QuotaRecord.start_root record limits ⦃ r record' =>
      Writes (recordOf · = ·) (fun _ _ => True) (errorOf · = ·) record r record'
        (((recordOf record).startRoot (limitsOf limits)).map (·, ())) ⦄

/-- `QuotaRecord::usage(item)`: the limit and the usages of
`QuotaRecord.usage`.
Feature: `krepi.kernel.object-table`. -/
def QuotaRecordUsage : Prop :=
  Usize64 →
  ∀ (record : objects.QuotaRecord) (item : objects.QuotaItem),
    objects.quota.QuotaRecord.usage record item ⦃ q =>
      itemQuotaOf q = (recordOf record).usage (itemOf item) ⦄

end Krepi.Statements.Objects
