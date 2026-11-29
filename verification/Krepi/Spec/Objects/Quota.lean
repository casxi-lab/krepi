module

public import Krepi.Spec.Objects.Basic

/-!
# Objects: quota records

`QuotaRecord::check`, `charge`, `credit`, `split`, `merge`, `start_root` and
`usage` of rows 6 and 8 of the contract's entry table
(`docs/domains/objects-capabilities/objects/contract.md`), with the rules of
`Metadata quotas`, `Errors` and `Check and execute`.

A quota record holds, for each of the seven items, a limit, an ordinary
usage and a control usage, each of 64 bits. The entries are functions of the
records that they take, the copies in a write set: `check` and `usage` read
one record, `charge`, `credit` and `start_root` change one, and `split` and
`merge` change two. Each checks in the order of its rule and returns the
error of the first broken rule and nothing else, so a refused call changes
no record.

The contract bounds the usages and the sums of limits by the capacities, so
on the records that the entries of the kernel reach no value leaves 64 bits.
The entries are stated for every pair of records, and three results could
leave 64 bits there: a control charge, which no limit bounds; the child's
limit that a split raises; and the parent's limit that a merge raises. Each
refuses then, with the error that its row already gives for its other rule:
`QuotaExceeded` for `charge` and `split`, `InvalidState` for `merge`.
Comparisons are on the exact values.
-/

@[expose] public section

namespace Krepi.Spec.Objects

/-! ## Records -/

/-- The limit, the ordinary usage and the control usage of one item. -/
structure ItemQuota where
  limit : UInt64
  ordinary : UInt64
  control : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- The usage of an item, ordinary and control together, exact. -/
def ItemQuota.used (q : ItemQuota) : Nat := q.ordinary.toNat + q.control.toNat

/-- An item with every limit and usage 0. -/
def ItemQuota.zero : ItemQuota := ⟨0, 0, 0⟩

/-- `objects::QuotaRecord`: the limit and the two usages of each of the seven
items (`Metadata quotas`, Records). -/
structure QuotaRecord where
  items : PerItem ItemQuota
  deriving DecidableEq, Repr

/-- The record with every limit and usage 0: the record that
`ObjectTable::new` writes for the kernel domain, and the record of a slot
that holds no process. -/
def QuotaRecord.zero : QuotaRecord := ⟨PerItem.const ItemQuota.zero⟩

instance : Inhabited QuotaRecord := ⟨QuotaRecord.zero⟩

/-- The limit and usages of an item. -/
def QuotaRecord.get (r : QuotaRecord) (i : Item) : ItemQuota := r.items.get i

/-- The record with the limit and usages of item `i` replaced. -/
def QuotaRecord.set (r : QuotaRecord) (i : Item) (q : ItemQuota) : QuotaRecord :=
  ⟨r.items.set i q⟩

/-- The starting state of the record of a process, which `occupy` of its
process slot writes: every limit and usage 0, except the capability slots,
whose limit is `capability_slots`, and the page-table pages, whose limit and
ordinary usage are the tables of one table pool (`Metadata quotas`,
Starting state). -/
def QuotaRecord.start (capabilitySlots tablePool : UInt64) : QuotaRecord :=
  (QuotaRecord.zero.set .capabilitySlots ⟨capabilitySlots, 0, 0⟩).set .pageTables
    ⟨tablePool, tablePool, 0⟩

/-! ## The read entries -/

/-- `QuotaRecord::check(record, item, n)`: `QuotaExceeded` when the ordinary
usage plus `n` exceeds the limit. It writes nothing. -/
def QuotaRecord.check (r : QuotaRecord) (i : Item) (n : UInt64) : Except ObjectError Unit :=
  let q := r.get i
  if q.ordinary.toNat + n.toNat ≤ q.limit.toNat then .ok () else .error .quotaExceeded

/-- `QuotaRecord::usage(record, item)`: the limit, the ordinary usage and the
control usage of the item. It writes nothing and has no error. -/
def QuotaRecord.usage (r : QuotaRecord) (i : Item) : ItemQuota := r.get i

/-! ## The write entries -/

/-- `QuotaRecord::charge(record, item, n, class)`: adds `n` to the ordinary
usage, refusing with `QuotaExceeded` as `check` does, or, for the control
class, to the control usage, which no limit bounds; a control usage that
would leave 64 bits is `QuotaExceeded` as well. -/
def QuotaRecord.charge (r : QuotaRecord) (i : Item) (n : UInt64) :
    AllocClass → Except ObjectError QuotaRecord
  | .ordinary => do
    r.check i n
    let q := r.get i
    pure (r.set i { q with ordinary := q.ordinary + n })
  | .control =>
    let q := r.get i
    if q.control.toNat + n.toNat < 2 ^ 64 then .ok (r.set i { q with control := q.control + n })
    else .error .quotaExceeded

/-- `QuotaRecord::credit(record, item, n, class)`: takes `n` from the usage
of the class, refusing with `InvalidState` when that usage is smaller than
`n`. -/
def QuotaRecord.credit (r : QuotaRecord) (i : Item) (n : UInt64) :
    AllocClass → Except ObjectError QuotaRecord
  | .ordinary =>
    let q := r.get i
    if n.toNat ≤ q.ordinary.toNat then .ok (r.set i { q with ordinary := q.ordinary - n })
    else .error .invalidState
  | .control =>
    let q := r.get i
    if n.toNat ≤ q.control.toNat then .ok (r.set i { q with control := q.control - n })
    else .error .invalidState

/-- `QuotaRecord::split(parent, child, item, share)`: lowers the parent's
limit of a split item by the share and raises the child's by it, a transfer
of limit and no usage of the parent. It refuses with `QuotaExceeded` when the
share exceeds the parent's limit less its ordinary usage, or when the child's
limit would leave 64 bits. -/
def QuotaRecord.split (parent child : QuotaRecord) (i : SplitItem) (share : UInt64) :
    Except ObjectError (QuotaRecord × QuotaRecord) :=
  let p := parent.get i.item
  let c := child.get i.item
  if p.limit.toNat < p.ordinary.toNat + share.toNat then .error .quotaExceeded
  else if 2 ^ 64 ≤ c.limit.toNat + share.toNat then .error .quotaExceeded
  else .ok (parent.set i.item { p with limit := p.limit - share },
    child.set i.item { c with limit := c.limit + share })

/-- `QuotaRecord::merge(parent, child)`: adds the child's limits of the five
split items to the parent's and leaves the child's at 0, the limits returning
to the parent. It refuses with `InvalidState` while a usage, ordinary or
control, of the child in one of these items is not 0, or when a limit of the
parent would leave 64 bits. -/
def QuotaRecord.merge (parent child : QuotaRecord) :
    Except ObjectError (QuotaRecord × QuotaRecord) :=
  if SplitItem.all.any (fun i => (child.get i.item).used ≠ 0) then .error .invalidState
  else if SplitItem.all.any (fun i =>
      2 ^ 64 ≤ (parent.get i.item).limit.toNat + (child.get i.item).limit.toNat) then
    .error .invalidState
  else
    .ok (SplitItem.all.foldl (fun r i =>
        let q := r.get i.item
        r.set i.item { q with limit := q.limit + (child.get i.item).limit }) parent,
      SplitItem.all.foldl (fun r i =>
        let q := r.get i.item
        r.set i.item { q with limit := 0 }) child)

/-- `QuotaRecord::start_root(record, limits)`: writes the root's starting
limits of the five split items into its record, after `occupy` has set the
starting state. It refuses with `InvalidState` unless the limit and both
usages of each of the five items are 0. -/
def QuotaRecord.startRoot (r : QuotaRecord) (l : Limits) : Except ObjectError QuotaRecord :=
  if SplitItem.all.all (fun i => r.get i.item == ItemQuota.zero) then
    .ok (SplitItem.all.foldl (fun r' i => r'.set i.item { r'.get i.item with limit := l.get i }) r)
  else .error .invalidState

end Krepi.Spec.Objects
