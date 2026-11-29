module

public import Krepi.Spec.Objects.Table

/-!
# Objects: write-set transactions

`WriteSet::stage`, `commit` and `discard` of row 7 of the contract's entry
table (`docs/domains/objects-capabilities/objects/contract.md`), and the
entries `ObjectTable::occupy` and `release` of row 5 on the copies of a
write set, with the rules of `Write-set transactions`, `Errors` and
`Check and execute`.

The write-set buffer of a CPU holds at most $W$ = 64 items, each a key and
its copy, in the order in which they were staged. A key names a slot of a
pool, the counts of a pool, the record of the kernel domain, or an item of
another component, such as a capability entry or the queue links of a
thread, which this component does not interpret: the key of another
component takes room in the buffer and holds no copy here. A slot of the
process pool holds the quota record of its process, so the key of a process
slot is also the key of that record.

- `stage` copies the item of a key from the table into the buffer. Of a key
  that the buffer holds already it keeps the first copy; of a new key in a
  full buffer it refuses with `WriteSetFull`. A key that names no item of
  the table, a slot beyond its pool, is staged without a copy.
- `occupy` and `release` find the copies of their slot and of the counts of
  its pool in the buffer and change only those copies; a copy that the
  buffer does not hold is `InvalidState`, the state of an item that a write
  entry needs, a call that no composing entry makes. The quota entries of
  `Krepi.Spec.Objects.Quota` are functions of the records, which a
  composing entry takes from the copies and puts back (`WriteSet.withRecord`,
  `WriteSet.withRecords`).
- `commit` writes every copy back, empties the buffer and increases the
  audit counters of the committing CPU. The keys of a buffer are distinct,
  so the write-back stores them in any order with the same result. It
  cannot fail, except at a fault-injection point of a test build, which the
  argument `armed` stands for: it is `InjectedFault`, and the buffer is
  discarded with the table and the counters as they were. A production
  build has no injection point and passes `false`.
- `discard` empties the buffer without writing.

The buffer is per-CPU and empty before and after every entry of the core, so
the result of `commit` gives the table and the counters, and the buffer
after it is the empty buffer whichever its outcome. The audit counters of a
CPU count committed operations only: for each pool, the slots occupied and
the slots released, a release that retires a slot included, which `commit`
reads from the copies, a copy of an allocated slot over a free one and a
copy of a free or retired slot over an allocated one. They are 64 bits and
wrap after $2^{64} - 1$ increases.
-/

@[expose] public section

namespace Krepi.Spec.Objects

/-! ## Keys and copies -/

/-- The key of an item of a write set (`Write-set transactions`, Checks
first): a slot by its pool and slot number, the counts of a pool, the record
of the kernel domain, or an item of another component by a number that that
component gives. -/
inductive Key where
  | slot (p : Pool) (i : Nat)
  | counts (p : Pool)
  | kernel
  | other (k : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The copy of an item: a slot, the counts of a pool, the record of the
kernel domain, or no copy, for a key of another component or a slot beyond
its pool. -/
inductive Copy where
  | slot (s : Slot)
  | counts (c : Counts)
  | record (r : QuotaRecord)
  | none
  deriving DecidableEq, Repr, Inhabited

/-- `objects::WriteSet`: the keys and copies of the buffer, in the order in
which they were staged. -/
structure WriteSet where
  entries : List (Key × Copy)
  deriving DecidableEq, Repr, Inhabited

/-- The empty buffer, as before and after every entry. -/
def WriteSet.empty : WriteSet := ⟨[]⟩

/-- The keys of the buffer. -/
def WriteSet.keys (ws : WriteSet) : List Key := ws.entries.map (·.1)

/-- The copy of a key, none when the buffer does not hold the key. -/
def WriteSet.find? (ws : WriteSet) (k : Key) : Option Copy :=
  (ws.entries.find? (·.1 == k)).map (·.2)

/-- The buffer with the copy of key `k` replaced by `c`; nothing changes when
the buffer does not hold the key. -/
def WriteSet.update (ws : WriteSet) (k : Key) (c : Copy) : WriteSet :=
  ⟨ws.entries.map fun e => if e.1 == k then (k, c) else e⟩

/-- The copy of slot `i` of pool `p`, when the buffer holds it. -/
def WriteSet.slot? (ws : WriteSet) (p : Pool) (i : Nat) : Option Slot :=
  match ws.find? (.slot p i) with
  | some (.slot s) => some s
  | _ => none

/-- The copy of the counts of pool `p`, when the buffer holds it. -/
def WriteSet.counts? (ws : WriteSet) (p : Pool) : Option Counts :=
  match ws.find? (.counts p) with
  | some (.counts c) => some c
  | _ => none

/-- The copy of the quota record of a key: the record of the kernel domain,
or the record of the process in the copy of a process slot. -/
def WriteSet.record? (ws : WriteSet) (k : Key) : Option QuotaRecord :=
  match k, ws.find? k with
  | .kernel, some (.record r) => some r
  | .slot .process _, some (.slot s) => some s.record
  | _, _ => none

/-- The buffer with the copy of the quota record of key `k` replaced by `r`;
nothing changes when the buffer holds no record for the key. -/
def WriteSet.setRecord (ws : WriteSet) (k : Key) (r : QuotaRecord) : WriteSet :=
  match k, ws.find? k with
  | .kernel, some (.record _) => ws.update k (.record r)
  | .slot .process _, some (.slot s) => ws.update k (.slot { s with record := r })
  | _, _ => ws

/-! ## Staging and discarding -/

/-- The item of a key in the table, as `stage` copies it. -/
def ObjectTable.item (t : ObjectTable) : Key → Copy
  | .slot p i =>
    match t.slot? p i with
    | some s => .slot s
    | none => .none
  | .counts p => .counts (t.counts p)
  | .kernel => .record t.kernel
  | .other _ => .none

/-- `WriteSet::stage(key)`: copies the item of the key from the table into
the buffer. It keeps the first copy of a key that the buffer holds already,
and refuses a new key in a buffer of $W$ items with `WriteSetFull`; it checks
the room before it copies. -/
def WriteSet.stage (ws : WriteSet) (t : ObjectTable) (k : Key) : Except ObjectError WriteSet :=
  if ws.keys.contains k then .ok ws
  else if W ≤ ws.entries.length then .error .writeSetFull
  else .ok ⟨ws.entries ++ [(k, t.item k)]⟩

/-- The keys staged one after the other, in their order. -/
def WriteSet.stageAll (ws : WriteSet) (t : ObjectTable) : List Key → Except ObjectError WriteSet
  | [] => .ok ws
  | k :: ks => do
    let ws' ← ws.stage t k
    ws'.stageAll t ks

/-- `WriteSet::discard`: the empty buffer, without a write. It cannot fail. -/
def WriteSet.discard (_ : WriteSet) : WriteSet := .empty

/-! ## Audit counters and commit -/

/-- The audit counts of one pool: the slots occupied and the slots released
by committed write sets. -/
structure AuditCounts where
  occupied : UInt64
  released : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- The audit counters of one CPU, a set for each pool. -/
abbrev Audit := PerPool AuditCounts

/-- The audit counters at boot, all 0. -/
def Audit.zero : Audit := PerPool.const ⟨0, 0⟩

/-- The audit counters after the write-back of the copy `c` of key `k` over
the table `t`: one more occupied slot of the pool for an allocated copy of a
free slot, one more released for a free or retired copy of an allocated
slot. -/
def Audit.count (a : Audit) (t : ObjectTable) (k : Key) (c : Copy) : Audit :=
  match k, c with
  | .slot p i, .slot s' =>
    match t.slot? p i with
    | some s =>
      let n := a.get p
      if s.isFree && s'.owner?.isSome then a.set p { n with occupied := n.occupied + 1 }
      else if s.owner?.isSome && s'.owner?.isNone then a.set p { n with released := n.released + 1 }
      else a
    | none => a
  | _, _ => a

/-- The table after the write-back of the copy `c` of key `k`. A key of
another component and a key without a copy write nothing here. -/
def ObjectTable.writeBack (t : ObjectTable) (k : Key) (c : Copy) : ObjectTable :=
  match k, c with
  | .slot p i, .slot s => t.setSlot p i s
  | .counts p, .counts n => t.setCounts p n
  | .kernel, .record r => { t with kernel := r }
  | _, _ => t

/-- `WriteSet::commit`: every copy of the buffer written back into the table,
and the audit counters `a` of the committing CPU increased for the slots
that it occupies and releases; at an armed fault-injection point of a test
build, `InjectedFault`, the buffer discarded. The buffer after it is empty
in both outcomes. -/
def WriteSet.commit (ws : WriteSet) (t : ObjectTable) (a : Audit) (armed : Bool) :
    Except ObjectError (ObjectTable × Audit) :=
  if armed then .error .injectedFault
  else .ok (ws.entries.foldl (fun t' e => t'.writeBack e.1 e.2) t,
    ws.entries.foldl (fun a' e => a'.count t e.1 e.2) a)

/-! ## The write entries on the copies -/

/-- `ObjectTable::occupy(pool, slot, owner)` on the copies of the buffer: it
checks the pool number, which names a pool of the table (`WrongPool`), and
then that the slot number is below the capacity, that the buffer holds the
copies of the slot and of the counts of its pool, and that the slot is free
(`InvalidState`); the copies changed as `occupyCopy` gives, and the
reference of the new object. -/
def ObjectTable.occupy (t : ObjectTable) (ws : WriteSet) (n : UInt64) (i : UInt32)
    (owner : Owner) : Except ObjectError (WriteSet × ObjectRef) :=
  match t.poolOf? n with
  | none => .error .wrongPool
  | some p =>
    match ws.slot? p i.toNat, ws.counts? p with
    | some s, some c => do
      let (s', c', r) ← t.occupyCopy p i.toNat owner s c
      pure (((ws.update (.slot p i.toNat) (.slot s')).update (.counts p) (.counts c')), r)
    | _, _ => .error .invalidState

/-- `ObjectTable::release(reference, kind)` on the copies of the buffer: it
checks the reference as `resolve` does, the pool number of the kind
(`WrongPool`) and the slot number below the capacity (`StaleReference`);
then that the buffer holds the copies of the slot and of the counts of its
pool (`InvalidState`); then, on the copy, that the slot is allocated at the
generation of the reference (`StaleReference`), and that it is neither the
slot of the device directory nor a process slot whose record counts a usage
other than its page-table pages (`InvalidState`); the copies changed as
`releaseCopy` gives. -/
def ObjectTable.release (t : ObjectTable) (ws : WriteSet) (r : ObjectRef) (k : Kind) :
    Except ObjectError WriteSet :=
  match k.pool? with
  | none => .error .wrongPool
  | some p =>
    if t.numberNat p ≠ r.pool.toNat then .error .wrongPool
    else if t.capacity p ≤ r.slot.toNat then .error .staleReference
    else
      match ws.slot? p r.slot.toNat, ws.counts? p with
      | some s, some c => do
        let (s', c') ← ObjectTable.releaseCopy p r s c
        pure ((ws.update (.slot p r.slot.toNat) (.slot s')).update (.counts p) (.counts c'))
      | _, _ => .error .invalidState

/-- A quota entry on the copy of the record of key `k`: `InvalidState` when
the buffer holds no record for the key, otherwise the entry `f` on the copy,
whose error is that of the entry. -/
def WriteSet.withRecord (ws : WriteSet) (k : Key)
    (f : QuotaRecord → Except ObjectError QuotaRecord) : Except ObjectError WriteSet :=
  match ws.record? k with
  | some r => do
    let r' ← f r
    pure (ws.setRecord k r')
  | none => .error .invalidState

/-- A quota entry of two records, `split` or `merge`, on the copies of the
records of keys `k₁` and `k₂`, which differ: `InvalidState` when the buffer
holds no record for one of them, otherwise the entry `f` on the copies. -/
def WriteSet.withRecords (ws : WriteSet) (k₁ k₂ : Key)
    (f : QuotaRecord → QuotaRecord → Except ObjectError (QuotaRecord × QuotaRecord)) :
    Except ObjectError WriteSet :=
  match ws.record? k₁, ws.record? k₂ with
  | some r₁, some r₂ =>
    if k₁ = k₂ then .error .invalidState
    else do
      let (r₁', r₂') ← f r₁ r₂
      pure ((ws.setRecord k₁ r₁').setRecord k₂ r₂')
  | _, _ => .error .invalidState

end Krepi.Spec.Objects
