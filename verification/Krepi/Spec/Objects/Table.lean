module

public import Krepi.Spec.Objects.Capacities
public import Krepi.Spec.Objects.Quota

/-!
# Objects: the object table

`ObjectTable::new`, `resolve`, `choose` and `counts` of rows 2 to 4 and 8 of
the contract's entry table
(`docs/domains/objects-capabilities/objects/contract.md`), and the effect of
`occupy` and `release`, row 5, on the copies of a slot and of the counts of
its pool, with the rules of `Object kinds and pools`,
`Identities and generations`, `Determinism` and `Check and execute`. The
entries `occupy` and `release` find those copies in the write-set buffer of
the executing CPU, `Krepi.Spec.Objects.WriteSet`.

The table holds its capacities, the number of its first pool, the six pools
and the quota record of the kernel domain. A pool is the list of its slots
and its counts of free, allocated and retired slots. A slot records its
state, free, allocated with its owner, or retired; its generation; and the
quota record of its process, which only slots of the process pool use and
which is the record with every limit and usage 0 in every other slot. The
fields that the components of the kinds define, among them the count of
capabilities of each object, are not modelled. The pool numbers are the
first pool number and the five after it, in the order of `Pool`, so a
number names at most one pool of the table.

The capacity of a pool is that of the capacities of the table, a 32-bit
field of the record for the five carved pools and 1 for the device
directory, so every slot number below it fits the 32 bits of a reference.
A table is an input as its type admits it: a pool whose list holds fewer
slots than its capacity has no slot at the missing numbers, which no entry
takes as free or allocated. On the tables that `ObjectTable::new` builds the
list holds exactly the capacity. The counts are `Nat`: on those tables they
are at most the capacity.

Every entry checks in the order of its rule and returns the error of the
first broken rule and nothing else. `resolve`, `choose` and `counts` write
nothing, so a refused request writes nothing and the table keeps no count of
failures (`Errors`, No change on failure).
-/

@[expose] public section

namespace Krepi.Spec.Objects

/-! ## Slots and pools -/

/-- The state of a slot: free, allocated with its owner, or retired, which
it stays until the next boot. -/
inductive SlotState where
  | free
  | allocated (owner : Owner)
  | retired
  deriving DecidableEq, Repr, Inhabited

/-- A slot: its state, its generation and the quota record of its process
(`Object kinds and pools`, Slots; `Metadata quotas`, Records). -/
structure Slot where
  state : SlotState
  generation : UInt64
  record : QuotaRecord
  deriving DecidableEq, Repr, Inhabited

/-- A slot as `ObjectTable::new` writes it in a carved pool: free at
generation 1, with the record of 0. -/
def Slot.fresh : Slot := ⟨.free, 1, .zero⟩

/-- Whether the slot is free. A retired slot is not free. -/
def Slot.isFree (s : Slot) : Bool :=
  match s.state with
  | .free => true
  | _ => false

/-- The owner of an allocated slot, none for a free or retired one. -/
def Slot.owner? (s : Slot) : Option Owner :=
  match s.state with
  | .allocated o => some o
  | _ => none

/-- Whether the slot is allocated at the generation `g`. -/
def Slot.liveAt (s : Slot) (g : UInt64) : Bool := s.owner?.isSome && s.generation == g

/-- The current generation of a slot (`Terms`, Generation): its generation,
or $2^{64}$ when it is retired, which no 64-bit generation equals. -/
def Slot.current (s : Slot) : Nat :=
  match s.state with
  | .retired => 2 ^ 64
  | _ => s.generation.toNat

/-- The counts of a pool: its free, allocated and retired slots
(`Identities and generations`, Counts). -/
structure Counts where
  free : Nat
  allocated : Nat
  retired : Nat
  deriving DecidableEq, Repr, Inhabited

/-- A pool: its slots, by slot number, and its counts. -/
structure PoolState where
  slots : List Slot
  counts : Counts
  deriving DecidableEq, Repr, Inhabited

/-- `objects::ObjectTable`: the capacities, the number of the first pool,
the six pools and the quota record of the kernel domain. -/
structure ObjectTable where
  caps : Capacities
  first : UInt64
  pools : PerPool PoolState
  kernel : QuotaRecord
  deriving DecidableEq, Repr, Inhabited

/-! ## Pools of the table -/

/-- The capacity of a pool of the table. -/
def ObjectTable.capacity (t : ObjectTable) (p : Pool) : Nat := t.caps.capacity p

/-- The control reserve of a pool of the table. -/
def ObjectTable.reserve (t : ObjectTable) (p : Pool) : Nat := t.caps.reserve p

/-- The pool number of a pool, exact: the first pool number plus its place.
-/
def ObjectTable.numberNat (t : ObjectTable) (p : Pool) : Nat := t.first.toNat + p.offset

/-- The pool number of a pool, as 64 bits; on the tables that
`ObjectTable::new` builds it equals `numberNat`. -/
def ObjectTable.number (t : ObjectTable) (p : Pool) : UInt64 := UInt64.ofNat (t.numberNat p)

/-- The pool of the table whose number is `n`, none when no pool has it. -/
def ObjectTable.poolOf? (t : ObjectTable) (n : UInt64) : Option Pool :=
  Pool.all.find? (fun p => t.numberNat p == n.toNat)

/-- The slot `i` of a pool: none at or beyond its capacity, or where the list
of the pool holds no slot. -/
def ObjectTable.slot? (t : ObjectTable) (p : Pool) (i : Nat) : Option Slot :=
  if i < t.capacity p then (t.pools.get p).slots[i]? else none

/-- Whether a reference is live (`Terms`, Live reference): its pool is a pool
of the table, its slot number is below the capacity of that pool, and its
slot is allocated at exactly its generation. -/
def ObjectTable.live (t : ObjectTable) (r : ObjectRef) : Bool :=
  match t.poolOf? r.pool with
  | none => false
  | some p =>
    match t.slot? p r.slot.toNat with
    | some s => s.liveAt r.generation
    | none => false

/-- The table with slot `i` of pool `p` replaced by `s`; nothing changes at a
number where the pool has no slot. -/
def ObjectTable.setSlot (t : ObjectTable) (p : Pool) (i : Nat) (s : Slot) : ObjectTable :=
  if i < t.capacity p then
    let q := t.pools.get p
    { t with pools := t.pools.set p { q with slots := q.slots.set i s } }
  else t

/-- The table with the counts of pool `p` replaced by `c`. -/
def ObjectTable.setCounts (t : ObjectTable) (p : Pool) (c : Counts) : ObjectTable :=
  { t with pools := t.pools.set p { t.pools.get p with counts := c } }

/-! ## Building the table -/

/-- The storage that the boot wiring hands to `ObjectTable::new`: the slots
of the slices of the five carved pools. -/
structure Storage where
  processes : Nat
  threads : Nat
  endpoints : Nat
  notifications : Nat
  deviceGrants : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Whether the storage holds exactly the slots that the capacities give for
each carved pool. -/
def Storage.fits (st : Storage) (c : Capacities) : Bool :=
  st.processes == c.capacity .process && st.threads == c.capacity .thread &&
    st.endpoints == c.capacity .endpoint && st.notifications == c.capacity .notification &&
    st.deviceGrants == c.capacity .deviceGrant

/-- A carved pool of `n` slots as `ObjectTable::new` writes it: every slot
free at generation 1, and the counts `n` free. -/
def PoolState.fresh (n : Nat) : PoolState := ⟨List.replicate n Slot.fresh, ⟨n, 0, 0⟩⟩

/-- The device directory as `ObjectTable::new` writes it: its one slot
allocated at generation 1 for the kernel domain. -/
def PoolState.directory : PoolState := ⟨[⟨.allocated .kernel, 1, .zero⟩], ⟨0, 1, 0⟩⟩

/-- `ObjectTable::new(capacities, first, storage)`: it checks the capacities
(checks 2 to 4), the sizes of its storage and the first pool number, which
is not 0 and whose five successors fit 64 bits, each with
`InvalidConfiguration`, before its first write; then every slot of the five
carved pools free at generation 1, their counts, the slot of the device
directory allocated at generation 1 for the kernel domain, and the record of
the kernel domain with every limit and usage 0. It runs once at boot and
cannot fail after its checks. -/
def ObjectTable.new (c : Capacities) (first : UInt64) (st : Storage) :
    Except ObjectError ObjectTable :=
  if !c.valid then .error .invalidConfiguration
  else if !st.fits c then .error .invalidConfiguration
  else if first.toNat = 0 ∨ 2 ^ 64 ≤ first.toNat + 5 then .error .invalidConfiguration
  else .ok
    { caps := c, first := first,
      pools := ⟨PoolState.fresh (c.capacity .process), PoolState.fresh (c.capacity .thread),
        PoolState.fresh (c.capacity .endpoint), PoolState.fresh (c.capacity .notification),
        PoolState.directory, PoolState.fresh (c.capacity .deviceGrant)⟩,
      kernel := .zero }

/-! ## The read entries -/

/-- `ObjectTable::resolve(reference, kind)`: the slot of a live reference to
an object of the kind. It checks in this order: the pool number is the
number of the pool of the kind, and a kind without a pool, a reply or a VM
region, has none (`WrongPool`); the slot number is below the capacity of the
pool, the slot is allocated and its generation equals that of the reference
(`StaleReference`). Total on every representable reference; it writes
nothing. -/
def ObjectTable.resolve (t : ObjectTable) (r : ObjectRef) (k : Kind) : Except ObjectError Slot :=
  match k.pool? with
  | none => .error .wrongPool
  | some p =>
    if t.numberNat p ≠ r.pool.toNat then .error .wrongPool
    else
      match t.slot? p r.slot.toNat with
      | some s => if s.liveAt r.generation then .ok s else .error .staleReference
      | none => .error .staleReference

/-- The lowest slot number from `lo` below `hi` whose slot is free. -/
def ObjectTable.lowestFree (t : ObjectTable) (p : Pool) (lo hi : Nat) : Option Nat :=
  (List.range' lo (hi - lo)).find? fun i =>
    match t.slot? p i with
    | some s => s.isFree
    | none => false

/-- `ObjectTable::choose(pool, class)`: the lowest free slot of the range of
the class. The ordinary range of a pool of capacity $N$ and control reserve
$r$ is the slots $0$ to $N - r - 1$, the reserved tail the slots $N - r$ to
$N - 1$; an ordinary allocation takes the lowest free slot of the ordinary
range, a control allocation that of the reserved tail and, when the tail has
none, that of the ordinary range. It checks the pool number, which names a
pool of the table (`WrongPool`), and then that the range has a free slot
(`PoolExhausted`). It writes nothing. -/
def ObjectTable.choose (t : ObjectTable) (n : UInt64) (cls : AllocClass) :
    Except ObjectError UInt32 :=
  match t.poolOf? n with
  | none => .error .wrongPool
  | some p =>
    let o := t.capacity p - t.reserve p
    let found :=
      match cls with
      | .ordinary => t.lowestFree p 0 o
      | .control =>
        match t.lowestFree p o (t.capacity p) with
        | some i => some i
        | none => t.lowestFree p 0 o
    match found with
    | some i => .ok (UInt32.ofNat i)
    | none => .error .poolExhausted

/-- `ObjectTable::counts(pool)`: the free, allocated and retired slots of a
pool. It takes a pool of the table, not a number, and has no error; it
writes nothing. -/
def ObjectTable.counts (t : ObjectTable) (p : Pool) : Counts := (t.pools.get p).counts

/-! ## The effects on the copies -/

/-- Whether a quota record counts no usage, ordinary or control, of an item
other than the page-table pages: the condition of the release of a process
slot. -/
def QuotaRecord.onlyTables (r : QuotaRecord) : Bool :=
  Item.all.all fun i => i == .pageTables || (r.get i).used == 0

/-- The effect of `occupy(pool, slot, owner)` on the copy `s` of slot `i` of
pool `p` and the copy `c` of its counts: `InvalidState` unless the slot
number is below the capacity and the slot is free; otherwise the slot
allocated with the owner at its generation, for a process slot with the
starting state of its quota record, one slot moved from free to allocated,
and the reference of the new object. -/
def ObjectTable.occupyCopy (t : ObjectTable) (p : Pool) (i : Nat) (owner : Owner) (s : Slot)
    (c : Counts) : Except ObjectError (Slot × Counts × ObjectRef) :=
  if !(i < t.capacity p && s.isFree) then .error .invalidState
  else
    let record :=
      if p = .process then
        QuotaRecord.start (UInt64.ofNat t.caps.record.capabilitySlots.toNat) t.caps.tablePool
      else s.record
    let c' : Counts := { c with free := c.free - 1, allocated := c.allocated + 1 }
    .ok (⟨.allocated owner, s.generation, record⟩, c',
      ⟨t.number p, UInt32.ofNat i, s.generation⟩)

/-- The effect of `release(reference, kind)` on the copy `s` of the slot of
the reference in pool `p` and the copy `c` of its counts, once the pool
number and the slot number have passed: `StaleReference` unless the slot is
allocated at the generation of the reference; `InvalidState` for the slot of
the device directory, which is never released, and for a process slot whose
quota record counts a usage other than its page-table pages; otherwise the
slot free at the next generation, or retired from $2^{64} - 1$, with its
owner and quota record cleared, and one slot moved from allocated to free or
to retired. -/
def ObjectTable.releaseCopy (p : Pool) (r : ObjectRef) (s : Slot) (c : Counts) :
    Except ObjectError (Slot × Counts) :=
  if !s.liveAt r.generation then .error .staleReference
  else if p = .deviceDirectory then .error .invalidState
  else if p = .process && !s.record.onlyTables then .error .invalidState
  else if s.generation.toNat < GENERATION_MAX then
    .ok (⟨.free, s.generation + 1, .zero⟩,
      { c with allocated := c.allocated - 1, free := c.free + 1 })
  else
    .ok (⟨.retired, s.generation, .zero⟩,
      { c with allocated := c.allocated - 1, retired := c.retired + 1 })

end Krepi.Spec.Objects
