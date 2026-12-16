module

public import Krepi.Spec.Capabilities.Basic

/-!
# Capabilities: entries, tables, counts and the state of the component

The entry of a capability table with its fields (`Derivation links`), the
state on which the entries of the component act, the view of a table for the
process that occupies its process slot (`Handles`), entry references and
their liveness (`Terms`), the counts of capabilities (`Capability counts`),
the keys of the items that the write entries change (`Check and execute`),
`Tables::new` and `Tables::count` of the contract's entry table
(`docs/domains/objects-capabilities/capabilities/contract.md`).

The state holds the object table of the objects component, the capability
table of each process slot, by slot number, and the count of capabilities of
each object slot, by pool and slot number. The objects specification's
slots hold no count, so the counts are held here; its process slots hold the
quota record of their process, which the entries charge and credit with
`QuotaRecord.charge` and `QuotaRecord.credit`. A table is an input as its type
admits it: a slot number beyond the list of a table holds no entry, which no
entry takes as empty or filled, and a write there changes nothing; on the
states that `Tables::new` builds every table holds `capability_slots`
entries. A count beyond its list is 0.

The entries act on the state as on the copies of the write set of their
caller (`Check and execute`): the write-set buffer, its staging, its commit
and its discard belong to the objects component and to the composing
operation, which `Krepi.Spec.Capabilities.Composed` states. The checks of an
entry come before its first write, and an entry that fails gives its error
and no state, so a refused call changes nothing (`Errors`, No change on
failure).

Each process argument of an entry is the reference of a process, `ObjectRef`
of the objects component: its slot number names the table and its
generation is the generation of the process, for which the generations of
the table count (`Handles`, Generations). The entries do not resolve it: the
caller is the process of the running thread, and the composing operation
names a live process for the others.
-/

@[expose] public section

namespace Krepi.Spec.Capabilities

open Krepi.Spec.Objects (Kind ObjectRef ObjectTable Pool PerPool QuotaRecord Capacities)

/-! ## Entries -/

/-- The state of an entry (`Terms`, Entry): empty, usable, reserved for a
copy, reserved for a move, or retired. -/
inductive EntryState where
  | empty
  | usable
  | reservedCopy
  | reservedMove
  | retired
  deriving DecidableEq, Repr, Inhabited

/-- The revocation mark of an entry: clear, or removing while a revocation of
its descendants is pending (`Derivation links`, `revocation`). -/
inductive RevocationMark where
  | clear
  | removing
  deriving DecidableEq, Repr, Inhabited

/-- `capabilities::Entry`: the fields of an entry in the order of the field
table of `Derivation links`. The path is the list of the references that the
entry's array of `MAX_DEPTH` holds, nearest first, without the unused ones,
which are none. -/
structure Entry where
  state : EntryState
  generation : UInt64
  epoch : UInt64
  kind : Kind
  rights : UInt8
  revocation : RevocationMark
  object : ObjectRef
  badge : UInt64
  moving : EntryRef
  path : List EntryRef
  previous : EntryRef
  next : EntryRef
  firstChild : EntryRef
  lastChild : EntryRef
  deriving DecidableEq, Repr, Inhabited

/-- An entry that keeps only its state, generation and epoch, the others none
or 0, as an empty or retired entry does; its kind is the first. -/
def Entry.cleared (st : EntryState) (g epoch : UInt64) : Entry :=
  ⟨st, g, epoch, .process, 0, .clear, ⟨0, 0, 0⟩, 0, .none, [], .none, .none, .none, .none⟩

/-- An entry as `Tables::new` writes it: empty at generation 1 with the epoch
0, which no process has. -/
def Entry.fresh : Entry := .cleared .empty 1 0

/-- Whether an entry is filled: usable or reserved, holding a capability. -/
def Entry.filled (e : Entry) : Bool :=
  match e.state with
  | .usable | .reservedCopy | .reservedMove => true
  | _ => false

/-- Whether an entry is reserved, for a copy or a move. -/
def Entry.reserved (e : Entry) : Bool :=
  match e.state with
  | .reservedCopy | .reservedMove => true
  | _ => false

/-- The entry after its deletion: empty at its next generation, or retired
at $2^{48} - 1$, with its epoch (`Handles`, Generations; `Close`, Effect). -/
def Entry.deleted (e : Entry) : Entry :=
  if e.generation.toNat < TABLE_GENERATION_MAX then .cleared .empty (e.generation + 1) e.epoch
  else .cleared .retired e.generation e.epoch

/-! ## The state -/

/-- The state of the component: the object table, the capability table of each
process slot by slot number, and the count of capabilities of each object
slot by pool and slot number. -/
structure State where
  objects : ObjectTable
  tables : List (List Entry)
  counts : PerPool (List Nat)
  deriving DecidableEq, Repr, Inhabited

/-- `capability_slots` of the capacities: the slots of every table. -/
def State.slots (s : State) : Nat := s.objects.caps.record.capabilitySlots.toNat

/-- The entry of slot `i` of the table of process slot `p`, none where the
table holds no entry. -/
def State.entry? (s : State) (p i : Nat) : Option Entry := (s.tables.getD p [])[i]?

/-- The entry of slot `i` of the table of the process `proc` as that process
sees it (`Handles`, Generations): the entry when its epoch is the generation
of the process; empty at generation 1 when it is another, the entry of an
earlier process or of none; retired where the table holds no entry. -/
def State.view (s : State) (proc : ObjectRef) (i : Nat) : Entry :=
  match s.entry? proc.slot.toNat i with
  | some e => if e.epoch == proc.generation then e else .cleared .empty 1 proc.generation
  | none => .cleared .retired 0 proc.generation

/-- The state with the entry of slot `i` of the table of process slot `p`
replaced by `e`; nothing changes where the table holds no entry. -/
def State.setEntry (s : State) (p i : Nat) (e : Entry) : State :=
  { s with tables := s.tables.set p ((s.tables.getD p []).set i e) }

/-! ## Entry references -/

/-- The reference of slot `i` of the table of `proc` at the generation `g`. -/
def refAt (proc : ObjectRef) (i : Nat) (g : UInt64) : EntryRef :=
  ⟨proc.slot, proc.generation, UInt16.ofNat i, g⟩

/-- The reference of the entry `e` in slot `i` of the table of process slot
`p`, at its epoch and generation. -/
def Entry.ref (e : Entry) (p i : Nat) : EntryRef :=
  ⟨UInt32.ofNat p, e.epoch, UInt16.ofNat i, e.generation⟩

/-- The entry of the slot that a reference names, whatever its generations. -/
def State.deref? (s : State) (r : EntryRef) : Option Entry := s.entry? r.process.toNat r.slot.toNat

/-- Whether a reference is live: not none, and its entry filled with both of
its generations (`Terms`, Entry reference). -/
def State.live (s : State) (r : EntryRef) : Bool :=
  !r.isNone &&
    (s.deref? r).any fun e => e.filled && e.epoch == r.epoch && e.generation == r.generation

/-- Whether a reference names a reservation at both of its generations
(`Transfer`, Commit and Abort). -/
def State.reservedAt (s : State) (r : EntryRef) : Bool :=
  !r.isNone &&
    (s.deref? r).any fun e => e.reserved && e.epoch == r.epoch && e.generation == r.generation

/-- The state with the entry of a live reference changed by `f`; nothing
changes for a reference that is not live. -/
def State.update (s : State) (r : EntryRef) (f : Entry → Entry) : State :=
  match s.deref? r with
  | some e => if s.live r then s.setEntry r.process.toNat r.slot.toNat (f e) else s
  | none => s

/-- The first live reference of a path: the nearest live ancestor of an entry
with that path, none when it has none (`Derivation links`, Ancestors). -/
def State.nearest (s : State) (path : List EntryRef) : EntryRef :=
  (path.find? s.live).getD .none

/-- Whether an entry that a live reference of the path names is marked for
revocation (`Lookup`, check 7). -/
def State.markedAncestor (s : State) (path : List EntryRef) : Bool :=
  path.any fun r => s.live r && (s.deref? r).any (·.revocation == .removing)

/-! ## Counts and records -/

/-- The count of capabilities of slot `i` of pool `q`, 0 beyond its list. -/
def State.countAt (s : State) (q : Pool) (i : Nat) : Nat := (s.counts.get q).getD i 0

/-- The state with the count of slot `i` of pool `q` replaced by `n`. -/
def State.setCount (s : State) (q : Pool) (i n : Nat) : State :=
  { s with counts := s.counts.set q ((s.counts.get q).set i n) }

/-- The count of the object of an entry of kind `k` with one more
(`Capability counts`, Changes): nothing for a reply, which counts for no
object, or for a kind without a pool. -/
def State.addCount (s : State) (r : ObjectRef) (k : Kind) : State :=
  match k with
  | .reply => s
  | _ =>
    match k.pool? with
    | some q => s.setCount q r.slot.toNat (s.countAt q r.slot.toNat + 1)
    | none => s

/-- The quota record of the process in slot `i` of the process pool. -/
def State.record? (s : State) (i : Nat) : Option QuotaRecord :=
  (s.objects.slot? .process i).map (·.record)

/-- A quota entry of the objects component on the record of process slot `i`:
its error as the entries return it, and `InvalidState` where the pool has no
slot, as for a copy that the buffer does not hold. -/
def State.withRecord (s : State) (i : Nat)
    (f : QuotaRecord → Except Objects.ObjectError QuotaRecord) : Except CapabilityError State :=
  match s.objects.slot? .process i with
  | some sl =>
    match f sl.record with
    | .ok r => .ok { s with objects := s.objects.setSlot .process i { sl with record := r } }
    | .error e => .error (.ofObject e)
  | none => .error (.object .invalidState)

/-- The charge of one capability slot to the process of table `p`
(`Derivation and badges`, the charge). -/
def State.charge (s : State) (p : Nat) : Except CapabilityError State :=
  s.withRecord p (·.charge .capabilitySlots 1 .ordinary)

/-- The credit of one capability slot to the process of table `p` (`Close`,
Effect). -/
def State.credit (s : State) (p : Nat) : Except CapabilityError State :=
  s.withRecord p (·.credit .capabilitySlots 1 .ordinary)

/-! ## Keys of the items that the write entries change -/

/-- The items of a write set, by the items of the objects contract
(`Check and execute`): an entry of a table; an object slot with its count;
the counts of a pool; the quota record of a process, in its process slot;
and the record of the kernel domain. -/
inductive Key where
  | entry (p i : Nat)
  | object (q : Pool) (i : Nat)
  | counts (q : Pool)
  | record (i : Nat)
  | kernel
  deriving DecidableEq, Repr, Inhabited

/-- The key of the entry that a reference names. -/
def EntryRef.key (r : EntryRef) : Key := .entry r.process.toNat r.slot.toNat

/-- The key of the object slot of a reference of kind `k`, none for a kind
without a pool. -/
def objectKey (r : ObjectRef) (k : Kind) : List Key :=
  match (objectKind k).pool? with
  | some q => [.object q r.slot.toNat]
  | none => []

/-- Whether `s'` equals `s` outside the items of `keys`: the capacities and
pool numbers, the number of tables and of entries of each, and every entry,
object slot with its count, counts of a pool and quota record whose key is
not among `keys`. -/
def State.SameOutside (keys : List Key) (s s' : State) : Prop :=
  s'.objects.caps = s.objects.caps ∧ s'.objects.first = s.objects.first ∧
    s'.tables.length = s.tables.length ∧
    (∀ p, (s'.tables.getD p []).length = (s.tables.getD p []).length) ∧
    (∀ p i, Key.entry p i ∉ keys → s'.entry? p i = s.entry? p i) ∧
    (∀ q i, Key.object q i ∉ keys →
      (s'.objects.slot? q i).map (fun x => (x.state, x.generation)) =
        (s.objects.slot? q i).map (fun x => (x.state, x.generation)) ∧
        s'.countAt q i = s.countAt q i) ∧
    (∀ q, Key.counts q ∉ keys → s'.objects.counts q = s.objects.counts q) ∧
    (∀ q i, (q = .process → Key.record i ∉ keys) →
      (s'.objects.slot? q i).map (·.record) = (s.objects.slot? q i).map (·.record)) ∧
    (Key.kernel ∉ keys → s'.objects.kernel = s.objects.kernel)

/-! ## `Tables::new` and the initial state -/

/-- `Tables::new(capacities, entries)`: it checks that its storage, the slice
of `entries` entries of the carved storage, holds `capability_slots` entries
for every slot of the process pool (`InvalidConfiguration` of the objects
component) before its first write; then every entry of every table empty at
generation 1 with the epoch 0 (`Check and execute`). It runs once at boot and
cannot fail after its check. -/
def Tables.new (c : Capacities) (entries : Nat) : Except CapabilityError (List (List Entry)) :=
  let n := c.record.capabilitySlots.toNat
  if entries ≠ c.capacity .process * n then .error .invalidConfiguration
  else .ok (List.replicate (c.capacity .process) (List.replicate n Entry.fresh))

/-- The counts of 0 for every slot of every pool of the table: a free slot has
the count 0 (`Capability counts`, Counts). -/
def zeroCounts (t : ObjectTable) : PerPool (List Nat) :=
  ⟨List.replicate (t.capacity .process) 0, List.replicate (t.capacity .thread) 0,
    List.replicate (t.capacity .endpoint) 0, List.replicate (t.capacity .notification) 0,
    List.replicate (t.capacity .deviceDirectory) 0, List.replicate (t.capacity .deviceGrant) 0⟩

/-- The state after `ObjectTable::new` and `Tables::new`: the table, the
tables and every count 0. -/
def State.init (t : ObjectTable) (tables : List (List Entry)) : State :=
  ⟨t, tables, zeroCounts t⟩

/-! ## `Tables::count` -/

/-- `Tables::count(root, reference)`: the count of capabilities of a live
reference, or the error of `resolve` for the kind of the pool that its pool
number names: `WrongPool` when no pool of the table has that number,
`StaleReference` when its slot is not allocated at its generation
(`Capability counts`, Query). It writes nothing. -/
def State.count (s : State) (r : ObjectRef) : Except CapabilityError Nat :=
  match s.objects.poolOf? r.pool with
  | none => .error .wrongPool
  | some q =>
    match s.objects.resolve r q.kind with
    | .ok _ => .ok (s.countAt q r.slot.toNat)
    | .error e => .error (.ofObject e)

end Krepi.Spec.Capabilities
