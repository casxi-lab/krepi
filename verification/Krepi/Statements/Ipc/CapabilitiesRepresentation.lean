module

public import Krepi.Statements.Ipc.ObjectsRepresentation
public import Krepi.SpecProperties.Capabilities.Invariants
public import Krepi.SpecProperties.Objects.Invariants

/-!
# IPC: the representation of the state of the capability tables

The entries `ipc::call`, `ipc::receive` and `ipc::reply` read and write the
capability tables through the functions of the module `capabilities`, so the
target `ipc` extracts their types a further time, into `KrepiGen.Ipc`. This
module states how those values stand for the values of
`Krepi.Spec.Capabilities`, and when the tables of the code, with an object
table and a write-set buffer, stand for a state of that specification.

It is a copy of `Krepi.Statements.Capabilities.Representation`, whose module
documentation describes the relations, and of `itemKey`, `keysOf` and `Kept`
of `Krepi.Statements.Capabilities.WriteEntries`. The copy is necessary
because a module of statements imports the generated definitions of one
target alone (`Krepi.Statements.Basic`), and the types of
`KrepiGen.Capabilities` are not those of this target. Each definition is that
of the same name there, docstring included, in the namespace of the generated
types of this target, and a change of one is a change of the other. The copy
leaves out:

- the results of `revoke`, `abort` and `teardown_step`, which no entry of
  `ipc` calls, so that the target has no type of them;
- the room, the staged keys, the conclusion and the premises that the
  statements of the capability entries share. A write set of `ipc` holds the
  items of several components, and its statements have their own.

The values of the objects component are those of
`Krepi.Statements.Ipc.ObjectsRepresentation`, `refOf` among them.

- `StateRepr` is the state that the write set in progress would leave if it
  were written back now, and `Stored` the state that the last write-back
  left. The write entries of the capability tables read through the copies of
  the buffer, and `lookup` reads the tables alone; an entry of `ipc` uses
  both, so its statements take both.
- `itemKey` gives the key of the buffer for each item of a write set of the
  specification of the tables; `keysOf` the keys that a buffer of the code
  holds, of every component; and `Kept` states that a buffer keeps its items.
  These two read the buffer alone, whatever component staged an item.
-/

@[expose] public section

open Aeneas
open Aeneas.Std (U16)
open KrepiGen.Ipc
open Krepi.Spec.Capabilities
open Krepi.Spec.Objects (Kind Pool WriteSet W)
open Krepi.Statements.Ipc.Objects (refOf poolOf tableOf keyOf WriteSetRepr)

namespace Krepi.Statements.Ipc.Caps

/-! ## Values -/

/-- A 16-bit word of the code as one of the specifications. -/
def word16 (x : U16) : UInt16 := UInt16.ofNat x.val

/-- An error of the code as the error of the specification of the same name,
with the error of the objects component that it carries. -/
def errorOf : capabilities.CapabilityError → CapabilityError
  | .InvalidConfiguration => .invalidConfiguration
  | .InvalidRights => .invalidRights
  | .InvalidSlot => .invalidSlot
  | .InvalidHandle => .invalidHandle
  | .NoCapability => .noCapability
  | .StaleHandle => .staleHandle
  | .WrongType => .wrongType
  | .WrongPool => .wrongPool
  | .StaleReference => .staleReference
  | .TransferGone => .transferGone
  | .PermissionDenied => .permissionDenied
  | .RevocationPending => .revocationPending
  | .TransferPending => .transferPending
  | .InvalidBadge => .invalidBadge
  | .SlotOccupied => .slotOccupied
  | .GenerationExhausted => .generationExhausted
  | .DepthExceeded => .depthExceeded
  | .Object e => .object (Objects.errorOf e)

/-- An entry reference, by its four fields. -/
def entryRefOf (r : capabilities.EntryRef) : EntryRef :=
  ⟨word32 r.process, word64 r.epoch, word16 r.slot, word64 r.generation⟩

/-- What `lookup` gives, by its three fields. -/
def foundOf (f : capabilities.Found) : Found :=
  ⟨entryRefOf f.entry, refOf f.object, word64 f.badge⟩

/-- A mode of the code as the mode of the specification of the same name. -/
def modeOf : capabilities.TransferMode → TransferMode
  | .Copy => .copy
  | .Move => .move

/-! ## The words of an entry -/

/-- The number of a state in the words of an entry. -/
def stateNumber : EntryState → Nat
  | .empty => 0
  | .usable => 1
  | .reservedCopy => 2
  | .reservedMove => 3
  | .retired => 4

/-- The number of a kind in the words of an entry. -/
def kindNumber : Kind → Nat
  | .process => 0
  | .thread => 1
  | .endpoint => 2
  | .reply => 3
  | .notification => 4
  | .vmRegion => 5
  | .deviceDirectory => 6
  | .deviceGrant => 7

/-- The number of a revocation mark in the words of an entry. -/
def markNumber : RevocationMark → Nat
  | .clear => 0
  | .removing => 1

/-- The four words of an entry reference, all 0 for none. -/
def referenceWords (r : EntryRef) : List Nat :=
  [r.process.toNat, r.epoch.toNat, r.slot.toNat, r.generation.toNat]

/-- The 92 words of an entry, as numbers. The words 0 to 2 hold the state, the
generation and the epoch; the word 3 the kind in its bits 0 to 7, the rights
in 8 to 15 and the revocation mark in 16 to 23, the others 0; the words 4 to 6
the reference of the object and the word 7 the badge; the words 8 to 11
`moving`; the words 12 to 75 the 16 references of the path, nearest first and
none beyond its length; and the words 76 to 79, 80 to 83, 84 to 87 and 88 to
91 `previous`, `next`, `first_child` and `last_child`. The places and the
numbers are literals here, not the constants of the code, so that a change of
one of them in the code contradicts the statements. -/
def entryWords (e : Entry) : List Nat :=
  [stateNumber e.state, e.generation.toNat, e.epoch.toNat,
    kindNumber e.kind + 2 ^ 8 * e.rights.toNat + 2 ^ 16 * markNumber e.revocation,
    e.object.pool.toNat, e.object.slot.toNat, e.object.generation.toNat, e.badge.toNat] ++
  referenceWords e.moving ++
  (List.range 16).flatMap (fun k => referenceWords (e.path.getD k .none)) ++
  referenceWords e.previous ++ referenceWords e.next ++
  referenceWords e.firstChild ++ referenceWords e.lastChild

/-- The words `x` of the code stand for the entry `e`: they are its words, and
its path fits the 16 references that they hold. -/
def EntryRepr (x : objects.CapabilityEntry) (e : Entry) : Prop :=
  x.words.val.map (·.val) = entryWords e ∧ e.path.length ≤ 16

/-! ## The table and the copies -/

/-- The words of entry `i` of the table of process slot `p` in the storage that
the object table holds, `capability_slots` entries for each process slot in
their order; none beyond the slots of a table and beyond the storage. -/
def storedEntry (t : objects.ObjectTable) (p i : Nat) : Option objects.CapabilityEntry :=
  if i < t.capacities.capability_slots.val then
    t.capability_tables.val[p * t.capacities.capability_slots.val + i]?
  else none

/-- The count of capabilities of slot `i` of pool `q` that the object table
holds, a field of the slot, that of the device directory included; 0 where the
pool has no slot. -/
def storedCount (t : objects.ObjectTable) (q : Pool) (i : Nat) : Nat :=
  match q with
  | .process => (t.processes.val[i]?).elim 0 (·.capabilities.val)
  | .thread => (t.threads.val[i]?).elim 0 (·.capabilities.val)
  | .endpoint => (t.endpoints.val[i]?).elim 0 (·.capabilities.val)
  | .notification => (t.notifications.val[i]?).elim 0 (·.capabilities.val)
  | .deviceDirectory => if i = 0 then t.directory.capabilities.val else 0
  | .deviceGrant => (t.device_grants.val[i]?).elim 0 (·.capabilities.val)

/-- The items that a buffer holds, in their order: its first `len` keys, each
with its copy, as values of the code. -/
def itemsOf (ws : objects.WriteSet) : List (objects.WriteKey × objects.WriteCopy) :=
  (ws.keys.val.zip ws.copies.val).take ws.len.val

/-- The counts that the write set in progress changed: the first `len` items. -/
def changesOf (T : capabilities.Tables) : List capabilities.Change :=
  T.changes.items.val.take T.changes.len.val

/-- Whether a key is that of entry `i` of the table of process slot `p`. -/
def isEntry (p i : Nat) : objects.WriteKey → Bool
  | .Entry q j => q.val == p && j.val == i
  | _ => false

/-- The words of entry `i` of the table of process slot `p` that a write entry
reads: the copy that the buffer holds under the key of the entry, and the
words of the table when it holds no such key. A key that is held without the
copy of an entry gives none, so that the relation of the entries gives each
key of an entry within the tables such a copy, and each beyond them none. -/
def readEntry (t : objects.ObjectTable) (ws : objects.WriteSet) (p i : Nat) :
    Option objects.CapabilityEntry :=
  match (itemsOf ws).find? (isEntry p i ·.1) with
  | some (_, .Entry x) => some x
  | some _ => none
  | none => storedEntry t p i

/-- The count of capabilities of slot `i` of pool `q` that a write entry reads:
the changed count of the slot, and the count of the table when the write set
has changed none. -/
def readCount (T : capabilities.Tables) (t : objects.ObjectTable) (q : Pool) (i : Nat) : Nat :=
  match (changesOf T).find? (fun c => poolOf c.pool == q && c.slot.val == i) with
  | some c => c.count.val
  | none => storedCount t q i

/-! ## The state -/

/-- The tables `T` and the object table `t` of the code, whose entries and
counts are read by `entry` and `count`, stand for the tables and the counts of
the state `s`. -/
structure TablesRepr (T : capabilities.Tables) (t : objects.ObjectTable)
    (entry : Nat → Nat → Option objects.CapabilityEntry) (count : Pool → Nat → Nat)
    (s : State) : Prop where
  /-- `Tables` holds the number of slots of the capacities. -/
  slots_eq : T.slots = t.capacities.capability_slots
  /-- The storage holds a table for each process slot. -/
  storage_eq : t.capability_tables.val.length =
    t.capacities.processes.val * t.capacities.capability_slots.val
  /-- The state holds a table for each process slot, -/
  tables_eq : s.tables.length = t.capacities.processes.val
  /-- each with an entry for each slot. -/
  table_eq : ∀ table ∈ s.tables, table.length = t.capacities.capability_slots.val
  /-- Every entry that the code reads stands for that of the state, and it reads
  none where the state has none. -/
  entry_eq : ∀ p i, OptionRel EntryRepr (entry p i) (s.entry? p i)
  /-- Every count that the code reads is that of the state. -/
  count_eq : ∀ q i, count q i = s.countAt q i

/-- The tables `T` and the object table `t` of the code stand for the state
`s` as the last write-back left it, whatever changes a write set in progress
holds: the relation of `lookup` and `count`. -/
structure Stored (T : capabilities.Tables) (t : objects.ObjectTable) (s : State) : Prop extends
    TablesRepr T t (storedEntry t) (storedCount t) s where
  /-- The object table stands for that of the state. -/
  objects_eq : tableOf t = s.objects

/-- The shape of the changed counts beside the buffer `B`: at most $W$, each
of another object slot, whose key the buffer holds. -/
def ChangesShaped (T : capabilities.Tables) (B : WriteSet) : Prop :=
  let keys := (changesOf T).map fun c => Krepi.Spec.Objects.Key.slot (poolOf c.pool) c.slot.val
  T.changes.len.val ≤ W ∧ keys.Nodup ∧ ∀ k ∈ keys, k ∈ B.keys

/-- The tables `T`, the object table `t` and the write-set buffer `ws` of the
code, which stands for `B`, stand for the state `s` that the write set would
leave if it were written back: the relation of the write entries. -/
structure StateRepr (T : capabilities.Tables) (t : objects.ObjectTable) (ws : objects.WriteSet)
    (B : WriteSet) (s : State) : Prop extends
    TablesRepr T t (readEntry t ws) (readCount T t) s where
  /-- The buffer of the code stands for `B`, -/
  buffer_eq : WriteSetRepr ws B
  /-- whose keys are distinct, each with a copy of its kind, -/
  buffer_shaped : B.WellFormed (tableOf t)
  /-- and which, written back, gives the object table of the state. -/
  objects_eq : B.result (tableOf t) = s.objects
  /-- The changed counts keep their shape. -/
  changes_shaped : ChangesShaped T B

/-! ## The keys and the items of a buffer -/

/-- The key under which the buffer holds an item of a write set of the
specification: an entry by the number that `Objects.keyOf` gives it, an object
slot, the counts of a pool and the record of the kernel domain under the keys
of the same names, and the quota record of a process under the key of its
process slot. The slot of a process and its record are two items of the
specification and one of the buffer. -/
def itemKey : Key → Krepi.Spec.Objects.Key
  | .entry p i => .other (2 ^ 64 + p * 2 ^ 32 + i)
  | .object q i => .slot q i
  | .counts q => .counts q
  | .record i => .slot .process i
  | .kernel => .kernel

/-- The keys that a buffer of the code holds. -/
def keysOf (ws : objects.WriteSet) : List Krepi.Spec.Objects.Key :=
  (itemsOf ws).map (keyOf ·.1)

/-- The buffer `ws'` holds the items of `ws` at their places, under their keys,
and with their copies, as values of the code, unless the key is one of
`changed`. -/
def Kept (ws ws' : objects.WriteSet) (changed : List Krepi.Spec.Objects.Key) : Prop :=
  ∀ (i : Nat) k c, (itemsOf ws)[i]? = some (k, c) →
    ∃ c', (itemsOf ws')[i]? = some (k, c') ∧ (keyOf k ∉ changed → c' = c)

end Krepi.Statements.Ipc.Caps
